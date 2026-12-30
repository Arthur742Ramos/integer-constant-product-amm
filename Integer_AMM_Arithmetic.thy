theory Integer_AMM_Arithmetic
  imports Main
begin

section \<open>Integer constant-product arithmetic\<close>

text \<open>The reserve mathematics uses unbounded natural numbers. In particular,
these definitions do not depend on fee schedules, an account representation,
a blockchain, or a fixed minimum share supply.\<close>

definition amm_swap_out :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "amm_swap_out x y n = y*n div (x+n)"

definition amm_ceil :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "amm_ceil a b = (a + (b-1)) div b"

lemma amm_swap_out_strict:
  assumes "0 < x" "0 < y"
  shows "amm_swap_out x y n < y"
proof -
  have "y*n < y*(x+n)"
    using assms by (simp add: mult_less_cancel1)
  thus ?thesis unfolding amm_swap_out_def
    using assms by (simp add: div_less_iff_less_mult mult.commute)
qed


lemma amm_withdrawal_fraction_bound:
  fixes x n s :: nat
  assumes "n<s" "0<x"
  shows "x*n div s < x"
  using assms by (simp add: div_less_iff_less_mult mult.commute)


lemma amm_ceil_bound:
  fixes a b m :: nat
  assumes "b>0" "a \<le> m*b"
  shows "amm_ceil a b \<le> m"
proof -
  have "a+(b-1) < (Suc m)*b" using assms by (simp; arith)
  hence "(a+(b-1)) div b < Suc m" using less_mult_imp_div_less by blast
  thus ?thesis by (simp add: amm_ceil_def)
qed

lemma amm_ceil_enough:
  fixes a b :: nat
  assumes "b>0"
  shows "a \<le> amm_ceil a b * b"
proof -
  let ?z = "a+(b-1)"
  have "?z div b < Suc (?z div b)" by simp
  hence " ?z < Suc (?z div b) * b"
    using div_less_iff_less_mult[OF assms, of ?z "Suc (?z div b)"] by blast
  thus ?thesis using assms by (simp add: amm_ceil_def; arith)
qed


lemma amm_swap_product:
  fixes x y n f :: nat
  assumes "0<x" "0<y"
  shows "x*y \<le> (x+n+f)*(y-amm_swap_out x y n)"
proof -
  let ?o = "amm_swap_out x y n"
  have O: "?o < y" using assms by (rule amm_swap_out_strict)
  have B: "?o*(x+n) \<le> y*n" unfolding amm_swap_out_def by simp
  have E: "(y-?o)+?o = y" using O by simp
  have B': "?o*x + ?o*n \<le> (y-?o)*n + ?o*n"
    using B by (metis E add_mult_distrib add_mult_distrib2)
  hence L: "x*?o \<le> n*(y-?o)" by (simp add: mult.commute)
  have "x*y = x*(y-?o) + x*?o"
    using E by (metis add_mult_distrib2)
  also have "\<dots> \<le> x*(y-?o) + n*(y-?o) + f*(y-?o)" using L by arith
  also have "\<dots> = (x+n+f)*(y-?o)" by (simp only: add_mult_distrib)
  finally show ?thesis .
qed

lemma amm_multiply_sides:
  fixes x y s x' y' s' :: nat
  assumes "x*s' \<le> x'*s" "y*s' \<le> y'*s"
  shows "x*y*(s'*s') \<le> x'*y'*(s*s)"
  using mult_le_mono[OF assms] by (simp add: algebra_simps)

lemma amm_add_side:
  fixes x s n :: nat
  assumes "0<s"
  shows "x*(s+n) \<le> (x+amm_ceil (x*n) s)*s"
  using amm_ceil_enough[OF assms, of "x*n"] by (simp add: algebra_simps)

lemma amm_remove_side:
  fixes x s n :: nat
  assumes "n<s" "0<x"
  shows "x*(s-n) \<le> (x-x*n div s)*s"
proof -
  let ?o = "x*n div s"
  have O: "?o < x" using assms by (rule amm_withdrawal_fraction_bound)
  have A: "?o*s \<le> x*n" by simp
  have E: "x-?o+?o = x" using O by simp
  have E': "s-n+n = s" using assms by simp
  have B: "(x-?o)*s + ?o*s = x*s"
    using arg_cong[OF E, of "\<lambda>z. z*s"] by (simp add: add_mult_distrib)
  have C: "x*(s-n) + x*n = x*s"
    using arg_cong[OF E', of "\<lambda>z. x*z"] by (simp add: add_mult_distrib2)
  from A B C show ?thesis by arith
qed


lemma amm_floor_slack_exact:
  fixes a b :: nat
  shows "a - (a div b)*b = a mod b"
  using div_mult_mod_eq[of a b] by arith

lemma amm_remove_slack:
  fixes x s n :: nat
  assumes "0<x" "n<s"
  shows "(x-x*n div s)*s-x*(s-n) = (x*n) mod s"
proof -
  let ?o = "x*n div s"
  have O: "?o<x" using amm_withdrawal_fraction_bound[OF assms(2,1)] .
  have A: "x-?o+?o=x" using O by simp
  have B: "s-n+n=s" using assms by simp
  have E: "(x-?o)*s + ?o*s = x*s"
    using arg_cong[OF A, of "\<lambda>z. z*s"] by (simp add: add_mult_distrib)
  have F: "x*(s-n) + x*n = x*s"
    using arg_cong[OF B, of "\<lambda>z. x*z"] by (simp add: add_mult_distrib2)
  have G: "?o*s \<le> x*n" by simp
  have "(x-?o)*s-x*(s-n) = x*n-?o*s" using E F G by arith
  thus ?thesis by (simp add: amm_floor_slack_exact)
qed

lemma amm_remove_slack_bound:
  fixes x s n :: nat
  assumes "0<x" "n<s"
  shows "(x-x*n div s)*s-x*(s-n) < s"
  using assms by (simp add: amm_remove_slack mod_less_divisor)

lemma amm_ceiling_slack_bound:
  fixes a b :: nat
  assumes "0<b"
  shows "amm_ceil a b*b-a < b"
proof -
  have "(amm_ceil a b)*b \<le> a+(b-1)" unfolding amm_ceil_def by simp
  moreover have "a \<le> amm_ceil a b*b" using amm_ceil_enough[OF assms] .
  ultimately show ?thesis using assms by arith
qed

lemma amm_add_slack:
  fixes x s n :: nat
  shows "(x+amm_ceil (x*n) s)*s-x*(s+n) = amm_ceil (x*n) s*s-x*n"
  by (simp only: add_mult_distrib add_mult_distrib2 add_diff_cancel_left')

lemma amm_add_slack_bound:
  fixes x s n :: nat
  assumes "0<s"
  shows "(x+amm_ceil (x*n) s)*s-x*(s+n)<s"
  using amm_ceiling_slack_bound[OF assms, of "x*n"] by (simp add: amm_add_slack)


lemma amm_ceil_div_exact:
  fixes a b :: nat
  assumes B: "0<b"
  shows "amm_ceil a b = a div b + (if a mod b=0 then 0 else 1)"
proof -
  let ?q = "a div b"
  let ?r = "a mod b"
  let ?c = "amm_ceil a b"
  have E: "?q*b + ?r = a" by simp
  have R: "?r<b" using B by simp
  have A: "a \<le> ?c*b" using amm_ceil_enough[OF B] .
  have Q: "?q*b \<le> ?c*b" using E A by arith
  hence LE: "?q \<le> ?c" using B by simp
  show ?thesis
  proof (cases "?r=0")
    case True
    hence "a \<le> ?q*b" using E by simp
    hence "?c \<le> ?q" using B by (blast intro: amm_ceil_bound)
    thus ?thesis using True LE by simp
  next
    case False
    hence "?q*b < ?c*b" using E A by arith
    hence LT: "?q < ?c" using B by simp
    have "a \<le> (Suc ?q)*b" using E R by (simp; arith)
    hence "?c \<le> Suc ?q" using B by (blast intro: amm_ceil_bound)
    thus ?thesis using LT False by simp
  qed
qed

lemma amm_ceiling_slack_exact:
  fixes a b :: nat
  assumes "0<b"
  shows "amm_ceil a b*b-a = (if a mod b=0 then 0 else b-a mod b)"
  using div_mult_mod_eq[of a b] mod_less_divisor[OF assms, of a]
  by (simp add: amm_ceil_div_exact[OF assms] add_mult_distrib; arith)

lemma amm_add_slack_zero_iff:
  fixes x s n :: nat
  assumes "0<s"
  shows "(x+amm_ceil (x*n) s)*s-x*(s+n)=0 \<longleftrightarrow> s dvd (x*n)"
proof -
  have M: "x*n mod s < s" using assms by simp
  have E: "(x+amm_ceil (x*n) s)*s-x*(s+n) =
      (if x*n mod s=0 then 0 else s-x*n mod s)"
    using assms by (simp only: amm_add_slack amm_ceiling_slack_exact)
  show ?thesis
  proof (cases "x*n mod s=0")
    case True
    then show ?thesis by (simp add: E dvd_eq_mod_eq_0)
  next
    case False
    have "0<s-x*n mod s" using M by arith
    then show ?thesis using False E by (simp add: dvd_eq_mod_eq_0)
  qed
qed

lemma amm_remove_slack_zero_iff:
  fixes x s n :: nat
  assumes "0<x" "n<s"
  shows "(x-x*n div s)*s-x*(s-n)=0 \<longleftrightarrow> s dvd (x*n)"
  using assms by (simp add: amm_remove_slack dvd_eq_mod_eq_0)


theorem swap_slack:
  fixes x y u :: nat
  assumes "0<x" "0<y"
  shows "(x+u)*(y-amm_swap_out x y u)-x*y = (y*u) mod (x+u)"
proof -
  let ?o = "amm_swap_out x y u"
  have O: "?o<y" using assms by (rule amm_swap_out_strict)
  have A: "y-?o+?o=y" using O by simp
  have E: "(x+u)*(y-?o)+(x+u)*?o=(x+u)*y"
    using arg_cong[OF A, of "\<lambda>z. (x+u)*z"] by (simp add: add_mult_distrib2)
  have F: "(x+u)*y=x*y+u*y" by (simp add: add_mult_distrib)
  have G: "(x+u)*?o\<le>u*y" by (simp add: amm_swap_out_def mult.commute)
  have "(x+u)*(y-?o)-x*y=y*u-(y*u div (x+u))*(x+u)"
    using E F G by (simp add: amm_swap_out_def mult.commute; arith)
  also have "...=(y*u) mod (x+u)" by (rule amm_floor_slack_exact)
  finally show ?thesis .
qed

corollary swap_slack_zero_iff:
  fixes x y u :: nat
  assumes "0<x" "0<y"
  shows "(x+u)*(y-amm_swap_out x y u)=x*y \<longleftrightarrow> (x+u) dvd (y*u)"
  using swap_slack[OF assms, of u] amm_swap_product[OF assms, of u 0]
  by (simp add: dvd_eq_mod_eq_0; arith)


section \<open>A generic reserve transition system\<close>

record amm_reserves =
  amm_x :: nat
  amm_y :: nat
  amm_s :: nat

definition amm_valid :: "nat \<Rightarrow> amm_reserves \<Rightarrow> bool" where
  "amm_valid lock p \<longleftrightarrow>
     0<amm_x p \<and> 0<amm_y p \<and> 0<amm_s p \<and> lock\<le>amm_s p"

datatype amm_operation = Swap_X nat nat | Swap_Y nat nat | Swap_Y_Retain nat nat | Provide nat | Withdraw nat

text \<open>Swaps specify a net input and an additional input-side amount retained
by the pool. For output-side fees the application may instead retain a
portion of the gross output. The two liquidity operations refer to a
fixed number of shares, not to an external funding or authorization
mechanism.\<close>

fun amm_transition :: "nat \<Rightarrow> amm_operation \<Rightarrow> amm_reserves \<Rightarrow> amm_reserves option" where
  "amm_transition lock (Swap_X n f) p =
    (if amm_valid lock p then Some (p\<lparr>amm_x := amm_x p+n+f,
       amm_y := amm_y p-amm_swap_out (amm_x p) (amm_y p) n\<rparr>) else None)"
| "amm_transition lock (Swap_Y n f) p =
    (if amm_valid lock p then Some (p\<lparr>amm_x := amm_x p-amm_swap_out (amm_y p) (amm_x p) n,
       amm_y := amm_y p+n+f\<rparr>) else None)"
| "amm_transition lock (Swap_Y_Retain n f) p =
    (if amm_valid lock p \<and> f\<le>amm_swap_out (amm_y p) (amm_x p) n
     then Some (p\<lparr>amm_x := amm_x p-amm_swap_out (amm_y p) (amm_x p) n+f,
       amm_y := amm_y p+n\<rparr>) else None)"
| "amm_transition lock (Provide n) p =
    (if amm_valid lock p then Some (p\<lparr>amm_x := amm_x p+amm_ceil (amm_x p*n) (amm_s p),
       amm_y := amm_y p+amm_ceil (amm_y p*n) (amm_s p), amm_s := amm_s p+n\<rparr>) else None)"
| "amm_transition lock (Withdraw n) p =
    (if amm_valid lock p \<and> n<amm_s p \<and> lock\<le>amm_s p-n then
       Some (p\<lparr>amm_x := amm_x p-amm_x p*n div amm_s p,
       amm_y := amm_y p-amm_y p*n div amm_s p, amm_s := amm_s p-n\<rparr>) else None)"

definition amm_order :: "amm_reserves \<Rightarrow> amm_reserves \<Rightarrow> bool" where
  "amm_order p q \<longleftrightarrow>
     amm_x p*amm_y p*(amm_s q*amm_s q) \<le> amm_x q*amm_y q*(amm_s p*amm_s p)"

lemma amm_transition_valid:
  assumes "amm_transition lock opn p=Some q"
  shows "amm_valid lock p" "amm_valid lock q"
  using assms amm_swap_out_strict amm_withdrawal_fraction_bound
  by (cases opn; auto simp: amm_valid_def split: if_splits)+

lemma amm_transition_order:
  assumes "amm_transition lock opn p=Some q"
  shows "amm_order p q"
proof (cases opn)
  case (Swap_X n f)
  have X: "0<amm_x p" "0<amm_y p" using amm_transition_valid(1)[OF assms] by (simp_all add: amm_valid_def)
  have H: "amm_x p*amm_y p\<le>(amm_x p+n+f)*(amm_y p-amm_swap_out (amm_x p) (amm_y p) n)"
    by (rule amm_swap_product[OF X])
  show ?thesis using assms Swap_X H by (auto simp: amm_order_def split: if_splits intro: mult_right_mono)
next
  case (Swap_Y n f)
  have Y: "0<amm_y p" "0<amm_x p" using amm_transition_valid(1)[OF assms] by (simp_all add: amm_valid_def)
  have H: "amm_y p*amm_x p\<le>(amm_y p+n+f)*(amm_x p-amm_swap_out (amm_y p) (amm_x p) n)"
    by (rule amm_swap_product[OF Y])
  show ?thesis using assms Swap_Y H by (auto simp: amm_order_def mult.commute split: if_splits intro: mult_right_mono)
next
  case (Swap_Y_Retain n f)
  have Y: "0<amm_y p" "0<amm_x p" using amm_transition_valid(1)[OF assms] by (simp_all add: amm_valid_def)
  have H: "amm_y p*amm_x p\<le>(amm_y p+n)*(amm_x p-amm_swap_out (amm_y p) (amm_x p) n)"
    using amm_swap_product[OF Y, of n 0] by simp
  have M: "(amm_y p+n)*(amm_x p-amm_swap_out (amm_y p) (amm_x p) n)
    \<le>(amm_y p+n)*(amm_x p-amm_swap_out (amm_y p) (amm_x p) n+f)" by simp
  have N: "amm_y p*amm_x p\<le>(amm_y p+n)*(amm_x p-amm_swap_out (amm_y p) (amm_x p) n+f)"
    using H M by arith
  show ?thesis using assms Swap_Y_Retain N
    by (auto simp: amm_order_def mult.commute split: if_splits intro: mult_right_mono)
next
  case (Provide n)
  have S: "0<amm_s p" using amm_transition_valid(1)[OF assms] by (simp add: amm_valid_def)
  have X: "amm_x p*(amm_s p+n)\<le>(amm_x p+amm_ceil (amm_x p*n) (amm_s p))*amm_s p"
    by (rule amm_add_side[OF S])
  have Y: "amm_y p*(amm_s p+n)\<le>(amm_y p+amm_ceil (amm_y p*n) (amm_s p))*amm_s p"
    by (rule amm_add_side[OF S])
  show ?thesis using assms Provide amm_multiply_sides[OF X Y]
    by (auto simp: amm_order_def split: if_splits)
next
  case (Withdraw n)
  have X: "0<amm_x p" "0<amm_y p" using amm_transition_valid(1)[OF assms] by (simp_all add: amm_valid_def)
  have N: "n<amm_s p" using assms Withdraw by (auto split: if_splits)
  have A: "amm_x p*(amm_s p-n)\<le>(amm_x p-amm_x p*n div amm_s p)*amm_s p"
    by (rule amm_remove_side[OF N X(1)])
  have B: "amm_y p*(amm_s p-n)\<le>(amm_y p-amm_y p*n div amm_s p)*amm_s p"
    by (rule amm_remove_side[OF N X(2)])
  show ?thesis using assms Withdraw amm_multiply_sides[OF A B]
    by (auto simp: amm_order_def split: if_splits)
qed

definition amm_keep :: "nat \<Rightarrow> amm_operation \<Rightarrow> amm_reserves \<Rightarrow> amm_reserves" where
  "amm_keep lock opn p = (case amm_transition lock opn p of None \<Rightarrow> p | Some q \<Rightarrow> q)"

lemma amm_order_refl [simp]: "amm_order p p"
  by (simp add: amm_order_def)

lemma amm_order_trans:
  assumes A: "amm_order p q" and B: "amm_order q t" and Q: "0<amm_s q"
  shows "amm_order p t"
proof -
  let ?a = "amm_x p*amm_y p"
  let ?b = "amm_x q*amm_y q"
  let ?c = "amm_x t*amm_y t"
  let ?u = "amm_s p*amm_s p"
  let ?v = "amm_s q*amm_s q"
  let ?w = "amm_s t*amm_s t"
  have V: "0<?v" using Q by simp
  have "?a*?v\<le>?b*?u" using A by (simp add: amm_order_def)
  hence "?a*?v*?w\<le>?b*?u*?w" by (rule mult_right_mono; simp)
  hence L: "?a*?w*?v\<le>?b*?w*?u" by (simp only: mult.assoc mult.left_commute mult.commute)
  have "?b*?w\<le>?c*?v" using B by (simp add: amm_order_def)
  hence "?b*?w*?u\<le>?c*?v*?u" by (rule mult_right_mono; simp)
  hence R: "?b*?w*?u\<le>?c*?u*?v" by (simp only: mult.assoc mult.left_commute mult.commute)
  have "?a*?w*?v\<le>?c*?u*?v" using L R by (rule order_trans)
  hence "?a*?w\<le>?c*?u" using V by simp
  thus ?thesis by (simp add: amm_order_def)
qed

lemma amm_keep_valid:
  assumes "amm_valid lock p"
  shows "amm_valid lock (amm_keep lock opn p)"
  using assms amm_transition_valid(2)
  by (cases "amm_transition lock opn p"; auto simp: amm_keep_def)

lemma amm_keep_order:
  "amm_order p (amm_keep lock opn p)"
  using amm_transition_order
  by (cases "amm_transition lock opn p"; auto simp: amm_keep_def)

theorem amm_trace:
  assumes "amm_valid lock p"
  shows "amm_valid lock (fold (amm_keep lock) ops p) \<and>
    amm_order p (fold (amm_keep lock) ops p)"
  using assms
proof (induction ops arbitrary: p)
  case Nil
  then show ?case by simp
next
  case (Cons opn ops)
  let ?q = "amm_keep lock opn p"
  have Q: "amm_valid lock ?q" using Cons.prems by (rule amm_keep_valid)
  have P: "0<amm_s ?q" using Q by (simp add: amm_valid_def)
  have I: "amm_valid lock (fold (amm_keep lock) ops ?q)"
    "amm_order ?q (fold (amm_keep lock) ops ?q)"
    using Cons.IH[OF Q] by auto
  show ?case using I amm_order_trans[OF amm_keep_order I(2) P] by simp
qed

end