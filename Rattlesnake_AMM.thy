theory Rattlesnake_AMM
  imports Integer_AMM_Arithmetic
begin

section \<open>Integer pool transitions\<close>

text \<open>The accounting model distinguishes the mathematical reserves
from actual asset holdings. The difference consists of a fixed deposit,
unpaid fee obligations and amounts made available for the next operation.
The reserve calculations instantiate the abstract integer AMM arithmetic;
account-specific guards remain part of this worked model.\<close>

record pool =
  deposit :: nat
  reserve_x :: nat
  reserve_y :: nat
  project_due :: nat
  creator_due :: nat
  share_supply :: nat
  actual_x :: nat
  actual_y :: nat
  circulating :: nat

record rates =
  lp_rate :: nat
  project_rate :: nat
  creator_rate :: nat

abbreviation limit :: nat where "limit \<equiv> 2^64"
abbreviation trade_limit :: nat where "trade_limit \<equiv> 2^50"
abbreviation locked :: nat where "locked \<equiv> 1000"
abbreviation rent :: nat where "rent \<equiv> 890880"

definition need :: "pool \<Rightarrow> nat" where
  "need p = deposit p + reserve_x p + project_due p + creator_due p"

abbreviation paid_x :: "pool \<Rightarrow> nat" where "paid_x p \<equiv> actual_x p - need p"
abbreviation paid_y :: "pool \<Rightarrow> nat" where "paid_y p \<equiv> actual_y p - reserve_y p"

definition fine :: "pool \<Rightarrow> bool" where
  "fine p \<longleftrightarrow> 0 < reserve_x p \<and> 0 < reserve_y p \<and>
     need p \<le> actual_x p \<and> reserve_y p \<le> actual_y p \<and>
     circulating p + locked \<le> share_supply p \<and>
     actual_x p < limit \<and> actual_y p < limit \<and> share_supply p < limit"

definition not_less :: "pool \<Rightarrow> pool \<Rightarrow> bool" where
  "not_less p q \<longleftrightarrow> reserve_x p * reserve_y p * (share_supply q * share_supply q)
    \<le> reserve_x q * reserve_y q * (share_supply p * share_supply p)"

definition cut :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "cut n r = (n * r + 9999) div 10000"

definition cuts :: "rates \<Rightarrow> nat \<Rightarrow> nat" where
  "cuts r n = cut n (lp_rate r) + cut n (project_rate r) + cut n (creator_rate r)"

definition net0 :: "rates \<Rightarrow> nat \<Rightarrow> nat" where
  "net0 r p = p * 10000 div (lp_rate r + project_rate r + creator_rate r + 10000)"

definition net :: "rates \<Rightarrow> nat \<Rightarrow> nat" where
  "net r p = min (p - cuts r (net0 r p)) (net0 r p)"

definition swap_out :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "swap_out x y n = y * n div (x+n)"

definition ceil_div :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "ceil_div a b = (a + (b-1)) div b"

datatype instruction =
    Buy nat | Sell nat | Add nat | Remove nat nat nat
  | Pay_Project nat | Pay_Creator nat
  | Send_X nat | Send_Y nat | Burn nat

type_synonym result = "(pool \<times> nat \<times> nat) option"

definition buy :: "rates \<Rightarrow> nat \<Rightarrow> pool \<Rightarrow> result" where
  "buy r l p =
    (let a = paid_x p; b = net0 r a; n = net r a;
         w = swap_out (reserve_x p) (reserve_y p) n
     in if need p \<le> actual_x p \<and> a < trade_limit \<and> cuts r b \<le> a
            \<and> 0 < w \<and> l \<le> w
        then Some (p\<lparr>reserve_x := reserve_x p + n + cut b (lp_rate r),
                     reserve_y := reserve_y p - w,
                     project_due := project_due p + cut b (project_rate r),
                     creator_due := creator_due p + cut b (creator_rate r),
                     actual_y := actual_y p - w\<rparr>, 0, w)
        else None)"

definition sell :: "rates \<Rightarrow> nat \<Rightarrow> pool \<Rightarrow> result" where
  "sell r l p =
    (let n = paid_y p;
         g = swap_out (reserve_y p) (reserve_x p) n;
         w = g - cuts r g
     in if reserve_y p < actual_y p \<and> g < trade_limit \<and> cuts r g < g
            \<and> l \<le> w
        then Some (p\<lparr>reserve_x := reserve_x p - g + cut g (lp_rate r),
                     reserve_y := reserve_y p + n,
                     project_due := project_due p + cut g (project_rate r),
                     creator_due := creator_due p + cut g (creator_rate r),
                     actual_x := actual_x p - w\<rparr>, w, 0)
        else None)"

definition add_liquidity :: "nat \<Rightarrow> pool \<Rightarrow> result" where
  "add_liquidity l p =
    (let a = share_supply p * paid_x p div reserve_x p;
         b = share_supply p * paid_y p div reserve_y p;
         n = min a b;
         x = ceil_div (reserve_x p * n) (share_supply p);
         y = ceil_div (reserve_y p * n) (share_supply p)
     in if need p \<le> actual_x p \<and> reserve_y p \<le> actual_y p \<and>
            a < limit \<and> b < limit \<and> 0 < n \<and> l \<le> n \<and> share_supply p+n < limit
        then Some (p\<lparr>reserve_x := reserve_x p+x, reserve_y := reserve_y p+y,
                     share_supply := share_supply p+n, circulating := circulating p+n,
                     actual_x := actual_x p - (paid_x p-x),
                     actual_y := actual_y p - (paid_y p-y)\<rparr>, paid_x p-x, paid_y p-y)
        else None)"

definition remove_liquidity :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> pool \<Rightarrow> result" where
  "remove_liquidity n a b p =
    (let x = reserve_x p*n div share_supply p; y = reserve_y p*n div share_supply p
     in if 0<n \<and> n \<le> circulating p \<and> a \<le> x \<and> b \<le> y
        then Some (p\<lparr>reserve_x := reserve_x p-x, reserve_y := reserve_y p-y,
                     share_supply := share_supply p-n, circulating := circulating p-n,
                     actual_x := actual_x p-x, actual_y := actual_y p-y\<rparr>, x, y)
        else None)"

fun step :: "rates \<Rightarrow> instruction \<Rightarrow> pool \<Rightarrow> result" where
  "step r (Buy l) p = buy r l p"
| "step r (Sell l) p = sell r l p"
| "step r (Add l) p = add_liquidity l p"
| "step r (Remove n a b) p = remove_liquidity n a b p"
| "step r (Pay_Project h) p =
    (if 0 < project_due p \<and> rent \<le> h + project_due p
     then Some (p\<lparr>project_due := 0, actual_x := actual_x p-project_due p\<rparr>, project_due p, 0)
     else None)"
| "step r (Pay_Creator h) p =
    (if 0 < creator_due p \<and> rent \<le> h + creator_due p
     then Some (p\<lparr>creator_due := 0, actual_x := actual_x p-creator_due p\<rparr>, creator_due p, 0)
     else None)"
| "step r (Send_X n) p =
    (if actual_x p+n < limit then Some (p\<lparr>actual_x := actual_x p+n\<rparr>,0,0) else None)"
| "step r (Send_Y n) p =
    (if actual_y p+n < limit then Some (p\<lparr>actual_y := actual_y p+n\<rparr>,0,0) else None)"
| "step r (Burn n) p =
    (if n \<le> circulating p then Some (p\<lparr>circulating := circulating p-n\<rparr>,0,0) else None)"

fun input_x :: "instruction \<Rightarrow> nat" where
  "input_x (Send_X n) = n"
| "input_x _ = 0"

fun input_y :: "instruction \<Rightarrow> nat" where
  "input_y (Send_Y n) = n"
| "input_y _ = 0"

definition keep :: "pool \<Rightarrow> result \<Rightarrow> pool" where
  "keep p t = (case t of None \<Rightarrow> p | Some (q,x,y) \<Rightarrow> q)"

definition run :: "rates \<Rightarrow> instruction list \<Rightarrow> pool \<Rightarrow> pool" where
  "run r xs p = fold (\<lambda>i q. keep q (step r i q)) xs p"

lemma rejected_identity [simp]: "keep p None = p"
  by (simp add: keep_def)

lemma successful_identity [simp]: "keep p (Some (q,x,y)) = q"
  by (simp add: keep_def)

lemma fine_supply_pos: "fine p \<Longrightarrow> share_supply p > 0"
  by (auto simp: fine_def)

lemma floor_product_bound:
  fixes a b :: nat
  shows "(a div b) * b \<le> a"
  by simp

lemma swap_out_strict:
  assumes "0 < x" "0 < y"
  shows "swap_out x y n < y"
  using amm_swap_out_strict[OF assms, of n] by (simp add: swap_out_def amm_swap_out_def)

lemma cut_net_bound:
  assumes "cuts r (net0 r p) \<le> p"
  shows "net r p + cuts r (net0 r p) \<le> p"
proof -
  have "net r p \<le> p-cuts r (net0 r p)" by (simp add: net_def)
  then show ?thesis using assms by arith
qed

lemma withdrawal_fraction_bound:
  fixes x n s :: nat
  assumes "n<s" "0<x"
  shows "x*n div s < x"
  using amm_withdrawal_fraction_bound[OF assms] .

lemma remove_exact:
  assumes "step r (Remove n a b) p = Some (q,x,y)"
  shows "0<n" "n \<le> circulating p" "x = reserve_x p*n div share_supply p"
    "y = reserve_y p*n div share_supply p" "a \<le> x" "b \<le> y"
  using assms by (auto simp: remove_liquidity_def Let_def split: if_splits)

lemma remove_accounting:
  assumes F: "fine p" and H: "step r (Remove n a b) p = Some (q,x,y)"
  shows "fine q \<and> actual_x q+x = actual_x p \<and>
    actual_y q+y = actual_y p \<and> deposit q = deposit p"
proof -
  have N: "n < share_supply p" using F remove_exact(2)[OF H] by (simp add: fine_def)
  have X: "x < reserve_x p" and Y: "y < reserve_y p"
    using F withdrawal_fraction_bound[OF N] remove_exact(3,4)[OF H]
    by (auto simp: fine_def)
  have K: "n\<le>circulating p" using remove_exact(2)[OF H] .
  have Q: "q=p\<lparr>reserve_x := reserve_x p-x, reserve_y := reserve_y p-y,
       share_supply := share_supply p-n, circulating := circulating p-n,
       actual_x := actual_x p-x, actual_y := actual_y p-y\<rparr>"
    using H by (auto simp: remove_liquidity_def Let_def split: if_splits)
  have B: "need p\<le>actual_x p" "reserve_y p\<le>actual_y p"
    using F by (simp_all add: fine_def)
  have X': "x\<le>actual_x p" using X B(1) by (simp add: need_def; arith)
  have Y': "y\<le>actual_y p" using Y B(2) by arith
  have E: "need q+x=need p" using Q X by (simp add: need_def; arith)
  have AX: "actual_x q+x=actual_x p" using Q X' by simp
  have AY: "actual_y q+y=actual_y p" using Q Y' by simp
  have BX: "need q\<le>actual_x q" using E AX B(1) by arith
  have BY: "reserve_y q\<le>actual_y q" using Q B(2) by simp
  have L: "circulating q+locked\<le>share_supply q"
    using Q K F unfolding fine_def by (simp; arith)
  have V: "fine q" using F X Y Q BX BY L
    by (simp add: fine_def; arith)
  show ?thesis using V AX AY Q by simp
qed

lemma simple_operations_accounting:
  assumes F: "fine p" and H: "step r i p = Some (q,x,y)"
  assumes "i \<notin> range Buy" "i \<notin> range Sell" "i \<notin> range Add"
    "\<not>(\<exists>n a b. i = Remove n a b)"
  shows "fine q \<and> actual_x q+x = actual_x p + input_x i \<and>
    actual_y q+y = actual_y p + input_y i \<and> deposit q = deposit p"
proof (cases i)
  case (Buy l)
  then show ?thesis using assms(3) by blast
next
  case (Sell l)
  then show ?thesis using assms(4) by blast
next
  case (Add l)
  then show ?thesis using assms(5) by blast
next
  case (Remove n a b)
  then show ?thesis using assms(6) by blast
next
  case (Pay_Project h)
  have Q: "q=p\<lparr>project_due := 0, actual_x := actual_x p-project_due p\<rparr>"
    "x=project_due p" "y=0"
    using H Pay_Project by (auto split: if_splits)
  have B: "need p\<le>actual_x p" using F by (simp add: fine_def)
  have D: "project_due p\<le>actual_x p" using B by (simp add: need_def; arith)
  have E: "need q+project_due p=need p" using Q by (simp add: need_def algebra_simps)
  have AX: "actual_x q+x=actual_x p" using Q D by simp
  have BQ: "need q\<le>actual_x q" using E AX Q B by arith
  have V: "fine q" using F Q BQ by (simp add: fine_def; arith)
  show ?thesis using V AX Q Pay_Project by simp
next
  case (Pay_Creator h)
  have Q: "q=p\<lparr>creator_due := 0, actual_x := actual_x p-creator_due p\<rparr>"
    "x=creator_due p" "y=0"
    using H Pay_Creator by (auto split: if_splits)
  have B: "need p\<le>actual_x p" using F by (simp add: fine_def)
  have D: "creator_due p\<le>actual_x p" using B by (simp add: need_def; arith)
  have E: "need q+creator_due p=need p" using Q by (simp add: need_def algebra_simps)
  have AX: "actual_x q+x=actual_x p" using Q D by simp
  have BQ: "need q\<le>actual_x q" using E AX Q B by arith
  have V: "fine q" using F Q BQ by (simp add: fine_def; arith)
  show ?thesis using V AX Q Pay_Creator by simp
next
  case (Send_X n)
  have Q: "q=p\<lparr>actual_x := actual_x p+n\<rparr>" "x=0" "y=0"
    "actual_x p+n<limit"
    using H Send_X by (auto split: if_splits)
  have V: "fine q" using F Q by (simp add: fine_def need_def; arith)
  show ?thesis using V Q Send_X by simp
next
  case (Send_Y n)
  have Q: "q=p\<lparr>actual_y := actual_y p+n\<rparr>" "x=0" "y=0"
    "actual_y p+n<limit"
    using H Send_Y by (auto split: if_splits)
  have V: "fine q" using F Q by (simp add: fine_def need_def; arith)
  show ?thesis using V Q Send_Y by simp
next
  case (Burn n)
  have Q: "q=p\<lparr>circulating := circulating p-n\<rparr>" "x=0" "y=0"
    using H Burn by (auto split: if_splits)
  have V: "fine q" using F Q by (simp add: fine_def need_def; arith)
  show ?thesis using V Q Burn by simp
qed


lemma buy_accounting:
  assumes F: "fine p" and H: "step r (Buy l) p = Some (q,x,y)"
  shows "fine q \<and> actual_x q+x = actual_x p \<and>
    actual_y q+y = actual_y p \<and> deposit q = deposit p"
proof -
  let ?n = "net r (paid_x p)"
  let ?b = "net0 r (paid_x p)"
  let ?w = "swap_out (reserve_x p) (reserve_y p) ?n"
  have A: "cuts r ?b \<le> paid_x p"
    using H by (auto simp: buy_def Let_def split: if_splits)
  have B: "?n + cuts r ?b \<le> paid_x p"
    using cut_net_bound[OF A] .
  have W: "?w < reserve_y p" using F by (auto simp: fine_def intro: swap_out_strict)
  have Q: "q=p\<lparr>reserve_x := reserve_x p+?n+cut ?b (lp_rate r),
       reserve_y := reserve_y p-?w,
       project_due := project_due p+cut ?b (project_rate r),
       creator_due := creator_due p+cut ?b (creator_rate r),
       actual_y := actual_y p-?w\<rparr>" "x=0" "y=?w"
    using H by (auto simp: buy_def Let_def split: if_splits)
  have P: "need p\<le>actual_x p" "reserve_y p\<le>actual_y p"
    using F by (simp_all add: fine_def)
  have E: "need q=need p+?n+cuts r ?b" using Q by (simp add: need_def cuts_def algebra_simps)
  have BQ: "need q\<le>actual_x q" using Q E B P(1) by (simp; arith)
  have YQ: "reserve_y q\<le>actual_y q" using Q P(2) by simp
  have AY: "actual_y q+y=actual_y p" using Q W P(2) by (simp; arith)
  have V: "fine q" using F Q W BQ YQ by (simp add: fine_def; arith)
  show ?thesis using V AY Q by simp
qed


lemma sell_transition_accounting:
  assumes F: "fine p" and D: "g < reserve_x p"
    and W: "f1+f2+f3 \<le> g" and N: "n = paid_y p"
  defines "w \<equiv> g-(f1+f2+f3)"
  defines "q \<equiv> p\<lparr>reserve_x := reserve_x p-g+f1, reserve_y := reserve_y p+n,
                project_due := project_due p+f2, creator_due := creator_due p+f3,
                actual_x := actual_x p-w\<rparr>"
  shows "fine q \<and> actual_x q+w = actual_x p \<and>
    actual_y q = actual_y p \<and> deposit q = deposit p"
proof -
  from F have P: "need p \<le> actual_x p" "reserve_y p \<le> actual_y p"
    by (auto simp: fine_def)
  have W': "w \<le> actual_x p" using P(1) D by (simp add: w_def need_def; arith)
  have E: "need q+w = need p"
    using D W by (simp add: q_def w_def need_def; arith)
  have B: "need q \<le> actual_x q"
    using P(1) E W' by (simp add: q_def; arith)
  have Y: "reserve_y q = actual_y p"
    using N P(2) by (simp add: q_def)
  have X: "0<reserve_x q" using D by (simp add: q_def)
  have Q: "fine q" using F X B Y W' by (simp add: fine_def q_def; arith)
  have AX: "actual_x q+w=actual_x p" using W' by (simp add: q_def)
  show ?thesis using Q AX by (simp add: q_def)
qed

lemma add_transition_accounting:
  assumes F: "fine p" and A: "u \<le> paid_x p" and B: "v \<le> paid_y p"
    and N: "share_supply p+n < limit"
  defines "a \<equiv> paid_x p-u"
  defines "b \<equiv> paid_y p-v"
  defines "q \<equiv> p\<lparr>reserve_x := reserve_x p+u, reserve_y := reserve_y p+v,
                share_supply := share_supply p+n, circulating := circulating p+n,
                actual_x := actual_x p-a, actual_y := actual_y p-b\<rparr>"
  shows "fine q \<and> actual_x q+a = actual_x p \<and>
    actual_y q+b = actual_y p \<and> deposit q = deposit p"
proof -
  from F have P: "need p \<le> actual_x p" "reserve_y p \<le> actual_y p"
    by (auto simp: fine_def)
  have A': "a \<le> actual_x p" and B': "b \<le> actual_y p"
    by (simp_all add: a_def b_def)
  have X: "need q = actual_x q"
    using P(1) A by (simp add: q_def a_def need_def; arith)
  have Y: "reserve_y q = actual_y q"
    using P(2) B by (simp add: q_def b_def; arith)
  have Q: "fine q" using F N X Y by (simp add: fine_def q_def; arith)
  have AX: "actual_x q+a=actual_x p" using A' by (simp add: q_def)
  have AY: "actual_y q+b=actual_y p" using B' by (simp add: q_def)
  show ?thesis using Q AX AY by (simp add: q_def)
qed

lemma sell_accounting:
  assumes F: "fine p" and H: "step r (Sell l) p = Some (q,x,y)"
  shows "fine q \<and> actual_x q+x = actual_x p \<and>
    actual_y q+y = actual_y p \<and> deposit q = deposit p"
proof -
  let ?g = "swap_out (reserve_y p) (reserve_x p) (paid_y p)"
  have G: "?g < reserve_x p" using F by (auto simp: fine_def intro: swap_out_strict)
  have C: "cuts r ?g < ?g" using H by (auto simp: sell_def Let_def split: if_splits)
  have L: "cut ?g (lp_rate r) + cut ?g (project_rate r) + cut ?g (creator_rate r) \<le> ?g"
    using C by (simp add: cuts_def)
  show ?thesis using H sell_transition_accounting[OF F G L refl]
    by (auto simp: sell_def Let_def cuts_def split: if_splits)
qed

lemma ceil_bound:
  fixes a b m :: nat
  assumes "b>0" "a \<le> m*b"
  shows "ceil_div a b \<le> m"
  using amm_ceil_bound[OF assms] by (simp add: ceil_div_def amm_ceil_def)

lemma ceil_enough:
  fixes a b :: nat
  assumes "b>0"
  shows "a \<le> ceil_div a b * b"
  using amm_ceil_enough[OF assms, of a] by (simp add: ceil_div_def amm_ceil_def)

lemma asks_paid:
  fixes x s p n :: nat
  assumes "0<x" "0<s" "n \<le> s*p div x"
  shows "ceil_div (x*n) s \<le> p"
proof -
  have "n*x \<le> s*p" using assms by (simp add: less_eq_div_iff_mult_less_eq)
  hence "x*n \<le> p*s" by (simp add: mult.commute)
  thus ?thesis using assms(2) by (blast intro: ceil_bound)
qed

lemma add_accounting:
  assumes F: "fine p" and H: "step r (Add l) p = Some (q,x,y)"
  shows "fine q \<and> actual_x q+x = actual_x p \<and>
    actual_y q+y = actual_y p \<and> deposit q = deposit p"
proof -
  let ?s = "share_supply p"
  let ?a = "share_supply p * paid_x p div reserve_x p"
  let ?b = "share_supply p * paid_y p div reserve_y p"
  let ?n = "min ?a ?b"
  have S: "0 < ?s" using F by (rule fine_supply_pos)
  have X: "ceil_div (reserve_x p*?n) ?s \<le> paid_x p"
    using F S by (auto simp: fine_def intro!: asks_paid)
  have Y: "ceil_div (reserve_y p*?n) ?s \<le> paid_y p"
    using F S by (auto simp: fine_def intro!: asks_paid)
  have N: "?s+?n < limit" using H by (auto simp: add_liquidity_def Let_def split: if_splits)
  let ?u = "ceil_div (reserve_x p*?n) ?s"
  let ?v = "ceil_div (reserve_y p*?n) ?s"
  let ?a = "paid_x p-?u"
  let ?b = "paid_y p-?v"
  let ?q = "p\<lparr>reserve_x := reserve_x p+?u, reserve_y := reserve_y p+?v,
                share_supply := ?s+?n, circulating := circulating p+?n,
                actual_x := actual_x p-?a, actual_y := actual_y p-?b\<rparr>"
  have E: "q=?q" "x=?a" "y=?b"
    using H by (auto simp: add_liquidity_def Let_def split: if_splits)
  show ?thesis unfolding E
    using add_transition_accounting[OF F X Y N] by simp
qed

theorem step_accounting:
  assumes "fine p" "step r i p = Some (q,x,y)"
  shows "fine q \<and> actual_x q+x = actual_x p + input_x i \<and>
    actual_y q+y = actual_y p + input_y i \<and> deposit q = deposit p"
  using assms
proof (cases i)
  case (Buy l)
  then show ?thesis using buy_accounting[OF assms(1), of r l q x y] assms(2) by simp
next
  case (Sell l)
  then show ?thesis using sell_accounting[OF assms(1), of r l q x y] assms(2) by simp
next
  case (Add l)
  then show ?thesis using add_accounting[OF assms(1), of r l q x y] assms(2) by simp
next
  case (Remove n a b)
  then show ?thesis using remove_accounting[OF assms(1), of r n a b q x y] assms(2) by simp
next
  case (Pay_Project h)
  then show ?thesis using simple_operations_accounting[OF assms] by auto
next
  case (Pay_Creator h)
  then show ?thesis using simple_operations_accounting[OF assms] by auto
next
  case (Send_X n)
  then show ?thesis using simple_operations_accounting[OF assms] by auto
next
  case (Send_Y n)
  then show ?thesis using simple_operations_accounting[OF assms] by auto
next
  case (Burn n)
  then show ?thesis using simple_operations_accounting[OF assms] by auto
qed

theorem run_fine:
  assumes "fine p"
  shows "fine (run r xs p)"
  unfolding run_def using assms
proof (induction xs arbitrary: p)
  case Nil
  then show ?case by simp
next
  case (Cons i xs)
  have "fine (keep p (step r i p))"
    using Cons.prems step_accounting by (cases "step r i p"; auto split: prod.splits)
  thus ?case using Cons.IH by simp
qed

end
