theory Integer_AMM
  imports Integer_AMM_Arithmetic Complex_Main
begin

section \<open>Proportional liquidity sequences\<close>

definition reserve_ratio :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "reserve_ratio r s = real r / real s"

lemma ratio_slack:
  fixes r s r' s' :: nat
  assumes S: "0<s" "0<s'" and M: "r*s'\<le>r'*s"
    and D: "r'*s-r*s'<s"
  shows "reserve_ratio r s \<le> reserve_ratio r' s'"
    "reserve_ratio r' s' - reserve_ratio r s < 1/real s'"
    "reserve_ratio r' s' - reserve_ratio r s =
      real (r'*s-r*s') / (real s * real s')"
proof -
  have P: "0 < real s * real s'" using S by simp
  have E: "real (r'*s-r*s') = real r'*real s-real r*real s'"
    using M by simp
  have F: "reserve_ratio r' s' - reserve_ratio r s =
      real (r'*s-r*s') / (real s * real s')"
    unfolding reserve_ratio_def using E S
    by (simp add: field_simps algebra_simps)
  show "reserve_ratio r' s' - reserve_ratio r s =
      real (r'*s-r*s') / (real s * real s')" by (rule F)
  have "0 \<le> real (r'*s-r*s') / (real s * real s')" using P by simp
  thus "reserve_ratio r s \<le> reserve_ratio r' s'" using F by linarith
  have "real (r'*s-r*s') < real s" using D by simp
  hence "real (r'*s-r*s')/(real s*real s') < real s/(real s*real s')"
    using P by (rule divide_strict_right_mono)
  also have "...=1/real s'" using S by simp
  finally show "reserve_ratio r' s' - reserve_ratio r s < 1/real s'" using F by simp
qed

lemma mint_ratio:
  fixes r s n :: nat
  assumes "0<s"
  defines "r' \<equiv> r+amm_ceil (r*n) s" and "s' \<equiv> s+n"
  shows "reserve_ratio r s \<le> reserve_ratio r' s'"
    "reserve_ratio r' s' - reserve_ratio r s < 1/real s'"
    "reserve_ratio r' s' = reserve_ratio r s \<longleftrightarrow> s dvd (r*n)"
proof -
  have P: "0<s'" using assms by simp
  have M: "r*s'\<le>r'*s" unfolding r'_def s'_def using assms(1) by (rule amm_add_side)
  have D: "r'*s-r*s'<s" unfolding r'_def s'_def using assms(1) by (rule amm_add_slack_bound)
  show "reserve_ratio r s \<le> reserve_ratio r' s'"
    "reserve_ratio r' s' - reserve_ratio r s < 1/real s'"
    using ratio_slack[OF assms(1) P M D] by auto
  have E: "reserve_ratio r' s' - reserve_ratio r s = 0 \<longleftrightarrow> r'*s-r*s'=0"
    using P assms(1) ratio_slack(3)[OF assms(1) P M D] by simp
  show "reserve_ratio r' s' = reserve_ratio r s \<longleftrightarrow> s dvd (r*n)"
    using E amm_add_slack_zero_iff[OF assms(1), of r n]
    unfolding r'_def s'_def by simp
qed

lemma redeem_ratio:
  fixes r s n :: nat
  assumes "0<r" "n<s"
  defines "r' \<equiv> r-r*n div s" and "s' \<equiv> s-n"
  shows "reserve_ratio r s \<le> reserve_ratio r' s'"
    "reserve_ratio r' s' - reserve_ratio r s < 1/real s'"
    "reserve_ratio r' s' = reserve_ratio r s \<longleftrightarrow> s dvd (r*n)"
proof -
  have P: "0<s" "0<s'" using assms by simp_all
  have M: "r*s'\<le>r'*s" unfolding r'_def s'_def using assms(2,1) by (rule amm_remove_side)
  have D: "r'*s-r*s'<s" unfolding r'_def s'_def using assms(1,2) by (rule amm_remove_slack_bound)
  show "reserve_ratio r s \<le> reserve_ratio r' s'"
    "reserve_ratio r' s' - reserve_ratio r s < 1/real s'"
    using ratio_slack[OF P M D] by auto
  have E: "reserve_ratio r' s' - reserve_ratio r s = 0 \<longleftrightarrow> r'*s-r*s'=0"
    using P ratio_slack(3)[OF P M D] by simp
  show "reserve_ratio r' s' = reserve_ratio r s \<longleftrightarrow> s dvd (r*n)"
    using E amm_remove_slack_zero_iff[OF assms(1,2)]
    unfolding r'_def s'_def by simp
qed

datatype liquidity_update = Mint nat | Redeem nat

fun update_reserve :: "liquidity_update \<Rightarrow> (nat \<times> nat) \<Rightarrow> (nat \<times> nat) option" where
  "update_reserve (Mint n) p =
    (if 0<fst p \<and> 0<snd p then Some (fst p+amm_ceil (fst p*n) (snd p),snd p+n) else None)"
| "update_reserve (Redeem n) p =
    (if 0<fst p \<and> n<snd p then Some (fst p-fst p*n div snd p,snd p-n) else None)"

definition positive_reserve :: "(nat \<times> nat) \<Rightarrow> bool" where
  "positive_reserve p \<longleftrightarrow> 0<fst p \<and> 0<snd p"

lemma update_valid:
  assumes "update_reserve u p = Some q"
  shows "positive_reserve p" "positive_reserve q"
  using assms amm_withdrawal_fraction_bound
  by (cases u; auto simp: positive_reserve_def split: if_splits)+

lemma update_ratio:
  assumes "update_reserve u p = Some q"
  shows "reserve_ratio (fst p) (snd p) \<le> reserve_ratio (fst q) (snd q)"
    "reserve_ratio (fst q) (snd q) - reserve_ratio (fst p) (snd p) < 1/real (snd q)"
    "reserve_ratio (fst q) (snd q) = reserve_ratio (fst p) (snd p)
      \<longleftrightarrow> snd p dvd (fst p * (case u of Mint n \<Rightarrow> n | Redeem n \<Rightarrow> n))"
  using assms mint_ratio redeem_ratio
  by (cases u; auto split: if_splits)+

inductive liquidity_path :: "(nat \<times> nat) \<Rightarrow> liquidity_update list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) \<Rightarrow> bool" where
  empty: "positive_reserve p \<Longrightarrow> liquidity_path p [] [] p"
| more: "update_reserve u p = Some q \<Longrightarrow> liquidity_path q us qs t
    \<Longrightarrow> liquidity_path p (u#us) (q#qs) t"

lemma path_ratio_bound_aux:
  assumes "liquidity_path p us qs t"
  shows "reserve_ratio (fst p) (snd p) \<le> reserve_ratio (fst t) (snd t) \<and>
    reserve_ratio (fst t) (snd t) - reserve_ratio (fst p) (snd p)
      \<le> sum_list (map (\<lambda>q. 1/real (snd q)) qs) \<and>
    (us\<noteq>[] \<longrightarrow> reserve_ratio (fst t) (snd t) - reserve_ratio (fst p) (snd p)
      < sum_list (map (\<lambda>q. 1/real (snd q)) qs))"
  using assms
proof (induction rule: liquidity_path.induct)
  case (empty p)
  then show ?case by simp
next
  case (more u p q us qs t)
  have H: "reserve_ratio (fst p) (snd p) \<le> reserve_ratio (fst q) (snd q)"
    "reserve_ratio (fst q) (snd q) - reserve_ratio (fst p) (snd p) < 1/real (snd q)"
    using update_ratio[OF more.hyps(1)] by auto
  have T: "reserve_ratio (fst q) (snd q) \<le> reserve_ratio (fst t) (snd t)"
    "reserve_ratio (fst t) (snd t) - reserve_ratio (fst q) (snd q)
      \<le> sum_list (map (\<lambda>q. 1/real (snd q)) qs)"
    using more.IH by blast+
  have L: "reserve_ratio (fst p) (snd p) \<le> reserve_ratio (fst t) (snd t)"
    by (rule order_trans[OF H(1) T(1)])
  have U: "reserve_ratio (fst t) (snd t) - reserve_ratio (fst p) (snd p)
      < 1/real (snd q) + sum_list (map (\<lambda>q. 1/real (snd q)) qs)"
    using H(2) T(2) by linarith
  show ?case using L U by simp
qed

theorem path_ratio_bound:
  assumes "liquidity_path p us qs t"
  shows "reserve_ratio (fst p) (snd p) \<le> reserve_ratio (fst t) (snd t)"
    "reserve_ratio (fst t) (snd t) - reserve_ratio (fst p) (snd p)
      \<le> sum_list (map (\<lambda>q. 1/real (snd q)) qs)"
    "us\<noteq>[] \<Longrightarrow> reserve_ratio (fst t) (snd t) - reserve_ratio (fst p) (snd p)
      < sum_list (map (\<lambda>q. 1/real (snd q)) qs)"
  using path_ratio_bound_aux[OF assms] by auto

fun exact_updates :: "(nat \<times> nat) \<Rightarrow> liquidity_update list \<Rightarrow> bool" where
  "exact_updates p [] = True"
| "exact_updates p (u#us) =
    (snd p dvd (fst p*(case u of Mint n \<Rightarrow> n | Redeem n \<Rightarrow> n)) \<and>
     (case update_reserve u p of None \<Rightarrow> False | Some q \<Rightarrow> exact_updates q us))"

theorem path_ratio_equality:
  assumes "liquidity_path p us qs t"
  shows "reserve_ratio (fst t) (snd t) = reserve_ratio (fst p) (snd p)
    \<longleftrightarrow> exact_updates p us"
  using assms
proof (induction rule: liquidity_path.induct)
  case (empty p)
  then show ?case by simp
next
  case (more u p q us qs t)
  have A: "reserve_ratio (fst p) (snd p) \<le> reserve_ratio (fst q) (snd q)"
    using update_ratio(1)[OF more.hyps(1)] .
  have B: "reserve_ratio (fst q) (snd q) \<le> reserve_ratio (fst t) (snd t)"
    using path_ratio_bound(1)[OF more.hyps(2)] .
  have E: "reserve_ratio (fst t) (snd t) = reserve_ratio (fst p) (snd p)
    \<longleftrightarrow> reserve_ratio (fst q) (snd q) = reserve_ratio (fst p) (snd p) \<and>
      reserve_ratio (fst t) (snd t) = reserve_ratio (fst q) (snd q)"
  proof
    assume "reserve_ratio (fst t) (snd t) = reserve_ratio (fst p) (snd p)"
    then show "reserve_ratio (fst q) (snd q) = reserve_ratio (fst p) (snd p) \<and>
      reserve_ratio (fst t) (snd t) = reserve_ratio (fst q) (snd q)"
      using A B by (metis antisym)
  next
    assume "reserve_ratio (fst q) (snd q) = reserve_ratio (fst p) (snd p) \<and>
      reserve_ratio (fst t) (snd t) = reserve_ratio (fst q) (snd q)"
    then show "reserve_ratio (fst t) (snd t) = reserve_ratio (fst p) (snd p)" by simp
  qed
  show ?case using E more.IH update_ratio(3)[OF more.hyps(1)] more.hyps(1) by simp
qed

section \<open>Fragmentation bounds\<close>

lemma two_swap_fragmentation:
  fixes x y a b :: nat
  assumes X: "0<x" and Y: "0<y"
  defines "out1 \<equiv> amm_swap_out x y a"
  defines "z \<equiv> amm_swap_out (x+a) (y-out1) b"
  shows "out1+z \<le> amm_swap_out x y (a+b)"
proof -
  have L: "out1<y" unfolding out1_def by (rule amm_swap_out_strict[OF X Y])
  have P: "0<x+a" "0<y-out1" using X L by simp_all
  have K: "z<y-out1" unfolding z_def by (rule amm_swap_out_strict[OF P])
  have A: "x*y\<le>(x+a)*(y-out1)"
    using amm_swap_product[OF X Y, of a 0] unfolding out1_def by simp
  have B: "(x+a)*(y-out1)\<le>(x+a+b)*(y-out1-z)"
    using amm_swap_product[OF P, of b 0] unfolding z_def by simp
  have C: "x*y\<le>(x+a+b)*(y-out1-z)" using A B by arith
  have E: "(y-out1-z)+(out1+z)=y" using L K by arith
  have F: "(x+a+b)*(y-out1-z)+(x+a+b)*(out1+z)=(x+a+b)*y"
    using arg_cong[OF E, of "\<lambda>v. (x+a+b)*v"] by (simp add: add_mult_distrib2)
  have "(x+a+b)*(out1+z)\<le>y*(a+b)" using C F
    by (simp add: algebra_simps; arith)
  thus ?thesis using X by (simp add: amm_swap_out_def less_eq_div_iff_mult_less_eq mult.commute add.assoc)
qed

lemma two_redeem_fragmentation:
  fixes r s a b :: nat
  assumes R: "0<r" and S: "a+b<s"
  defines "out1 \<equiv> r*a div s"
  defines "z \<equiv> (r-out1)*b div (s-a)"
  shows "out1+z\<le>r*(a+b) div s"
proof -
  have L: "a<s" "b<s-a" using S by arith+
  have O: "out1<r" unfolding out1_def by (rule amm_withdrawal_fraction_bound[OF L(1) R])
  have K: "z<r-out1" unfolding z_def using L O by (intro amm_withdrawal_fraction_bound; simp)
  have A: "r*(s-a)\<le>(r-out1)*s" unfolding out1_def by (rule amm_remove_side[OF L(1) R])
  have B: "(r-out1)*(s-a-b)\<le>(r-out1-z)*(s-a)"
    unfolding z_def using L O by (intro amm_remove_side; simp)
  have "r*(s-a)*(s-a-b)\<le>(r-out1)*s*(s-a-b)" using A by (rule mult_right_mono; simp)
  also have "...\<le>(r-out1-z)*(s-a)*s"
  proof -
    have "(r-out1)*(s-a-b)*s\<le>(r-out1-z)*(s-a)*s" using B by (rule mult_right_mono; simp)
    thus ?thesis by (simp only: mult.assoc mult.left_commute mult.commute)
  qed
  finally have "r*(s-a-b)*(s-a)\<le>((r-out1-z)*s)*(s-a)"
    by (simp only: mult.assoc mult.left_commute mult.commute)
  hence C: "r*(s-a-b)\<le>(r-out1-z)*s" using L by simp
  have E: "r-out1-z+(out1+z)=r" using O K by arith
  have F: "(r-out1-z)*s+(out1+z)*s=r*s"
    using arg_cong[OF E, of "\<lambda>v. v*s"] by (simp add: add_mult_distrib)
  have G: "r*(s-a-b)+r*(a+b)=r*s"
  proof -
    have "(s-a-b)+(a+b)=s" using S by arith
    hence "r*((s-a-b)+(a+b))=r*s" by (rule arg_cong)
    thus ?thesis by (simp only: add_mult_distrib2)
  qed
  have "(out1+z)*s\<le>r*(a+b)" using C F G by arith
  thus ?thesis using S by (simp add: less_eq_div_iff_mult_less_eq)
qed

lemma two_mint_fragmentation:
  fixes r s a b :: nat
  assumes S: "0<s"
  defines "out1 \<equiv> amm_ceil (r*a) s"
  defines "z \<equiv> amm_ceil ((r+out1)*b) (s+a)"
  shows "amm_ceil (r*(a+b)) s \<le> out1+z"
proof -
  have A: "r*(s+a)\<le>(r+out1)*s" unfolding out1_def by (rule amm_add_side[OF S])
  have P: "0<s+a" using S by simp
  have B: "(r+out1)*(s+a+b)\<le>(r+out1+z)*(s+a)" unfolding z_def by (rule amm_add_side[OF P])
  have "r*(s+a)*(s+a+b)\<le>(r+out1)*s*(s+a+b)" using A by (rule mult_right_mono; simp)
  also have "...\<le>(r+out1+z)*(s+a)*s"
  proof -
    have "(r+out1)*(s+a+b)*s\<le>(r+out1+z)*(s+a)*s" using B by (rule mult_right_mono; simp)
    thus ?thesis by (simp only: mult.assoc mult.left_commute mult.commute)
  qed
  finally have "r*(s+a+b)*(s+a)\<le>((r+out1+z)*s)*(s+a)"
    by (simp only: mult.assoc mult.left_commute mult.commute)
  hence C: "r*(s+a+b)\<le>(r+out1+z)*s" using P by (simp only: mult_le_cancel2; blast)
  have "r*(a+b)\<le>(out1+z)*s" using C by (simp add: algebra_simps)
  thus ?thesis by (rule amm_ceil_bound[OF S])
qed

lemma fragmentation_controls:
  "amm_swap_out 2 3 2 + amm_swap_out 4 (3-amm_swap_out 2 3 2) 2 < amm_swap_out 2 3 4"
  "(2::nat)*1 div 4 + (2-2*1 div 4)*1 div 3 < 2*2 div 4"
  "amm_ceil (1*2) 3 < amm_ceil (1*1) 3 + amm_ceil ((1+amm_ceil (1*1) 3)*1) 4"
  by (simp_all add: amm_swap_out_def amm_ceil_def)

end
