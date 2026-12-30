theory Rattlesnake_AMM_Rounding
  imports Rattlesnake_AMM_Open "HOL-Library.Discrete_Functions"
begin

section \<open>Equivalence to the library square root and optimal share minting\<close>

lemma integer_root_library:
  assumes "n<4^k"
  shows "integer_root k n = floor_sqrt n"
proof -
  have I: "(integer_root k n)^2 \<le> n" "n < (Suc (integer_root k n))^2"
    using integer_root_correct[OF assms] by (simp_all add: power2_eq_square)
  show ?thesis using floor_sqrt_unique[OF I] by simp
qed

lemma ceil_div_iff:
  fixes a b d :: nat
  assumes "0<b"
  shows "ceil_div a b \<le> d \<longleftrightarrow> a \<le> d*b"
proof
  assume "ceil_div a b \<le> d"
  hence "ceil_div a b*b \<le> d*b" by (intro mult_right_mono; simp)
  with ceil_enough[OF assms, of a] show "a \<le> d*b" by arith
next
  assume "a \<le> d*b"
  then show "ceil_div a b \<le> d" using assms by (blast intro: ceil_bound)
qed

lemma fundable_iff:
  fixes x s d n :: nat
  assumes "x>0" "s>0"
  shows "ceil_div (x*n) s \<le> d \<longleftrightarrow> n \<le> s*d div x"
  using assms by (simp add: ceil_div_iff less_eq_div_iff_mult_less_eq mult.commute)

theorem maximum_fundable_shares:
  fixes x y s a b n :: nat
  assumes "0<x" "0<y" "0<s"
  shows "ceil_div (x*n) s \<le> a \<and> ceil_div (y*n) s \<le> b
    \<longleftrightarrow> n \<le> min (s*a div x) (s*b div y)"
  using assms by (simp add: fundable_iff)

lemma floor_slack_exact:
  fixes a b :: nat
  shows "a - (a div b)*b = a mod b"
  by (rule amm_floor_slack_exact)

lemma remove_slack:
  fixes x s n :: nat
  assumes "0<x" "n<s"
  shows "(x-x*n div s)*s-x*(s-n) = (x*n) mod s"
  by (rule amm_remove_slack[OF assms])

lemma remove_slack_bound:
  fixes x s n :: nat
  assumes "0<x" "n<s"
  shows "(x-x*n div s)*s-x*(s-n) < s"
  by (rule amm_remove_slack_bound[OF assms])

lemma ceiling_slack_bound:
  fixes a b :: nat
  assumes "0<b"
  shows "ceil_div a b*b-a < b"
  using amm_ceiling_slack_bound[OF assms, of a] by (simp only: ceil_div_def amm_ceil_def)

lemma add_slack:
  fixes x s n :: nat
  shows "(x+ceil_div (x*n) s)*s-x*(s+n) = ceil_div (x*n) s*s-x*n"
  using amm_add_slack[of x n s] by (simp only: ceil_div_def amm_ceil_def)

lemma add_slack_bound:
  fixes x s n :: nat
  assumes "0<s"
  shows "(x+ceil_div (x*n) s)*s-x*(s+n)<s"
  using amm_add_slack_bound[OF assms, of x n] by (simp only: ceil_div_def amm_ceil_def)

lemma rounding_controls:
  "(1001+ceil_div (1001*1) 1001)*1001-1001*(1001+1)=0"
  "(1002+ceil_div (1002*1) 1001)*1001-1002*(1001+1)=1000"
  "((1001::nat)-1001*1 div 1001)*1001-1001*(1001-1)=0"
  "((1002::nat)-1002*1 div 1001)*1001-1002*(1001-1)=1"
  by (simp_all add: ceil_div_def)

lemma ceil_div_exact:
  fixes a b :: nat
  assumes B: "0<b"
  shows "ceil_div a b = a div b + (if a mod b=0 then 0 else 1)"
  using amm_ceil_div_exact[OF B, of a] by (simp only: ceil_div_def amm_ceil_def)

lemma ceiling_slack_exact:
  fixes a b :: nat
  assumes "0<b"
  shows "ceil_div a b*b-a = (if a mod b=0 then 0 else b-a mod b)"
  using amm_ceiling_slack_exact[OF assms, of a] by (simp only: ceil_div_def amm_ceil_def)

lemma add_slack_zero_iff:
  fixes x s n :: nat
  assumes "0<s"
  shows "(x+ceil_div (x*n) s)*s-x*(s+n)=0 \<longleftrightarrow> s dvd (x*n)"
  using amm_add_slack_zero_iff[OF assms, of x n] by (simp only: ceil_div_def amm_ceil_def)

lemma remove_slack_zero_iff:
  fixes x s n :: nat
  assumes "0<x" "n<s"
  shows "(x-x*n div s)*s-x*(s-n)=0 \<longleftrightarrow> s dvd (x*n)"
  by (rule amm_remove_slack_zero_iff[OF assms])

lemma opening_root_boundary:
  "integer_root 64 (1001^2-1)=1000"
  "integer_root 64 (1001^2)=1001"
  "integer_root 64 (1001^2+1)=1001"
  by (simp_all add: integer_root_library floor_sqrt_unique power2_eq_square)

lemma opening_refuses_locked_only:
  "open_pool 0 1 1002000 = None"
  using opening_root_boundary(1)
  by (simp add: open_pool_def power2_eq_square)

lemma opening_first_holder:
  "(case open_pool 0 1 1002001 of None \<Rightarrow> False
     | Some p \<Rightarrow> circulating p=1 \<and> fine p)"
  using opening_root_boundary(2)
  by (simp add: open_pool_def opened_def Let_def power2_eq_square fine_def need_def)

end
