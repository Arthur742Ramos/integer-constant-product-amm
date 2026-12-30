theory Rattlesnake_AMM_Bounds
  imports Rattlesnake_AMM_Payout Complex_Main
begin

section \<open>Integer bounds and normalized value over the reals\<close>

lemma net0_le:
  "net0 r n \<le> n"
proof -
  let ?d = "lp_rate r + project_rate r + creator_rate r + 10000"
  have "n*10000 \<le> n*?d" by (intro mult_left_mono; simp)
  hence "n*10000 div ?d \<le> n*?d div ?d" by (rule div_le_mono)
  thus ?thesis by (simp add: net0_def)
qed

lemma fine_fits:
  assumes "fine p"
  shows "deposit p < limit" "reserve_x p < limit" "reserve_y p < limit"
    "project_due p < limit" "creator_due p < limit" "share_supply p < limit"
    "actual_x p < limit" "actual_y p < limit" "circulating p < limit"
proof -
  from assms have B: "need p\<le>actual_x p" "reserve_y p\<le>actual_y p"
    "circulating p+locked\<le>share_supply p"
    "actual_x p<limit" "actual_y p<limit" "share_supply p<limit"
    by (simp_all add: fine_def)
  show "deposit p < limit" "reserve_x p < limit"
    "project_due p < limit" "creator_due p < limit"
    using B(1,4) unfolding need_def by arith+
  show "reserve_y p < limit" using B(2,5) by arith
  show "share_supply p < limit" "actual_x p < limit" "actual_y p < limit"
    by (rule B)+
  show "circulating p < limit" using B(3,6) by arith
qed

lemma payout_fits:
  assumes F: "fine p" and H: "step r i p = Some (q,x,y)"
  shows "x<limit" "y<limit"
proof -
  have E: "actual_x q+x=actual_x p+input_x i"
    "actual_y q+y=actual_y p+input_y i"
    using step_accounting[OF F H] by blast+
  have X: "actual_x p<limit" "actual_y p<limit" using F by (simp_all add: fine_def)
  show "x<limit"
  proof (cases "input_x i=0")
    case True
    then show ?thesis using E(1) X(1) by arith
  next
    case False
    then obtain n where I: "i=Send_X n" by (cases i; auto)
    have "x=0" using H I by (auto split: if_splits)
    then show ?thesis by simp
  qed
  show "y<limit"
  proof (cases "input_y i=0")
    case True
    then show ?thesis using E(2) X(2) by arith
  next
    case False
    then obtain n where I: "i=Send_Y n" by (cases i; auto)
    have "y=0" using H I by (auto split: if_splits)
    then show ?thesis by simp
  qed
qed

lemma bounded_fee_numerator:
  fixes n r :: nat
  assumes "n<trade_limit" "r\<le>1000"
  shows "n*r+9999<limit"
proof -
  have "n*r \<le> n*1000" using assms(2) by (intro mult_left_mono; simp)
  thus ?thesis using assms(1) by (simp; arith)
qed

theorem buy_intermediate_bounds:
  assumes F: "fine p" and H: "step r (Buy l) p = Some (q,x,y)"
    and L: "lp_rate r \<le> 1000" "project_rate r \<le> 1000" "creator_rate r \<le> 1000"
  shows "paid_x p*10000 < limit"
    "net0 r (paid_x p)*lp_rate r+9999 < limit"
    "net0 r (paid_x p)*project_rate r+9999 < limit"
    "net0 r (paid_x p)*creator_rate r+9999 < limit"
    "cuts r (net0 r (paid_x p)) < limit"
    "reserve_x q < limit" "y<limit" "project_due q < limit" "creator_due q < limit"
proof -
  have T: "paid_x p < trade_limit" "cuts r (net0 r (paid_x p)) \<le> paid_x p"
    using H by (auto simp: buy_def Let_def split: if_splits)
  have N: "net0 r (paid_x p) < trade_limit" using net0_le T(1) by (meson le_less_trans)
  have Q: "fine q" using step_accounting[OF F H] by simp
  show "paid_x p*10000 < limit" using T(1) by (simp; arith)
  show "net0 r (paid_x p)*lp_rate r+9999 < limit"
    by (rule bounded_fee_numerator[OF N L(1)])
  show "net0 r (paid_x p)*project_rate r+9999 < limit"
    by (rule bounded_fee_numerator[OF N L(2)])
  show "net0 r (paid_x p)*creator_rate r+9999 < limit"
    by (rule bounded_fee_numerator[OF N L(3)])
  show "cuts r (net0 r (paid_x p)) < limit" using T by (simp; arith)
  show "reserve_x q < limit" "project_due q < limit" "creator_due q < limit"
    using fine_fits[OF Q] by auto
  show "y<limit" using payout_fits[OF F H] by auto
qed

lemma round_trip:
  fixes x s n :: nat
  assumes "0<s"
  shows "(x+ceil_div (x*n) s)*n div (s+n) \<le> ceil_div (x*n) s"
proof -
  let ?c = "ceil_div (x*n) s"
  have H: "x*n \<le> ?c*s" using ceil_enough[OF assms] .
  have "(x+?c)*n \<le> ?c*(s+n)" using H by (simp add: algebra_simps)
  hence "(x+?c)*n div (s+n) \<le> ?c*(s+n) div (s+n)" by (rule div_le_mono)
  thus ?thesis using assms by simp
qed

definition normalized_real :: "pool \<Rightarrow> real" where
  "normalized_real p = (real (reserve_x p) * real (reserve_y p)) /
     (real (share_supply p) * real (share_supply p))"

lemma normalized_real_bridge:
  assumes "fine p" "fine q"
  shows "not_less p q \<longleftrightarrow> normalized_real p \<le> normalized_real q"
proof -
  have P: "0 < (real (share_supply p))^2" using fine_supply_pos[OF assms(1)] by simp
  have Q: "0 < (real (share_supply q))^2" using fine_supply_pos[OF assms(2)] by simp
  have H: "normalized_real p \<le> normalized_real q \<longleftrightarrow>
    real (reserve_x p)*real (reserve_y p)*(real (share_supply q)*real (share_supply q))
      \<le> real (reserve_x q)*real (reserve_y q)*(real (share_supply p)*real (share_supply p))"
    using P Q unfolding normalized_real_def by (simp add: field_simps power2_eq_square)
  show ?thesis using H by (simp only: not_less_def of_nat_mult[symmetric] of_nat_le_iff)
qed

end
