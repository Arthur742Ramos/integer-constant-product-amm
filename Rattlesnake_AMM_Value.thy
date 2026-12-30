theory Rattlesnake_AMM_Value
  imports Rattlesnake_AMM
begin

section \<open>Normalized reserve value\<close>

lemma swap_product:
  fixes x y n f :: nat
  assumes "0<x" "0<y"
  shows "x*y \<le> (x+n+f)*(y-swap_out x y n)"
  using amm_swap_product[OF assms, of n f]
  by (simp add: swap_out_def amm_swap_out_def)
lemma multiply_sides:
  fixes x y s x' y' s' :: nat
  assumes "x*s' \<le> x'*s" "y*s' \<le> y'*s"
  shows "x*y*(s'*s') \<le> x'*y'*(s*s)"
  using mult_le_mono[OF assms] by (simp add: algebra_simps)

lemma add_side:
  fixes x s n :: nat
  assumes "0<s"
  shows "x*(s+n) \<le> (x+ceil_div (x*n) s)*s"
  using amm_add_side[OF assms, of x n]
  by (simp add: ceil_div_def amm_ceil_def)

lemma remove_side:
  fixes x s n :: nat
  assumes "n<s" "0<x"
  shows "x*(s-n) \<le> (x-x*n div s)*s"
  using amm_remove_side[OF assms] .
lemma buy_value:
  assumes F: "fine p" and H: "step r (Buy l) p = Some (q,x,y)"
  shows "not_less p q"
  using F H swap_product[of "reserve_x p" "reserve_y p" "net r (paid_x p)"
    "cut (net0 r (paid_x p)) (lp_rate r)"]
  by (auto simp: buy_def Let_def fine_def not_less_def split: if_splits intro: mult_right_mono)

lemma sell_value:
  assumes F: "fine p" and H: "step r (Sell l) p = Some (q,x,y)"
  shows "not_less p q"
proof -
  let ?g = "swap_out (reserve_y p) (reserve_x p) (paid_y p)"
  let ?z = "reserve_x p-?g"
  let ?f = "cut ?g (lp_rate r)"
  have A: "0<reserve_y p" "0<reserve_x p" using F by (auto simp: fine_def)
  have B: "reserve_y p*reserve_x p \<le> (reserve_y p+paid_y p)*?z"
    using swap_product[OF A, of "paid_y p" 0] by simp
  have C: "(reserve_y p+paid_y p)*?z \<le> (reserve_y p+paid_y p)*(?z+?f)" by simp
  have D: "reserve_y p*reserve_x p \<le> (reserve_y p+paid_y p)*(?z+?f)" using B C by arith
  show ?thesis using H F D
    by (auto simp: sell_def Let_def fine_def not_less_def mult.commute split: if_splits intro: mult_right_mono)
qed

lemma add_value:
  assumes F: "fine p" and H: "step r (Add l) p = Some (q,x,y)"
  shows "not_less p q"
proof -
  let ?n = "min (share_supply p * paid_x p div reserve_x p)
    (share_supply p * paid_y p div reserve_y p)"
  have S: "0 < share_supply p" using F by (rule fine_supply_pos)
  have A: "reserve_x p*(share_supply p+?n) \<le>
     (reserve_x p+ceil_div (reserve_x p*?n) (share_supply p))*share_supply p"
    using S by (rule add_side)
  have B: "reserve_y p*(share_supply p+?n) \<le>
     (reserve_y p+ceil_div (reserve_y p*?n) (share_supply p))*share_supply p"
    using S by (rule add_side)
  show ?thesis using H multiply_sides[OF A B]
    by (auto simp: add_liquidity_def Let_def not_less_def split: if_splits)
qed

lemma remove_value:
  assumes F: "fine p" and H: "step r (Remove n a b) p = Some (q,x,y)"
  shows "not_less p q"
proof -
  have N: "n < share_supply p" using F remove_exact(2)[OF H] by (simp add: fine_def)
  have X: "0 < reserve_x p" and Y: "0 < reserve_y p" using F by (auto simp: fine_def)
  show ?thesis using H multiply_sides[OF remove_side[OF N X] remove_side[OF N Y]]
    by (auto simp: remove_liquidity_def Let_def not_less_def split: if_splits)
qed


theorem step_value:
  assumes F: "fine p" and H: "step r i p = Some (q,x,y)"
  shows "not_less p q"
proof (cases i)
  case (Buy l) then show ?thesis using H F by (blast intro: buy_value)
next
  case (Sell l) then show ?thesis using H F by (blast intro: sell_value)
next
  case (Add l) then show ?thesis using H F by (blast intro: add_value)
next
  case (Remove n a b) then show ?thesis using H F by (blast intro: remove_value)
next
  case (Pay_Project h) then show ?thesis using H by (auto simp: not_less_def split: if_splits)
next
  case (Pay_Creator h) then show ?thesis using H by (auto simp: not_less_def split: if_splits)
next
  case (Send_X n) then show ?thesis using H by (auto simp: not_less_def split: if_splits)
next
  case (Send_Y n) then show ?thesis using H by (auto simp: not_less_def split: if_splits)
next
  case (Burn n) then show ?thesis using H by (auto simp: not_less_def split: if_splits)
qed

lemma not_less_refl [simp]: "not_less p p"
  by (simp add: not_less_def)

lemma not_less_trans:
  assumes A: "not_less p q" and B: "not_less q s" and F: "fine q"
  shows "not_less p s"
proof -
  let ?a = "reserve_x p*reserve_y p"
  let ?b = "reserve_x q*reserve_y q"
  let ?c = "reserve_x s*reserve_y s"
  let ?u = "share_supply p*share_supply p"
  let ?v = "share_supply q*share_supply q"
  let ?w = "share_supply s*share_supply s"
  have "0<?v" using fine_supply_pos[OF F] by simp
  have "?a*?v \<le> ?b*?u" using A by (simp add: not_less_def)
  hence "?a*?v*?w \<le> ?b*?u*?w" by (rule mult_right_mono; simp)
  hence L: "?a*?w*?v \<le> ?b*?w*?u" by (simp add: algebra_simps)
  have "?b*?w \<le> ?c*?v" using B by (simp add: not_less_def)
  hence "?b*?w*?u \<le> ?c*?v*?u" by (rule mult_right_mono; simp)
  hence R: "?b*?w*?u \<le> ?c*?u*?v" by (simp add: algebra_simps)
  have "?a*?w*?v \<le> ?c*?u*?v" using L R by (rule order_trans)
  hence "?a*?w \<le> ?c*?u" using \<open>0<?v\<close> by simp
  thus ?thesis by (simp add: not_less_def)
qed

lemma keep_value:
  assumes F: "fine p"
  shows "not_less p (keep p (step r i p))"
proof (cases "step r i p")
  case None then show ?thesis by simp
next
  case (Some t)
  then obtain q x y where T: "step r i p = Some (q,x,y)" by (cases t; auto split: prod.splits)
  show ?thesis using step_value[OF F T] by (simp add: T)
qed

theorem run_value:
  assumes "fine p"
  shows "not_less p (run r xs p)"
  using assms unfolding run_def
proof (induction xs arbitrary: p)
  case Nil then show ?case by simp
next
  case (Cons i xs)
  let ?q = "keep p (step r i p)"
  have F: "fine ?q"
    using Cons.prems step_accounting by (cases "step r i p"; auto split: prod.splits)
  have I: "not_less ?q (fold (\<lambda>i q. keep q (step r i q)) xs ?q)"
    using Cons.IH[OF F] .
  show ?case using not_less_trans[OF keep_value[OF Cons.prems] I F] by simp
qed
section \<open>Reserve projection into the generic transition system\<close>

definition reserve_projection :: "pool \<Rightarrow> amm_reserves" where
  "reserve_projection p = \<lparr>amm_x=reserve_x p, amm_y=reserve_y p, amm_s=share_supply p\<rparr>"

lemma projected_valid:
  assumes "fine p"
  shows "amm_valid locked (reserve_projection p)"
  using assms by (auto simp: fine_def reserve_projection_def amm_valid_def)

lemma buy_projection:
  assumes "fine p" "step r (Buy l) p = Some (q,x,y)"
  shows "amm_transition locked (Swap_X (net r (paid_x p)) (cut (net0 r (paid_x p)) (lp_rate r)))
     (reserve_projection p) = Some (reserve_projection q)"
  using assms projected_valid[OF assms(1)]
  by (auto simp: buy_def Let_def reserve_projection_def swap_out_def amm_swap_out_def split: if_splits)

lemma sell_projection:
  assumes F: "fine p" and H: "step r (Sell l) p = Some (q,x,y)"
  shows "amm_transition locked
     (Swap_Y_Retain (paid_y p) (cut (swap_out (reserve_y p) (reserve_x p) (paid_y p)) (lp_rate r)))
     (reserve_projection p) = Some (reserve_projection q)"
proof -
  let ?g = "swap_out (reserve_y p) (reserve_x p) (paid_y p)"
  have B: "cuts r ?g < ?g" using H by (auto simp: sell_def Let_def split: if_splits)
  have L: "cut ?g (lp_rate r)\<le>?g" using B by (simp add: cuts_def; arith)
  show ?thesis using H L projected_valid[OF F]
    by (auto simp: sell_def Let_def reserve_projection_def swap_out_def amm_swap_out_def split: if_splits)
qed

lemma add_projection:
  assumes F: "fine p" and H: "step r (Add l) p = Some (q,x,y)"
  shows "amm_transition locked (Provide (share_supply q-share_supply p))
     (reserve_projection p) = Some (reserve_projection q)"
proof -
  let ?n = "min (share_supply p*paid_x p div reserve_x p) (share_supply p*paid_y p div reserve_y p)"
  have Q: "reserve_x q=reserve_x p+ceil_div (reserve_x p*?n) (share_supply p)"
    "reserve_y q=reserve_y p+ceil_div (reserve_y p*?n) (share_supply p)"
    "share_supply q=share_supply p+?n"
    using H by (auto simp: add_liquidity_def Let_def split: if_splits)
  show ?thesis using Q projected_valid[OF F]
    by (simp add: reserve_projection_def ceil_div_def amm_ceil_def)
qed
lemma remove_projection:
  assumes F: "fine p" and H: "step r (Remove n a b) p = Some (q,x,y)"
  shows "amm_transition locked (Withdraw n) (reserve_projection p) = Some (reserve_projection q)"
proof -
  have N: "n\<le>circulating p" using remove_exact(2)[OF H] .
  have L: "circulating p + locked\<le>share_supply p" using F by (simp add: fine_def)
  have S: "n<share_supply p" "locked\<le>share_supply p-n" using N L by arith+
  show ?thesis using H S projected_valid[OF F]
    by (auto simp: remove_liquidity_def Let_def reserve_projection_def split: if_splits)
qed
lemma projected_order:
  "amm_order (reserve_projection p) (reserve_projection q) \<longleftrightarrow> not_less p q"
  by (simp add: amm_order_def reserve_projection_def not_less_def)

end