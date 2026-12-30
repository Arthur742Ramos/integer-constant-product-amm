theory Rattlesnake_AMM_Payout
  imports Rattlesnake_AMM
begin

section \<open>Bounds on asset payouts and eligible withdrawals\<close>

fun max_x :: "instruction \<Rightarrow> pool \<Rightarrow> nat" where
  "max_x (Sell l) p = swap_out (reserve_y p) (reserve_x p) (paid_y p)"
| "max_x (Add l) p = paid_x p"
| "max_x (Remove n a b) p = reserve_x p*n div share_supply p"
| "max_x (Pay_Project h) p = project_due p"
| "max_x (Pay_Creator h) p = creator_due p"
| "max_x _ p = 0"

fun max_y :: "instruction \<Rightarrow> pool \<Rightarrow> nat" where
  "max_y (Buy l) p = swap_out (reserve_x p) (reserve_y p) (paid_x p)"
| "max_y (Add l) p = paid_y p"
| "max_y (Remove n a b) p = reserve_y p*n div share_supply p"
| "max_y _ p = 0"

lemma swap_out_mono:
  fixes x y u v :: nat
  assumes X: "0<x" and L: "u\<le>v"
  shows "swap_out x y u \<le> swap_out x y v"
proof -
  let ?w = "swap_out x y u"
  let ?d = "v-u"
  have W: "?w*(x+u) \<le> y*u" by (simp add: swap_out_def)
  have E: "u+?d=v" using L by simp
  have H: "?w \<le> y"
  proof (cases "y=0")
    case True then show ?thesis by (simp add: swap_out_def)
  next
    case False then show ?thesis using X swap_out_strict[of x y u] by simp
  qed
  have D: "?w*?d \<le> y*?d" using H by (rule mult_right_mono; simp)
  have "?w*(x+v) = ?w*(x+u) + ?w*?d" using E by (metis add.assoc add_mult_distrib2)
  also have "\<dots> \<le> y*u + y*?d" using W D by arith
  also have "\<dots> = y*v" using E by (metis add_mult_distrib2)
  finally show ?thesis using X
    by (simp add: swap_out_def less_eq_div_iff_mult_less_eq)
qed

lemma net_le_paid: "net r n \<le> n"
proof -
  have "net r n \<le> n-cuts r (net0 r n)" by (simp add: net_def)
  also have "...\<le>n" by simp
  finally show ?thesis .
qed

theorem payout_bounds:
  assumes F: "fine p" and H: "step r i p = Some (q,x,y)"
  shows "x \<le> max_x i p \<and> y \<le> max_y i p"
proof (cases i)
  case (Buy l)
  have X: "0<reserve_x p" using F by (simp add: fine_def)
  show ?thesis using H Buy swap_out_mono[OF X net_le_paid[of r "paid_x p"], of "reserve_y p"]
    by (auto simp: buy_def Let_def split: if_splits)
next
  case (Sell l)
  then show ?thesis using H by (auto simp: sell_def Let_def split: if_splits)
next
  case (Add l)
  then show ?thesis using H by (auto simp: add_liquidity_def Let_def split: if_splits intro: diff_le_mono2)
next
  case (Remove n a b)
  then show ?thesis using H by (auto simp: remove_liquidity_def Let_def split: if_splits)
next
  case (Pay_Project h) then show ?thesis using H by (auto split: if_splits)
next
  case (Pay_Creator h) then show ?thesis using H by (auto split: if_splits)
next
  case (Send_X n) then show ?thesis using H by (auto split: if_splits)
next
  case (Send_Y n) then show ?thesis using H by (auto split: if_splits)
next
  case (Burn n) then show ?thesis using H by (auto split: if_splits)
qed


theorem eligible_withdrawal_minimums:
  assumes "0<n" "n \<le> circulating p"
      "a \<le> reserve_x p*n div share_supply p"
      "b \<le> reserve_y p*n div share_supply p"
  shows "\<exists>q. step r (Remove n a b) p =
     Some (q, reserve_x p*n div share_supply p, reserve_y p*n div share_supply p)
     \<and> circulating q = circulating p-n"
  using assms by (auto simp: remove_liquidity_def Let_def)

theorem eligible_withdrawal:
  assumes "0<n" "n \<le> circulating p"
  shows "\<exists>q. step r (Remove n (reserve_x p*n div share_supply p)
    (reserve_y p*n div share_supply p)) p =
     Some (q, reserve_x p*n div share_supply p, reserve_y p*n div share_supply p)
     \<and> circulating q = circulating p-n"
  using assms by (auto simp: remove_liquidity_def Let_def)

lemma withdrawal_backed:
  assumes F: "fine p" and N: "n \<le> circulating p"
  shows "reserve_x p*n div share_supply p + deposit p + project_due p +
      creator_due p < actual_x p"
    "reserve_y p*n div share_supply p < actual_y p"
proof -
  have NS: "n<share_supply p" using F N by (simp add: fine_def)
  have X: "0<reserve_x p" and Y: "0<reserve_y p" using F by (auto simp: fine_def)
  show "reserve_x p*n div share_supply p + deposit p + project_due p +
      creator_due p < actual_x p"
    using F withdrawal_fraction_bound[OF NS X] by (simp add: fine_def need_def; arith)
  show "reserve_y p*n div share_supply p < actual_y p"
    using F withdrawal_fraction_bound[OF NS Y] by (simp add: fine_def; arith)
qed

text \<open>A sequence of eligible share redemptions, each quoted at its
  current state. Zero-sized requests are not actual redemptions.\<close>

fun redeem_sequence :: "rates \<Rightarrow> nat list \<Rightarrow> pool \<Rightarrow> pool option" where
  "redeem_sequence r [] p = Some p"
| "redeem_sequence r (n#ns) p =
   (if n=0 then redeem_sequence r ns p
    else case step r (Remove n (reserve_x p*n div share_supply p)
      (reserve_y p*n div share_supply p)) p of
        None \<Rightarrow> None | Some (q,x,y) \<Rightarrow> redeem_sequence r ns q)"

theorem redeem_sequence_eligible:
  assumes "fine p" "sum_list ns \<le> circulating p"
  shows "\<exists>q. redeem_sequence r ns p=Some q \<and> fine q \<and>
    circulating q = circulating p-sum_list ns"
  using assms
proof (induction ns arbitrary: p)
  case Nil then show ?case by simp
next
  case (Cons n ns)
  show ?case
  proof (cases "n=0")
    case True then show ?thesis using Cons by simp
  next
    case False
    have N: "0<n" "n \<le> circulating p" using False Cons.prems by auto
    then obtain q where Q: "step r (Remove n (reserve_x p*n div share_supply p)
      (reserve_y p*n div share_supply p)) p =
       Some (q, reserve_x p*n div share_supply p, reserve_y p*n div share_supply p)"
      "circulating q = circulating p-n" using eligible_withdrawal by blast
    have F: "fine q" using step_accounting[OF Cons.prems(1) Q(1)] by simp
    have L: "sum_list ns \<le> circulating q" using Cons.prems Q(2) by simp
    obtain q' where "redeem_sequence r ns q=Some q'" "fine q'"
      "circulating q'=circulating q-sum_list ns" using Cons.IH[OF F L] by blast
    thus ?thesis using False Q by auto
  qed
qed

end
