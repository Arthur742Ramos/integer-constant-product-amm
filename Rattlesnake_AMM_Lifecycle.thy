theory Rattlesnake_AMM_Lifecycle
  imports Rattlesnake_AMM_Open Rattlesnake_AMM_Examples Rattlesnake_AMM_Value
begin

section \<open>A pool lifecycle and boundary controls\<close>

text \<open>The following synthetic example is an independent integer
  calculation, not a benchmark of the deployed program. It exercises
  opening, both asset deposits, trading, addition and withdrawal with
  rounding, payment of both fee accounts, and the locked reserve dust.
  Each post-state and payout is stated as an expected constant.\<close>

definition lifecycle_initial :: pool where
  "lifecycle_initial = \<lparr>deposit=10, reserve_x=1000000, reserve_y=1000000,
    project_due=0, creator_due=0, share_supply=1000000,
    actual_x=1000010, actual_y=1000000, circulating=999000\<rparr>"

definition purchased :: pool where
  "purchased = lifecycle_initial\<lparr>reserve_x:=1009990,reserve_y:=990129,
     actual_x:=1010010,actual_y:=990129,project_due:=5,creator_due:=5\<rparr>"

definition deposited :: pool where
  "deposited = purchased\<lparr>reserve_x:=1109990,reserve_y:=1088162,
     share_supply:=1099010, circulating:=1098010, actual_x:=1110010,
     actual_y:=1088162\<rparr>"

definition traded :: pool where
  "traded = deposited\<lparr>reserve_x:=1104925,reserve_y:=1093162,
    actual_x:=1104951,actual_y:=1093162,project_due:=8,creator_due:=8\<rparr>"

definition paid :: pool where
  "paid = traded\<lparr>project_due:=0,creator_due:=0,actual_x:=1104935\<rparr>"

definition first_exit :: pool where
  "first_exit = paid\<lparr>reserve_x:=1005383,reserve_y:=994679,
    actual_x:=1005393,actual_y:=994679,share_supply:=1000000,circulating:=999000\<rparr>"

definition last_exit :: pool where
  "last_exit = first_exit\<lparr>reserve_x:=1006,reserve_y:=995,
    actual_x:=1016,actual_y:=995,share_supply:=1000,circulating:=0\<rparr>"

lemmas lifecycle_defs = lifecycle_initial_def purchased_def deposited_def traded_def
  paid_def first_exit_def last_exit_def

lemma start_fixture: "open_pool 10 1000010 1000000 = Some lifecycle_initial"
proof -
  have I: "integer_root 64 (1000000*1000000) = 1000000"
  proof -
    let ?s = "integer_root 64 (1000000*1000000)"
    have B: "?s*?s \<le> 1000000*1000000 \<and> 1000000*1000000 < (?s+1)*(?s+1)"
      by (rule integer_root_correct; simp)
    have "\<not> ?s<1000000"
    proof
      assume "?s<1000000"
      hence "?s+1 \<le> 1000000" by simp
      hence "(?s+1)*(?s+1) \<le> 1000000*1000000" by (intro mult_le_mono)
      with B show False by simp
    qed
    moreover have "\<not> 1000000<?s"
    proof
      assume "1000000<?s"
      hence "1000000*1000000 < ?s*?s" by (intro mult_strict_mono; simp)
      with B show False by simp
    qed
    ultimately show ?thesis by arith
  qed
  have J: "integer_root 64 1000000000000 = 1000000" using I by simp
  show ?thesis by (simp add: open_pool_def opened_def lifecycle_initial_def Let_def J)
qed

lemma lifecycle_buy:
  "step test_rates (Buy 0) (lifecycle_initial\<lparr>actual_x:=1010010\<rparr>) =
    Some (purchased,0,9871)"
  by (simp add: lifecycle_defs test_rates_def buy_def Let_def need_def
    swap_out_def net_def net0_def cuts_def cut_def)

lemma lifecycle_add:
  "step test_rates (Add 0) (purchased\<lparr>actual_x:=1110010,actual_y:=1090129\<rparr>) =
    Some (deposited,0,1967)"
  by (simp add: lifecycle_defs test_rates_def add_liquidity_def Let_def need_def ceil_div_def)

lemma lifecycle_sell:
  "step test_rates (Sell 0) (deposited\<lparr>actual_y:=1093162\<rparr>) =
    Some (traded,5059,0)"
  by (simp add: lifecycle_defs test_rates_def sell_def Let_def need_def
    swap_out_def cuts_def cut_def)

lemma lifecycle_pay_project:
  "step test_rates (Pay_Project 890880) traded =
    Some (traded\<lparr>project_due:=0,actual_x:=1104943\<rparr>,8,0)"
  by (simp add: lifecycle_defs)

lemma lifecycle_pay_creator:
  "step test_rates (Pay_Creator 890880) (traded\<lparr>project_due:=0,actual_x:=1104943\<rparr>) =
    Some (paid,8,0)"
  by (simp add: lifecycle_defs)

lemma lifecycle_exit:
  "step test_rates (Remove 99010 0 0) paid = Some (first_exit,99542,98483)"
  "step test_rates (Remove 999000 0 0) first_exit = Some (last_exit,1004377,993684)"
  by (simp_all add: lifecycle_defs remove_liquidity_def Let_def)

lemma lifecycle_locked:
  "fine last_exit" "share_supply last_exit=locked" "circulating last_exit=0"
  "step test_rates (Remove 1 0 0) last_exit = None"
  by (simp_all add: lifecycle_defs fine_def need_def remove_liquidity_def Let_def)

lemma control_slippage:
  "step test_rates (Buy 9872) (lifecycle_initial\<lparr>actual_x:=1010010\<rparr>) = None"
  "step test_rates (Sell 5060) (deposited\<lparr>actual_y:=1093162\<rparr>) = None"
  by (simp_all add: lifecycle_defs test_rates_def buy_def sell_def Let_def need_def
    swap_out_def net_def net0_def cuts_def cut_def)

lemma control_account_overflow:
  "step test_rates (Send_X limit) lifecycle_initial = None"
  "step test_rates (Send_Y limit) lifecycle_initial = None"
  by (simp_all add: lifecycle_initial_def)

lemma control_fee_rent:
  "step test_rates (Pay_Project 0) traded = None"
  "step test_rates (Pay_Creator 0) traded = None"
  by (simp_all add: lifecycle_defs)

end
