theory Rattlesnake_AMM_Examples
  imports Rattlesnake_AMM
begin

section \<open>Executable regression fixtures\<close>

definition test_rates :: rates where
  "test_rates = \<lparr>lp_rate=20, project_rate=5, creator_rate=5\<rparr>"

definition test_pool :: pool where
  "test_pool = \<lparr>deposit=890880, reserve_x=20000000000, reserve_y=400000000000000,
    project_due=0, creator_due=0, share_supply=2828427124746,
    actual_x=21000890880, actual_y=400000000000000,
    circulating=2828427123746\<rparr>"

lemma example_valid: "fine test_pool"
  by (simp add: test_pool_def test_rates_def fine_def need_def buy_def remove_liquidity_def Let_def swap_out_def net_def net0_def cuts_def cut_def)

text \<open>The first buy in the upstream published lifecycle fixture:
  twenty SOL initially, 400 million tokens with six decimals, one SOL paid.
  The expected output of 18,993,352.307074 tokens is an exact integer
  in the token's smallest units. The supply is immaterial to this buy.\<close>

lemma published_buy:
  "(case step test_rates (Buy 0) test_pool of None \<Rightarrow> False
    | Some (q,x,y) \<Rightarrow> x=0 \<and> y=18993352307074 \<and> fine q)"
  by (simp add: test_pool_def test_rates_def fine_def need_def buy_def remove_liquidity_def Let_def swap_out_def net_def net0_def cuts_def cut_def)

lemma published_buy_refused_above_quote:
  "step test_rates (Buy 18993352307075) test_pool = None"
  by (simp add: test_pool_def test_rates_def fine_def need_def buy_def remove_liquidity_def Let_def swap_out_def net_def net0_def cuts_def cut_def)

lemma withdrawal_nonvacuous:
  "(case step test_rates (Remove 1000000 0 0) test_pool of None \<Rightarrow> False
    | Some (q,x,y) \<Rightarrow> x=7071 \<and> y=141421356 \<and> fine q)"
  by (simp add: test_pool_def test_rates_def fine_def need_def buy_def remove_liquidity_def Let_def swap_out_def net_def net0_def cuts_def cut_def)

lemma withdrawal_refused_above_circulation:
  "step test_rates (Remove 2828427123747 0 0) test_pool = None"
  by (simp add: test_pool_def test_rates_def fine_def need_def buy_def remove_liquidity_def Let_def swap_out_def net_def net0_def cuts_def cut_def)

lemma zero_withdrawal_refused:
  "step test_rates (Remove 0 0 0) test_pool = None"
  by (simp add: test_pool_def test_rates_def fine_def need_def buy_def remove_liquidity_def Let_def swap_out_def net_def net0_def cuts_def cut_def)


text \<open>Two of the 30 upstream experiment inputs are also specified in
  the pinned trades.json (trades 1 and 2). The expected outputs are
  Rattlesnake's arithmetic outputs reported in the README, not
  necessarily PumpSwap's payouts. The supply fields here are arbitrary
  valid values, irrelevant to the two swap instructions.\<close>

definition trade1_rates :: rates where
  "trade1_rates = \<lparr>lp_rate=25, project_rate=5, creator_rate=0\<rparr>"

definition trade1_pool :: pool where
  "trade1_pool = \<lparr>deposit=0, reserve_x=152858321179, reserve_y=71294559977755,
    project_due=0, creator_due=0, share_supply=2000,
    actual_x=152858321179, actual_y=71455367340167, circulating=1000\<rparr>"

definition trade2_pool :: pool where
  "trade2_pool = \<lparr>deposit=0, reserve_x=10700070491645, reserve_y=1648654746796,
    project_due=0, creator_due=0, share_supply=2000,
    actual_x=10700097130294, actual_y=1648654746796, circulating=1000\<rparr>"

lemma upstream_sell_fixture:
  "(case step trade1_rates (Sell 0) trade1_pool of None \<Rightarrow> False
    | Some (q,x,y) \<Rightarrow> x=342969353 \<and> y=0 \<and> fine q)"
  by (simp add: trade1_rates_def trade1_pool_def sell_def Let_def swap_out_def
    cuts_def cut_def fine_def need_def)

lemma upstream_buy_fixture:
  "(case step test_rates (Buy 0) trade2_pool of None \<Rightarrow> False
    | Some (q,x,y) \<Rightarrow> x=0 \<and> y=4092166 \<and> fine q)"
  by (simp add: test_rates_def trade2_pool_def buy_def Let_def swap_out_def net_def
    net0_def cuts_def cut_def fine_def need_def)

lemma upstream_sell_slippage:
  "step trade1_rates (Sell 342969354) trade1_pool = None"
  by (simp add: trade1_rates_def trade1_pool_def sell_def Let_def swap_out_def
    cuts_def cut_def fine_def need_def)

lemma upstream_buy_slippage:
  "step test_rates (Buy 4092167) trade2_pool = None"
  by (simp add: test_rates_def trade2_pool_def buy_def Let_def swap_out_def net_def
    net0_def cuts_def cut_def fine_def need_def)

end
