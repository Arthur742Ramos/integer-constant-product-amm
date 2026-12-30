theory Rattlesnake_AMM_Trace
  imports Rattlesnake_AMM_Open Rattlesnake_AMM_Value Rattlesnake_AMM_Payout
begin

section \<open>Accepted payouts and conservation along traces\<close>

record totals =
  input_total_x :: nat
  input_total_y :: nat
  payout_total_x :: nat
  payout_total_y :: nat

definition zero_totals :: totals where
  "zero_totals = \<lparr>input_total_x=0,input_total_y=0,payout_total_x=0,payout_total_y=0\<rparr>"

fun ledger :: "rates \<Rightarrow> instruction list \<Rightarrow> pool \<Rightarrow> totals" where
  "ledger r [] p = zero_totals"
| "ledger r (i#xs) p =
   (case step r i p of None \<Rightarrow> ledger r xs p
    | Some (q,x,y) \<Rightarrow>
      (let t=ledger r xs q in t\<lparr>input_total_x:=input_total_x t+input_x i,
       input_total_y:=input_total_y t+input_y i,
       payout_total_x:=payout_total_x t+x,payout_total_y:=payout_total_y t+y\<rparr>))"

lemma run_nil [simp]: "run r [] p = p"
  by (simp add: run_def)

lemma run_cons [simp]: "run r (i#xs) p = run r xs (keep p (step r i p))"
  by (simp add: run_def)

theorem trace_conservation:
  assumes "fine p"
  shows "actual_x (run r xs p) + payout_total_x (ledger r xs p)
      = actual_x p + input_total_x (ledger r xs p) \<and>
    actual_y (run r xs p) + payout_total_y (ledger r xs p)
      = actual_y p + input_total_y (ledger r xs p) \<and>
    deposit (run r xs p) = deposit p"
  using assms
proof (induction xs arbitrary: p)
  case Nil then show ?case by (simp add: zero_totals_def)
next
  case (Cons i xs)
  show ?case
  proof (cases "step r i p")
    case None
    then show ?thesis using Cons.IH[OF Cons.prems] by simp
  next
    case (Some t)
    then obtain q x y where H: "step r i p = Some (q,x,y)"
      by (cases t; auto split: prod.splits)
    have A: "fine q" "actual_x q+x = actual_x p + input_x i"
      "actual_y q+y = actual_y p + input_y i" "deposit q=deposit p"
      using step_accounting[OF Cons.prems H] by auto
    show ?thesis using Cons.IH[OF A(1)] A H by (simp add: Let_def; arith)
  qed
qed

theorem opened_trace_safe:
  assumes "a<limit" "b<limit" "open_pool d a b=Some p"
  shows "fine (run r xs p) \<and> not_less p (run r xs p)"
  using opening_correct[OF assms] run_fine[of p r xs] run_value[of p r xs] by blast

end
