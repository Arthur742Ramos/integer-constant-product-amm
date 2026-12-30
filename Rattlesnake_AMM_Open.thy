theory Rattlesnake_AMM_Open
  imports Rattlesnake_AMM
begin

section \<open>Opening a pool\<close>

definition refine_root :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "refine_root r n = (if (2*r+1)*(2*r+1) \<le> n then 2*r+1 else 2*r)"

fun integer_root :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "integer_root 0 n = 0"
| "integer_root (Suc k) n = refine_root (integer_root k (n div 4)) n"

lemma refine_root_correct:
  fixes r n :: nat
  assumes "r*r \<le> n div 4" "n div 4 < (r+1)*(r+1)"
  shows "refine_root r n * refine_root r n \<le> n \<and>
    n < (refine_root r n+1)*(refine_root r n+1)"
proof -
  have L: "(r*r)*4 \<le> n" using assms(1) by (simp add: less_eq_div_iff_mult_less_eq)
  have H: "n < ((r+1)*(r+1))*4" using assms(2) by (simp add: div_less_iff_less_mult)
  have "(2*r)*(2*r) \<le> n" using L by (simp add: algebra_simps)
  moreover have "n < (2*r+1+1)*(2*r+1+1)"
    using H by (simp add: algebra_simps)
  ultimately show ?thesis by (auto simp: refine_root_def)
qed

lemma integer_root_correct:
  assumes "n < 4^k"
  shows "integer_root k n * integer_root k n \<le> n \<and>
    n < (integer_root k n+1)*(integer_root k n+1)"
  using assms
proof (induction k arbitrary: n)
  case 0
  then show ?case by simp
next
  case (Suc k)
  have "n div 4 < 4^k" using Suc.prems
    by (simp add: power_Suc div_less_iff_less_mult mult.commute)
  hence I: "integer_root k (n div 4) * integer_root k (n div 4) \<le> n div 4 \<and>
    n div 4 < (integer_root k (n div 4)+1)*(integer_root k (n div 4)+1)"
    using Suc.IH by blast
  then show ?case using refine_root_correct by auto
qed

definition opened :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> pool" where
  "opened d a b =
    (let s=integer_root 64 ((a-d)*b)
     in \<lparr>deposit=d, reserve_x=a-d, reserve_y=b, project_due=0, creator_due=0,
           share_supply=s, actual_x=a, actual_y=b, circulating=s-locked\<rparr>)"

definition open_pool :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> pool option" where
  "open_pool d a b = (if d<a \<and> locked < integer_root 64 ((a-d)*b)
                      then Some (opened d a b) else None)"

lemma opening_correct:
  assumes A: "a < limit" and B: "b < limit" and H: "open_pool d a b = Some p"
  shows "fine p \<and> reserve_x p + d = a \<and> reserve_y p=b \<and>
    share_supply p * share_supply p \<le> reserve_x p * reserve_y p \<and>
    reserve_x p * reserve_y p < (share_supply p+1)*(share_supply p+1) \<and>
    circulating p+locked=share_supply p \<and> 0<circulating p"
proof -
  let ?s = "integer_root 64 ((a-d)*b)"
  have D: "d<a" and S: "locked<?s" and P: "p=opened d a b"
    using H by (auto simp: open_pool_def split: if_splits)
  have X: "a-d < limit" using A by arith
  have L: "(a-d)*b < limit*limit"
    using mult_strict_mono[OF X B] by simp
  have "limit*limit = (4::nat)^64" by simp
  with L have L': "(a-d)*b < 4^64" by simp
  have I: "?s*?s \<le> (a-d)*b" "(a-d)*b < (?s+1)*(?s+1)"
    using integer_root_correct[OF L'] by auto
  have Y: "0<b" using I(1) S by (cases b; auto)
  have U: "?s<limit"
  proof (rule ccontr)
    assume "\<not> ?s<limit"
    hence "limit \<le> ?s" by simp
    hence "limit*limit \<le> ?s*?s" by (intro mult_le_mono)
    with L I(1) show False by arith
  qed
  have X': "reserve_x p+d=a" "reserve_y p=b" "share_supply p=?s"
    using P D by (simp_all add: opened_def Let_def)
  have C: "circulating p+locked=share_supply p" "0<circulating p"
    using P S by (simp_all add: opened_def Let_def)
  have E: "need p=a" "actual_x p=a" "actual_y p=b"
    using P D by (simp_all add: opened_def Let_def need_def)
  have R: "0<reserve_x p" using D P by (simp add: opened_def Let_def)
  have F: "fine p" using A B U Y C E R X' by (simp add: fine_def)
  have SQ: "share_supply p*share_supply p\<le>reserve_x p*reserve_y p"
    "reserve_x p*reserve_y p<(share_supply p+1)*(share_supply p+1)"
    using I P by (simp_all add: opened_def Let_def)
  show ?thesis using F X' C SQ by simp
qed

end
