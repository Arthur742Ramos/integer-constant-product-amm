theory Integer_AMM_Contraction
 imports Integer_AMM
begin
section \<open>Contracting rounded rescalings\<close>

lemma rounded_rescale_error:
  fixes r n d :: nat
  assumes D: "0<d"
  shows "real r*real n/real d \<le> real (amm_ceil (r*n) d)"
    "real (amm_ceil (r*n) d) - real r*real n/real d < 1"
proof -
  let ?c = "amm_ceil (r*n) d"
  have A: "r*n\<le>?c*d" using amm_ceil_enough[OF D] .
  have B: "?c*d-r*n<d" using amm_ceiling_slack_bound[OF D, of "r*n"] .
  have C: "?c*d<r*n+d" using A B by arith
  have A': "real r*real n\<le>real ?c*real d" using A by (simp only: of_nat_mult[symmetric] of_nat_le_iff)
  have C': "real ?c*real d<real r*real n+real d" using C by (simp only: of_nat_mult[symmetric] of_nat_add[symmetric] of_nat_less_iff)
  have P: "0<real d" using D by simp
  show "real r*real n/real d\<le>real ?c" using A' P by (simp add: divide_le_eq)
  have "(real ?c-1)*real d < real r*real n"
    using C' by (simp add: algebra_simps)
  hence "real ?c-1 < real r*real n/real d" using P by (simp add: less_divide_eq)
  thus "real ?c-real r*real n/real d<1" by linarith
qed

definition contract_factor :: "(nat \<times> nat) \<Rightarrow> real" where
  "contract_factor p = real (fst p) / real (snd p)"

definition valid_factor :: "(nat \<times> nat) \<Rightarrow> bool" where
  "valid_factor p \<longleftrightarrow> 0<snd p \<and> fst p\<le>snd p"

fun rounded_chain :: "(nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat" where
  "rounded_chain [] r = r"
| "rounded_chain (p#ps) r = rounded_chain ps (amm_ceil (r*fst p) (snd p))"

lemma factor_range:
  assumes "valid_factor p"
  shows "0\<le>contract_factor p" "contract_factor p\<le>1"
  using assms by (auto simp: contract_factor_def valid_factor_def divide_le_eq)

lemma product_range_aux:
  assumes "list_all valid_factor xs"
  shows "0\<le>prod_list (map contract_factor xs) \<and> prod_list (map contract_factor xs)\<le>1"
  using assms
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons p ps)
  have V: "valid_factor p" "list_all valid_factor ps" using Cons.prems by simp_all
  have P: "0\<le>contract_factor p" "contract_factor p\<le>1"
    using factor_range[OF V(1)] by auto
  have Q: "0\<le>prod_list (map contract_factor ps)" "prod_list (map contract_factor ps)\<le>1"
    using Cons.IH[OF V(2)] by auto
  show ?case using mult_nonneg_nonneg[OF P(1) Q(1)] mult_le_one[OF P(2) Q]
    by simp
qed

lemma product_range:
  assumes "list_all valid_factor xs"
  shows "0\<le>prod_list (map contract_factor xs)"
    "prod_list (map contract_factor xs)\<le>1"
  using product_range_aux[OF assms] by auto
theorem rounded_chain_error:
  assumes "list_all valid_factor xs"
  shows "0\<le>real (rounded_chain xs r) - real r*prod_list (map contract_factor xs) \<and>
    (xs\<noteq>[] \<longrightarrow> real (rounded_chain xs r) - real r*prod_list (map contract_factor xs) < real (length xs))"
  using assms
proof (induction xs arbitrary: r)
  case Nil
  show ?case by simp
next
  case (Cons p ps)
  let ?c = "amm_ceil (r*fst p) (snd p)"
  let ?f = "contract_factor p"
  let ?g = "prod_list (map contract_factor ps)"
  let ?e = "real ?c-real r*?f"
  let ?d = "real (rounded_chain ps ?c)-real ?c*?g"
  have V: "valid_factor p" "list_all valid_factor ps" using Cons.prems by simp_all
  have P: "0<snd p" using V by (simp add: valid_factor_def)
  have A: "0\<le>?e" "?e<1"
    using rounded_rescale_error[OF P, of r "fst p"] by (simp_all add: contract_factor_def algebra_simps)
  have G: "0\<le>?g" "?g\<le>1" using product_range[OF V(2)] by auto
  have I: "0\<le>?d" "ps\<noteq>[] \<Longrightarrow> ?d<real (length ps)"
    using Cons.IH[OF V(2), of ?c] by auto
  have B: "0\<le>?d" "?d\<le>real (length ps)"
  proof -
    show "0\<le>?d" by (rule I(1))
    show "?d\<le>real (length ps)"
    proof (cases "ps=[]")
      case True then show ?thesis by simp
    next
      case False then show ?thesis using I(2)[OF False] by linarith
    qed
  qed
  have E: "0\<le>?e*?g" using A G by (intro mult_nonneg_nonneg)
  have "?e*?g\<le>?e*1" by (rule mult_left_mono[OF G(2) A(1)])
  hence E': "?e*?g\<le>?e" by simp
  have F: "?e*?g<1" by (rule le_less_trans[OF E' A(2)])
  have "real (rounded_chain (p#ps) r)-real r*prod_list (map contract_factor (p#ps)) = ?d + ?e*?g"
    by (simp add: algebra_simps)
  thus ?case using E F B by (simp; linarith)
qed

lemma remaining_as_ceiling:
  fixes r d n :: nat
  assumes D: "0<d" and N: "n\<le>d"
  shows "r-r*n div d = amm_ceil (r*(d-n)) d"
proof -
  let ?o = "r*n div d"
  let ?c = "amm_ceil (r*(d-n)) d"
  have "r*n\<le>r*d" using N by (rule mult_left_mono; simp)
  hence "?o\<le>r*d div d" by (rule div_le_mono)
  hence A: "?o\<le>r" using D by simp
  have R: "?o*d+r*n mod d=r*n" by simp
  have M: "r*n mod d<d" using D by simp
  have H: "r-?o+?o=r" using A by (simp only: of_nat_mult[symmetric] of_nat_le_iff)
  have E: "(r-?o)*d+?o*d=r*d"
    using arg_cong[OF H, of "\<lambda>v. v*d"] by (simp add: add_mult_distrib)
  have "d-n+n=d" using N by simp
  hence "r*(d-n+n)=r*d" by (rule arg_cong)
  hence F: "r*(d-n)+r*n=r*d" by (simp only: add_mult_distrib2)
  have B: "r*(d-n)\<le>(r-?o)*d" using E F R by arith
  have C: "(r-?o)*d<r*(d-n)+d" using E F R M by arith
  have L: "?c\<le>r-?o" using B by (rule amm_ceil_bound[OF D])
  have U: "r*(d-n)\<le>?c*d" by (rule amm_ceil_enough[OF D])
  show ?thesis
  proof (rule ccontr)
    assume "r-?o\<noteq>?c"
    hence "?c<r-?o" using L by arith
    hence "Suc ?c\<le>r-?o" by simp
    hence "(Suc ?c)*d\<le>(r-?o)*d" by (rule mult_right_mono; simp)
    thus False using C U by (simp; arith)
  qed
qed

corollary withdrawal_residual_scale:
  fixes r s n :: nat
  assumes "n<s"
  shows "r-r*n div s=amm_ceil (r*(s-n)) s"
  using assms by (intro remaining_as_ceiling; simp)

corollary swap_residual_scale:
  fixes x y n :: nat
  assumes "0<x"
  shows "y-amm_swap_out x y n=amm_ceil (y*x) (x+n)"
  using remaining_as_ceiling[of "x+n" n y] assms
  by (simp add: amm_swap_out_def)

fun redeem_factors :: "nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list" where
  "redeem_factors s []=[]"
| "redeem_factors s (n#ns)=(s-n,s)#redeem_factors (s-n) ns"

fun swap_factors :: "nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list" where
  "swap_factors x []=[]"
| "swap_factors x (n#ns)=(x,x+n)#swap_factors (x+n) ns"

lemma redeem_factors_valid:
  assumes "sum_list ns < s"
  shows "list_all valid_factor (redeem_factors s ns)"
  using assms by (induction ns arbitrary: s; auto simp: valid_factor_def; arith)

lemma swap_factors_valid:
  assumes "0<x"
  shows "list_all valid_factor (swap_factors x ns)"
  using assms by (induction ns arbitrary: x; auto simp: valid_factor_def)

lemma redeem_factor_product:
  assumes "sum_list ns < s"
  shows "prod_list (map contract_factor (redeem_factors s ns)) = real (s-sum_list ns)/real s"
  using assms
proof (induction ns arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons n ns)
  have L: "sum_list ns < s-n" "n<s" using Cons.prems by simp_all
  have E: "s-n-sum_list ns=s-(n+sum_list ns)" by arith
  show ?case using Cons.IH[OF L(1)] L E by (simp add: contract_factor_def field_simps)
qed

lemma swap_factor_product:
  assumes "0<x"
  shows "prod_list (map contract_factor (swap_factors x ns)) = real x/real (x+sum_list ns)"
  using assms
proof (induction ns arbitrary: x)
  case Nil then show ?case by simp
next
  case (Cons n ns)
  have P: "0<x+n" using Cons.prems by simp
  show ?case using Cons.IH[OF P] P Cons.prems
    by (simp add: contract_factor_def field_simps add.assoc)
qed

fun redeem_residual :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "redeem_residual r s []=r"
| "redeem_residual r s (n#ns)=redeem_residual (r-r*n div s) (s-n) ns"

fun swap_residual :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "swap_residual x y []=y"
| "swap_residual x y (n#ns)=swap_residual (x+n) (y-amm_swap_out x y n) ns"

lemma redeem_chain:
  assumes "sum_list ns<s"
  shows "redeem_residual r s ns=rounded_chain (redeem_factors s ns) r"
  using assms
proof (induction ns arbitrary: r s)
  case Nil then show ?case by simp
next
  case (Cons n ns)
  have L: "sum_list ns<s-n" "n<s" using Cons.prems by simp_all
  show ?case using Cons.IH[OF L(1)] withdrawal_residual_scale[OF L(2), of r] by simp
qed

lemma swap_chain:
  assumes "0<x"
  shows "swap_residual x y ns=rounded_chain (swap_factors x ns) y"
  using assms
proof (induction ns arbitrary: x y)
  case Nil then show ?case by simp
next
  case (Cons n ns)
  have P: "0<x+n" using Cons.prems by simp
  show ?case using Cons.IH[OF P] swap_residual_scale[OF Cons.prems, of y n] by simp
qed

lemma length_redeem_factors [simp]: "length (redeem_factors s ns)=length ns"
  by (induction ns arbitrary: s; simp)

lemma length_swap_factors [simp]: "length (swap_factors x ns)=length ns"
  by (induction ns arbitrary: x; simp)

theorem finite_split_redemption_error:
  assumes "sum_list ns<s" "ns\<noteq>[]"
  shows "0\<le>real (redeem_residual r s ns)-real r*real (s-sum_list ns)/real s"
    "real (redeem_residual r s ns)-real r*real (s-sum_list ns)/real s < real (length ns)"
  using rounded_chain_error[OF redeem_factors_valid[OF assms(1)], of r]
    redeem_factor_product[OF assms(1)] redeem_chain[OF assms(1), of r] assms(2)
  by (cases ns; simp_all add: algebra_simps)+

theorem finite_split_swap_error:
  assumes X: "0<x" "ns\<noteq>[]"
  shows "0\<le>real (swap_residual x y ns)-real y*real x/real (x+sum_list ns)"
    "real (swap_residual x y ns)-real y*real x/real (x+sum_list ns) < real (length ns)"
proof -
  have V: "list_all valid_factor (swap_factors x ns)" by (rule swap_factors_valid[OF X(1)])
  have C: "swap_residual x y ns=rounded_chain (swap_factors x ns) y" by (rule swap_chain[OF X(1)])
  have P: "prod_list (map contract_factor (swap_factors x ns))=real x/real (x+sum_list ns)"
    by (rule swap_factor_product[OF X(1)])
  show "0\<le>real (swap_residual x y ns)-real y*real x/real (x+sum_list ns)"
    "real (swap_residual x y ns)-real y*real x/real (x+sum_list ns) < real (length ns)"
    using rounded_chain_error[OF V, of y] C P X(2)
    by (cases ns; simp_all add: algebra_simps)+
qed
lemma rounded_gap:
  fixes r n d z k :: nat
  assumes D: "0<d" and A: "0\<le>real z-real r*real n/real d"
    and B: "real z-real r*real n/real d<real k"
  shows "amm_ceil (r*n) d\<le>z" "z-amm_ceil (r*n) d<k"
proof -
  let ?c = "amm_ceil (r*n) d"
  have P: "0<real d" using D by simp
  have "real r*real n/real d\<le>real z" using A by linarith
  hence "real r*real n\<le>real z*real d" using P by (simp add: divide_le_eq)
  hence "r*n\<le>z*d" by (simp only: of_nat_mult[symmetric] of_nat_le_iff)
  hence C: "?c\<le>z" by (rule amm_ceil_bound[OF D])
  show "?c\<le>z" by (rule C)
  have "real r*real n/real d\<le>real ?c" by (rule rounded_rescale_error(1)[OF D])
  hence "real z-real ?c<real k" using B by linarith
  thus "z-?c<k" using C by simp
qed

lemma redemption_residual_le: "redeem_residual r s ns\<le>r"
proof (induction ns arbitrary: r s)
  case Nil then show ?case by simp
next
  case (Cons n ns)
  have "redeem_residual (r-r*n div s) (s-n) ns\<le>r-r*n div s" by (rule Cons.IH)
  thus ?case by simp
qed

lemma swap_residual_le: "swap_residual x y ns\<le>y"
proof (induction ns arbitrary: x y)
  case Nil then show ?case by simp
next
  case (Cons n ns)
  have "swap_residual (x+n) (y-amm_swap_out x y n) ns\<le>y-amm_swap_out x y n" by (rule Cons.IH)
  thus ?case by simp
qed

theorem finite_split_redemption:
  fixes r s :: nat
  assumes N: "sum_list ns<s" "ns\<noteq>[]"
  defines "lump \<equiv> r*sum_list ns div s"
  defines "paid \<equiv> r-redeem_residual r s ns"
  shows "paid\<le>lump" "lump-paid<length ns"
proof -
  have S: "0<s" using N by arith
  have E: "r-lump=amm_ceil (r*(s-sum_list ns)) s"
    unfolding lump_def by (rule withdrawal_residual_scale[OF N(1)])
  have G: "amm_ceil (r*(s-sum_list ns)) s\<le>redeem_residual r s ns"
    "redeem_residual r s ns-amm_ceil (r*(s-sum_list ns)) s<length ns"
    using rounded_gap[OF S finite_split_redemption_error(1)[OF N] finite_split_redemption_error(2)[OF N]] by auto
  have "r*sum_list ns\<le>r*s" using N by (intro mult_left_mono; simp)
  hence "r*sum_list ns div s\<le>r*s div s" by (rule div_le_mono)
  hence L: "lump\<le>r" unfolding lump_def using S by simp
  have R: "redeem_residual r s ns\<le>r" by (rule redemption_residual_le)
  show "paid\<le>lump" "lump-paid<length ns"
    using E G L R unfolding paid_def by arith+
qed

theorem finite_split_swap:
  fixes x y :: nat
  assumes X: "0<x" "ns\<noteq>[]"
  defines "lump \<equiv> amm_swap_out x y (sum_list ns)"
  defines "paid \<equiv> y-swap_residual x y ns"
  shows "paid\<le>lump" "lump-paid<length ns"
proof -
  have P: "0<x+sum_list ns" using X by simp
  have E: "y-lump=amm_ceil (y*x) (x+sum_list ns)"
    unfolding lump_def by (rule swap_residual_scale[OF X(1)])
  have G: "amm_ceil (y*x) (x+sum_list ns)\<le>swap_residual x y ns"
    "swap_residual x y ns-amm_ceil (y*x) (x+sum_list ns)<length ns"
    using rounded_gap[OF P finite_split_swap_error(1)[OF X] finite_split_swap_error(2)[OF X]] by auto
  have L: "lump\<le>y"
  proof (cases "y=0")
    case True then show ?thesis by (simp add: lump_def amm_swap_out_def)
  next
    case False then have "0<y" by simp
    thus ?thesis unfolding lump_def using amm_swap_out_strict[OF X(1)] by (meson less_imp_le)
  qed
  have R: "swap_residual x y ns\<le>y" by (rule swap_residual_le)
  show "paid\<le>lump" "lump-paid<length ns" using E G L R unfolding paid_def by arith+
qed

lemma sum_nonzero [simp]:
  "sum_list (filter (\<lambda>n::nat. 0<n) ns)=sum_list ns"
  by (induction ns; simp)

lemma redeem_nonzero:
  "redeem_residual r s (filter (\<lambda>n. 0<n) ns)=redeem_residual r s ns"
  by (induction ns arbitrary: r s; auto)

lemma swap_nonzero:
  "swap_residual x y (filter (\<lambda>n. 0<n) ns)=swap_residual x y ns"
  by (induction ns arbitrary: x y; auto simp: amm_swap_out_def)

corollary finite_split_redemption_nonzero:
  assumes N: "sum_list ns<s" "filter (\<lambda>n. 0<n) ns\<noteq>[]"
  shows "r-redeem_residual r s ns\<le>r*sum_list ns div s"
    "r*sum_list ns div s-(r-redeem_residual r s ns)<length (filter (\<lambda>n. 0<n) ns)"
proof -
  let ?ms = "filter (\<lambda>n. 0<n) ns"
  have "sum_list ?ms<s" using N by simp
  from finite_split_redemption[OF this N(2), of r]
  show "r-redeem_residual r s ns\<le>r*sum_list ns div s"
    "r*sum_list ns div s-(r-redeem_residual r s ns)<length ?ms"
    by (simp_all add: redeem_nonzero)
qed

corollary finite_split_swap_nonzero:
  assumes X: "0<x" "filter (\<lambda>n. 0<n) ns\<noteq>[]"
  shows "y-swap_residual x y ns\<le>amm_swap_out x y (sum_list ns)"
    "amm_swap_out x y (sum_list ns)-(y-swap_residual x y ns)<length (filter (\<lambda>n. 0<n) ns)"
  using finite_split_swap[OF X, of y] by (simp_all add: swap_nonzero)

fun mint_cost :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "mint_cost r s []=0"
| "mint_cost r s (n#ns)=
    (let c = amm_ceil (r*n) s in c+mint_cost (r+c) (s+n) ns)"

theorem finite_split_mint:
  assumes "0<s"
  shows "amm_ceil (r*sum_list ns) s\<le>mint_cost r s ns"
  using assms
proof (induction ns arbitrary: r s)
  case Nil
  then show ?case by (simp add: amm_ceil_def)
next
  case (Cons n ns)
  let ?c = "amm_ceil (r*n) s"
  have S: "0<s+n" using Cons.prems by simp
  have IH: "amm_ceil ((r+?c)*sum_list ns) (s+n)\<le>mint_cost (r+?c) (s+n) ns"
    by (rule Cons.IH[OF S])
  have Q: "amm_ceil (r*(n+sum_list ns)) s\<le>?c+amm_ceil ((r+?c)*sum_list ns) (s+n)"
    by (rule two_mint_fragmentation[OF Cons.prems])
  show ?case using IH Q by (simp add: Let_def; arith)
qed

end