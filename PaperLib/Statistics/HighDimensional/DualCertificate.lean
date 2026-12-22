module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Small-Support Exact Interpolation and Candès–Tao Dual Certificates under RIP

This module develops small-support exact interpolation and the alternating Neumann-series dual
certificate construction for matrices satisfying the Restricted Isometry Property
(`Matrix.IsRestrictedIsometry`) over arbitrary finite index types, under standard Lean axioms:

1. `Matrix.IsRestrictedIsometry.exists_exact_on_support`: whenever $A \in \mathbb{R}^{m \times n}$
   satisfies RIP of order $s$ with $\delta < 1$, $|S| \le s$, and $b \in \mathbb{R}^n$ vanishes
   outside $S$, Neumann-series inversion of the restricted Gram operator produces
   $u = A z \in \mathbb{R}^m$ with $(A^\top u)_S = b_S$, $\|u\|_2 \le (1-\delta)^{-1/2}\|b\|_2$,
   and $\|(A^\top u)_J\|_2 \le \frac{\delta}{1-\delta}\|b\|_2$ for disjoint $J$ with
   $|S \cup J| \le s$.
2. `Matrix.IsRestrictedIsometry.exists_dualCertificate` and
   `Matrix.IsRestrictedIsometry.exists_dualCertificate_card`: under RIP of order $3k$ with
   $k \ge 1$ and $\delta < 1/2$ (plus $|T| \le k$ and $\mathrm{supp}(c) \subseteq T$), an
   inductive top-magnitude residual cancellation series constructs $u$ satisfying
   $(A^\top u)_T = c_T$, $|(A^\top u)_i| \le \frac{\delta}{(1-2\delta)\sqrt{k}}\|c\|_2$ for
   $i \notin T$, and $\|u\|_2 \le \frac{\sqrt{1-\delta}}{1-2\delta}\|c\|_2$ (specializing to
   $\|u\|_2 \le 3\|c\|_2$ when $k = |T| \ge 1$ and $\delta \le 1/3$).

## References

* Kiril Bangachev, Guy Bresler, Jonathan Kogan, Yury Polyanskiy, *Is Dimensionality a Barrier
  for Retrieval Models?*, arXiv:2605.23556 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open PaperLib.Matrix

open Filter Finset
open scoped Topology

section ExactInterpolation

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma dotProduct_mulVec_transpose (A : Matrix m n ℝ) (u : n → ℝ) (y : m → ℝ) :
    dotProduct (A *ᵥ u) y = dotProduct u (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, mulVec_transpose]

private lemma dotProduct_eq_dotProduct_vecRestrict [DecidableEq n] (S : Finset n)
    {z : n → ℝ} (hz : ∀ i ∉ S, z i = 0) (w : n → ℝ) :
    dotProduct z w = dotProduct z (vecRestrict S w) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi, hz]

omit [Fintype m] in
private lemma abs_entry_le_vecL2Norm (v : n → ℝ) (i : n) : |v i| ≤ vecL2Norm v := by
  rw [vecL2Norm_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j ↦ v j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private noncomputable def restrictedGramPerturbCLM [DecidableEq n] (A : Matrix m n ℝ)
    {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry s δ) (S : Finset n) (hS : S.card ≤ s) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2
        (vecRestrict S v.ofLp - vecRestrict S (Aᵀ *ᵥ (A *ᵥ vecRestrict S v.ofLp)))
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective
        simp only [WithLp.ofLp_add, vecRestrict_add, mulVec_add]
        ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
      map_smul' := fun c v ↦ by
        apply WithLp.ofLp_injective
        simp only [WithLp.ofLp_smul, RingHom.id_apply, vecRestrict_smul, mulVec_smul]
        ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring }
    δ fun v ↦ by
      change ‖WithLp.toLp 2
        (vecRestrict S v.ofLp - vecRestrict S (Aᵀ *ᵥ (A *ᵥ vecRestrict S v.ofLp)))‖ ≤ δ * ‖v‖
      rw [← vecL2Norm_eq_norm_toLp, ← vecL2Norm_eq_norm_toLp, vecL2Norm_sub_comm]
      exact (hA.vecL2Norm_vecRestrict_gram_sub_le hS fun j hj ↦ by simp [hj]).trans
        (mul_le_mul_of_nonneg_left (vecL2Norm_vecRestrict_le S v.ofLp) hA.delta_nonneg)

private lemma restrictedGramPerturbCLM_apply [DecidableEq n] (A : Matrix m n ℝ)
    {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry s δ) (S : Finset n) (hS : S.card ≤ s)
    (v : EuclideanSpace ℝ n) :
    (restrictedGramPerturbCLM A hA S hS v).ofLp =
      vecRestrict S v.ofLp - vecRestrict S (Aᵀ *ᵥ (A *ᵥ vecRestrict S v.ofLp)) := rfl

private lemma restrictedGramPerturbCLM_norm_le [DecidableEq n] (A : Matrix m n ℝ)
    {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry s δ) (S : Finset n) (hS : S.card ≤ s)
    (v : EuclideanSpace ℝ n) :
    ‖restrictedGramPerturbCLM A hA S hS v‖ ≤ δ * ‖v‖ :=
  ((restrictedGramPerturbCLM A hA S hS).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hA.delta_nonneg _)
      (norm_nonneg v))

private lemma exists_restrictedGram_solution [DecidableEq n] {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry s δ) (hδ : δ < 1) {S : Finset n} (hS : S.card ≤ s)
    {b : n → ℝ} (hb : ∀ i ∉ S, b i = 0) :
    ∃ z : n → ℝ,
      (∀ i ∉ S, z i = 0) ∧
      vecRestrict S (Aᵀ *ᵥ (A *ᵥ z)) = b ∧
      vecL2Norm z ≤ vecL2Norm b / (1 - δ) := by
  let T := restrictedGramPerturbCLM A hA S hS
  let b₀ : EuclideanSpace ℝ n := WithLp.toLp 2 b
  have hnorm_iter : ∀ r : ℕ, ‖(T^[r]) b₀‖ ≤ δ ^ r * ‖b₀‖ := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        calc ‖T ((T^[r]) b₀)‖
          _ ≤ δ * ‖(T^[r]) b₀‖ := restrictedGramPerturbCLM_norm_le A hA S hS _
          _ ≤ δ * (δ ^ r * ‖b₀‖) := mul_le_mul_of_nonneg_left ih hA.delta_nonneg
          _ = δ * δ ^ r * ‖b₀‖ := by ring
  have hsumm : Summable fun r : ℕ ↦ (T^[r]) b₀ :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hA.delta_nonneg hδ).mul_right ‖b₀‖)
      hnorm_iter
  let z₀ : EuclideanSpace ℝ n := ∑' r : ℕ, (T^[r]) b₀
  have hsupp_iter : ∀ (r : ℕ) {i : n}, i ∉ S → ((T^[r]) b₀).ofLp i = 0 := by
    intro r; induction r with
    | zero => exact fun hi ↦ hb _ hi
    | succ r _ =>
        intro i hi
        rw [Function.iterate_succ_apply']
        simpa [hi] using congrFun (restrictedGramPerturbCLM_apply A hA S hS ((T^[r]) b₀)) i
  have hz_supp : ∀ i ∉ S, z₀.ofLp i = 0 := by
    intro i hi
    have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).map_tsum hsumm
    change (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ) z₀ = 0
    rw [hproj]
    have hzero : ∀ r : ℕ, (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ)
        ((T^[r]) b₀) = 0 := fun r ↦ hsupp_iter r hi
    simp [hzero]
  have hT_eq : T z₀ = ∑' r : ℕ, (T^[r + 1]) b₀ := by
    rw [T.map_tsum hsumm]
    exact tsum_congr fun r ↦ (Function.iterate_succ_apply' T r b₀).symm
  have htsum_split : z₀ = b₀ + ∑' r : ℕ, (T^[r + 1]) b₀ := by
    simpa only [Function.iterate_zero, id_eq] using hsumm.tsum_eq_zero_add
  have hfix : z₀ - T z₀ = b₀ := by
    rw [hT_eq]; nth_rw 1 [htsum_split]; exact add_sub_cancel_right _ _
  have hgram : vecRestrict S (Aᵀ *ᵥ (A *ᵥ z₀.ofLp)) = b := by
    have h1 := congrArg WithLp.ofLp hfix
    rw [WithLp.ofLp_sub, restrictedGramPerturbCLM_apply,
      vecRestrict_eq_self_of_support_subset hz_supp] at h1
    simpa [sub_sub_cancel] using h1
  refine ⟨z₀.ofLp, hz_supp, hgram, ?_⟩
  rw [vecL2Norm_eq_norm_toLp, vecL2Norm_eq_norm_toLp, div_eq_inv_mul]
  exact tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hA.delta_nonneg hδ).mul_right ‖b₀‖)
    hnorm_iter

/-- **Exact interpolation on small supports under RIP**: if $A \in \mathbb{R}^{m \times n}$
satisfies `Matrix.IsRestrictedIsometry s δ` with $\delta < 1$, $|S| \le s$, and
$b \in \mathbb{R}^n$ vanishes outside $S$, then there exists $u \in \mathbb{R}^m$ such that
$(A^\top u)_i = b_i$ for all $i \in S$, $\|u\|_2 \le (1 - \delta)^{-1/2}\|b\|_2$, and for every
disjoint $J \subseteq n$ with $|S \cup J| \le s$, $\|(A^\top u)_J\|_2 \le
\frac{\delta}{1 - \delta}\|b\|_2$. -/
theorem IsRestrictedIsometry.exists_exact_on_support [DecidableEq n]
    {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry s δ)
    (hδ : δ < 1) {S : Finset n} (hS : S.card ≤ s) {b : n → ℝ}
    (hb : ∀ i ∉ S, b i = 0) :
    ∃ u : m → ℝ,
      (∀ i ∈ S, (Aᵀ *ᵥ u) i = b i) ∧
      vecL2Norm u ≤ (1 / Real.sqrt (1 - δ)) * vecL2Norm b ∧
      ∀ J : Finset n, Disjoint S J → (S ∪ J).card ≤ s →
        vecL2Norm (vecRestrict J (Aᵀ *ᵥ u)) ≤ (δ / (1 - δ)) * vecL2Norm b := by
  obtain ⟨z, hz_supp, hgram, hz_norm⟩ := exists_restrictedGram_solution hA hδ hS hb
  refine ⟨A *ᵥ z, fun i hi ↦ ?_, ?_, fun J hdisj hSJ ↦ ?_⟩
  · simpa [vecRestrict_apply, hi] using congrFun hgram i
  · have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ
    have hu_sq : vecL2NormSq (A *ᵥ z) = dotProduct z b := by
      rw [vecL2NormSq_eq_dotProduct, dotProduct_mulVec_transpose,
        dotProduct_eq_dotProduct_vecRestrict S hz_supp, hgram]
    have hsq_le : (vecL2Norm (A *ᵥ z)) ^ 2 ≤ ((1 / Real.sqrt (1 - δ)) * vecL2Norm b) ^ 2 := by
      calc (vecL2Norm (A *ᵥ z)) ^ 2
        _ = dotProduct z b := (sq_vecL2Norm _).trans hu_sq
        _ ≤ |dotProduct z b| := le_abs_self _
        _ ≤ vecL2Norm z * vecL2Norm b := abs_dotProduct_le_vecL2Norm_mul z b
        _ ≤ (vecL2Norm b / (1 - δ)) * vecL2Norm b :=
            mul_le_mul_of_nonneg_right hz_norm (vecL2Norm_nonneg b)
        _ = ((1 / Real.sqrt (1 - δ)) * vecL2Norm b) ^ 2 := by
            rw [mul_pow, div_pow, one_pow, Real.sq_sqrt h1mδ.le]; ring
    exact (sq_le_sq₀ (vecL2Norm_nonneg _)
      (mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (vecL2Norm_nonneg _))).mp hsq_le
  · set v : n → ℝ := vecRestrict J (Aᵀ *ᵥ (A *ᵥ z))
    have hv_supp : ∀ j ∉ J, v j = 0 := fun j hj ↦ by simp [v, hj]
    have hv_sq : vecL2NormSq v = dotProduct (A *ᵥ v) (A *ᵥ z) := by
      calc vecL2NormSq v
        _ = dotProduct v (vecRestrict J (Aᵀ *ᵥ (A *ᵥ z))) := vecL2NormSq_eq_dotProduct v
        _ = dotProduct v (Aᵀ *ᵥ (A *ᵥ z)) :=
            (dotProduct_eq_dotProduct_vecRestrict J hv_supp _).symm
        _ = dotProduct (A *ᵥ v) (A *ᵥ z) := (dotProduct_mulVec_transpose A v _).symm
    have hcross : |dotProduct (A *ᵥ v) (A *ᵥ z)| ≤ δ * vecL2Norm v * vecL2Norm z :=
      hA.abs_dotProduct_mulVec_le_of_disjoint hdisj.symm (by rwa [Finset.union_comm])
        hv_supp hz_supp
    have hv_le_z : vecL2Norm v ≤ δ * vecL2Norm z := by
      rcases eq_or_lt_of_le (vecL2Norm_nonneg v) with hv0 | hv_pos
      · rw [← hv0]; exact mul_nonneg hA.delta_nonneg (vecL2Norm_nonneg z)
      · have hsq_le : (vecL2Norm v) ^ 2 ≤ (δ * vecL2Norm z) * vecL2Norm v := by
          calc (vecL2Norm v) ^ 2
            _ = dotProduct (A *ᵥ v) (A *ᵥ z) := (sq_vecL2Norm v).trans hv_sq
            _ ≤ |dotProduct (A *ᵥ v) (A *ᵥ z)| := le_abs_self _
            _ ≤ (δ * vecL2Norm z) * vecL2Norm v := by linarith
        nlinarith
    calc vecL2Norm v
      _ ≤ δ * vecL2Norm z := hv_le_z
      _ ≤ δ * (vecL2Norm b / (1 - δ)) := mul_le_mul_of_nonneg_left hz_norm hA.delta_nonneg
      _ = (δ / (1 - δ)) * vecL2Norm b := by ring

end ExactInterpolation

section DualCertificate

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] [Fintype n] in
private lemma exists_top_subset_of_finset [DecidableEq n] (s : ℕ) (h : n → ℝ)
    (R : Finset n) :
    ∃ B : Finset n, B ⊆ R ∧ B.card = min s R.card ∧
      ∀ i ∈ B, ∀ j ∈ R \ B, |h j| ≤ |h i| := by
  obtain ⟨S, hS⟩ := exists_isTopMagnitudeSupport s (fun i : R ↦ h i.val)
  obtain ⟨hScard, hSmax⟩ := isTopMagnitudeSupport_iff.mp hS
  refine ⟨S.map (Function.Embedding.subtype _), fun x hx ↦ ?_, ?_, fun i hi j hj ↦ ?_⟩
  · rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.property
  · rw [Finset.card_map, hScard, Fintype.card_coe]
  · rcases Finset.mem_map.mp hi with ⟨a, haS, rfl⟩
    rcases Finset.mem_sdiff.mp hj with ⟨hjR, hjB⟩
    exact hSmax a haS ⟨j, hjR⟩ fun hm ↦ hjB (Finset.mem_map.mpr ⟨⟨j, hjR⟩, hm, rfl⟩)

private structure DualStepState (m n : Type*) where
  T_curr : Finset n
  b_curr : n → ℝ
  w_curr : m → ℝ

private structure DualStepInv [DecidableEq n] (A : Matrix m n ℝ)
    (k : ℕ) (δ : ℝ) (T : Finset n) (st : DualStepState m n) : Prop where
  card_le : st.T_curr.card ≤ k
  b_supp : ∀ i ∉ st.T_curr, st.b_curr i = 0
  exact : ∀ i ∈ T ∪ st.T_curr, (Aᵀ *ᵥ st.w_curr) i = st.b_curr i
  w_norm : vecL2Norm st.w_curr ≤ (1 / Real.sqrt (1 - δ)) * vecL2Norm st.b_curr
  leak : ∀ J : Finset n, Disjoint (T ∪ st.T_curr) J → ((T ∪ st.T_curr) ∪ J).card ≤ 3 * k →
    vecL2Norm (vecRestrict J (Aᵀ *ᵥ st.w_curr)) ≤ (δ / (1 - δ)) * vecL2Norm st.b_curr

private structure DualStepRel [DecidableEq n] (A : Matrix m n ℝ)
    (k : ℕ) (δ : ℝ) (T : Finset n) (prev next : DualStepState m n) : Prop where
  sub_compl : next.T_curr ⊆ (T ∪ prev.T_curr)ᶜ
  card_eq : next.T_curr.card = min k ((T ∪ prev.T_curr)ᶜ).card
  top_max : ∀ i ∈ next.T_curr, ∀ j ∈ (T ∪ prev.T_curr)ᶜ \ next.T_curr,
    |(Aᵀ *ᵥ prev.w_curr) j| ≤ |(Aᵀ *ᵥ prev.w_curr) i|
  b_eq : next.b_curr = vecRestrict next.T_curr (Aᵀ *ᵥ prev.w_curr)
  b_decay : vecL2Norm next.b_curr ≤ (δ / (1 - δ)) * vecL2Norm prev.b_curr

private lemma dualStep_succ [DecidableEq n] {A : Matrix m n ℝ} {k : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry (3 * k) δ) (hδ : δ < 1)
    {T : Finset n} (hT : T.card ≤ k)
    (st : DualStepState m n) (hst : DualStepInv A k δ T st) :
    ∃ next : DualStepState m n,
      DualStepInv A k δ T next ∧ DualStepRel A k δ T st next := by
  classical
  set R := (T ∪ st.T_curr)ᶜ
  obtain ⟨T_next, hT_sub, hT_card, hT_max⟩ := exists_top_subset_of_finset k (Aᵀ *ᵥ st.w_curr) R
  have hT_next_le : T_next.card ≤ k := hT_card.le.trans (min_le_left _ _)
  have hdisj : Disjoint (T ∪ st.T_curr) T_next :=
    Finset.disjoint_right.mpr fun j hj ↦ Finset.mem_compl.mp (hT_sub hj)
  have hunion_le : ((T ∪ st.T_curr) ∪ T_next).card ≤ 3 * k := by
    rw [Finset.card_union_of_disjoint hdisj]
    have := Finset.card_union_le T st.T_curr; have := hst.card_le; omega
  set b_next : n → ℝ := vecRestrict T_next (Aᵀ *ᵥ st.w_curr)
  have hb_next_supp : ∀ i ∉ T_next, b_next i = 0 := fun i hi ↦ by simp [b_next, hi]
  have hb_next_S_supp : ∀ i ∉ T ∪ T_next, b_next i = 0 :=
    fun i hi ↦ hb_next_supp i fun hi' ↦ hi (Finset.mem_union_right T hi')
  have hS_next_le : (T ∪ T_next).card ≤ 3 * k := by
    have := Finset.card_union_le T T_next; omega
  obtain ⟨w_next, hw_exact, hw_norm, hw_leak⟩ :=
    hA.exists_exact_on_support hδ hS_next_le hb_next_S_supp
  exact ⟨⟨T_next, b_next, w_next⟩,
    ⟨hT_next_le, hb_next_supp, hw_exact, hw_norm, hw_leak⟩,
    ⟨hT_sub, hT_card, hT_max, rfl, hst.leak T_next hdisj hunion_le⟩⟩

omit [Fintype m] in
private lemma outside_top_subset_entry_le [DecidableEq n] {k : ℕ} (hk : 1 ≤ k)
    {R B : Finset n} (hB_sub : B ⊆ R) (hB_card : B.card = min k R.card)
    {v : n → ℝ} (hB_max : ∀ i ∈ B, ∀ j ∈ R \ B, |v j| ≤ |v i|)
    {j : n} (hjR : j ∈ R) (hjB : j ∉ B) :
    |v j| ≤ vecL2Norm (vecRestrict B v) / Real.sqrt k := by
  have hlt : B.card < R.card := Finset.card_lt_card ⟨hB_sub, fun hsub ↦ hjB (hsub hjR)⟩
  have hBk : B.card = k := by rw [hB_card, min_eq_left]; omega
  have hsq : |v j| ^ 2 * (k : ℝ) ≤ vecL2NormSq (vecRestrict B v) := by
    rw [vecL2NormSq_vecRestrict, sq_abs]
    calc v j ^ 2 * (k : ℝ)
      _ = ∑ _i ∈ B, v j ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hBk, mul_comm]
      _ ≤ ∑ i ∈ B, v i ^ 2 := Finset.sum_le_sum fun i hi ↦ by
          rw [← sq_abs (v j), ← sq_abs (v i)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (hB_max i hi j (Finset.mem_sdiff.mpr ⟨hjR, hjB⟩)) 2
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)), ← Real.sqrt_sq (abs_nonneg (v j)),
    ← Real.sqrt_mul (sq_nonneg _), vecL2Norm_def]
  exact Real.sqrt_le_sqrt hsq

omit [Fintype m] in
private lemma alternating_partial_sum_bound (T_seq : ℕ → Finset n)
    (b_seq : ℕ → n → ℝ) (a : ℕ → ℝ) (err : ℕ → ℝ) (i : n)
    (herr_nonneg : ∀ r, 0 ≤ err r)
    (hT_disj : ∀ r, i ∈ T_seq (r + 1) → i ∉ T_seq r)
    (h_pair : ∀ r, i ∈ T_seq (r + 1) → a (r + 1) = a r)
    (h_in : ∀ r, i ∈ T_seq (r + 1) → |a r| ≤ vecL2Norm (b_seq (r + 1)))
    (h_out : ∀ r, i ∉ T_seq r → i ∉ T_seq (r + 1) → |a r| ≤ err r)
    (hi0 : i ∉ T_seq 0) :
    ∀ M : ℕ,
      ((M = 0 ∨ i ∉ T_seq M) →
        |∑ r ∈ Finset.range M, (-1 : ℝ) ^ r * a r| ≤ ∑ r ∈ Finset.range M, err r) ∧
      |∑ r ∈ Finset.range M, (-1 : ℝ) ^ r * a r| ≤
        (∑ r ∈ Finset.range M, err r) + (if M = 0 then 0 else vecL2Norm (b_seq M)) := by
  have habs_alt : ∀ r : ℕ, |(-1 : ℝ) ^ r * a r| = |a r| := fun r ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
      cases M with
      | zero => exact ⟨fun _ ↦ by simp, by simp⟩
      | succ r =>
          have hstep : (r + 1 = 0 ∨ i ∉ T_seq (r + 1)) →
              |∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * a j| ≤
                ∑ j ∈ Finset.range (r + 1), err j := by
            rintro (hzero | hnot)
            · exact absurd hzero (Nat.succ_ne_zero r)
            cases r with
            | zero => simpa using h_out 0 hi0 hnot
            | succ s =>
                by_cases his : i ∈ T_seq (s + 1)
                · have hcancel : (-1 : ℝ) ^ s * a s + (-1 : ℝ) ^ (s + 1) * a (s + 1) = 0 := by
                    rw [h_pair s his, pow_succ]; ring
                  have hsum_eq : ∑ j ∈ Finset.range (s + 2), (-1 : ℝ) ^ j * a j =
                      ∑ j ∈ Finset.range s, (-1 : ℝ) ^ j * a j := by
                    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, hcancel,
                      add_zero]
                  have hs_cond : s = 0 ∨ i ∉ T_seq s := match s with
                    | 0 => Or.inl rfl
                    | s' + 1 => Or.inr (hT_disj (s' + 1) his)
                  have hprev := (ih s (by omega)).1 hs_cond
                  rw [hsum_eq, Finset.sum_range_succ, Finset.sum_range_succ]
                  linarith [herr_nonneg s, herr_nonneg (s + 1)]
                · have hprev := (ih (s + 1) (by omega)).1 (Or.inr his)
                  have har := h_out (s + 1) his hnot
                  rw [Finset.sum_range_succ (n := s + 1), Finset.sum_range_succ (n := s + 1)]
                  exact (abs_add_le _ _).trans (by rw [habs_alt]; exact add_le_add hprev har)
          refine ⟨hstep, ?_⟩
          by_cases hmem : i ∈ T_seq (r + 1)
          · have hr_cond : r = 0 ∨ i ∉ T_seq r := match r with
              | 0 => Or.inl rfl
              | s + 1 => Or.inr (hT_disj (s + 1) hmem)
            have hprev := (ih r (by omega)).1 hr_cond
            have har := h_in r hmem
            rw [Finset.sum_range_succ (n := r), Finset.sum_range_succ (n := r)]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            calc |∑ j ∈ Finset.range r, (-1 : ℝ) ^ j * a j + (-1 : ℝ) ^ r * a r|
              _ ≤ |∑ j ∈ Finset.range r, (-1 : ℝ) ^ j * a j| + |a r| := by
                  rw [← habs_alt r]; exact abs_add_le _ _
              _ ≤ (∑ j ∈ Finset.range r, err j) + err r + vecL2Norm (b_seq (r + 1)) := by
                  linarith [herr_nonneg r]
          · simp only [Nat.succ_ne_zero, ↓reduceIte]
            linarith [hstep (Or.inr hmem), vecL2Norm_nonneg (b_seq (r + 1))]

/-- **Candès–Tao (2005) Lemma 2.2 dual certificate**: if $A \in \mathbb{R}^{m \times n}$ satisfies
`Matrix.IsRestrictedIsometry (3 * k) δ` with $k \ge 1$ and $\delta < 1 / 2$, $|T| \le k$, and
$c \in \mathbb{R}^n$ vanishes outside $T$, then there exists $u \in \mathbb{R}^m$ such that
$(A^\top u)_i = c_i$ for all $i \in T$, $|(A^\top u)_i| \le \frac{\delta}{(1 - 2\delta)\sqrt{k}}
\|c\|_2$ for all $i \notin T$, and $\|u\|_2 \le \frac{\sqrt{1 - \delta}}{1 - 2\delta}\|c\|_2$. -/
theorem IsRestrictedIsometry.exists_dualCertificate
    {A : Matrix m n ℝ} {k : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry (3 * k) δ)
    (hk : 1 ≤ k) (hδ : δ < 1 / 2) {T : Finset n} (hT : T.card ≤ k) {c : n → ℝ}
    (hc : ∀ i ∉ T, c i = 0) :
    ∃ u : m → ℝ,
      (∀ i ∈ T, (Aᵀ *ᵥ u) i = c i) ∧
      (∀ i ∉ T, |(Aᵀ *ᵥ u) i| ≤ (δ / ((1 - 2 * δ) * Real.sqrt k)) * vecL2Norm c) ∧
      vecL2Norm u ≤ (Real.sqrt (1 - δ) / (1 - 2 * δ)) * vecL2Norm c := by
  classical
  have hδ1 : δ < 1 := by linarith
  obtain ⟨w₀, hw₀_exact, hw₀_norm, hw₀_leak⟩ := hA.exists_exact_on_support hδ1 (by omega) hc
  let st₀ : DualStepState m n := ⟨T, c, w₀⟩
  have inv₀ : DualStepInv A k δ T st₀ := by
    refine ⟨hT, hc, ?_, hw₀_norm, ?_⟩
    · intro i hi; rw [union_self] at hi; exact hw₀_exact i hi
    · intro J hd hc'; rw [union_self] at hd hc'; exact hw₀_leak J hd hc'
  let stepPair (p : { st : DualStepState m n // DualStepInv A k δ T st }) :
      { nxt : { st : DualStepState m n // DualStepInv A k δ T st } //
        DualStepRel A k δ T p.val nxt.val } :=
    let h := dualStep_succ hA hδ1 hT p.val p.property
    ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩, (Classical.choose_spec h).2⟩
  let seq : ℕ → { st : DualStepState m n // DualStepInv A k δ T st } :=
    Nat.rec ⟨st₀, inv₀⟩ fun (_ : ℕ) prev ↦ (stepPair prev).val
  let hinv : ∀ r, DualStepInv A k δ T (seq r).val := fun r ↦ (seq r).property
  let hrel : ∀ r, DualStepRel A k δ T (seq r).val (seq (r + 1)).val :=
    fun r ↦ (stepPair (seq r)).property
  let T_seq : ℕ → Finset n := fun r ↦ (seq r).val.T_curr
  let b_seq : ℕ → n → ℝ := fun r ↦ (seq r).val.b_curr
  let w_seq : ℕ → m → ℝ := fun r ↦ (seq r).val.w_curr
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1m2δ : 0 < 1 - 2 * δ := by linarith
  let q : ℝ := δ / (1 - δ)
  have hq0 : 0 ≤ q := div_nonneg hA.delta_nonneg h1mδ.le
  have hq1 : q < 1 := (div_lt_one h1mδ).mpr (by linarith)
  have hb_bound : ∀ r : ℕ, vecL2Norm (b_seq r) ≤ q ^ r * vecL2Norm c := by
    intro r; induction r with
    | zero => change vecL2Norm c ≤ 1 * vecL2Norm c; rw [one_mul]
    | succ r ih =>
        rw [pow_succ']
        exact ((hrel r).b_decay.trans (mul_le_mul_of_nonneg_left ih hq0)).trans_eq (by ring)
  let W : ℕ → EuclideanSpace ℝ m := fun r ↦ (-1 : ℝ) ^ r • WithLp.toLp 2 (w_seq r)
  let Cw : ℝ := (1 / Real.sqrt (1 - δ)) * vecL2Norm c
  have hW_norm : ∀ r : ℕ, ‖W r‖ ≤ Cw * q ^ r := fun r ↦ by
    calc ‖W r‖
      _ = |(-1 : ℝ) ^ r| * ‖(WithLp.toLp 2 (w_seq r) : EuclideanSpace ℝ m)‖ := norm_smul _ _
      _ = vecL2Norm (w_seq r) := by
          rw [abs_pow, abs_neg, abs_one, one_pow, one_mul, ← vecL2Norm_eq_norm_toLp]
      _ ≤ (1 / Real.sqrt (1 - δ)) * vecL2Norm (b_seq r) := (hinv r).w_norm
      _ ≤ (1 / Real.sqrt (1 - δ)) * (q ^ r * vecL2Norm c) :=
          mul_le_mul_of_nonneg_left (hb_bound r) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
      _ = Cw * q ^ r := by dsimp only [Cw]; ring
  have hgeomW : HasSum (fun r : ℕ ↦ Cw * q ^ r) (Cw * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left Cw
  have hsummW : Summable W := Summable.of_norm_bounded hgeomW.summable hW_norm
  let U : EuclideanSpace ℝ m := ∑' r : ℕ, W r
  let u : m → ℝ := U.ofLp
  have hq_sub : 1 - q = (1 - 2 * δ) / (1 - δ) := by
    dsimp only [q]; field_simp [h1mδ.ne']; ring
  have hsq_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1mδ
  have hu_norm : vecL2Norm u ≤ (Real.sqrt (1 - δ) / (1 - 2 * δ)) * vecL2Norm c := by
    have hconst : Cw * (1 - q)⁻¹ = (Real.sqrt (1 - δ) / (1 - 2 * δ)) * vecL2Norm c := by
      have hsq : 1 - δ = Real.sqrt (1 - δ) ^ 2 := (Real.sq_sqrt h1mδ.le).symm
      rw [hq_sub, inv_div]; dsimp only [Cw]; field_simp [hsq_pos.ne', h1m2δ.ne']; rw [← hsq]
    rw [vecL2Norm_eq_norm_toLp]
    exact (tsum_of_norm_bounded hgeomW hW_norm).trans_eq hconst
  let φ : n → (EuclideanSpace ℝ m →L[ℝ] ℝ) := fun i ↦
    LinearMap.mkContinuous
      { toFun := fun y ↦ (Aᵀ *ᵥ y.ofLp) i
        map_add' := fun _ _ ↦ by simp [mulVec_add]
        map_smul' := fun _ _ ↦ by simp [mulVec_smul] }
      (vecL2Norm (Aᵀ i)) fun y ↦ by
        change |dotProduct (Aᵀ i) y.ofLp| ≤ vecL2Norm (Aᵀ i) * ‖y‖
        rw [← vecL2Norm_eq_norm_toLp]; exact abs_dotProduct_le_vecL2Norm_mul (Aᵀ i) y.ofLp
  have hφ_term : ∀ (i : n) (r : ℕ), φ i (W r) = (-1 : ℝ) ^ r * (Aᵀ *ᵥ w_seq r) i := fun i r ↦ by
    change (Aᵀ *ᵥ (W r).ofLp) i = _
    simp only [W, WithLp.ofLp_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have htsum_coord : ∀ i : n, (Aᵀ *ᵥ u) i = ∑' r : ℕ, (-1 : ℝ) ^ r * (Aᵀ *ᵥ w_seq r) i :=
    fun i ↦ by
      change φ i U = _
      rw [(φ i).map_tsum hsummW]; exact tsum_congr (hφ_term i)
  refine ⟨u, ?_, ?_, hu_norm⟩
  · intro i hiT
    have hrest : ∀ r : ℕ, r ≠ 0 → (-1 : ℝ) ^ r * (Aᵀ *ᵥ w_seq r) i = 0 := by
      rintro (_ | s) hr0
      · exact absurd rfl hr0
      have hex := (hinv (s + 1)).exact i (Finset.mem_union_left _ hiT)
      have hdisj : i ∉ T_seq (s + 1) := fun hm ↦
        (Finset.mem_compl.mp ((hrel s).sub_compl hm)) (Finset.mem_union_left _ hiT)
      rw [hex, (hinv (s + 1)).b_supp i hdisj, mul_zero]
    rw [htsum_coord i, tsum_eq_single 0 hrest]
    have h0 : (Aᵀ *ᵥ w_seq 0) i = b_seq 0 i := (hinv 0).exact i (Finset.mem_union_left _ hiT)
    simpa [b_seq, seq, st₀] using h0
  · intro i hiT
    have hsumm_i : Summable fun r : ℕ ↦ (-1 : ℝ) ^ r * (Aᵀ *ᵥ w_seq r) i := by
      simpa only [hφ_term i] using (φ i).summable hsummW
    have hlim_abs : Tendsto (fun M ↦ |∑ r ∈ Finset.range M, (-1 : ℝ) ^ r * (Aᵀ *ᵥ w_seq r) i|)
        atTop (𝓝 |(Aᵀ *ᵥ u) i|) := by
      rw [htsum_coord i]
      exact continuous_abs.continuousAt.tendsto.comp hsumm_i.hasSum.tendsto_sum_nat
    have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
    let err : ℕ → ℝ := fun r ↦ q ^ (r + 1) * vecL2Norm c / Real.sqrt k
    have herr_nonneg : ∀ r, 0 ≤ err r :=
      fun r ↦ div_nonneg (mul_nonneg (pow_nonneg hq0 _) (vecL2Norm_nonneg c)) hsqrt_pos.le
    have hb_at : ∀ r, i ∈ T_seq (r + 1) → b_seq (r + 1) i = (Aᵀ *ᵥ w_seq r) i := fun r hr ↦ by
      have hbeq : b_seq (r + 1) = vecRestrict (T_seq (r + 1)) (Aᵀ *ᵥ w_seq r) := (hrel r).b_eq
      rw [hbeq, vecRestrict_apply, ite_eq_left_iff.mpr fun h ↦ (h hr).elim]
    have hbd_M : ∀ M : ℕ, |∑ r ∈ Finset.range M, (-1 : ℝ) ^ r * (Aᵀ *ᵥ w_seq r) i| ≤
        (∑ r ∈ Finset.range M, err r) + (if M = 0 then 0 else q ^ M * vecL2Norm c) := fun M ↦ by
      refine (alternating_partial_sum_bound T_seq b_seq (fun r ↦ (Aᵀ *ᵥ w_seq r) i) err i
        herr_nonneg
        (fun r hr hm ↦
          (Finset.mem_compl.mp ((hrel r).sub_compl hr)) (Finset.mem_union_right T hm))
        (fun r hr ↦ ((hinv (r + 1)).exact i (Finset.mem_union_right T hr)).trans (hb_at r hr))
        (fun r hr ↦ by rw [← hb_at r hr]; exact abs_entry_le_vecL2Norm _ i)
        (fun r hnr hnr1 ↦ by
          have hiR : i ∈ (T ∪ T_seq r)ᶜ :=
            Finset.mem_compl.mpr fun hm ↦ (Finset.mem_union.mp hm).elim hiT hnr
          have hbeq : b_seq (r + 1) = vecRestrict (T_seq (r + 1)) (Aᵀ *ᵥ w_seq r) := (hrel r).b_eq
          calc |(Aᵀ *ᵥ w_seq r) i|
            _ ≤ vecL2Norm (vecRestrict (T_seq (r + 1)) (Aᵀ *ᵥ w_seq r)) / Real.sqrt k :=
                outside_top_subset_entry_le hk (hrel r).sub_compl (hrel r).card_eq
                  (hrel r).top_max hiR hnr1
            _ = vecL2Norm (b_seq (r + 1)) / Real.sqrt k := by rw [← hbeq]
            _ ≤ err r := div_le_div_of_nonneg_right (hb_bound (r + 1)) hsqrt_pos.le)
        hiT M).2.trans ?_
      split_ifs with hM0
      · simp [hM0]
      · exact add_le_add le_rfl (hb_bound M)
    have herr_hasSum : HasSum err ((δ / ((1 - 2 * δ) * Real.sqrt k)) * vecL2Norm c) := by
      have h1 := ((hasSum_geometric_of_lt_one hq0 hq1).mul_left q).mul_right
        (vecL2Norm c / Real.sqrt k)
      have herr_eq : (fun r : ℕ ↦ q * q ^ r * (vecL2Norm c / Real.sqrt k)) = err := by
        ext r; dsimp only [err]; rw [pow_succ']; ring
      have hfac : q * (1 - q)⁻¹ * (vecL2Norm c / Real.sqrt k) =
          (δ / ((1 - 2 * δ) * Real.sqrt k)) * vecL2Norm c := by
        rw [hq_sub, inv_div]; dsimp only [q]; field_simp [h1mδ.ne', h1m2δ.ne', hsqrt_pos.ne']
      rwa [herr_eq, hfac] at h1
    have htail_lim : Tendsto (fun M : ℕ ↦ if M = 0 then (0 : ℝ) else q ^ M * vecL2Norm c)
        atTop (𝓝 0) := by
      have hbase : Tendsto (fun M : ℕ ↦ q ^ M * vecL2Norm c) atTop (𝓝 0) := by
        simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _
      refine hbase.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      simp [show M ≠ 0 by omega]
    have hlim_rhs : Tendsto (fun M ↦ (∑ r ∈ Finset.range M, err r) +
          (if M = 0 then (0 : ℝ) else q ^ M * vecL2Norm c))
        atTop (𝓝 ((δ / ((1 - 2 * δ) * Real.sqrt k)) * vecL2Norm c)) := by
      simpa using herr_hasSum.tendsto_sum_nat.add htail_lim
    exact le_of_tendsto_of_tendsto' hlim_abs hlim_rhs hbd_M

/-- **Candès–Tao (2005) dual certificate with $k = |T|$ and $\delta \le 1 / 3$**:
if $T \neq \emptyset$, $A$ satisfies `Matrix.IsRestrictedIsometry (3 * T.card) δ` with
$\delta \le 1 / 3$, and $c \in \mathbb{R}^n$ vanishes outside $T$, then there exists
$u \in \mathbb{R}^m$ with $(A^\top u)_i = c_i$ for $i \in T$,
$|(A^\top u)_i| \le \frac{\delta}{(1 - 2\delta)\sqrt{|T|}}\|c\|_2$ for $i \notin T$, and
$\|u\|_2 \le 3\|c\|_2$. -/
theorem IsRestrictedIsometry.exists_dualCertificate_card
    {A : Matrix m n ℝ} {δ : ℝ} {T : Finset n} (hT : T.Nonempty)
    (hA : A.IsRestrictedIsometry (3 * T.card) δ) (hδ : δ ≤ 1 / 3) {c : n → ℝ}
    (hc : ∀ i ∉ T, c i = 0) :
    ∃ u : m → ℝ,
      (∀ i ∈ T, (Aᵀ *ᵥ u) i = c i) ∧
      (∀ i ∉ T, |(Aᵀ *ᵥ u) i| ≤ (δ / ((1 - 2 * δ) * Real.sqrt T.card)) * vecL2Norm c) ∧
      vecL2Norm u ≤ 3 * vecL2Norm c := by
  obtain ⟨u, h1, h2, h3⟩ :=
    hA.exists_dualCertificate (Finset.card_pos.mpr hT) (by linarith) le_rfl hc
  refine ⟨u, h1, h2, h3.trans (mul_le_mul_of_nonneg_right ?_ (vecL2Norm_nonneg c))⟩
  have hsqrt_le : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hA.delta_nonneg])
  rw [div_le_iff₀ (by linarith)]; linarith

end DualCertificate

end Matrix
