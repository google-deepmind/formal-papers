module

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.OrientedMatroid.SignedCircuit
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Realizable Vector and Affine Signed-Circuit Oriented Matroids

This module develops realizable vector signed-circuit oriented matroids (`vectorSignedMatroid`)
and affine signed-circuit oriented matroids (`affineSignedMatroid`) over linearly ordered fields,
connects their underlying unoriented matroids to `Matroid.vectorMatroid`, characterizes their
anchored fundamental circuits via unique basis representations, characterizes positive-support
anchored fundamental circuits (`(M.anchoredFundCircuit e B).neg = {e}`) geometrically via conical
hulls (`PointedCone.hull`) and convex hulls (`convexHull`), establishes rank and basis
characterizations for full-dimensional affine point configurations, and exhibits concrete positive
and negative planar witnesses in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `OrientedMatroid.IsVectorSignedCircuit`, `OrientedMatroid.isVectorSignedCircuit_def`,
  `OrientedMatroid.isVectorSignedCircuit_iff`, `OrientedMatroid.not_isVectorSignedCircuit_empty`,
  `OrientedMatroid.IsVectorSignedCircuit.neg`, `OrientedMatroid.isVectorSignedCircuit_neg_iff`,
  `OrientedMatroid.IsVectorSignedCircuit.eq_or_eq_neg_of_subset`,
  `OrientedMatroid.IsVectorSignedCircuit.circuit_elim`: signed circuits and axioms `(C1)`–`(C4)`.
- `OrientedMatroid.vectorSignedMatroid`, `OrientedMatroid.vectorSignedMatroid_def`,
  `OrientedMatroid.vectorSignedMatroid_ground`, `OrientedMatroid.vectorSignedMatroid_isCircuit_iff`,
  `OrientedMatroid.vectorSignedMatroid_toMatroid_eq`: realizable signed-circuit oriented matroid.
- `OrientedMatroid.existsUnique_basisCoord`, `OrientedMatroid.basisCoord`,
  `OrientedMatroid.basisCoord_spec`, `OrientedMatroid.basisCoord_eq`,
  `OrientedMatroid.vectorSignedMatroid_anchoredFundCircuit_pos`,
  `OrientedMatroid.vectorSignedMatroid_anchoredFundCircuit_neg`,
  `OrientedMatroid.vectorSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff`: basis coordinates
  and conical-hull characterization of `anchoredFundCircuit.neg = {e}`.
- `OrientedMatroid.affineLift`, `OrientedMatroid.affineLift_def`,
  `OrientedMatroid.affineLift_apply`, `OrientedMatroid.affineLift_fst`,
  `OrientedMatroid.affineLift_snd`, `OrientedMatroid.linearIndepOn_affineLift_iff`: affine lift.
- `OrientedMatroid.affineSignedMatroid`, `OrientedMatroid.affineSignedMatroid_def`,
  `OrientedMatroid.affineSignedMatroid_ground`, `OrientedMatroid.affineSignedMatroid_isCircuit_iff`,
  `OrientedMatroid.affineSignedMatroid_toMatroid_eq`,
  `OrientedMatroid.affineSignedMatroid_indep_iff`,
  `OrientedMatroid.affineSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff`,
  `OrientedMatroid.affineSignedMatroid_rank_eq`, `OrientedMatroid.affineSignedMatroid_isBase_iff`:
  affine oriented matroids, convex-hull characterization of `anchoredFundCircuit.neg = {e}`, and
  full-dimensional rank and bases.
- `OrientedMatroid.originHullPlaneBasis`, `OrientedMatroid.originHullPlaneGround`,
  `OrientedMatroid.originHullPlane_anchoredFundCircuit_neg`, `OrientedMatroid.shiftedPlaneBasis`,
  `OrientedMatroid.shiftedPlaneGround`, `OrientedMatroid.shiftedPlane_isBase_and_mem_sdiff`,
  `OrientedMatroid.shiftedPlane_anchoredFundCircuit_neg_ne`: planar witnesses in `ℝ²`.

## References

* Kristóf Bérczi, Benedek Nádor, *A note on embracing exchange sequences in oriented matroids*,
  arXiv:2511.14526 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace OrientedMatroid

/-! ### 1. Vector Signed Circuits and Verification of `(C1)`–`(C4)` -/

section VectorSignedCircuits

variable {α : Type*}

section Defs
variable {K W : Type*} [Field K] [LinearOrder K] [AddCommGroup W] [Module K W]

variable (K) in
/-- A signed set `C : SignedSet α` is a **vector signed circuit** of a vector family `w : α → W`
on ground set `E : Set α` over a linearly ordered field `K` if `C.support ⊆ E`, `C.support` is a
circuit of `Matroid.vectorMatroid K w E`, and there exist coefficients `c : α → K` strictly
positive on `C.pos`, strictly negative on `C.neg`, zero outside `C.support`, and satisfying
`∑ᶠ x, c x • w x = 0`. -/
@[expose]
def IsVectorSignedCircuit (w : α → W) (E : Set α) (C : SignedSet α) : Prop :=
  C.support ⊆ E ∧ (Matroid.vectorMatroid K w E).IsCircuit C.support ∧
    ∃ c : α → K, (∀ x ∈ C.pos, 0 < c x) ∧ (∀ x ∈ C.neg, c x < 0) ∧
      (∀ x ∉ C.support, c x = 0) ∧ ∑ᶠ x, c x • w x = 0

variable (K) in
/-- Unfolded definition of `OrientedMatroid.IsVectorSignedCircuit`. -/
theorem isVectorSignedCircuit_def (w : α → W) (E : Set α) (C : SignedSet α) :
    IsVectorSignedCircuit K w E C =
      (C.support ⊆ E ∧ (Matroid.vectorMatroid K w E).IsCircuit C.support ∧
        ∃ c : α → K, (∀ x ∈ C.pos, 0 < c x) ∧ (∀ x ∈ C.neg, c x < 0) ∧
          (∀ x ∉ C.support, c x = 0) ∧ ∑ᶠ x, c x • w x = 0) := rfl

theorem isVectorSignedCircuit_iff {w : α → W} {E : Set α} {C : SignedSet α} :
    IsVectorSignedCircuit K w E C ↔
      C.support ⊆ E ∧ (Matroid.vectorMatroid K w E).IsCircuit C.support ∧
        ∃ c : α → K, (∀ x ∈ C.pos, 0 < c x) ∧ (∀ x ∈ C.neg, c x < 0) ∧
          (∀ x ∉ C.support, c x = 0) ∧ ∑ᶠ x, c x • w x = 0 := Iff.rfl

variable (K) in
/-- `(C1)` Nontriviality for vector signed circuits: `SignedSet.empty` is never a vector signed
circuit. -/
theorem not_isVectorSignedCircuit_empty (w : α → W) (E : Set α) :
    ¬ IsVectorSignedCircuit K w E SignedSet.empty := fun h ↦
  (Matroid.vectorMatroid K w E).empty_not_isCircuit (SignedSet.empty_support ▸ h.2.1)
end Defs

private def signedSetOfCoeff {K : Type*} [Zero K] [LinearOrder K] (c : α → K) : SignedSet α :=
  ⟨{x | 0 < c x}, {x | c x < 0}, Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.not_gt hx₂⟩

private lemma signedSetOfCoeff_support {K : Type*} [Zero K] [LinearOrder K] (c : α → K) :
    (signedSetOfCoeff c).support = Function.support c := by
  ext x; simp only [SignedSet.support_def, signedSetOfCoeff, Set.mem_union, Set.mem_ofPred_eq,
    Function.mem_support, ne_eq]
  exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩

private lemma coeff_support_eq {K : Type*} [Zero K] [LinearOrder K] {C : SignedSet α} {c : α → K}
    (hpos : ∀ x ∈ C.pos, 0 < c x) (hneg : ∀ x ∈ C.neg, c x < 0)
    (hzero : ∀ x ∉ C.support, c x = 0) : Function.support c = C.support := by
  ext x
  exact ⟨fun hx ↦ by_contra fun hnot ↦ hx (hzero x hnot),
    fun h ↦ h.elim (fun hxp ↦ ne_of_gt (hpos x hxp)) (fun hxn ↦ ne_of_lt (hneg x hxn))⟩

private lemma finsum_smul_eq_sum_of_support_subset {K W : Type*} [Semiring K] [AddCommMonoid W]
    [Module K W] {c : α → K} {s : Finset α}
    (hs : Function.support c ⊆ (s : Set α)) (w : α → W) :
    ∑ᶠ x, c x • w x = ∑ x ∈ s, c x • w x :=
  finsum_eq_sum_of_support_subset _ ((Function.support_smul_subset_left c w).trans hs)

private lemma finsum_linear_comb_eq_zero {K W : Type*} [Ring K] [AddCommGroup W] [Module K W]
    {S : Set α} (hS : S.Finite) {c₁ c₂ : α → K} (a : K) {w : α → W}
    (h₁ : Function.support c₁ ⊆ S) (h₂ : Function.support c₂ ⊆ S)
    (hs₁ : ∑ᶠ x, c₁ x • w x = 0) (hs₂ : ∑ᶠ x, c₂ x • w x = 0) :
    ∑ᶠ x, (c₁ x + a * c₂ x) • w x = 0 := by
  have hs1 : Function.support c₁ ⊆ (hS.toFinset : Set α) := by rwa [hS.coe_toFinset]
  have hs2 : Function.support c₂ ⊆ (hS.toFinset : Set α) := by rwa [hS.coe_toFinset]
  have hsc : Function.support (fun x ↦ c₁ x + a * c₂ x) ⊆ (hS.toFinset : Set α) := by
    rw [hS.coe_toFinset]; intro x hx; by_contra hxS
    exact hx (by simp [Function.notMem_support.mp fun h ↦ hxS (h₁ h),
      Function.notMem_support.mp fun h ↦ hxS (h₂ h)])
  rw [finsum_smul_eq_sum_of_support_subset hsc w,
    show ∑ x ∈ hS.toFinset, (c₁ x + a * c₂ x) • w x =
        (∑ x ∈ hS.toFinset, c₁ x • w x) + a • ∑ x ∈ hS.toFinset, c₂ x • w x by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_smul, mul_smul],
    ← finsum_smul_eq_sum_of_support_subset hs1 w,
    ← finsum_smul_eq_sum_of_support_subset hs2 w, hs₁, hs₂, smul_zero, add_zero]

private lemma exists_nontrivial_dep_of_not_linearIndepOn {K W : Type*} [Ring K] [AddCommGroup W]
    [Module K W] {w : α → W} {S : Set α} (hdep : ¬ LinearIndepOn K w S) :
    ∃ d : α → K, d ≠ 0 ∧ Function.support d ⊆ S ∧ ∑ᶠ x, d x • w x = 0 := by
  classical
  rw [linearIndepOn_iff'] at hdep; push Not at hdep
  obtain ⟨t, g, htS, hsum, x₀, hx₀t, hx₀⟩ := hdep
  let d : α → K := fun x ↦ if x ∈ t then g x else 0
  have hsupp : Function.support d ⊆ (t : Set α) := fun x hx ↦
    Finset.mem_coe.mpr (by_contra fun hxt ↦ Function.mem_support.mp hx (ite_eq_right hxt))
  refine ⟨d, fun h ↦ hx₀ (by simpa [d, hx₀t] using congr_fun h x₀), hsupp.trans htS, ?_⟩
  rw [finsum_smul_eq_sum_of_support_subset hsupp w, ← hsum]
  exact Finset.sum_congr rfl fun x hx ↦ by simp [d, hx]

private lemma not_linearIndepOn_of_finsum_eq_zero {K W : Type*} [Ring K] [AddCommGroup W]
    [Module K W] {w : α → W} {c : α → K} {S : Set α}
    (hc0 : c ≠ 0) (hsupp : Function.support c ⊆ S) (hfin : S.Finite)
    (hsum : ∑ᶠ x, c x • w x = 0) : ¬ LinearIndepOn K w S := by
  classical
  intro hli
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hc0
  have hsum' : ∑ x ∈ hfin.toFinset, c x • w x = 0 := by
    rwa [← finsum_smul_eq_sum_of_support_subset (hfin.coe_toFinset.symm ▸ hsupp) w]
  exact hx₀ (linearIndepOn_iff'.mp hli hfin.toFinset c (by simp) hsum' x₀
    (hfin.mem_toFinset.mpr (hsupp hx₀)))

section VectorLemmas

variable {K W : Type*} [Field K] [LinearOrder K]
  [AddCommGroup W] [Module K W] {w : α → W} {E : Set α}

private lemma isVectorSignedCircuit_of_isCircuit_finsum {c : α → K} (hCE : Function.support c ⊆ E)
    (hcirc : (Matroid.vectorMatroid K w E).IsCircuit (Function.support c))
    (hsum : ∑ᶠ x, c x • w x = 0) : IsVectorSignedCircuit K w E (signedSetOfCoeff c) := by
  rw [isVectorSignedCircuit_iff, signedSetOfCoeff_support]
  exact ⟨hCE, hcirc, c, fun _ hx ↦ hx, fun _ hx ↦ hx,
    fun _ hx ↦ Function.notMem_support.mp hx, hsum⟩

variable [IsStrictOrderedRing K]

private lemma signedSet_eq_of_pos_scale {C₁ C₂ : SignedSet α} {c₁ c₂ : α → K} {r : K}
    (hsupp : C₁.support = C₂.support) (hr : 0 < r)
    (hpos₁ : ∀ x ∈ C₁.pos, 0 < c₁ x) (hneg₁ : ∀ x ∈ C₁.neg, c₁ x < 0)
    (hpos₂ : ∀ x ∈ C₂.pos, 0 < c₂ x) (hneg₂ : ∀ x ∈ C₂.neg, c₂ x < 0)
    (hrel : ∀ x, c₁ x = r * c₂ x) : C₁ = C₂ := by
  ext x
  · exact ⟨fun hx ↦ (hsupp ▸ SignedSet.pos_subset_support C₁ hx).resolve_right
        fun hxn ↦ (pos_of_mul_pos_right (hrel x ▸ hpos₁ x hx) hr.le).not_gt (hneg₂ x hxn),
      fun hx ↦ (hsupp.symm ▸ SignedSet.pos_subset_support C₂ hx).resolve_right
        fun hxn ↦ ((hrel x).symm ▸ mul_pos hr (hpos₂ x hx)).not_gt (hneg₁ x hxn)⟩
  · exact ⟨fun hx ↦ (hsupp ▸ SignedSet.neg_subset_support C₁ hx).resolve_left
        fun hxp ↦ (hpos₂ x hxp).not_gt (neg_of_mul_neg_right (hrel x ▸ hneg₁ x hx) hr.le),
      fun hx ↦ (hsupp.symm ▸ SignedSet.neg_subset_support C₂ hx).resolve_left
        fun hxp ↦ (hpos₁ x hxp).not_gt ((hrel x).symm ▸ mul_neg_of_pos_of_neg hr (hneg₂ x hx))⟩

private lemma sub_min_ratio_pos_imp {c d : α → K} {μ : K} (hμ : 0 < μ)
    (hsub : Function.support d ⊆ Function.support c)
    (hmin : ∀ x, c x ≠ 0 → d x ≠ 0 → 0 < c x / d x → μ ≤ c x / d x)
    {x : α} (hx' : 0 < c x - μ * d x) : 0 < c x := by
  by_contra hcx_le
  rcases eq_or_lt_of_le (le_of_not_gt hcx_le) with hcx0 | hcx_neg
  · have hdx0 : d x = 0 := Function.notMem_support.mp fun hd ↦
      (by simp [hcx0] : x ∉ Function.support c) (hsub hd)
    simp [hcx0, hdx0] at hx'
  · by_cases hdx0 : d x = 0
    · simp [hdx0] at hx'; linarith
    · rcases lt_or_gt_of_ne hdx0 with hdx_neg | hdx_pos
      · have hle := hmin x (ne_of_lt hcx_neg) hdx0 (div_pos_of_neg_of_neg hcx_neg hdx_neg)
        linarith [(le_div_iff_of_neg hdx_neg).mp hle]
      · linarith [mul_pos hμ hdx_pos]

private lemma exists_isVectorSignedCircuit_of_dep_finsum :
    ∀ (n : ℕ) (c : α → K), (Function.support c).Finite → (Function.support c).ncard = n →
      c ≠ 0 → Function.support c ⊆ E → ∑ᶠ x, c x • w x = 0 →
      ∃ C : SignedSet α, IsVectorSignedCircuit K w E C ∧
        C.pos ⊆ {x | 0 < c x} ∧ C.neg ⊆ {x | c x < 0} := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hcfin hncard hc0 hcE hcsum
    by_cases hcirc : (Matroid.vectorMatroid K w E).IsCircuit (Function.support c)
    · exact ⟨signedSetOfCoeff c, isVectorSignedCircuit_of_isCircuit_finsum hcE hcirc hcsum,
        Set.Subset.rfl, Set.Subset.rfl⟩
    have hnot_indep : ¬ (Matroid.vectorMatroid K w E).Indep (Function.support c) :=
      fun hI ↦ not_linearIndepOn_of_finsum_eq_zero hc0 Set.Subset.rfl hcfin hcsum hI.2
    rw [Matroid.isCircuit_iff_minimal_not_indep hcE] at hcirc
    obtain ⟨D, hD_dep, hD_ssub⟩ : ∃ D : Set α, ¬ (Matroid.vectorMatroid K w E).Indep D ∧
        D ⊂ Function.support c := by
      by_contra hno; push Not at hno
      exact hcirc ⟨hnot_indep, fun D hD hDc ↦
        by_contra fun hns ↦ hno D hD (hDc.ssubset_of_not_subset hns)⟩
    obtain ⟨d₀, hd₀_ne, hd₀_supp, hd₀_sum⟩ := exists_nontrivial_dep_of_not_linearIndepOn
      fun hli ↦ hD_dep ⟨hD_ssub.subset.trans hcE, hli⟩
    obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hd₀_ne
    have hy₀' : d₀ y₀ ≠ 0 := hy₀
    have hy₀_c : c y₀ ≠ 0 := hD_ssub.subset (hd₀_supp hy₀)
    let sgn : K := if 0 < c y₀ / d₀ y₀ then 1 else -1
    have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
    let d : α → K := fun x ↦ sgn * d₀ x
    have hd_sub_D : Function.support d ⊆ D := fun x hx ↦ hd₀_supp (by simpa [d, hsgn_ne] using hx)
    have hd_sum : ∑ᶠ x, d x • w x = 0 := by
      simpa [d] using finsum_linear_comb_eq_zero (hcfin.subset hD_ssub.subset) (c₁ := 0)
        sgn (by simp) hd₀_supp (by simp) hd₀_sum
    have hy₀_pos : 0 < c y₀ / d y₀ := by
      dsimp [d, sgn]; split_ifs with hpos
      · simpa using hpos
      · rw [neg_one_mul, div_neg]
        exact neg_pos.mpr ((lt_or_gt_of_ne (div_ne_zero hy₀_c hy₀')).resolve_right hpos)
    classical
    let Sfin : Finset α := hcfin.toFinset.filter (fun x ↦ d x ≠ 0 ∧ 0 < c x / d x)
    have hy₀_mem : y₀ ∈ Sfin := Finset.mem_filter.mpr
      ⟨hcfin.mem_toFinset.mpr hy₀_c, mul_ne_zero hsgn_ne hy₀', hy₀_pos⟩
    obtain ⟨x_min, hx_min_mem, hx_min_le⟩ :=
      Sfin.exists_min_image (fun x ↦ c x / d x) ⟨y₀, hy₀_mem⟩
    let μ : K := c x_min / d x_min
    have hμ_pos : 0 < μ := (Finset.mem_filter.mp hx_min_mem).2.2
    let c' : α → K := fun x ↦ c x - μ * d x
    have hc'_xmin : c' x_min = 0 := by
      dsimp [c', μ]; rw [div_mul_cancel₀ _ (Finset.mem_filter.mp hx_min_mem).2.1, sub_self]
    have hmin_all : ∀ x, c x ≠ 0 → d x ≠ 0 → 0 < c x / d x → μ ≤ c x / d x := fun x hcx hdx hq ↦
      hx_min_le x (Finset.mem_filter.mpr ⟨hcfin.mem_toFinset.mpr hcx, hdx, hq⟩)
    have hc'_pos_sub : ∀ x, 0 < c' x → 0 < c x := fun x hx' ↦
      sub_min_ratio_pos_imp hμ_pos (hd_sub_D.trans hD_ssub.subset) hmin_all hx'
    have hc'_neg_sub : ∀ x, c' x < 0 → c x < 0 := fun x hx' ↦ by
      have hnc : 0 < (-c) x := sub_min_ratio_pos_imp (c := -c) (d := -d) hμ_pos
        (by simpa using hd_sub_D.trans hD_ssub.subset)
        (fun z hcz hdz hqz ↦ by
          simpa [neg_div_neg_eq] using hmin_all z (neg_ne_zero.mp hcz)
            (neg_ne_zero.mp hdz) (by simpa [neg_div_neg_eq] using hqz))
        (by dsimp [c'] at hx' ⊢; linarith)
      exact neg_pos.mp hnc
    have hc'_supp_ssub : Function.support c' ⊂ Function.support c :=
      Set.ssubset_iff_subset_ne.mpr
        ⟨fun x hx ↦ (lt_or_gt_of_ne hx).elim (fun h ↦ ne_of_lt (hc'_neg_sub x h))
          (fun h ↦ ne_of_gt (hc'_pos_sub x h)),
         fun heq ↦ (Function.mem_support.mp
          (heq ▸ hcfin.mem_toFinset.mp (Finset.mem_filter.mp hx_min_mem).1)) hc'_xmin⟩
    obtain ⟨z, hz_c, hz_not_D⟩ := Set.exists_of_ssubset hD_ssub
    have hdz : d z = 0 := Function.notMem_support.mp fun h ↦ hz_not_D (hd_sub_D h)
    have hc'_ne : c' ≠ 0 := fun h0 ↦ hz_c (by simpa [c', hdz] using congr_fun h0 z)
    have hc'_sum : ∑ᶠ x, c' x • w x = 0 := by
      simpa [c', sub_eq_add_neg, neg_mul] using finsum_linear_comb_eq_zero hcfin (-μ)
        Set.Subset.rfl (hd_sub_D.trans hD_ssub.subset) hcsum hd_sum
    obtain ⟨C₃, hC₃, hpos₃, hneg₃⟩ := ih (Function.support c').ncard
      (hncard ▸ Set.ncard_lt_ncard hc'_supp_ssub hcfin) c' (hcfin.subset hc'_supp_ssub.subset) rfl
      hc'_ne (hc'_supp_ssub.subset.trans hcE) hc'_sum
    exact ⟨C₃, hC₃, fun x hx ↦ hc'_pos_sub x (hpos₃ hx), fun x hx ↦ hc'_neg_sub x (hneg₃ hx)⟩

/-- `(C2)` Symmetry for vector signed circuits: if `C` is a vector signed circuit, then `-C` is a
vector signed circuit. -/
theorem IsVectorSignedCircuit.neg {C : SignedSet α} (hC : IsVectorSignedCircuit K w E C) :
    IsVectorSignedCircuit K w E (-C) := by
  obtain ⟨hCE, hcirc, c, hpos, hneg, hzero, hsum⟩ := hC
  refine ⟨by simpa using hCE, by simpa using hcirc, fun x ↦ -c x,
    fun x hx ↦ neg_pos.mpr (hneg x hx), fun x hx ↦ neg_lt_zero.mpr (hpos x hx),
    fun x hx ↦ by rw [SignedSet.support_neg] at hx; simp [hzero x hx], ?_⟩
  simpa using finsum_linear_comb_eq_zero hcirc.finite (c₁ := 0) (-1 : K) (by simp)
    (coeff_support_eq hpos hneg hzero).subset (by simp) hsum

@[simp, grind =]
theorem isVectorSignedCircuit_neg_iff {C : SignedSet α} :
    IsVectorSignedCircuit K w E (-C) ↔ IsVectorSignedCircuit K w E C :=
  ⟨fun h ↦ by simpa using h.neg, IsVectorSignedCircuit.neg⟩

/-- `(C3)` Incomparability for vector signed circuits: if `C₁` and `C₂` are vector signed circuits
with `C₁.support ⊆ C₂.support`, then `C₁ = C₂` or `C₁ = -C₂`. -/
theorem IsVectorSignedCircuit.eq_or_eq_neg_of_subset {C₁ C₂ : SignedSet α}
    (h₁ : IsVectorSignedCircuit K w E C₁) (h₂ : IsVectorSignedCircuit K w E C₂)
    (hsub : C₁.support ⊆ C₂.support) : C₁ = C₂ ∨ C₁ = -C₂ := by
  obtain ⟨_, hcirc₁, c₁, hpos₁, hneg₁, hzero₁, hsum₁⟩ := h₁
  obtain ⟨_, hcirc₂, c₂, hpos₂, hneg₂, hzero₂, hsum₂⟩ := h₂
  have hsupp_eq : C₁.support = C₂.support := hcirc₁.eq_of_subset_isCircuit hcirc₂ hsub
  obtain ⟨e, he₁⟩ := hcirc₁.nonempty
  have hc₁_supp := coeff_support_eq hpos₁ hneg₁ hzero₁
  have hc₂_supp := coeff_support_eq hpos₂ hneg₂ hzero₂
  have hc₁_e : c₁ e ≠ 0 := Function.mem_support.mp (hc₁_supp.symm ▸ he₁)
  have hc₂_e : c₂ e ≠ 0 := Function.mem_support.mp (hc₂_supp.symm ▸ hsupp_eq ▸ he₁)
  let r : K := c₁ e / c₂ e
  have hr_ne : r ≠ 0 := div_ne_zero hc₁_e hc₂_e
  let d : α → K := fun x ↦ c₁ x - r * c₂ x
  have hd_e : d e = 0 := by dsimp [d, r]; rw [div_mul_cancel₀ _ hc₂_e, sub_self]
  have hd_supp : Function.support d ⊆ C₁.support \ {e} := fun x hx ↦
    ⟨by_contra fun hnot ↦ hx (by simp [d, hzero₁ x hnot, hzero₂ x (hsupp_eq ▸ hnot)]),
      fun hxe ↦ hx (hxe ▸ hd_e)⟩
  have hd_sum : ∑ᶠ x, d x • w x = 0 := by
    simpa [d, sub_eq_add_neg, neg_mul] using finsum_linear_comb_eq_zero hcirc₁.finite (-r)
      hc₁_supp.subset (hsupp_eq ▸ hc₂_supp).subset hsum₁ hsum₂
  have hli : LinearIndepOn K w (C₁.support \ {e}) := (hcirc₁.sdiff_singleton_indep he₁).2
  have hd0 : d = 0 := by_contra fun hd_ne ↦
    not_linearIndepOn_of_finsum_eq_zero hd_ne hd_supp hcirc₁.finite.sdiff hd_sum hli
  have hc_rel : ∀ x, c₁ x = r * c₂ x := fun x ↦ sub_eq_zero.mp (congr_fun hd0 x)
  rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
  · refine Or.inr (signedSet_eq_of_pos_scale (c₁ := c₁) (c₂ := fun x ↦ -c₂ x) (r := -r)
      (by simpa using hsupp_eq) (neg_pos.mpr hr_neg) hpos₁ hneg₁
      (fun x hx ↦ neg_pos.mpr (hneg₂ x hx)) (fun x hx ↦ neg_lt_zero.mpr (hpos₂ x hx))
      fun x ↦ by rw [hc_rel x, neg_mul_neg])
  · exact Or.inl (signedSet_eq_of_pos_scale hsupp_eq hr_pos hpos₁ hneg₁ hpos₂ hneg₂ hc_rel)

/-- `(C4)` Weak circuit elimination for vector signed circuits. -/
theorem IsVectorSignedCircuit.circuit_elim {C₁ C₂ : SignedSet α} {e : α}
    (h₁ : IsVectorSignedCircuit K w E C₁) (h₂ : IsVectorSignedCircuit K w E C₂)
    (hne : C₁ ≠ -C₂) (he₁ : e ∈ C₁.pos) (he₂ : e ∈ C₂.neg) :
    ∃ C₃ : SignedSet α, IsVectorSignedCircuit K w E C₃ ∧
      C₃.pos ⊆ (C₁.pos ∪ C₂.pos) \ {e} ∧ C₃.neg ⊆ (C₁.neg ∪ C₂.neg) \ {e} := by
  classical
  obtain ⟨hCE₁, hcirc₁, c₁, hpos₁, hneg₁, hzero₁, hsum₁⟩ := h₁
  obtain ⟨hCE₂, hcirc₂, c₂, hpos₂, hneg₂, hzero₂, hsum₂⟩ := h₂
  let t : K := -(c₁ e / c₂ e)
  have ht_pos : 0 < t := neg_pos.mpr (div_neg_of_pos_of_neg (hpos₁ e he₁) (hneg₂ e he₂))
  let c : α → K := fun x ↦ c₁ x + t * c₂ x
  have hce : c e = 0 := by
    dsimp [c, t]; rw [neg_mul, div_mul_cancel₀ _ (ne_of_lt (hneg₂ e he₂)), add_neg_cancel]
  have hc_ne : c ≠ 0 := fun hc0 ↦ hne <| by
    have hrel : ∀ x, c₁ x = t * (-c₂ x) := fun x ↦ by
      have hx := congr_fun hc0 x; dsimp [c] at hx; linarith
    have hsupp_eq : C₁.support = (-C₂).support := by
      rw [SignedSet.support_neg, ← coeff_support_eq hpos₁ hneg₁ hzero₁,
        ← coeff_support_eq hpos₂ hneg₂ hzero₂]
      ext x; simp [Function.mem_support, hrel x, ne_of_gt ht_pos]
    exact signedSet_eq_of_pos_scale hsupp_eq ht_pos hpos₁ hneg₁
      (fun x hx ↦ neg_pos.mpr (hneg₂ x hx)) (fun x hx ↦ neg_lt_zero.mpr (hpos₂ x hx)) hrel
  have hfin₁₂ : (C₁.support ∪ C₂.support).Finite := hcirc₁.finite.union hcirc₂.finite
  have hc_supp_sub : Function.support c ⊆ C₁.support ∪ C₂.support := fun x hx ↦
    by_contra fun hnot ↦ hx (by
      rw [Set.mem_union, not_or] at hnot; simp [c, hzero₁ x hnot.1, hzero₂ x hnot.2])
  have hc_sum : ∑ᶠ x, c x • w x = 0 := finsum_linear_comb_eq_zero hfin₁₂ t
    ((coeff_support_eq hpos₁ hneg₁ hzero₁).trans_subset Set.subset_union_left)
    ((coeff_support_eq hpos₂ hneg₂ hzero₂).trans_subset Set.subset_union_right) hsum₁ hsum₂
  obtain ⟨C₃, hC₃, hpos₃, hneg₃⟩ := exists_isVectorSignedCircuit_of_dep_finsum
    (Function.support c).ncard c (hfin₁₂.subset hc_supp_sub) rfl hc_ne
    (hc_supp_sub.trans (Set.union_subset hCE₁ hCE₂)) hc_sum
  refine ⟨C₃, hC₃, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine ⟨by_contra fun hnot ↦ (hpos₃ hx).not_ge ?_, fun hxe ↦ (ne_of_gt (hpos₃ hx)) (hxe ▸ hce)⟩
    rw [Set.mem_union, not_or] at hnot
    exact add_nonpos
      (if hx₁ : x ∈ C₁.support then (hneg₁ x (hx₁.resolve_left hnot.1)).le else (hzero₁ x hx₁).le)
      (mul_nonpos_of_nonneg_of_nonpos ht_pos.le
        (if hx₂ : x ∈ C₂.support then (hneg₂ x (hx₂.resolve_left hnot.2)).le
         else (hzero₂ x hx₂).le))
  · refine ⟨by_contra fun hnot ↦ (hneg₃ hx).not_ge ?_, fun hxe ↦ (ne_of_lt (hneg₃ hx)) (hxe ▸ hce)⟩
    rw [Set.mem_union, not_or] at hnot
    exact add_nonneg
      (if hx₁ : x ∈ C₁.support then (hpos₁ x (hx₁.resolve_right hnot.1)).le else (hzero₁ x hx₁).ge)
      (mul_nonneg ht_pos.le
        (if hx₂ : x ∈ C₂.support then (hpos₂ x (hx₂.resolve_right hnot.2)).le
         else (hzero₂ x hx₂).ge))

variable (K) in
/-- The **realizable (vector) signed-circuit oriented matroid** on a finite ground set `E : Set α`
associated with a vector family `w : α → W` over a linearly ordered field `K`. -/
@[expose]
def vectorSignedMatroid (w : α → W) (E : Set α) (hE : E.Finite) : SignedMatroid α :=
  ⟨E, hE, IsVectorSignedCircuit K w E, fun _ hC ↦ hC.1, not_isVectorSignedCircuit_empty K w E,
    fun _ hC ↦ hC.neg, fun _ _ h₁ h₂ hsub ↦ h₁.eq_or_eq_neg_of_subset h₂ hsub,
    fun _ _ _ h₁ h₂ hne he₁ he₂ ↦ h₁.circuit_elim h₂ hne he₁ he₂⟩

variable (K) in
/-- Unfolded definition of `OrientedMatroid.vectorSignedMatroid`. -/
theorem vectorSignedMatroid_def (w : α → W) (E : Set α) (hE : E.Finite) :
    vectorSignedMatroid K w E hE = ⟨E, hE, IsVectorSignedCircuit K w E, fun _ hC ↦ hC.1,
      not_isVectorSignedCircuit_empty K w E, fun _ hC ↦ hC.neg,
      fun _ _ h₁ h₂ hsub ↦ h₁.eq_or_eq_neg_of_subset h₂ hsub,
      fun _ _ _ h₁ h₂ hne he₁ he₂ ↦ h₁.circuit_elim h₂ hne he₁ he₂⟩ := rfl

variable (K) in
@[simp, grind =]
theorem vectorSignedMatroid_ground (w : α → W) (E : Set α) (hE : E.Finite) :
    (vectorSignedMatroid K w E hE).E = E := rfl

@[simp, grind =]
theorem vectorSignedMatroid_isCircuit_iff {hE : E.Finite} {C : SignedSet α} :
    (vectorSignedMatroid K w E hE).IsCircuit C ↔ IsVectorSignedCircuit K w E C := Iff.rfl

variable (K) in
/-- The underlying unoriented matroid `(vectorSignedMatroid K w E hE).toMatroid` coincides with
`Matroid.vectorMatroid K w E`. -/
@[simp, grind =]
theorem vectorSignedMatroid_toMatroid_eq (w : α → W) (E : Set α) (hE : E.Finite) :
    (vectorSignedMatroid K w E hE).toMatroid = Matroid.vectorMatroid K w E := by
  refine Matroid.ext_isCircuit rfl fun S hSE ↦ ?_
  rw [SignedMatroid.toMatroid_isCircuit_iff]
  refine ⟨fun ⟨_, hC, hsupp⟩ ↦ hsupp ▸ hC.2.1, fun hS ↦ ?_⟩
  obtain ⟨c, hc0, hcsupp, hcsum⟩ := exists_nontrivial_dep_of_not_linearIndepOn
    (fun hli ↦ hS.not_indep ⟨hSE, hli⟩)
  have hsupp_eq : Function.support c = S := hS.eq_of_not_indep_subset
    (fun hI ↦ not_linearIndepOn_of_finsum_eq_zero hc0 Set.Subset.rfl
      ((hE.subset hSE).subset hcsupp) hcsum hI.2) hcsupp
  exact ⟨signedSetOfCoeff c, isVectorSignedCircuit_of_isCircuit_finsum
    (hsupp_eq ▸ hSE) (hsupp_eq.symm ▸ hS) hcsum, by rw [signedSetOfCoeff_support, hsupp_eq]⟩
end VectorLemmas
end VectorSignedCircuits

/-! ### 2. Basis Coordinates, Anchored Fundamental Circuits, and Conical Hulls -/

section VectorFundCircuitCone
variable {α : Type*}

section BasisCoord
variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
  {w : α → W} {E B : Set α} {e : α}

/-- When `B` is a basis of `Matroid.vectorMatroid K w E` and `e ∈ E` (under `hE : E.Finite`),
there exists a unique coefficient family `c : α → K` supported in `B` whose linear combination
equals `w e`. -/
theorem existsUnique_basisCoord (hE : E.Finite)
    (hB : (Matroid.vectorMatroid K w E).IsBase B) (he : e ∈ E) :
    ∃! c : α → K, (∀ x ∉ B, c x = 0) ∧ ∑ᶠ b, c b • w b = w e := by
  have hBE : B ⊆ E := hB.subset_ground
  have hBfin : B.Finite := hE.subset hBE
  have he_cl : e ∈ (Matroid.vectorMatroid K w E).closure B := hB.closure_eq.symm ▸ he
  rw [Matroid.mem_vectorMatroid_closure_iff, Set.inter_eq_self_of_subset_left hBE] at he_cl
  obtain ⟨l, hlB, hlsum⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp he_cl.2
  rw [Finsupp.mem_supported] at hlB
  have hl_out : ∀ x ∉ B, l x = 0 := fun x hxB ↦
    by_contra fun hne ↦ hxB (hlB (Finsupp.mem_support_iff.mpr hne))
  have hl_supp : Function.support (l : α → K) ⊆ (hBfin.toFinset : Set α) := by
    rw [hBfin.coe_toFinset]; exact fun x hx ↦ hlB (Finsupp.mem_support_iff.mpr hx)
  have hl_sum : ∑ᶠ b, l b • w b = w e := by
    rw [finsum_smul_eq_sum_of_support_subset hl_supp w, ← hlsum, Finsupp.linearCombination_apply,
      Finsupp.sum]
    exact (Finset.sum_subset (fun x hx ↦ hBfin.mem_toFinset.mpr (hlB hx))
      fun x _ hxnot ↦ by rw [Finsupp.notMem_support_iff.mp hxnot, zero_smul]).symm
  refine ⟨l, ⟨hl_out, hl_sum⟩, fun c' ⟨hc'_out, hc'_sum⟩ ↦ by_contra fun hne ↦ ?_⟩
  have hc'_supp : Function.support c' ⊆ B := fun x hx ↦ by_contra fun hxB ↦ hx (hc'_out x hxB)
  have hdiff_supp : Function.support (c' - ⇑l) ⊆ B := fun x hx ↦
    by_contra fun hxB ↦ hx (by simp [hc'_out x hxB, hl_out x hxB])
  have hdiff_sum : ∑ᶠ b, (c' - ⇑l) b • w b = 0 := by
    rw [finsum_smul_eq_sum_of_support_subset (hBfin.coe_toFinset.symm ▸ hdiff_supp) w]
    simp_rw [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [← finsum_smul_eq_sum_of_support_subset (hBfin.coe_toFinset.symm ▸ hc'_supp) w,
      ← finsum_smul_eq_sum_of_support_subset hl_supp w, hc'_sum, hl_sum, sub_self]
  exact not_linearIndepOn_of_finsum_eq_zero (sub_ne_zero.mpr hne) hdiff_supp hBfin hdiff_sum
    hB.indep.2

variable (K) in
/-- Canonical basis coordinate function `basisCoord K w E B e : α → K` when `E` is finite, `B` is
a basis of `Matroid.vectorMatroid K w E`, and `e ∈ E` (`0` outside that domain). -/
@[expose]
noncomputable def basisCoord (w : α → W) (E B : Set α) (e : α) : α → K :=
  @dite _ (E.Finite ∧ (Matroid.vectorMatroid K w E).IsBase B ∧ e ∈ E) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_basisCoord h.1 h.2.1 h.2.2).choose) (fun _ ↦ 0)

variable (K) in
/-- Unfolded definition of `OrientedMatroid.basisCoord`. -/
theorem basisCoord_def (w : α → W) (E B : Set α) (e : α) :
    basisCoord K w E B e = @dite _ (E.Finite ∧ (Matroid.vectorMatroid K w E).IsBase B ∧ e ∈ E)
      (Classical.propDecidable _) (fun h ↦ (existsUnique_basisCoord h.1 h.2.1 h.2.2).choose)
      (fun _ ↦ 0) := rfl

/-- Defining specification of `basisCoord K w E B e` when `E` is finite, `B` is a basis of
`Matroid.vectorMatroid K w E`, and `e ∈ E`. -/
theorem basisCoord_spec (hE : E.Finite) (hB : (Matroid.vectorMatroid K w E).IsBase B)
    (he : e ∈ E) :
    (∀ x ∉ B, basisCoord K w E B e x = 0) ∧ ∑ᶠ b, basisCoord K w E B e b • w b = w e := by
  rw [basisCoord_def, dite_eq_left ⟨hE, hB, he⟩]
  exact (existsUnique_basisCoord hE hB he).choose_spec.1

/-- Uniqueness characterization of `basisCoord K w E B e` for any coefficient family supported in
`B` representing `w e`. -/
theorem basisCoord_eq {c : α → K} (hE : E.Finite) (hB : (Matroid.vectorMatroid K w E).IsBase B)
    (he : e ∈ E) (hout : ∀ x ∉ B, c x = 0) (hsum : ∑ᶠ b, c b • w b = w e) :
    basisCoord K w E B e = c := by
  rw [basisCoord_def, dite_eq_left ⟨hE, hB, he⟩]
  exact ((existsUnique_basisCoord hE hB he).choose_spec.2 c ⟨hout, hsum⟩).symm

end BasisCoord

section AnchoredSignsAndCone

variable {K W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup W] [Module K W] {w : α → W} {E B : Set α} {e : α}

private lemma exists_anchoredFundCircuit_witness (hE : E.Finite)
    (hB : (Matroid.vectorMatroid K w E).IsBase B) (he : e ∈ E \ B) :
    ∃ ct : α → K,
      (∀ x ∈ ((vectorSignedMatroid K w E hE).anchoredFundCircuit e B).pos, 0 < ct x) ∧
      (∀ x ∈ ((vectorSignedMatroid K w E hE).anchoredFundCircuit e B).neg, ct x < 0) ∧
      (∀ x ∉ ((vectorSignedMatroid K w E hE).anchoredFundCircuit e B).support, ct x = 0) ∧
      ((vectorSignedMatroid K w E hE).anchoredFundCircuit e B).support ⊆ insert e B ∧
      e ∈ ((vectorSignedMatroid K w E hE).anchoredFundCircuit e B).neg ∧
      0 < -(ct e)⁻¹ ∧ ∀ x ∈ B, basisCoord K w E B e x = ct x * -(ct e)⁻¹ := by
  classical
  obtain ⟨hcirc, hsub, he_neg⟩ := (vectorSignedMatroid K w E hE).anchoredFundCircuit_spec
    ((vectorSignedMatroid_toMatroid_eq K w E hE).symm ▸ hB) he
  obtain ⟨_, _, ct, hpos, hneg, hzero, hsum⟩ := vectorSignedMatroid_isCircuit_iff.mp hcirc
  have hct_e_neg : ct e < 0 := hneg e he_neg
  let c₀ : α → K := fun x ↦ if x = e then 0 else ct x * -(ct e)⁻¹
  have hc₀_out : ∀ x ∉ B, c₀ x = 0 := fun x hxB ↦ by
    by_cases hxe : x = e
    · simp [c₀, hxe]
    · simp [c₀, hxe, hzero x fun hxC ↦ hxB ((Set.mem_insert_iff.mp (hsub hxC)).resolve_left hxe)]
  have hBfin : B.Finite := hE.subset hB.subset_ground
  have hct_supp : Function.support ct ⊆ ((insert e hBfin.toFinset : Finset α) : Set α) := by
    rw [Finset.coe_insert, hBfin.coe_toFinset]
    exact (coeff_support_eq hpos hneg hzero).trans_subset hsub
  have hc₀_supp : Function.support c₀ ⊆ (hBfin.toFinset : Set α) := by
    rw [hBfin.coe_toFinset]; exact fun x hx ↦ by_contra fun hxB ↦ hx (hc₀_out x hxB)
  have hc₀_sum : ∑ᶠ b, c₀ b • w b = w e := by
    have he_not_fin : e ∉ hBfin.toFinset := fun h ↦ he.2 (hBfin.mem_toFinset.mp h)
    have hsum' : ct e • w e + ∑ b ∈ hBfin.toFinset, ct b • w b = 0 := by
      rw [← Finset.sum_insert (f := fun b ↦ ct b • w b) he_not_fin,
        ← finsum_smul_eq_sum_of_support_subset hct_supp w, hsum]
    rw [finsum_smul_eq_sum_of_support_subset hc₀_supp w,
      show ∑ b ∈ hBfin.toFinset, c₀ b • w b = (-(ct e)⁻¹) • ∑ b ∈ hBfin.toFinset, ct b • w b by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hbe : b ≠ e := fun h ↦ he.2 (h ▸ hBfin.mem_toFinset.mp hb)
        dsimp [c₀]; rw [ite_eq_right hbe, mul_comm, mul_smul],
      eq_neg_of_add_eq_zero_right hsum', smul_neg, neg_smul, neg_neg,
      inv_smul_smul₀ (ne_of_lt hct_e_neg)]
  have hcoord : basisCoord K w E B e = c₀ := basisCoord_eq hE hB he.1 hc₀_out hc₀_sum
  exact ⟨ct, hpos, hneg, hzero, hsub, he_neg, neg_pos.mpr (inv_lt_zero.mpr hct_e_neg),
    fun x hxB ↦ by simp [hcoord, c₀, show x ≠ e from fun h ↦ he.2 (h ▸ hxB)]⟩

/-- For a basis `B` of `Matroid.vectorMatroid K w E` and `e ∈ E \ B`, the positive part of the
anchored fundamental circuit `(vectorSignedMatroid K w E hE).anchoredFundCircuit e B` equals
`{b ∈ B | 0 < basisCoord K w E B e b}`. -/
theorem vectorSignedMatroid_anchoredFundCircuit_pos (hE : E.Finite)
    (hB : (Matroid.vectorMatroid K w E).IsBase B) (he : e ∈ E \ B) :
    ((vectorSignedMatroid K w E hE).anchoredFundCircuit e B).pos =
      {b ∈ B | 0 < basisCoord K w E B e b} := by
  obtain ⟨ct, hpos, hneg, hzero, hsub, he_neg, hinv_pos, hcoord⟩ :=
    exists_anchoredFundCircuit_witness hE hB he
  ext x; simp only [Set.mem_sep_iff]
  refine ⟨fun hxpos ↦ ?_, fun ⟨hxB, hxpos⟩ ↦ ?_⟩
  · have hxe : x ≠ e := fun h ↦ SignedSet.notMem_neg_of_mem_pos (h ▸ hxpos) he_neg
    have hxB : x ∈ B := (Set.mem_insert_iff.mp (hsub (Or.inl hxpos))).resolve_left hxe
    exact ⟨hxB, (hcoord x hxB).symm ▸ mul_pos (hpos x hxpos) hinv_pos⟩
  · have hctx_pos : 0 < ct x := pos_of_mul_pos_left (hcoord x hxB ▸ hxpos) hinv_pos.le
    exact (by_contra fun hxnot ↦ (ne_of_gt hctx_pos) (hzero x hxnot)).resolve_right
      fun hxneg ↦ hctx_pos.not_gt (hneg x hxneg)

/-- For a basis `B` of `Matroid.vectorMatroid K w E` and `e ∈ E \ B`, the negative part of the
anchored fundamental circuit `(vectorSignedMatroid K w E hE).anchoredFundCircuit e B` equals
`insert e {b ∈ B | basisCoord K w E B e b < 0}`. -/
theorem vectorSignedMatroid_anchoredFundCircuit_neg (hE : E.Finite)
    (hB : (Matroid.vectorMatroid K w E).IsBase B) (he : e ∈ E \ B) :
    ((vectorSignedMatroid K w E hE).anchoredFundCircuit e B).neg =
      insert e {b ∈ B | basisCoord K w E B e b < 0} := by
  obtain ⟨ct, hpos, hneg, hzero, hsub, he_neg, hinv_pos, hcoord⟩ :=
    exists_anchoredFundCircuit_witness hE hB he
  ext x; simp only [Set.mem_insert_iff, Set.mem_sep_iff]
  refine ⟨fun hxneg ↦ ?_, ?_⟩
  · by_cases hxe : x = e
    · exact Or.inl hxe
    · have hxB : x ∈ B := (Set.mem_insert_iff.mp (hsub (Or.inr hxneg))).resolve_left hxe
      exact Or.inr ⟨hxB, (hcoord x hxB).symm ▸ mul_neg_of_neg_of_pos (hneg x hxneg) hinv_pos⟩
  · rintro (rfl | ⟨hxB, hxneg⟩)
    · exact he_neg
    · have hctx_neg : ct x < 0 := neg_of_mul_neg_left (hcoord x hxB ▸ hxneg) hinv_pos.le
      exact (by_contra fun hxnot ↦ (ne_of_lt hctx_neg) (hzero x hxnot)).resolve_left
        fun hxpos ↦ (hpos x hxpos).not_gt hctx_neg

/-- **Conical-hull characterization of positive-support anchored fundamental circuits in a vector
oriented matroid**: `((vectorSignedMatroid K w E hE).anchoredFundCircuit e B).neg = {e}` holds if
and only if `B` is a basis of `Matroid.vectorMatroid K w E`, `e ∈ E \ B`, and `w e` belongs to
`PointedCone.hull K (w '' B)`. -/
theorem vectorSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff (hE : E.Finite) :
    ((vectorSignedMatroid K w E hE).anchoredFundCircuit e B).neg = {e} ↔
      (Matroid.vectorMatroid K w E).IsBase B ∧ e ∈ E \ B ∧
        w e ∈ (PointedCone.hull K (w '' B) : Set W) := by
  classical
  constructor
  · intro hneg
    have hdom := (SignedMatroid.anchoredFundCircuit_neg_eq_singleton_iff.mp hneg)
    have hB : (Matroid.vectorMatroid K w E).IsBase B := by
      simpa [vectorSignedMatroid_toMatroid_eq] using hdom.1
    have he : e ∈ E \ B := hdom.2.1
    have hneg_eq : insert e {b ∈ B | basisCoord K w E B e b < 0} = {e} :=
      vectorSignedMatroid_anchoredFundCircuit_neg hE hB he ▸ hneg
    have hnonneg : ∀ b ∈ B, 0 ≤ basisCoord K w E B e b := fun b hb ↦ by
      by_contra hlt
      have hb_mem : b ∈ ({e} : Set α) := hneg_eq ▸ Set.mem_insert_of_mem e ⟨hb, lt_of_not_ge hlt⟩
      exact he.2 (Set.mem_singleton_iff.mp hb_mem ▸ hb)
    obtain ⟨hout, hsum⟩ := basisCoord_spec (w := w) hE hB he.1
    have hBfin : B.Finite := hE.subset hB.subset_ground
    have hsupp_B : Function.support (basisCoord K w E B e) ⊆ (hBfin.toFinset : Set α) := by
      rw [hBfin.coe_toFinset]; exact fun x hx ↦ by_contra fun hxB ↦ hx (hout x hxB)
    rw [finsum_smul_eq_sum_of_support_subset hsupp_B w] at hsum
    exact ⟨hB, he, SetLike.mem_coe.mpr <| hsum ▸ Submodule.sum_mem _ fun b hb ↦
      PointedCone.smul_mem _ (hnonneg b (hBfin.mem_toFinset.mp hb))
        (PointedCone.subset_hull ⟨b, hBfin.mem_toFinset.mp hb, rfl⟩)⟩
  · rintro ⟨hB, he, hcone⟩
    rw [vectorSignedMatroid_anchoredFundCircuit_neg hE hB he]
    obtain ⟨f, hf_supp, hf_nn, hf_sum⟩ := PointedCone.mem_hull_set.mp (SetLike.mem_coe.mp hcone)
    have hBfin : B.Finite := hE.subset hB.subset_ground
    let d : α → K := fun x ↦ if x ∈ B then f (w x) else 0
    have hd_out : ∀ x ∉ B, d x = 0 := fun x hxB ↦ ite_eq_right hxB
    have hd_supp : Function.support d ⊆ (hBfin.toFinset : Set α) := by
      rw [hBfin.coe_toFinset]; exact fun x hx ↦ by_contra fun hxB ↦ hx (hd_out x hxB)
    have hd_sum : ∑ᶠ b, d b • w b = w e := by
      rw [finsum_smul_eq_sum_of_support_subset hd_supp w, ← hf_sum, Finsupp.sum,
        Finset.sum_congr rfl fun b hb ↦ (by simp [d, hBfin.mem_toFinset.mp hb] :
          d b • w b = f (w b) • w b),
        ← Finset.sum_image (f := fun y : W ↦ f y • y)
          (fun x hx y hy ↦ hB.indep.2.injOn (hBfin.mem_toFinset.mp hx) (hBfin.mem_toFinset.mp hy))]
      exact (Finset.sum_subset (fun y hy ↦ let ⟨b, hbB, hbw⟩ := hf_supp hy
          hbw ▸ Finset.mem_image_of_mem w (hBfin.mem_toFinset.mpr hbB))
        fun y _ hynot ↦ by rw [Finsupp.notMem_support_iff.mp hynot, zero_smul]).symm
    rw [basisCoord_eq hE hB he.1 hd_out hd_sum]
    ext x; simp only [Set.mem_insert_iff, Set.mem_sep_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim id fun ⟨hxB, hlt⟩ ↦ False.elim (hlt.not_ge (by simp [d, hxB, hf_nn])),
      Or.inl⟩
end AnchoredSignsAndCone
end VectorFundCircuitCone

/-! ### 3. Affine Lift, Affine Oriented Matroids, Convex Hulls, and Rank -/

section AffineSignedMatroid
variable {α : Type*}

section LiftDefs
variable {K V : Type*}

variable (K) in
/-- Homogeneous **affine lift** `x ↦ (v x, 1) ∈ V × K` of a point configuration `v : α → V`. -/
@[expose]
def affineLift [One K] (v : α → V) (x : α) : V × K := (v x, 1)

variable (K) in
/-- Unfolded definition of `OrientedMatroid.affineLift`. -/
theorem affineLift_def [One K] (v : α → V) : affineLift K v = fun x ↦ (v x, (1 : K)) := rfl

variable (K) in
@[simp, grind =]
theorem affineLift_apply [One K] (v : α → V) (x : α) : affineLift K v x = (v x, 1) := rfl

variable (K) in
@[simp, grind =]
theorem affineLift_fst [One K] (v : α → V) (x : α) : (affineLift K v x).1 = v x := rfl

variable (K) in
@[simp, grind =]
theorem affineLift_snd [One K] (v : α → V) (x : α) : (affineLift K v x).2 = 1 := rfl

/-- Linear independence of the homogeneous lift `affineLift K v` on `I : Set α` is equivalent to
affine independence of `v` on `I`. -/
@[simp, grind =]
theorem linearIndepOn_affineLift_iff [Ring K] [AddCommGroup V] [Module K V]
    {v : α → V} {I : Set α} :
    LinearIndepOn K (affineLift K v) I ↔ AffineIndepOn K v I := by
  classical
  rw [LinearIndepOn, AffineIndepOn, linearIndependent_iff', affineIndependent_iff]
  refine forall₂_congr fun s g ↦ ?_
  have hprod : ∑ i ∈ s, g i • affineLift K v (i : α) =
      (∑ i ∈ s, g i • v (i : α), ∑ i ∈ s, g i) := by ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hprod, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  exact ⟨fun h hsum0 hsumv ↦ h ⟨hsumv, hsum0⟩, fun h ⟨hsumv, hsum0⟩ ↦ h hsum0 hsumv⟩
end LiftDefs

section OrderedField
variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

variable (K) in
/-- The **affine signed-circuit oriented matroid** of a point configuration `v : α → V` on a
finite ground set `E : Set α` over a linearly ordered field `K`, defined via the homogeneous lift
`affineLift K v : α → V × K`. -/
@[expose]
def affineSignedMatroid (v : α → V) (E : Set α) (hE : E.Finite) : SignedMatroid α :=
  vectorSignedMatroid K (affineLift K v) E hE

variable (K) in
/-- Unfolded definition of `OrientedMatroid.affineSignedMatroid`. -/
theorem affineSignedMatroid_def (v : α → V) (E : Set α) (hE : E.Finite) :
    affineSignedMatroid K v E hE = vectorSignedMatroid K (affineLift K v) E hE := rfl

@[simp, grind =]
theorem affineSignedMatroid_ground (v : α → V) (E : Set α) (hE : E.Finite) :
    (affineSignedMatroid K v E hE).E = E := rfl

@[simp, grind =]
theorem affineSignedMatroid_isCircuit_iff {v : α → V} {E : Set α} {hE : E.Finite}
    {C : SignedSet α} :
    (affineSignedMatroid K v E hE).IsCircuit C ↔
      IsVectorSignedCircuit K (affineLift K v) E C := Iff.rfl

/-- Underlying unoriented matroid of `affineSignedMatroid K v E hE`. -/
theorem affineSignedMatroid_toMatroid_eq (v : α → V) (E : Set α) (hE : E.Finite) :
    (affineSignedMatroid K v E hE).toMatroid = Matroid.vectorMatroid K (affineLift K v) E :=
  vectorSignedMatroid_toMatroid_eq K (affineLift K v) E hE

/-- Independence in `(affineSignedMatroid K v E hE).toMatroid` is equivalent to `I ⊆ E` and
`AffineIndepOn K v I`. -/
@[grind =]
theorem affineSignedMatroid_indep_iff {v : α → V} {E I : Set α} (hE : E.Finite) :
    (affineSignedMatroid K v E hE).toMatroid.Indep I ↔ I ⊆ E ∧ AffineIndepOn K v I := by
  rw [affineSignedMatroid_toMatroid_eq, Matroid.vectorMatroid_indep_iff_linearIndepOn,
    linearIndepOn_affineLift_iff]

/-- **Convex-hull characterization of positive-support anchored fundamental circuits in an affine
oriented matroid**: `((affineSignedMatroid K v E hE).anchoredFundCircuit e B).neg = {e}` holds if
and only if `B` is a basis of `(affineSignedMatroid K v E hE).toMatroid`, `e ∈ E \ B`, and
`v e ∈ convexHull K (v '' B)`. -/
theorem affineSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff {v : α → V} {E B : Set α}
    {e : α} (hE : E.Finite) :
    ((affineSignedMatroid K v E hE).anchoredFundCircuit e B).neg = {e} ↔
      (affineSignedMatroid K v E hE).toMatroid.IsBase B ∧ e ∈ E \ B ∧
        v e ∈ convexHull K (v '' B) := by
  classical
  rw [affineSignedMatroid_def, vectorSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff hE,
    ← vectorSignedMatroid_toMatroid_eq K (affineLift K v) E hE]
  refine and_congr_right fun hB ↦ and_congr_right fun _ ↦ ?_
  have hBfin : B.Finite := hE.subset hB.subset_ground
  constructor
  · intro hcone
    obtain ⟨f, hf_supp, hf_nn, hf_sum⟩ := PointedCone.mem_hull_set.mp (SetLike.mem_coe.mp hcone)
    let _ : Fintype f.support := Finset.fintypeCoeSort f.support
    have h1 : ∑ x ∈ f.support, f x • x.1 = v e := by
      have hfst := congr_arg Prod.fst hf_sum; rwa [Finsupp.sum, Prod.fst_sum] at hfst
    have h2'' : ∑ x ∈ f.support, f x = 1 := by
      have hsnd0 := congr_arg Prod.snd hf_sum
      rw [Finsupp.sum, Prod.snd_sum, affineLift_snd] at hsnd0; rw [← hsnd0]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      obtain ⟨b, _, hb_eq⟩ := hf_supp hx
      rw [Prod.smul_snd, (congr_arg Prod.snd hb_eq).symm.trans (affineLift_snd K v b),
        smul_eq_mul, mul_one]
    exact mem_convexHull_of_exists_fintype (fun z : f.support ↦ f z.val)
      (fun z : f.support ↦ z.val.1) (fun z ↦ hf_nn z.val) (by rwa [← Finset.sum_attach] at h2'')
      (fun z ↦ let ⟨b, hbB, hb_eq⟩ := hf_supp z.property; ⟨b, hbB, congr_arg Prod.fst hb_eq⟩)
      (by rwa [← Finset.sum_attach] at h1)
  · intro hconv
    have himg_fin : (v '' B).Finite := hBfin.image v
    obtain ⟨μ, hμ_nn, hμ_sum, hμ_comb⟩ := Finset.mem_convexHull'.mp
      (himg_fin.coe_toFinset.symm ▸ hconv : v e ∈ convexHull K (himg_fin.toFinset : Set V))
    have hinj_fin : ∀ x ∈ hBfin.toFinset, ∀ y ∈ hBfin.toFinset, v x = v y → x = y := by
      have hB_ind : (affineSignedMatroid K v E hE).toMatroid.Indep B :=
        (affineSignedMatroid_def K v E hE).symm ▸ hB.indep
      exact fun x hx y hy ↦ ((affineSignedMatroid_indep_iff hE).mp hB_ind).2.injOn
        (hBfin.mem_toFinset.mp hx) (hBfin.mem_toFinset.mp hy)
    have himg_eq : hBfin.toFinset.image v = himg_fin.toFinset := by ext; simp
    have hv_bij : ∑ b ∈ hBfin.toFinset, μ (v b) • affineLift K v b = (v e, 1) := by
      ext
      · simp only [Prod.fst_sum, Prod.smul_fst, affineLift_fst]
        rw [← Finset.sum_image (f := fun u ↦ μ u • u) hinj_fin, himg_eq, hμ_comb]
      · simp only [Prod.snd_sum, Prod.smul_snd, affineLift_snd, smul_eq_mul, mul_one]
        rw [← Finset.sum_image (f := μ) hinj_fin, himg_eq, hμ_sum]
    rw [SetLike.mem_coe, affineLift_apply, ← hv_bij]
    exact Submodule.sum_mem _ fun b hb ↦ PointedCone.smul_mem _
      (hμ_nn (v b) (himg_fin.mem_toFinset.mpr ⟨b, hBfin.mem_toFinset.mp hb, rfl⟩))
      (PointedCone.subset_hull ⟨b, hBfin.mem_toFinset.mp hb, rfl⟩)

/-- When `V` is finite-dimensional over `K` and `affineSpan K (v '' E) = ⊤`, the rank of
`(affineSignedMatroid K v E hE).toMatroid` equals `Module.finrank K V + 1`. -/
theorem affineSignedMatroid_rank_eq [FiniteDimensional K V] {v : α → V} {E : Set α}
    (hE : E.Finite) (hspan : affineSpan K (v '' E) = ⊤) :
    (affineSignedMatroid K v E hE).toMatroid.rank = Module.finrank K V + 1 := by
  rw [affineSignedMatroid_toMatroid_eq, Matroid.vectorMatroid_rank_eq_finrank]
  have htop : Submodule.span K (affineLift K v '' E) = ⊤ := by
    obtain ⟨_, ⟨x₀, hx₀E, rfl⟩⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top K V V hspan
    have hvsub_eq := vectorSpan_eq_span_vsub_set_right K (Set.mem_image_of_mem v hx₀E)
    rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top K V V hspan] at hvsub_eq
    have hle : (⊤ : Submodule K V) ≤
        (Submodule.span K (affineLift K v '' E)).comap (LinearMap.inl K V K) := by
      rw [hvsub_eq, Submodule.span_le]
      rintro _ ⟨_, ⟨x, hxE, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.inl_apply,
        show (v x -ᵥ v x₀, (0 : K)) = affineLift K v x - affineLift K v x₀ by
          ext <;> simp [vsub_eq_sub]]
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨x, hxE, rfl⟩) (Submodule.subset_span ⟨x₀, hx₀E, rfl⟩)
    refine Submodule.eq_top_iff'.mpr fun ⟨u, t⟩ ↦ ?_
    rw [show (u, t) = (u - t • v x₀, (0 : K)) + t • affineLift K v x₀ by ext <;> simp]
    exact Submodule.add_mem _ (hle Submodule.mem_top)
      (Submodule.smul_mem _ t (Submodule.subset_span ⟨x₀, hx₀E, rfl⟩))
  rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self]

/-- When `V` is finite-dimensional over `K` and `affineSpan K (v '' E) = ⊤`, a subset `B` is a
basis of `(affineSignedMatroid K v E hE).toMatroid` if and only if `B ⊆ E`, `AffineIndepOn K v B`,
and `B.ncard = Module.finrank K V + 1`. -/
theorem affineSignedMatroid_isBase_iff [FiniteDimensional K V] {v : α → V} {E B : Set α}
    (hE : E.Finite) (hspan : affineSpan K (v '' E) = ⊤) :
    (affineSignedMatroid K v E hE).toMatroid.IsBase B ↔
      B ⊆ E ∧ AffineIndepOn K v B ∧ B.ncard = Module.finrank K V + 1 := by
  let M := (affineSignedMatroid K v E hE).toMatroid
  refine ⟨fun hB ↦ ⟨hB.subset_ground, ((affineSignedMatroid_indep_iff hE).mp hB.indep).2,
    by rw [hB.ncard_eq_rank, affineSignedMatroid_rank_eq hE hspan]⟩, fun ⟨hBE, hind, hcard⟩ ↦ ?_⟩
  have hBfin : B.Finite := hE.subset hBE
  have hMind : M.Indep B := (affineSignedMatroid_indep_iff hE).mpr ⟨hBE, hind⟩
  exact hMind.isBase_of_eRk_ge hBfin <| by
    rw [← M.cast_rank_eq, affineSignedMatroid_rank_eq hE hspan, ← hcard,
      hMind.eRk_eq_encard, hBfin.cast_ncard_eq]
end OrderedField
end AffineSignedMatroid

/-! ### 4. Concrete Planar Witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section PlaneWitnesses

/-- Positive planar witness basis `B₁ = {(-1, 0), (1, -1), (1, 1)}` containing the origin in its
convex hull in `ℝ²`. -/
@[expose]
noncomputable def originHullPlaneBasis : Set (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, -1], WithLp.toLp 2 ![1, 1]}

/-- Unfolded definition of `OrientedMatroid.originHullPlaneBasis`. -/
theorem originHullPlaneBasis_def : originHullPlaneBasis =
    {WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, -1], WithLp.toLp 2 ![1, 1]} := rfl

/-- Ground set `E₁ = insert 0 B₁` for the positive planar witness. -/
@[expose]
noncomputable def originHullPlaneGround : Set (EuclideanSpace ℝ (Fin 2)) :=
  insert 0 originHullPlaneBasis

/-- Unfolded definition of `OrientedMatroid.originHullPlaneGround`. -/
theorem originHullPlaneGround_def : originHullPlaneGround = insert 0 originHullPlaneBasis := rfl

/-- Finiteness of `originHullPlaneGround`. -/
theorem originHullPlaneGround_finite : originHullPlaneGround.Finite :=
  (((Set.finite_singleton _).insert _).insert _).insert 0

/-- Negative planar witness basis `B₂ = {(1, 0), (2, 0), (1, 1)}` strictly separated from the
origin in `ℝ²`. -/
@[expose]
noncomputable def shiftedPlaneBasis : Set (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![1, 1]}

/-- Unfolded definition of `OrientedMatroid.shiftedPlaneBasis`. -/
theorem shiftedPlaneBasis_def : shiftedPlaneBasis =
    {WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![1, 1]} := rfl

/-- Ground set `E₂ = insert 0 B₂` for the shifted planar witness. -/
@[expose]
noncomputable def shiftedPlaneGround : Set (EuclideanSpace ℝ (Fin 2)) :=
  insert 0 shiftedPlaneBasis

/-- Unfolded definition of `OrientedMatroid.shiftedPlaneGround`. -/
theorem shiftedPlaneGround_def : shiftedPlaneGround = insert 0 shiftedPlaneBasis :=
  rfl

/-- Finiteness of `shiftedPlaneGround`. -/
theorem shiftedPlaneGround_finite : shiftedPlaneGround.Finite :=
  (((Set.finite_singleton _).insert _).insert _).insert 0

private lemma plane_triple_isBase_and_mem_sdiff {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hdet : (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) ≠ 0)
    (hp₁0 : p₁ 0 ≠ 0) (hp₂0 : p₂ 0 ≠ 0) (hp₃0 : p₃ 0 ≠ 0)
    (hfin : Set.Finite (insert 0 ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))))) :
    (affineSignedMatroid ℝ id
        (insert 0 ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))) hfin).toMatroid.IsBase
      {p₁, p₂, p₃} ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        insert 0 ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) \ {p₁, p₂, p₃} := by
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₁, p₂, p₃]
  have hrange : Set.range f = ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [f],
      fun h ↦ h.elim (fun h1 ↦ ⟨0, h1.symm⟩)
        (fun h23 ↦ h23.elim (fun h2 ↦ ⟨1, h2.symm⟩) (fun h3 ↦ ⟨2, h3.symm⟩))⟩
  have hli_pair : LinearIndependent ℝ ![p₂ - p₁, p₃ - p₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at h0 h1
    intro i; fin_cases i
    · exact (mul_eq_zero.mp (by linear_combination (p₃ 1 - p₁ 1) * h0 - (p₃ 0 - p₁ 0) * h1 :
        c 0 * ((p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0)) = 0)).resolve_right
        hdet
    · exact (mul_eq_zero.mp (by linear_combination (p₂ 0 - p₁ 0) * h1 - (p₂ 1 - p₁ 1) * h0 :
        c 1 * ((p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0)) = 0)).resolve_right
        hdet
  have haff : AffineIndependent ℝ f := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ f 0]
    let e : {x : Fin 3 // x ≠ 0} ≃ Fin 2 := ⟨fun x ↦ if x.val = 1 then 0 else 1,
      fun i ↦ if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩,
      fun ⟨⟨x, hlt⟩, hx⟩ ↦ by match x, hlt with | 0, _ => exact (hx rfl).elim | 1, _ | 2, _ => rfl,
      fun ⟨i, hlt⟩ ↦ by match i, hlt with | 0, _ | 1, _ => rfl⟩
    refine (linearIndependent_equiv' e ?_).mpr hli_pair
    ext ⟨⟨x, hlt⟩, hx⟩; match x, hlt with
    | 0, _ => exact (hx rfl).elim
    | 1, _ | 2, _ => simp [e, f, vsub_eq_sub]
  have hinj := haff.injective
  have h12 : p₁ ≠ p₂ := fun h ↦ absurd (@hinj 0 1 h) (by decide)
  have h13 : p₁ ≠ p₃ := fun h ↦ absurd (@hinj 0 2 h) (by decide)
  have h23 : p₂ ≠ p₃ := fun h ↦ absurd (@hinj 1 2 h) (by decide)
  have hcard : Set.ncard ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
  have hspanB : affineSpan ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    rw [← hrange, haff.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  have hspanE :
      affineSpan ℝ (id '' insert 0 ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))) = ⊤ := by
    rw [Set.image_id]; exact top_unique (hspanB ▸ affineSpan_mono ℝ (Set.subset_insert 0 _))
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ ({p₁, p₂, p₃} : Set _) := by
    rintro (h | h | h)
    exacts [hp₁0 (congr_arg (· 0) h).symm, hp₂0 (congr_arg (· 0) h).symm,
      hp₃0 (congr_arg (· 0) h).symm]
  exact ⟨(affineSignedMatroid_isBase_iff hfin hspanE).mpr ⟨Set.subset_insert 0 _,
    hrange ▸ haff.affineIndepOn_id, by rwa [finrank_euclideanSpace_fin]⟩,
    Set.mem_insert 0 _, h0_not⟩

/-- **Positive planar witness**: for `B₁ = {(-1, 0), (1, -1), (1, 1)}`, the anchored fundamental
circuit of `0` in `affineSignedMatroid ℝ id originHullPlaneGround originHullPlaneGround_finite`
has negative part `{0}`. -/
theorem originHullPlane_anchoredFundCircuit_neg :
    ((affineSignedMatroid ℝ id originHullPlaneGround
        originHullPlaneGround_finite).anchoredFundCircuit 0 originHullPlaneBasis).neg = {0} := by
  obtain ⟨hB, he⟩ := plane_triple_isBase_and_mem_sdiff
    (by simp; norm_num) (by simp) (by simp) (by simp) originHullPlaneGround_finite
  refine (affineSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff
    originHullPlaneGround_finite).mpr ⟨hB, he, ?_⟩
  rw [Set.image_id]
  refine mem_convexHull_of_exists_fintype (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ)
    ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, -1], WithLp.toLp 2 ![1, 1]]
    (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
    (fun i ↦ by fin_cases i <;> simp [originHullPlaneBasis_def]) ?_
  ext j; fin_cases j
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]

/-- `shiftedPlaneBasis = {(1, 0), (2, 0), (1, 1)}` is a basis of
`(affineSignedMatroid ℝ id shiftedPlaneGround shiftedPlaneGround_finite).toMatroid` avoiding
`0`. -/
theorem shiftedPlane_isBase_and_mem_sdiff :
    (affineSignedMatroid ℝ id shiftedPlaneGround
        shiftedPlaneGround_finite).toMatroid.IsBase shiftedPlaneBasis ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ shiftedPlaneGround \ shiftedPlaneBasis :=
  plane_triple_isBase_and_mem_sdiff (by simp; norm_num) (by simp) (by simp) (by simp)
    shiftedPlaneGround_finite

/-- **Negative planar witness**: for `B₂ = {(1, 0), (2, 0), (1, 1)}`, the anchored fundamental
circuit of `0` in `affineSignedMatroid ℝ id shiftedPlaneGround shiftedPlaneGround_finite` has
negative part distinct from `{0}`. -/
theorem shiftedPlane_anchoredFundCircuit_neg_ne :
    ((affineSignedMatroid ℝ id shiftedPlaneGround
        shiftedPlaneGround_finite).anchoredFundCircuit 0 shiftedPlaneBasis).neg ≠ {0} := by
  rw [Ne, affineSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff]
  rintro ⟨_, _, hconv⟩
  rw [Set.image_id] at hconv
  have hhalf : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0} := fun x hx y hy _ _ ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith
  have h0_ge := convexHull_min (by rintro x (rfl | rfl | rfl) <;> simp) hhalf hconv
  simp at h0_ge; linarith
end PlaneWitnesses
end OrientedMatroid
