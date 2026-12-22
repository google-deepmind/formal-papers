module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Combination

/-!
# Quadratic McCormick Envelopes and Box-Lifted Polytope Representations

Domain-agnostic convex-optimization infrastructure for the scalar quadratic McCormick envelope on a
compact interval, finite extreme-point convex-hull representations, multilinear box-lift vertices in
`ℝ⁶` and `ℝ⁴`, and factorized-weight marginal linking identities.

## Main definitions

- `PaperLib.Optimization.IsQuadEnvelope`: scalar quadratic convex envelope predicate on
  `[xLo, xHi]`.
- `PaperLib.Optimization.IsExtremePointRep`: finite extreme-point convex-hull representation over
  a family `v : ι → E`.
- `PaperLib.Optimization.boxEndpoint`: binary endpoint selector `Fin 2 → ℝ` for `[a, b]`.
- `PaperLib.Optimization.boxLiftVertex`: `4|ι|` box-lifted polytope vertices in `ℝ⁶`.
- `PaperLib.Optimization.trilinearBoxVertex`: eight-corner trilinear box-lift vertices in `ℝ⁴`.

## Main results

- **Quadratic McCormick convex envelope**: `PaperLib.Optimization.isQuadEnvelope_def`,
  `PaperLib.Optimization.isQuadEnvelope_iff`, `PaperLib.Optimization.IsQuadEnvelope.sq_le`,
  `PaperLib.Optimization.IsQuadEnvelope.le_secant`,
  `PaperLib.Optimization.IsQuadEnvelope.nonneg`, `PaperLib.Optimization.isQuadEnvelope_self`,
  `PaperLib.Optimization.IsQuadEnvelope.min_sq_le`,
  `PaperLib.Optimization.IsQuadEnvelope.le_max_sq`,
  `PaperLib.Optimization.IsQuadEnvelope.sq_le_and_le_sq_of_nonneg`,
  `PaperLib.Optimization.IsQuadEnvelope.sq_le_and_le_sq_of_nonpos`,
  `PaperLib.Optimization.convex_isQuadEnvelope`, `PaperLib.Optimization.convexHull_quadGraph_eq`.
- **Extreme-point representations**: `PaperLib.Optimization.isExtremePointRep_def`,
  `PaperLib.Optimization.isExtremePointRep_iff`, `PaperLib.Optimization.isExtremePointRep_self`,
  `PaperLib.Optimization.convex_isExtremePointRep`,
  `PaperLib.Optimization.isExtremePointRep_iff_mem_convexHull`.
- **Box endpoints, box-lifted vertices, and trilinear envelopes**:
  `PaperLib.Optimization.boxEndpoint_def`, `PaperLib.Optimization.boxEndpoint_zero`,
  `PaperLib.Optimization.boxEndpoint_one`, `PaperLib.Optimization.boxEndpoint_mem_Icc`,
  `PaperLib.Optimization.isExtremePointRep_boxEndpoint_iff`,
  `PaperLib.Optimization.boxLiftVertex_def`, `PaperLib.Optimization.boxLiftVertex_apply`,
  `PaperLib.Optimization.boxLiftVertex_factorized_sum`,
  `PaperLib.Optimization.exists_factorized_boxLiftVertex_rep`,
  `PaperLib.Optimization.boxLiftVertex_rep`,
  `PaperLib.Optimization.convex_convexHull_boxLiftVertex`,
  `PaperLib.Optimization.trilinearBoxVertex_def`, `PaperLib.Optimization.trilinearBoxVertex_apply`,
  `PaperLib.Optimization.trilinearBoxVertex_factorized_sum`,
  `PaperLib.Optimization.exists_factorized_trilinearBoxVertex_rep`,
  `PaperLib.Optimization.trilinearBoxVertex_rep`,
  `PaperLib.Optimization.convex_convexHull_trilinearBoxVertex`,
  `PaperLib.Optimization.boxLift_marginal_linking_eq_zero`,
  `PaperLib.Optimization.trilinearBox_marginal_linking_eq_zero`.
- **Sharpness and counterexamples**: `PaperLib.Optimization.not_min_sq_le_at_zero`,
  `PaperLib.Optimization.quadEnvelope_min_sq_counterexample` (additional non-vacuity and sharpness
  witnesses are verified as `private` theorems).

## References

- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs: Part I —
  Convex underestimating problems*, Mathematical Programming 10 (1976), 147–175,
  doi:10.1007/bf01580665.
- F. A. Al-Khayyal and J. E. Falk, *Jointly Constrained Biconvex Programming*, Mathematics of
  Operations Research 8 (1983), 273–286, doi:10.1287/moor.8.2.273.
- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer (2002), doi:10.1007/978-1-4757-3532-1,
  ISBN 9781441952356.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  doi:10.1515/9781400873173, ISBN 0-691-08069-0.
* Mohammad Rasoul Narimani, Daniel K. Molzahn, Katherine R. Davis, Mariesa L. Crow, *Tightening
  QC Relaxations of AC Optimal Power Flow through Improved Linear Convex Envelopes*,
  arXiv:2310.14463 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### Quadratic McCormick convex envelopes -/

section QuadEnvelope

/-- Quadratic convex envelope predicate on `[xLo, xHi]`: a pair `(x, w)` satisfies
`x ^ 2 ≤ w` and `w ≤ (xLo + xHi) * x - xLo * xHi`. -/
@[expose] def IsQuadEnvelope (xLo xHi x w : ℝ) : Prop :=
  x ^ 2 ≤ w ∧ w ≤ (xLo + xHi) * x - xLo * xHi

/-- Definitional equality for `IsQuadEnvelope`. -/
theorem isQuadEnvelope_def (xLo xHi x w : ℝ) :
    IsQuadEnvelope xLo xHi x w = (x ^ 2 ≤ w ∧ w ≤ (xLo + xHi) * x - xLo * xHi) := rfl

/-- Logical equivalence unfolding `IsQuadEnvelope`. -/
@[simp, grind =]
theorem isQuadEnvelope_iff (xLo xHi x w : ℝ) :
    IsQuadEnvelope xLo xHi x w ↔ x ^ 2 ≤ w ∧ w ≤ (xLo + xHi) * x - xLo * xHi := Iff.rfl

/-- Lower parabolic bound `x ^ 2 ≤ w` implied by `IsQuadEnvelope`. -/
theorem IsQuadEnvelope.sq_le {xLo xHi x w : ℝ} (h : IsQuadEnvelope xLo xHi x w) :
    x ^ 2 ≤ w := h.1

/-- Upper secant bound `w ≤ (xLo + xHi) * x - xLo * xHi` implied by `IsQuadEnvelope`. -/
theorem IsQuadEnvelope.le_secant {xLo xHi x w : ℝ} (h : IsQuadEnvelope xLo xHi x w) :
    w ≤ (xLo + xHi) * x - xLo * xHi := h.2

/-- Every point in a quadratic convex envelope satisfies `0 ≤ w`. -/
theorem IsQuadEnvelope.nonneg {xLo xHi x w : ℝ} (h : IsQuadEnvelope xLo xHi x w) :
    0 ≤ w := (sq_nonneg x).trans h.1

/-- Every point `(x, x ^ 2)` on the quadratic graph over `x ∈ [xLo, xHi]` lies in the quadratic
convex envelope. -/
theorem isQuadEnvelope_self {xLo xHi x : ℝ} (hx : x ∈ Set.Icc xLo xHi) :
    IsQuadEnvelope xLo xHi x (x ^ 2) := by
  refine ⟨le_rfl, ?_⟩
  have hprod : 0 ≤ (x - xLo) * (xHi - x) := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  linarith

/-- Endpoint lower value bound for `IsQuadEnvelope`: when `[xLo, xHi]` does not straddle `0`
(`0 ≤ xLo ∨ xHi ≤ 0`), every `x ∈ [xLo, xHi]` and `w` satisfying `IsQuadEnvelope xLo xHi x w`
satisfies `min (xLo ^ 2) (xHi ^ 2) ≤ w`. -/
theorem IsQuadEnvelope.min_sq_le {xLo xHi x w : ℝ} (hx : x ∈ Set.Icc xLo xHi)
    (hw : IsQuadEnvelope xLo xHi x w) (hsign : 0 ≤ xLo ∨ xHi ≤ 0) :
    min (xLo ^ 2) (xHi ^ 2) ≤ w := by
  rcases hsign with hxLo | hxHi
  · have hsq : xLo ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
    exact (min_le_left _ _).trans (hsq.trans hw.sq_le)
  · have hsq : xHi ^ 2 ≤ x ^ 2 := by nlinarith [hx.2]
    exact (min_le_right _ _).trans (hsq.trans hw.sq_le)

/-- Upper value bound for `IsQuadEnvelope`: for every `x ∈ [xLo, xHi]` and `w` satisfying
`IsQuadEnvelope xLo xHi x w`, `w ≤ max (xLo ^ 2) (xHi ^ 2)`. -/
theorem IsQuadEnvelope.le_max_sq {xLo xHi x w : ℝ} (hx : x ∈ Set.Icc xLo xHi)
    (hw : IsQuadEnvelope xLo xHi x w) :
    w ≤ max (xLo ^ 2) (xHi ^ 2) := by
  rcases le_total 0 (xLo + xHi) with hsum | hsum
  · have hhi : (xLo + xHi) * x - xLo * xHi ≤ xHi ^ 2 := by nlinarith [hx.2]
    exact (hw.le_secant.trans hhi).trans (le_max_right _ _)
  · have hlo : (xLo + xHi) * x - xLo * xHi ≤ xLo ^ 2 := by nlinarith [hx.1]
    exact (hw.le_secant.trans hlo).trans (le_max_left _ _)

/-- Nonnegative-interval value bounds for `IsQuadEnvelope`: when `0 ≤ xLo` and `x ∈ [xLo, xHi]`,
`xLo ^ 2 ≤ w ∧ w ≤ xHi ^ 2`. -/
theorem IsQuadEnvelope.sq_le_and_le_sq_of_nonneg {xLo xHi x w : ℝ} (hx : x ∈ Set.Icc xLo xHi)
    (hw : IsQuadEnvelope xLo xHi x w) (hxLo : 0 ≤ xLo) :
    xLo ^ 2 ≤ w ∧ w ≤ xHi ^ 2 := by
  have hlo : xLo ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
  have hsum : 0 ≤ xLo + xHi := by linarith [hx.1, hx.2]
  have hhi : (xLo + xHi) * x - xLo * xHi ≤ xHi ^ 2 := by nlinarith [hx.2]
  exact ⟨hlo.trans hw.sq_le, hw.le_secant.trans hhi⟩

/-- Nonpositive-interval value bounds for `IsQuadEnvelope`: when `xHi ≤ 0` and `x ∈ [xLo, xHi]`,
`xHi ^ 2 ≤ w ∧ w ≤ xLo ^ 2`. -/
theorem IsQuadEnvelope.sq_le_and_le_sq_of_nonpos {xLo xHi x w : ℝ} (hx : x ∈ Set.Icc xLo xHi)
    (hw : IsQuadEnvelope xLo xHi x w) (hxHi : xHi ≤ 0) :
    xHi ^ 2 ≤ w ∧ w ≤ xLo ^ 2 := by
  have hhi : xHi ^ 2 ≤ x ^ 2 := by nlinarith [hx.2]
  have hsum : xLo + xHi ≤ 0 := by linarith [hx.1, hx.2]
  have hlo : (xLo + xHi) * x - xLo * xHi ≤ xLo ^ 2 := by nlinarith [hx.1]
  exact ⟨hhi.trans hw.sq_le, hw.le_secant.trans hlo⟩

/-- The quadratic convex envelope region `{(x, w) | xLo ≤ x ≤ xHi ∧ IsQuadEnvelope xLo xHi x w}`
is convex in `ℝ × ℝ`. -/
theorem convex_isQuadEnvelope (xLo xHi : ℝ) :
    Convex ℝ {p : ℝ × ℝ | xLo ≤ p.1 ∧ p.1 ≤ xHi ∧ IsQuadEnvelope xLo xHi p.1 p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, isQuadEnvelope_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hp hq ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc xLo = (a + b) * xLo := by rw [hab, one_mul]
      _ = a * xLo + b * xLo := by ring
      _ ≤ a * p.1 + b * q.1 :=
        add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
  · calc a * p.1 + b * q.1
        ≤ a * xHi + b * xHi :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2.1 ha) (mul_le_mul_of_nonneg_left hq.2.1 hb)
      _ = (a + b) * xHi := by ring
      _ = xHi := by rw [hab, one_mul]
  · have hquad : (a * p.1 + b * q.1) ^ 2 =
        (a + b) * (a * p.1 ^ 2 + b * q.1 ^ 2) - a * b * (p.1 - q.1) ^ 2 := by ring
    rw [hquad, hab, one_mul]
    have hnonneg : 0 ≤ a * b * (p.1 - q.1) ^ 2 := by positivity
    have hcomb : a * p.1 ^ 2 + b * q.1 ^ 2 ≤ a * p.2 + b * q.2 :=
      add_le_add (mul_le_mul_of_nonneg_left hp.2.2.1 ha) (mul_le_mul_of_nonneg_left hq.2.2.1 hb)
    linarith
  · have hsec : a * ((xLo + xHi) * p.1 - xLo * xHi) + b * ((xLo + xHi) * q.1 - xLo * xHi) =
        (xLo + xHi) * (a * p.1 + b * q.1) - (a + b) * (xLo * xHi) := by ring
    have hcomb : a * p.2 + b * q.2 ≤
        a * ((xLo + xHi) * p.1 - xLo * xHi) + b * ((xLo + xHi) * q.1 - xLo * xHi) :=
      add_le_add (mul_le_mul_of_nonneg_left hp.2.2.2 ha) (mul_le_mul_of_nonneg_left hq.2.2.2 hb)
    rw [hsec, hab, one_mul] at hcomb
    exact hcomb

/-- Exact convex hull of the quadratic graph: for `xLo ≤ xHi`, the convex hull of
`{(x, x ^ 2) | xLo ≤ x ≤ xHi}` in `ℝ × ℝ` equals the quadratic convex envelope region
`{(x, w) | xLo ≤ x ≤ xHi ∧ IsQuadEnvelope xLo xHi x w}`. -/
theorem convexHull_quadGraph_eq {xLo xHi : ℝ} (h : xLo ≤ xHi) :
    convexHull ℝ {p : ℝ × ℝ | xLo ≤ p.1 ∧ p.1 ≤ xHi ∧ p.2 = p.1 ^ 2} =
      {p : ℝ × ℝ | xLo ≤ p.1 ∧ p.1 ≤ xHi ∧ IsQuadEnvelope xLo xHi p.1 p.2} := by
  let G : Set (ℝ × ℝ) := {p : ℝ × ℝ | xLo ≤ p.1 ∧ p.1 ≤ xHi ∧ p.2 = p.1 ^ 2}
  refine Set.Subset.antisymm (convexHull_min (fun p hp ↦ ?_) (convex_isQuadEnvelope xLo xHi)) ?_
  · exact ⟨hp.1, hp.2.1, hp.2.2 ▸ isQuadEnvelope_self ⟨hp.1, hp.2.1⟩⟩
  · rintro ⟨x, w⟩ ⟨hxLo, hxHi, hw⟩
    rcases h.eq_or_lt with rfl | hlt
    · have hw_eq : w = x ^ 2 := le_antisymm (by nlinarith [hw.le_secant]) hw.sq_le
      exact subset_convexHull ℝ G ⟨hxLo, hxHi, hw_eq⟩
    · have hpLo : (xLo, xLo ^ 2) ∈ convexHull ℝ G :=
        subset_convexHull ℝ G ⟨le_rfl, h, rfl⟩
      have hpHi : (xHi, xHi ^ 2) ∈ convexHull ℝ G :=
        subset_convexHull ℝ G ⟨h, le_rfl, rfl⟩
      have hpMid : (x, x ^ 2) ∈ convexHull ℝ G :=
        subset_convexHull ℝ G ⟨hxLo, hxHi, rfl⟩
      have hden : 0 < xHi - xLo := sub_pos.mpr hlt
      let t : ℝ := (x - xLo) / (xHi - xLo)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxLo) hden.le
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
      have hsec_mem : (1 - t) • (xLo, xLo ^ 2) + t • (xHi, xHi ^ 2) ∈ convexHull ℝ G :=
        (convex_convexHull ℝ G) hpLo hpHi ht1 ht0 (sub_add_cancel 1 t)
      have hsec_eq :
          (1 - t) • (xLo, xLo ^ 2) + t • (xHi, xHi ^ 2) =
            (x, (xLo + xHi) * x - xLo * xHi) := by
        ext <;> dsimp [t] <;> field_simp [hden.ne'] <;> ring
      rw [hsec_eq] at hsec_mem
      rcases eq_or_lt_of_le (hw.sq_le.trans hw.le_secant) with hflat | hgap
      · have hw_eq : w = x ^ 2 := le_antisymm (hw.le_secant.trans hflat.symm.le) hw.sq_le
        simpa [hw_eq] using hpMid
      · let α : ℝ := ((xLo + xHi) * x - xLo * xHi - w) / ((xLo + xHi) * x - xLo * xHi - x ^ 2)
        let β : ℝ := (w - x ^ 2) / ((xLo + xHi) * x - xLo * xHi - x ^ 2)
        have hgap_pos : 0 < (xLo + xHi) * x - xLo * xHi - x ^ 2 := sub_pos.mpr hgap
        have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hw.le_secant) hgap_pos.le
        have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hw.sq_le) hgap_pos.le
        have hαβ : α + β = 1 := by
          dsimp [α, β]
          field_simp [hgap_pos.ne']
          ring
        have hcomb :
            α • (x, x ^ 2) + β • (x, (xLo + xHi) * x - xLo * xHi) = (x, w) := by
          ext
          · dsimp [α, β]; field_simp [hgap_pos.ne']; ring
          · dsimp [α, β]; field_simp [hgap_pos.ne']; ring
        rw [← hcomb]
        exact (convex_convexHull ℝ G) hpMid hsec_mem hα0 hβ0 hαβ

end QuadEnvelope

/-! ### Extreme-point convex-hull representations -/

section ExtremePointRep

/-- An element `x` admits an *extreme-point convex-hull representation* over a finite indexed
family `v : ι → E` if there exist nonnegative weights `lam : ι → ℝ` summing to `1` such that
`∑ k, lam k • v k = x`. -/
@[expose] def IsExtremePointRep {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) (x : E) : Prop :=
  ∃ lam : ι → ℝ, (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ ∑ k, lam k • v k = x

/-- Definitional equality for `IsExtremePointRep`. -/
theorem isExtremePointRep_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) (x : E) :
    IsExtremePointRep v x =
      (∃ lam : ι → ℝ, (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ ∑ k, lam k • v k = x) := rfl

/-- Logical equivalence unfolding `IsExtremePointRep`. -/
@[grind =]
theorem isExtremePointRep_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) (x : E) :
    IsExtremePointRep v x ↔
      ∃ lam : ι → ℝ, (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ ∑ k, lam k • v k = x := Iff.rfl

/-- Every vertex `v k₀` admits an extreme-point representation over `v`. -/
theorem isExtremePointRep_self {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) (k₀ : ι) :
    IsExtremePointRep v (v k₀) := by
  classical
  refine ⟨fun k ↦ if k = k₀ then 1 else 0, fun k ↦ by dsimp; split_ifs <;> norm_num, by simp, ?_⟩
  simp [ite_smul]

/-- The set of points admitting an extreme-point representation over `v` is convex. -/
theorem convex_isExtremePointRep {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) :
    Convex ℝ {x : E | IsExtremePointRep v x} := by
  rintro x ⟨lam₁, h₁0, h₁1, h₁x⟩ y ⟨lam₂, h₂0, h₂1, h₂y⟩ a b ha hb hab
  refine ⟨fun k ↦ a * lam₁ k + b * lam₂ k,
    fun k ↦ add_nonneg (mul_nonneg ha (h₁0 k)) (mul_nonneg hb (h₂0 k)), ?_, ?_⟩
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, h₁1, h₂1, mul_one, hab]
  · simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, h₁x, h₂y]

end ExtremePointRep

section ExtremePointRepGroup

/-- Over a real vector space (`[AddCommGroup E] [Module ℝ E]`), admitting an extreme-point
representation over `v` is equivalent to belonging to `convexHull ℝ (Set.range v)`. -/
theorem isExtremePointRep_iff_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) (x : E) :
    IsExtremePointRep v x ↔ x ∈ convexHull ℝ (Set.range v) := by
  classical
  constructor
  · rintro ⟨lam, hlam0, hlam1, hlamx⟩
    exact mem_convexHull_of_exists_fintype lam v hlam0 hlam1 (fun k ↦ Set.mem_range_self k) hlamx
  · rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq]
    rintro ⟨s, w, hw0, hw1, rfl⟩
    refine ⟨fun k ↦ if k ∈ s then w k else 0,
      fun k ↦ by dsimp; split_ifs with hk <;> [exact hw0 k hk; exact le_rfl], ?_, ?_⟩
    · rw [Finset.sum_ite_mem, Finset.univ_inter, hw1]
    · rw [Finset.affineCombination_eq_linear_combination s v w hw1]
      simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]

end ExtremePointRepGroup

/-! ### Box endpoints, box-lifted polytope vertices, and marginal linking -/

section BoxLift

/-- Binary endpoint selector `Fin 2 → ℝ` for an interval `[a, b]`, returning `a` at `0` and `b`
at `1`. -/
@[expose] def boxEndpoint (a b : ℝ) (i : Fin 2) : ℝ := if i = 0 then a else b

/-- Definitional equality for `boxEndpoint`. -/
theorem boxEndpoint_def (a b : ℝ) :
    boxEndpoint a b = fun i : Fin 2 ↦ if i = 0 then a else b := rfl

/-- Evaluation of `boxEndpoint` at `0`. -/
@[simp, grind =]
theorem boxEndpoint_zero (a b : ℝ) : boxEndpoint a b 0 = a := rfl

/-- Evaluation of `boxEndpoint` at `1`. -/
@[simp, grind =]
theorem boxEndpoint_one (a b : ℝ) : boxEndpoint a b 1 = b := rfl

/-- Every value of `boxEndpoint a b` belongs to `[a, b]` when `a ≤ b`. -/
theorem boxEndpoint_mem_Icc {a b : ℝ} (h : a ≤ b) (i : Fin 2) :
    boxEndpoint a b i ∈ Set.Icc a b := by
  fin_cases i <;> simp [h]

/-- For `a ≤ b`, admitting an extreme-point representation over `boxEndpoint a b` is equivalent
to belonging to `Set.Icc a b`. -/
theorem isExtremePointRep_boxEndpoint_iff {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    IsExtremePointRep (boxEndpoint a b) x ↔ x ∈ Set.Icc a b := by
  constructor
  · rintro ⟨w, hw0, hw1, hwx⟩
    simp only [smul_eq_mul, Fin.sum_univ_two, boxEndpoint_zero, boxEndpoint_one] at hw1 hwx
    refine ⟨?_, ?_⟩
    · calc a = (w 0 + w 1) * a := by rw [hw1, one_mul]
        _ ≤ w 0 * a + w 1 * b := by linarith [mul_le_mul_of_nonneg_left hab (hw0 1)]
        _ = x := hwx
    · calc x = w 0 * a + w 1 * b := hwx.symm
        _ ≤ (w 0 + w 1) * b := by linarith [mul_le_mul_of_nonneg_left hab (hw0 0)]
        _ = b := by rw [hw1, one_mul]
  · intro hx
    rcases hab.eq_or_lt with rfl | hlt
    · have hx_eq : x = a := le_antisymm hx.2 hx.1
      refine ⟨fun i : Fin 2 ↦ if i = 0 then 1 else 0,
        fun i ↦ by fin_cases i <;> norm_num, by simp, ?_⟩
      simp [hx_eq]
    · have hden : 0 < b - a := sub_pos.mpr hlt
      refine ⟨fun i : Fin 2 ↦ if i = 0 then (b - x) / (b - a) else (x - a) / (b - a),
        fun i ↦ by fin_cases i <;> simp [div_nonneg, sub_nonneg.mpr, hx.1, hx.2, hden.le], ?_, ?_⟩
      · simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, Fin.reduceEq]
        field_simp [hden.ne']
        ring
      · simp only [smul_eq_mul, Fin.sum_univ_two, ↓reduceIte, boxEndpoint_zero, Fin.isValue,
          Fin.reduceEq, boxEndpoint_one]
        field_simp [hden.ne']
        ring

private lemma sum_prod_mul_triple {ι : Type*} [Fintype ι]
    (w₁ w₂ : Fin 2 → ℝ) (α : ι → ℝ) (A B : Fin 2 → ℝ) (C : ι → ℝ) :
    ∑ k : Fin 2 × Fin 2 × ι, (w₁ k.1 * w₂ k.2.1 * α k.2.2) * (A k.1 * B k.2.1 * C k.2.2) =
      (∑ i, w₁ i * A i) * (∑ j, w₂ j * B j) * (∑ r, α r * C r) := by
  calc ∑ k : Fin 2 × Fin 2 × ι, (w₁ k.1 * w₂ k.2.1 * α k.2.2) * (A k.1 * B k.2.1 * C k.2.2)
      = ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : ι, (w₁ i * A i) * (w₂ j * B j) * (α r * C r) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun r _ ↦ by ring
    _ = (∑ i, w₁ i * A i) * (∑ j, w₂ j * B j) * (∑ r, α r * C r) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Box-lifted polytope vertices in `ℝ⁶` extending a finite planar family `p : ι → ℝ × ℝ` over
`[a₁, b₁] × [a₂, b₂]`: maps `(i, j, r)` to
`(v₁ i, v₂ j, cᵣ, sᵣ, v₁ i * v₂ j * cᵣ, v₁ i * v₂ j * sᵣ)`. -/
@[expose] def boxLiftVertex (a₁ b₁ a₂ b₂ : ℝ) {ι : Type*} (p : ι → ℝ × ℝ)
    (k : Fin 2 × Fin 2 × ι) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let v₁ := boxEndpoint a₁ b₁ k.1
  let v₂ := boxEndpoint a₂ b₂ k.2.1
  let c := (p k.2.2).1
  let s := (p k.2.2).2
  (v₁, v₂, c, s, v₁ * v₂ * c, v₁ * v₂ * s)

/-- Definitional equality for `boxLiftVertex`. -/
theorem boxLiftVertex_def (a₁ b₁ a₂ b₂ : ℝ) {ι : Type*} (p : ι → ℝ × ℝ)
    (k : Fin 2 × Fin 2 × ι) :
    boxLiftVertex a₁ b₁ a₂ b₂ p k =
      (boxEndpoint a₁ b₁ k.1, boxEndpoint a₂ b₂ k.2.1, (p k.2.2).1, (p k.2.2).2,
        boxEndpoint a₁ b₁ k.1 * boxEndpoint a₂ b₂ k.2.1 * (p k.2.2).1,
        boxEndpoint a₁ b₁ k.1 * boxEndpoint a₂ b₂ k.2.1 * (p k.2.2).2) := rfl

/-- Evaluation of `boxLiftVertex` at an explicit triple `(i, j, r)`. -/
@[simp, grind =]
theorem boxLiftVertex_apply (a₁ b₁ a₂ b₂ : ℝ) {ι : Type*} (p : ι → ℝ × ℝ)
    (i j : Fin 2) (r : ι) :
    boxLiftVertex a₁ b₁ a₂ b₂ p (i, j, r) =
      (boxEndpoint a₁ b₁ i, boxEndpoint a₂ b₂ j, (p r).1, (p r).2,
        boxEndpoint a₁ b₁ i * boxEndpoint a₂ b₂ j * (p r).1,
        boxEndpoint a₁ b₁ i * boxEndpoint a₂ b₂ j * (p r).2) := rfl

/-- Factorized sum identity for `boxLiftVertex`: any weights `w₁`, `w₂`, `α` summing to `1` and
representing `x₁`, `x₂`, `(c, s)` multiply to represent `(x₁, x₂, c, s, x₁ * x₂ * c, x₁ * x₂ * s)`.
-/
theorem boxLiftVertex_factorized_sum {ι : Type*} [Fintype ι]
    {a₁ b₁ a₂ b₂ x₁ x₂ c s : ℝ} {p : ι → ℝ × ℝ}
    {w₁ w₂ : Fin 2 → ℝ} {α : ι → ℝ}
    (hw₁ : ∑ i, w₁ i = 1) (hw₂ : ∑ j, w₂ j = 1) (hα : ∑ r, α r = 1)
    (hx₁ : ∑ i, w₁ i * boxEndpoint a₁ b₁ i = x₁)
    (hx₂ : ∑ j, w₂ j * boxEndpoint a₂ b₂ j = x₂)
    (hcs : ∑ r, α r • p r = (c, s)) :
    (∑ k : Fin 2 × Fin 2 × ι,
      (w₁ k.1 * w₂ k.2.1 * α k.2.2) • boxLiftVertex a₁ b₁ a₂ b₂ p k) =
        (x₁, x₂, c, s, x₁ * x₂ * c, x₁ * x₂ * s) := by
  have hc : ∑ r, α r * (p r).1 = c := by
    simpa [Prod.fst_sum, smul_eq_mul] using congrArg Prod.fst hcs
  have hs : ∑ r, α r * (p r).2 = s := by
    simpa [Prod.snd_sum, smul_eq_mul] using congrArg Prod.snd hcs
  have h1 := sum_prod_mul_triple w₁ w₂ α (boxEndpoint a₁ b₁) (fun _ ↦ 1) (fun _ ↦ 1)
  have h2 := sum_prod_mul_triple w₁ w₂ α (fun _ ↦ 1) (boxEndpoint a₂ b₂) (fun _ ↦ 1)
  have h3 := sum_prod_mul_triple w₁ w₂ α (fun _ ↦ 1) (fun _ ↦ 1) (fun r ↦ (p r).1)
  have h4 := sum_prod_mul_triple w₁ w₂ α (fun _ ↦ 1) (fun _ ↦ 1) (fun r ↦ (p r).2)
  have h5 := sum_prod_mul_triple w₁ w₂ α (boxEndpoint a₁ b₁) (boxEndpoint a₂ b₂) (fun r ↦ (p r).1)
  have h6 := sum_prod_mul_triple w₁ w₂ α (boxEndpoint a₁ b₁) (boxEndpoint a₂ b₂) (fun r ↦ (p r).2)
  simp only [mul_one, one_mul] at h1 h2 h3 h4
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · simpa [Prod.fst_sum, smul_eq_mul, boxLiftVertex, mul_assoc, hw₂, hα, hx₁] using h1
  · simpa [Prod.snd_sum, Prod.fst_sum, smul_eq_mul, boxLiftVertex, mul_assoc, hw₁, hα, hx₂] using h2
  · simpa [Prod.snd_sum, Prod.fst_sum, smul_eq_mul, boxLiftVertex, mul_assoc, hw₁, hw₂, hc] using h3
  · simpa [Prod.snd_sum, Prod.fst_sum, smul_eq_mul, boxLiftVertex, mul_assoc, hw₁, hw₂, hs] using h4
  · simpa [Prod.snd_sum, Prod.fst_sum, smul_eq_mul, boxLiftVertex, mul_assoc, hx₁, hx₂, hc] using h5
  · simpa [Prod.snd_sum, smul_eq_mul, boxLiftVertex, mul_assoc, hx₁, hx₂, hs] using h6

/-- Factorized extreme-point representation over `boxLiftVertex`: whenever `x₁ ∈ [a₁, b₁]`,
`x₂ ∈ [a₂, b₂]`, and `(c, s) ∈ convexHull ℝ (Set.range p)`, there exist factorized nonnegative
simplex weights `w₁, w₂ : Fin 2 → ℝ` and `α : ι → ℝ` whose product `w₁ i * w₂ j * α r`
represents `(x₁, x₂, c, s, x₁ * x₂ * c, x₁ * x₂ * s)`. -/
theorem exists_factorized_boxLiftVertex_rep {ι : Type*} [Fintype ι]
    {a₁ b₁ a₂ b₂ x₁ x₂ c s : ℝ} {p : ι → ℝ × ℝ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hx₁ : x₁ ∈ Set.Icc a₁ b₁) (hx₂ : x₂ ∈ Set.Icc a₂ b₂)
    (hcs : (c, s) ∈ convexHull ℝ (Set.range p)) :
    ∃ (w₁ w₂ : Fin 2 → ℝ) (α : ι → ℝ),
      (∀ i, 0 ≤ w₁ i) ∧ (∑ i, w₁ i = 1) ∧
      (∀ j, 0 ≤ w₂ j) ∧ (∑ j, w₂ j = 1) ∧
      (∀ r, 0 ≤ α r) ∧ (∑ r, α r = 1) ∧
      (∀ k : Fin 2 × Fin 2 × ι, 0 ≤ w₁ k.1 * w₂ k.2.1 * α k.2.2) ∧
      (∑ k : Fin 2 × Fin 2 × ι, w₁ k.1 * w₂ k.2.1 * α k.2.2 = 1) ∧
      (∑ k : Fin 2 × Fin 2 × ι,
        (w₁ k.1 * w₂ k.2.1 * α k.2.2) • boxLiftVertex a₁ b₁ a₂ b₂ p k) =
          (x₁, x₂, c, s, x₁ * x₂ * c, x₁ * x₂ * s) := by
  obtain ⟨w₁, hw₁0, hw₁1, hw₁x⟩ := (isExtremePointRep_boxEndpoint_iff ha₁ x₁).2 hx₁
  obtain ⟨w₂, hw₂0, hw₂1, hw₂x⟩ := (isExtremePointRep_boxEndpoint_iff ha₂ x₂).2 hx₂
  obtain ⟨α, hα0, hα1, hαp⟩ := (isExtremePointRep_iff_mem_convexHull p (c, s)).2 hcs
  have hprod_sum : ∑ k : Fin 2 × Fin 2 × ι, w₁ k.1 * w₂ k.2.1 * α k.2.2 = 1 := by
    have h := sum_prod_mul_triple w₁ w₂ α (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    simpa [hw₁1, hw₂1, hα1] using h
  refine ⟨w₁, w₂, α, hw₁0, hw₁1, hw₂0, hw₂1, hα0, hα1,
    fun k ↦ mul_nonneg (mul_nonneg (hw₁0 k.1) (hw₂0 k.2.1)) (hα0 k.2.2), hprod_sum,
    boxLiftVertex_factorized_sum hw₁1 hw₂1 hα1 (by simpa [smul_eq_mul] using hw₁x)
      (by simpa [smul_eq_mul] using hw₂x) hαp⟩

/-- Extreme-point representation over `boxLiftVertex`: whenever `x₁ ∈ [a₁, b₁]`, `x₂ ∈ [a₂, b₂]`,
and `(c, s) ∈ convexHull ℝ (Set.range p)`, the lifted vector
`(x₁, x₂, c, s, x₁ * x₂ * c, x₁ * x₂ * s)` belongs to the extreme-point convex hull of
`boxLiftVertex a₁ b₁ a₂ b₂ p`. -/
theorem boxLiftVertex_rep {ι : Type*} [Fintype ι]
    {a₁ b₁ a₂ b₂ x₁ x₂ c s : ℝ} {p : ι → ℝ × ℝ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hx₁ : x₁ ∈ Set.Icc a₁ b₁) (hx₂ : x₂ ∈ Set.Icc a₂ b₂)
    (hcs : (c, s) ∈ convexHull ℝ (Set.range p)) :
    IsExtremePointRep (boxLiftVertex a₁ b₁ a₂ b₂ p)
      (x₁, x₂, c, s, x₁ * x₂ * c, x₁ * x₂ * s) := by
  obtain ⟨w₁, w₂, α, _, _, _, _, _, _, hlam0, hlam1, hlam_sum⟩ :=
    exists_factorized_boxLiftVertex_rep ha₁ ha₂ hx₁ hx₂ hcs
  exact ⟨fun k ↦ w₁ k.1 * w₂ k.2.1 * α k.2.2, hlam0, hlam1, hlam_sum⟩

/-- Convexity of the box-lifted polytope `convexHull ℝ (Set.range (boxLiftVertex ...))`. -/
theorem convex_convexHull_boxLiftVertex (a₁ b₁ a₂ b₂ : ℝ) {ι : Type*} (p : ι → ℝ × ℝ) :
    Convex ℝ (convexHull ℝ (Set.range (boxLiftVertex a₁ b₁ a₂ b₂ p))) :=
  convex_convexHull ℝ _

/-- Eight-corner trilinear box-lift vertices in `ℝ⁴` for `[a₁, b₁] × [a₂, b₂] × [a₃, b₃]`:
maps `(i, j, r) : Fin 2 × Fin 2 × Fin 2` to `(v₁ i, v₂ j, v₃ r, v₁ i * v₂ j * v₃ r)`. -/
@[expose] def trilinearBoxVertex (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (k : Fin 2 × Fin 2 × Fin 2) :
    ℝ × ℝ × ℝ × ℝ :=
  let v₁ := boxEndpoint a₁ b₁ k.1
  let v₂ := boxEndpoint a₂ b₂ k.2.1
  let v₃ := boxEndpoint a₃ b₃ k.2.2
  (v₁, v₂, v₃, v₁ * v₂ * v₃)

/-- Definitional equality for `trilinearBoxVertex`. -/
theorem trilinearBoxVertex_def (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (k : Fin 2 × Fin 2 × Fin 2) :
    trilinearBoxVertex a₁ b₁ a₂ b₂ a₃ b₃ k =
      (boxEndpoint a₁ b₁ k.1, boxEndpoint a₂ b₂ k.2.1, boxEndpoint a₃ b₃ k.2.2,
        boxEndpoint a₁ b₁ k.1 * boxEndpoint a₂ b₂ k.2.1 * boxEndpoint a₃ b₃ k.2.2) := rfl

/-- Evaluation of `trilinearBoxVertex` at an explicit triple `(i, j, r)`. -/
@[simp, grind =]
theorem trilinearBoxVertex_apply (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (i j r : Fin 2) :
    trilinearBoxVertex a₁ b₁ a₂ b₂ a₃ b₃ (i, j, r) =
      (boxEndpoint a₁ b₁ i, boxEndpoint a₂ b₂ j, boxEndpoint a₃ b₃ r,
        boxEndpoint a₁ b₁ i * boxEndpoint a₂ b₂ j * boxEndpoint a₃ b₃ r) := rfl

/-- Factorized sum identity for `trilinearBoxVertex`. -/
theorem trilinearBoxVertex_factorized_sum
    {a₁ b₁ a₂ b₂ a₃ b₃ x₁ x₂ x₃ : ℝ} {w₁ w₂ w₃ : Fin 2 → ℝ}
    (hw₁ : ∑ i, w₁ i = 1) (hw₂ : ∑ j, w₂ j = 1) (hw₃ : ∑ r, w₃ r = 1)
    (hx₁ : ∑ i, w₁ i * boxEndpoint a₁ b₁ i = x₁)
    (hx₂ : ∑ j, w₂ j * boxEndpoint a₂ b₂ j = x₂)
    (hx₃ : ∑ r, w₃ r * boxEndpoint a₃ b₃ r = x₃) :
    (∑ k : Fin 2 × Fin 2 × Fin 2,
      (w₁ k.1 * w₂ k.2.1 * w₃ k.2.2) • trilinearBoxVertex a₁ b₁ a₂ b₂ a₃ b₃ k) =
        (x₁, x₂, x₃, x₁ * x₂ * x₃) := by
  have h1 := sum_prod_mul_triple w₁ w₂ w₃ (boxEndpoint a₁ b₁) (fun _ ↦ 1) (fun _ ↦ 1)
  have h2 := sum_prod_mul_triple w₁ w₂ w₃ (fun _ ↦ 1) (boxEndpoint a₂ b₂) (fun _ ↦ 1)
  have h3 := sum_prod_mul_triple w₁ w₂ w₃ (fun _ ↦ 1) (fun _ ↦ 1) (boxEndpoint a₃ b₃)
  have h4 :=
    sum_prod_mul_triple w₁ w₂ w₃ (boxEndpoint a₁ b₁) (boxEndpoint a₂ b₂) (boxEndpoint a₃ b₃)
  simp only [mul_one, one_mul] at h1 h2 h3
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simpa [Prod.fst_sum, smul_eq_mul, trilinearBoxVertex, mul_assoc, hw₂, hw₃, hx₁] using h1
  · simpa [Prod.snd_sum, Prod.fst_sum, smul_eq_mul, trilinearBoxVertex, mul_assoc, hw₁, hw₃, hx₂]
      using h2
  · simpa [Prod.snd_sum, Prod.fst_sum, smul_eq_mul, trilinearBoxVertex, mul_assoc, hw₁, hw₂, hx₃]
      using h3
  · simpa [Prod.snd_sum, smul_eq_mul, trilinearBoxVertex, mul_assoc, hx₁, hx₂, hx₃] using h4

/-- Factorized extreme-point representation over `trilinearBoxVertex`: whenever `x₁ ∈ [a₁, b₁]`,
`x₂ ∈ [a₂, b₂]`, and `x₃ ∈ [a₃, b₃]`, there exist factorized nonnegative simplex weights
`w₁, w₂, w₃ : Fin 2 → ℝ` whose product represents `(x₁, x₂, x₃, x₁ * x₂ * x₃)`. -/
theorem exists_factorized_trilinearBoxVertex_rep {a₁ b₁ a₂ b₂ a₃ b₃ x₁ x₂ x₃ : ℝ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) (ha₃ : a₃ ≤ b₃)
    (hx₁ : x₁ ∈ Set.Icc a₁ b₁) (hx₂ : x₂ ∈ Set.Icc a₂ b₂) (hx₃ : x₃ ∈ Set.Icc a₃ b₃) :
    ∃ (w₁ w₂ w₃ : Fin 2 → ℝ),
      (∀ i, 0 ≤ w₁ i) ∧ (∑ i, w₁ i = 1) ∧
      (∀ j, 0 ≤ w₂ j) ∧ (∑ j, w₂ j = 1) ∧
      (∀ r, 0 ≤ w₃ r) ∧ (∑ r, w₃ r = 1) ∧
      (∀ k : Fin 2 × Fin 2 × Fin 2, 0 ≤ w₁ k.1 * w₂ k.2.1 * w₃ k.2.2) ∧
      (∑ k : Fin 2 × Fin 2 × Fin 2, w₁ k.1 * w₂ k.2.1 * w₃ k.2.2 = 1) ∧
      (∑ k : Fin 2 × Fin 2 × Fin 2,
        (w₁ k.1 * w₂ k.2.1 * w₃ k.2.2) • trilinearBoxVertex a₁ b₁ a₂ b₂ a₃ b₃ k) =
          (x₁, x₂, x₃, x₁ * x₂ * x₃) := by
  obtain ⟨w₁, hw₁0, hw₁1, hw₁x⟩ := (isExtremePointRep_boxEndpoint_iff ha₁ x₁).2 hx₁
  obtain ⟨w₂, hw₂0, hw₂1, hw₂x⟩ := (isExtremePointRep_boxEndpoint_iff ha₂ x₂).2 hx₂
  obtain ⟨w₃, hw₃0, hw₃1, hw₃x⟩ := (isExtremePointRep_boxEndpoint_iff ha₃ x₃).2 hx₃
  have hprod_sum : ∑ k : Fin 2 × Fin 2 × Fin 2, w₁ k.1 * w₂ k.2.1 * w₃ k.2.2 = 1 := by
    have h := sum_prod_mul_triple w₁ w₂ w₃ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    simpa [hw₁1, hw₂1, hw₃1] using h
  refine ⟨w₁, w₂, w₃, hw₁0, hw₁1, hw₂0, hw₂1, hw₃0, hw₃1,
    fun k ↦ mul_nonneg (mul_nonneg (hw₁0 k.1) (hw₂0 k.2.1)) (hw₃0 k.2.2), hprod_sum,
    trilinearBoxVertex_factorized_sum hw₁1 hw₂1 hw₃1 (by simpa [smul_eq_mul] using hw₁x)
      (by simpa [smul_eq_mul] using hw₂x) (by simpa [smul_eq_mul] using hw₃x)⟩

/-- Extreme-point representation over `trilinearBoxVertex`: whenever `x₁ ∈ [a₁, b₁]`,
`x₂ ∈ [a₂, b₂]`, and `x₃ ∈ [a₃, b₃]`, `(x₁, x₂, x₃, x₁ * x₂ * x₃)` admits an extreme-point
representation over `trilinearBoxVertex a₁ b₁ a₂ b₂ a₃ b₃`. -/
theorem trilinearBoxVertex_rep {a₁ b₁ a₂ b₂ a₃ b₃ x₁ x₂ x₃ : ℝ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) (ha₃ : a₃ ≤ b₃)
    (hx₁ : x₁ ∈ Set.Icc a₁ b₁) (hx₂ : x₂ ∈ Set.Icc a₂ b₂) (hx₃ : x₃ ∈ Set.Icc a₃ b₃) :
    IsExtremePointRep (trilinearBoxVertex a₁ b₁ a₂ b₂ a₃ b₃) (x₁, x₂, x₃, x₁ * x₂ * x₃) := by
  obtain ⟨w₁, w₂, w₃, _, _, _, _, _, _, hlam0, hlam1, hlam_sum⟩ :=
    exists_factorized_trilinearBoxVertex_rep ha₁ ha₂ ha₃ hx₁ hx₂ hx₃
  exact ⟨fun k ↦ w₁ k.1 * w₂ k.2.1 * w₃ k.2.2, hlam0, hlam1, hlam_sum⟩

/-- Convexity of the trilinear box polytope `convexHull ℝ (Set.range (trilinearBoxVertex ...))`. -/
theorem convex_convexHull_trilinearBoxVertex (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    Convex ℝ (convexHull ℝ (Set.range (trilinearBoxVertex a₁ b₁ a₂ b₂ a₃ b₃))) :=
  convex_convexHull ℝ _

/-- Marginal linking identity for factorized box-lift weights over an arbitrary finite index type
`ι`: when `mu (i, j, r) = w₁ i * w₂ j * alpha r` and `gamma (i, j, r) = w₁ i * w₂ j * beta r`
with `∑ r, alpha r = 1` and `∑ r, beta r = 1`, the `(i, j)`-marginal difference against the
endpoint products `boxEndpoint a₁ b₁ i * boxEndpoint a₂ b₂ j` vanishes identically. -/
theorem boxLift_marginal_linking_eq_zero {ι : Type*} [Fintype ι]
    (a₁ b₁ a₂ b₂ : ℝ) {w₁ w₂ : Fin 2 → ℝ} {alpha beta : ι → ℝ} {mu gamma : Fin 2 × Fin 2 × ι → ℝ}
    (hmu : ∀ i j r, mu (i, j, r) = w₁ i * w₂ j * alpha r)
    (hgamma : ∀ i j r, gamma (i, j, r) = w₁ i * w₂ j * beta r)
    (halpha : ∑ r, alpha r = 1) (hbeta : ∑ r, beta r = 1) :
    ∑ p : Fin 2 × Fin 2,
      ((∑ r, mu (p.1, p.2, r)) - (∑ r, gamma (p.1, p.2, r))) *
        (boxEndpoint a₁ b₁ p.1 * boxEndpoint a₂ b₂ p.2) = 0 := by
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have h1 : ∑ r, mu (p.1, p.2, r) = w₁ p.1 * w₂ p.2 := by
    simp_rw [hmu p.1 p.2, ← Finset.mul_sum, halpha, mul_one]
  have h2 : ∑ r, gamma (p.1, p.2, r) = w₁ p.1 * w₂ p.2 := by
    simp_rw [hgamma p.1 p.2, ← Finset.mul_sum, hbeta, mul_one]
  rw [h1, h2, sub_self, zero_mul]

/-- Eight-corner QC relaxation marginal linking identity (`ι = Fin 2` specialization of
`boxLift_marginal_linking_eq_zero`). -/
theorem trilinearBox_marginal_linking_eq_zero
    (a₁ b₁ a₂ b₂ : ℝ) {w₁ w₂ alpha beta : Fin 2 → ℝ} {mu gamma : Fin 2 × Fin 2 × Fin 2 → ℝ}
    (hmu : ∀ i j r, mu (i, j, r) = w₁ i * w₂ j * alpha r)
    (hgamma : ∀ i j r, gamma (i, j, r) = w₁ i * w₂ j * beta r)
    (halpha : ∑ r, alpha r = 1) (hbeta : ∑ r, beta r = 1) :
    ∑ p : Fin 2 × Fin 2,
      ((∑ r, mu (p.1, p.2, r)) - (∑ r, gamma (p.1, p.2, r))) *
        (boxEndpoint a₁ b₁ p.1 * boxEndpoint a₂ b₂ p.2) = 0 :=
  boxLift_marginal_linking_eq_zero a₁ b₁ a₂ b₂ hmu hgamma halpha hbeta

end BoxLift

/-! ### Non-vacuity, sharpness, and counterexample witnesses -/

section Witnesses

/-- Positive strict-slack witness on `[1, 2]`: `(3 / 2, 5 / 2)` belongs to the quadratic convex
envelope with strict parabolic slack `(3 / 2) ^ 2 < 5 / 2`. -/
private theorem isQuadEnvelope_strict_slack_witness :
    (3 / 2 : ℝ) ∈ Set.Icc 1 2 ∧ IsQuadEnvelope 1 2 (3 / 2) (5 / 2) ∧ (3 / 2 : ℝ) ^ 2 < 5 / 2 := by
  rw [isQuadEnvelope_iff]
  norm_num

/-- Negative outside-interval witness on `[1, 2]`: at `x = 3`, no `w : ℝ` satisfies
`IsQuadEnvelope 1 2 3 w`, and `(3, w)` lies outside the quadratic-graph convex hull. -/
private theorem not_mem_quadGraphHull_outside_interval_witness (w : ℝ) :
    ¬ IsQuadEnvelope 1 2 3 w ∧
      ((3 : ℝ), w) ∉ convexHull ℝ {p : ℝ × ℝ | (1 : ℝ) ≤ p.1 ∧ p.1 ≤ 2 ∧ p.2 = p.1 ^ 2} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    linarith
  · rw [convexHull_quadGraph_eq (by norm_num : (1 : ℝ) ≤ 2), Set.mem_ofPred_eq]
    rintro ⟨_, hle, _⟩
    linarith

/-- Non-product interior witness over `[1, 2] × [1, 2] × {(1, 0), (0, 1)}`: the midpoint of
`(1, 1, 1, 0, 1, 0)` and `(2, 2, 0, 1, 0, 4)` is `(3 / 2, 3 / 2, 1 / 2, 1 / 2, 1 / 2, 2)`,
which lies in the box-lifted convex hull with `3 / 2 ∈ (1, 2)` while `1 / 2 ≠ 9 / 8` and
`2 ≠ 9 / 8`. -/
private theorem boxLiftVertex_interior_witness :
    let p : Fin 2 → ℝ × ℝ := fun r ↦ if r = 0 then (1, 0) else (0, 1)
    let q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := (3 / 2, 3 / 2, 1 / 2, 1 / 2, 1 / 2, 2)
    IsExtremePointRep (boxLiftVertex 1 2 1 2 p) q ∧
      q ∈ convexHull ℝ (Set.range (boxLiftVertex 1 2 1 2 p)) ∧
      q.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ q.2.1 ∈ Set.Ioo (1 : ℝ) 2 ∧
      q.2.2.2.2.1 ≠ q.1 * q.2.1 * q.2.2.1 ∧
      q.2.2.2.2.2 ≠ q.1 * q.2.1 * q.2.2.2.1 := by
  intro p q
  let lam : Fin 2 × Fin 2 × Fin 2 → ℝ :=
    fun k ↦ if k = (0, 0, 0) ∨ k = (1, 1, 1) then (1 / 2 : ℝ) else 0
  have hrep : IsExtremePointRep (boxLiftVertex 1 2 1 2 p) q := by
    refine ⟨lam, fun k ↦ by dsimp [lam]; split_ifs <;> norm_num, ?_, ?_⟩
    · simp [lam, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    · simp only [lam, Fintype.sum_prod_type, Fin.sum_univ_two, boxLiftVertex_apply,
        boxEndpoint_zero, boxEndpoint_one, p]
      norm_num [q]
  refine ⟨hrep, (isExtremePointRep_iff_mem_convexHull _ _).1 hrep,
    by norm_num [q], by norm_num [q], by norm_num [q], by norm_num [q]⟩

/-- General sharpness counterexample for `IsQuadEnvelope.min_sq_le`: whenever `xLo < 0 < xHi`,
`(0, 0)` belongs to the quadratic envelope on `[xLo, xHi]` yet `0 < min (xLo ^ 2) (xHi ^ 2)`. -/
theorem not_min_sq_le_at_zero {xLo xHi : ℝ} (hxLo : xLo < 0) (hxHi : 0 < xHi) :
    (0 : ℝ) ∈ Set.Icc xLo xHi ∧ IsQuadEnvelope xLo xHi 0 0 ∧ (0 : ℝ) < min (xLo ^ 2) (xHi ^ 2) :=
  ⟨⟨hxLo.le, hxHi.le⟩, by simpa using isQuadEnvelope_self ⟨hxLo.le, hxHi.le⟩,
    lt_min (sq_pos_of_ne_zero hxLo.ne) (sq_pos_of_ne_zero hxHi.ne')⟩

/-- Concrete counterexample on `[-1, 1]` showing that `0 ≤ xLo ∨ xHi ≤ 0` cannot be dropped from
`IsQuadEnvelope.min_sq_le`. -/
theorem quadEnvelope_min_sq_counterexample :
    (0 : ℝ) ∈ Set.Icc (-1) 1 ∧ IsQuadEnvelope (-1) 1 0 0 ∧
      (0 : ℝ) < min ((-1 : ℝ) ^ 2) ((1 : ℝ) ^ 2) :=
  not_min_sq_le_at_zero (by norm_num) (by norm_num)

end Witnesses

end PaperLib.Optimization
