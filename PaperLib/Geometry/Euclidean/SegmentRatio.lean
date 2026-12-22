module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp

/-!
# Directed Segment Ratios in Euclidean Affine Spaces

This module defines the directed integral ratio and fractional ratio of a point `P` with respect
to an ordered pair `(A, B)` in a Euclidean affine space via inner-product projections, proves their
algebraic equivalence with affine `lineMap` coordinates on the line through `A` and `B`, establishes
the trichotomy relating the fractional ratio to strict betweenness (`Sbtw`), develops the
origin-free frame representation and 1D coordinate correspondence, and proves all seven algebraic
identities linking fractional and integral ratios.

## Main declarations

* `EuclideanGeometry.segmentIntegralRatio`, `EuclideanGeometry.segmentIntegralRatio_def`,
  `EuclideanGeometry.segmentIntegralRatio_apply`,
  `EuclideanGeometry.segmentFractionalRatio`, `EuclideanGeometry.segmentFractionalRatio_def`,
  `EuclideanGeometry.segmentFractionalRatio_apply`: directed integral and fractional segment
  ratios.
* `EuclideanGeometry.segmentIntegralRatio_lineMap`,
  `EuclideanGeometry.eq_lineMap_segmentIntegralRatio`,
  `EuclideanGeometry.vsub_eq_segmentFractionalRatio_smul`,
  `EuclideanGeometry.lineMap_segmentFractionalRatio`,
  `EuclideanGeometry.segmentFractionalRatio_lineMap`: `lineMap` and collinear characterizations.
* `EuclideanGeometry.sbtw_left_iff_segmentFractionalRatio_mem_Ioo`,
  `EuclideanGeometry.eq_left_or_sbtw_iff_segmentFractionalRatio_nonneg`,
  `EuclideanGeometry.sbtw_right_iff_segmentFractionalRatio_lt_neg_one`: betweenness trichotomy.
* `EuclideanGeometry.vsub_eq_segmentFractionalRatio_weights`,
  `EuclideanGeometry.segmentFractionalRatio_eq_sub_div_sub`,
  `EuclideanGeometry.segmentFractionalRatio_bijective_real`: origin-free frame representation and
  one-dimensional coordinate bijection.
* `EuclideanGeometry.segmentFractionalRatio_mul_symm`,
  `EuclideanGeometry.segmentIntegralRatio_add_symm`,
  `EuclideanGeometry.segmentIntegralRatio_eq_segmentFractionalRatio_div`,
  `EuclideanGeometry.inv_segmentIntegralRatio_sub_inv_segmentFractionalRatio`,
  `EuclideanGeometry.segmentFractionalRatio_eq_segmentIntegralRatio_div`,
  `EuclideanGeometry.segmentFractionalRatio_eq_segmentIntegralRatio_div_symm`,
  `EuclideanGeometry.segmentFractionalRatio_eq_neg_segmentIntegralRatio`,
  `EuclideanGeometry.segmentIntegralRatio_eq_neg_segmentFractionalRatio`: the seven ratio
  identities.
* `EuclideanGeometry.segmentRatio_witness_sbtw`,
  `EuclideanGeometry.segmentRatio_witness_external`: concrete two-dimensional witnesses.

## References

* Mathew Miltonhardy, *The One-Seventh Area Triangle in the Complex Plane: Proving the
  Proportionality Using Features of the Complex Number System*, arXiv:2510.15918 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace EuclideanGeometry

section Definitions

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V Pt]

/-- The directed integral ratio $\kappa_{AB}(P) = \langle P -_{\mathrm{v}} A, B -_{\mathrm{v}} A
\rangle / \|B -_{\mathrm{v}} A\|^2$ of `P` along the ordered segment `(A, B)`. -/
noncomputable def segmentIntegralRatio (A B P : Pt) : ℝ :=
  ⟪P -ᵥ A, B -ᵥ A⟫_ℝ / ‖B -ᵥ A‖ ^ 2

/-- Definitional function-level unfolding of `EuclideanGeometry.segmentIntegralRatio`. -/
theorem segmentIntegralRatio_def :
    (segmentIntegralRatio (V := V) (Pt := Pt) : Pt → Pt → Pt → ℝ) =
      fun A B P ↦ ⟪P -ᵥ A, B -ᵥ A⟫_ℝ / ‖B -ᵥ A‖ ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.segmentIntegralRatio`. -/
@[grind =]
theorem segmentIntegralRatio_apply (A B P : Pt) :
    segmentIntegralRatio A B P = ⟪P -ᵥ A, B -ᵥ A⟫_ℝ / ‖B -ᵥ A‖ ^ 2 := by
  rfl

/-- The directed fractional ratio $\lambda_{AB}(P) = \langle P -_{\mathrm{v}} A, B -_{\mathrm{v}} P
\rangle / \|B -_{\mathrm{v}} P\|^2$ of `P` along the ordered segment `(A, B)`. -/
noncomputable def segmentFractionalRatio (A B P : Pt) : ℝ :=
  ⟪P -ᵥ A, B -ᵥ P⟫_ℝ / ‖B -ᵥ P‖ ^ 2

/-- Definitional function-level unfolding of `EuclideanGeometry.segmentFractionalRatio`. -/
theorem segmentFractionalRatio_def :
    (segmentFractionalRatio (V := V) (Pt := Pt) : Pt → Pt → Pt → ℝ) =
      fun A B P ↦ ⟪P -ᵥ A, B -ᵥ P⟫_ℝ / ‖B -ᵥ P‖ ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.segmentFractionalRatio`. -/
@[grind =]
theorem segmentFractionalRatio_apply (A B P : Pt) :
    segmentFractionalRatio A B P = ⟪P -ᵥ A, B -ᵥ P⟫_ℝ / ‖B -ᵥ P‖ ^ 2 := by
  rfl

end Definitions

section Collinear

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V Pt]

/-- Any point `P` on `line[ℝ, A, B]` distinct from `B` forces `A ≠ B`. -/
theorem ne_of_mem_line_ne {A B P : Pt} (hP : P ∈ line[ℝ, A, B]) (hPB : P ≠ B) : A ≠ B := by
  rintro rfl
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hP
  rw [AffineMap.lineMap_apply, vsub_self, smul_zero, zero_vadd] at ht
  exact hPB ht.symm

/-- For `A ≠ B`, the integral ratio of `AffineMap.lineMap A B κ` equals `κ`. -/
theorem segmentIntegralRatio_lineMap {A B : Pt} (hAB : A ≠ B) (κ : ℝ) :
    segmentIntegralRatio A B (AffineMap.lineMap A B κ) = κ := by
  have hv : ‖B -ᵥ A‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hAB.symm)
  rw [segmentIntegralRatio_apply, AffineMap.lineMap_vsub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hv)]

/-- For `A ≠ B`, the integral ratio at the start point `A` is `0`. -/
@[simp]
theorem segmentIntegralRatio_left {A B : Pt} :
    segmentIntegralRatio A B A = 0 := by
  simp [segmentIntegralRatio_apply]

/-- For `A ≠ B`, the integral ratio at the terminal point `B` is `1`. -/
theorem segmentIntegralRatio_right {A B : Pt} (hAB : A ≠ B) :
    segmentIntegralRatio A B B = 1 := by
  simpa using segmentIntegralRatio_lineMap hAB 1

/-- Vector representation of a point on `line[ℝ, A, B]` using `segmentIntegralRatio`. -/
theorem vsub_eq_segmentIntegralRatio_smul {A B P : Pt} (hP : P ∈ line[ℝ, A, B]) :
    P -ᵥ A = segmentIntegralRatio A B P • (B -ᵥ A) := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hP
  subst ht
  by_cases hAB : A = B
  · subst hAB
    simp
  · rw [segmentIntegralRatio_lineMap hAB t, AffineMap.lineMap_vsub_left]

/-- Every point on `line[ℝ, A, B]` equals `AffineMap.lineMap A B (segmentIntegralRatio A B P)`. -/
theorem eq_lineMap_segmentIntegralRatio {A B P : Pt} (hP : P ∈ line[ℝ, A, B]) :
    P = AffineMap.lineMap A B (segmentIntegralRatio A B P) := by
  apply eq_of_vsub_eq_zero
  rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, vsub_eq_segmentIntegralRatio_smul hP,
    sub_self]

/-- Characterization of `segmentIntegralRatio A B P = κ` for `A ≠ B` and `P ∈ line[ℝ, A, B]`. -/
theorem segmentIntegralRatio_eq_iff {A B P : Pt} (hAB : A ≠ B) (hP : P ∈ line[ℝ, A, B])
    {κ : ℝ} :
    segmentIntegralRatio A B P = κ ↔ P -ᵥ A = κ • (B -ᵥ A) := by
  constructor
  · rintro rfl
    exact vsub_eq_segmentIntegralRatio_smul hP
  · intro h
    have hP' : P = AffineMap.lineMap A B κ := by
      rw [AffineMap.lineMap_apply, ← h, vsub_vadd]
    rw [hP', segmentIntegralRatio_lineMap hAB]

/-- The fractional ratio at the start point `A` is `0`. -/
@[simp]
theorem segmentFractionalRatio_left {A B : Pt} :
    segmentFractionalRatio A B A = 0 := by
  simp [segmentFractionalRatio_apply]

/-- Vector representation $P -_{\mathrm{v}} A = \lambda_{AB}(P)(B -_{\mathrm{v}} P)$ for
`P ∈ line[ℝ, A, B]` and `P ≠ B`. -/
theorem vsub_eq_segmentFractionalRatio_smul {A B P : Pt} (hP : P ∈ line[ℝ, A, B])
    (hPB : P ≠ B) :
    P -ᵥ A = segmentFractionalRatio A B P • (B -ᵥ P) := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hP
  have ht1 : t ≠ 1 := by
    rintro rfl
    simp only [AffineMap.lineMap_apply_one] at ht
    exact hPB ht.symm
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hBP_eq : B -ᵥ P = (1 - t) • (B -ᵥ A) := by
    rw [← ht, AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, sub_smul, one_smul]
  have hPA_eq : P -ᵥ A = t • (B -ᵥ A) := by
    rw [← ht, AffineMap.lineMap_vsub_left]
  have hlam : segmentFractionalRatio A B P = t / (1 - t) := by
    rw [segmentFractionalRatio_apply, hPA_eq, hBP_eq, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hAB : A ≠ B := ne_of_mem_line_ne hP hPB
    have hv : ‖B -ᵥ A‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hAB.symm)
    field_simp [hv, h1t]
  rw [hlam, hPA_eq, hBP_eq, smul_smul, div_mul_cancel₀ _ h1t]

/-- Characterization of `segmentFractionalRatio A B P = r` for `P ∈ line[ℝ, A, B]` and
`P ≠ B`. -/
theorem segmentFractionalRatio_eq_iff {A B P : Pt} (hP : P ∈ line[ℝ, A, B]) (hPB : P ≠ B)
    {r : ℝ} :
    segmentFractionalRatio A B P = r ↔ P -ᵥ A = r • (B -ᵥ P) := by
  constructor
  · rintro rfl
    exact vsub_eq_segmentFractionalRatio_smul hP hPB
  · intro h
    have hPB_ne : ‖B -ᵥ P‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hPB.symm)
    rw [segmentFractionalRatio_apply, h, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hPB_ne)]

/-- If `P ∈ line[ℝ, A, B]`, `A ≠ B`, and `P ≠ B`, then `segmentFractionalRatio A B P ≠ -1`. -/
theorem segmentFractionalRatio_ne_neg_one {A B P : Pt} (hP : P ∈ line[ℝ, A, B]) (hAB : A ≠ B)
    (hPB : P ≠ B) :
    segmentFractionalRatio A B P ≠ -1 := by
  intro h
  have hv := vsub_eq_segmentFractionalRatio_smul hP hPB
  rw [h, neg_one_smul, neg_vsub_eq_vsub_rev] at hv
  have hv' : A -ᵥ P = B -ᵥ P := by
    rw [← neg_vsub_eq_vsub_rev P A, ← neg_vsub_eq_vsub_rev P B, hv]
  exact hAB (vsub_left_cancel hv')

/-- If `P ∈ line[ℝ, A, B]` and `P ≠ B`, then `1 + segmentFractionalRatio A B P ≠ 0`. -/
theorem one_add_segmentFractionalRatio_ne_zero {A B P : Pt} (hP : P ∈ line[ℝ, A, B])
    (hPB : P ≠ B) :
    1 + segmentFractionalRatio A B P ≠ 0 := by
  have hAB : A ≠ B := ne_of_mem_line_ne hP hPB
  intro h
  exact segmentFractionalRatio_ne_neg_one hP hAB hPB (by linarith)

/-- Expressing a collinear point `P ≠ B` on `line[ℝ, A, B]` via `AffineMap.lineMap` and
`segmentFractionalRatio A B P`. -/
theorem lineMap_segmentFractionalRatio {A B P : Pt} (hP : P ∈ line[ℝ, A, B]) (hPB : P ≠ B) :
    AffineMap.lineMap A B (segmentFractionalRatio A B P / (1 + segmentFractionalRatio A B P)) =
      P := by
  have h1 : 1 + segmentFractionalRatio A B P ≠ 0 :=
    one_add_segmentFractionalRatio_ne_zero hP hPB
  have hv := vsub_eq_segmentFractionalRatio_smul hP hPB
  have hBA : B -ᵥ A = (1 + segmentFractionalRatio A B P) • (B -ᵥ P) := by
    rw [add_smul, one_smul, ← hv, vsub_add_vsub_cancel]
  apply eq_of_vsub_eq_zero
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, hBA, smul_smul,
    div_mul_cancel₀ _ h1, ← hv, vsub_add_vsub_cancel, vsub_self]

/-- For `A ≠ B` and `1 + r ≠ 0`, `segmentFractionalRatio A B` of
`AffineMap.lineMap A B (r / (1 + r))` equals `r`. -/
theorem segmentFractionalRatio_lineMap {A B : Pt} (hAB : A ≠ B) {r : ℝ} (hr : 1 + r ≠ 0) :
    segmentFractionalRatio A B (AffineMap.lineMap A B (r / (1 + r))) = r := by
  set P := AffineMap.lineMap A B (r / (1 + r))
  have hP : P ∈ line[ℝ, A, B] := AffineMap.lineMap_mem_affineSpan_pair (r / (1 + r)) A B
  have ht : r / (1 + r) ≠ 1 := by
    intro h
    have heq : r = 1 + r := (div_eq_iff hr).mp h |>.trans (one_mul _)
    linarith
  have hPB : P ≠ B := by
    intro h
    have h0 : P -ᵥ A = B -ᵥ A := congrArg (· -ᵥ A) h
    rw [show P = AffineMap.lineMap A B (r / (1 + r)) from rfl,
      AffineMap.lineMap_vsub_left] at h0
    have h1' : (r / (1 + r) - 1) • (B -ᵥ A) = (0 : V) := by
      rw [sub_smul, one_smul, h0, sub_self]
    have hv : B -ᵥ A ≠ (0 : V) := vsub_ne_zero.mpr hAB.symm
    exact ht (sub_eq_zero.mp ((smul_eq_zero.mp h1').resolve_right hv))
  rw [segmentFractionalRatio_eq_iff hP hPB]
  have hPA_eq : P -ᵥ A = (r / (1 + r)) • (B -ᵥ A) := AffineMap.lineMap_vsub_left A B _
  have hBP_eq : B -ᵥ P = (1 - r / (1 + r)) • (B -ᵥ A) := by
    rw [show P = AffineMap.lineMap A B (r / (1 + r)) from rfl,
      AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, sub_smul, one_smul]
  rw [hPA_eq, hBP_eq, smul_smul]
  congr 1
  field_simp [hr]
  ring

end Collinear

section Betweenness

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V Pt]

/-- On `line[ℝ, A, B]` with `P ≠ B`, `Sbtw ℝ P A B` holds iff `segmentFractionalRatio A B P` lies
in `(-1, 0)`. -/
theorem sbtw_left_iff_segmentFractionalRatio_mem_Ioo {A B P : Pt} (hP : P ∈ line[ℝ, A, B])
    (hAB : A ≠ B) (hPB : P ≠ B) :
    Sbtw ℝ P A B ↔ segmentFractionalRatio A B P ∈ Set.Ioo (-1 : ℝ) 0 := by
  set lam := segmentFractionalRatio A B P
  have h1 : 1 + lam ≠ 0 := one_add_segmentFractionalRatio_ne_zero hP hPB
  have hline : P = AffineMap.lineMap A B (lam / (1 + lam)) :=
    (lineMap_segmentFractionalRatio hP hPB).symm
  have hne : lam / (1 + lam) ≠ 1 := by
    intro h
    have heq : lam = 1 + lam := (div_eq_iff h1).mp h |>.trans (one_mul _)
    linarith
  have hA : A = AffineMap.lineMap P B (-lam) := by
    apply eq_of_vsub_eq_zero
    have hvPA : P -ᵥ A = lam • (B -ᵥ P) := vsub_eq_segmentFractionalRatio_smul hP hPB
    rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub,
      show A -ᵥ P = -(P -ᵥ A) from (neg_vsub_eq_vsub_rev P A).symm, hvPA, neg_smul, sub_self]
  constructor
  · intro hS
    have hPA : P ≠ A := hS.left_ne
    have ht_lt_zero : lam / (1 + lam) < 0 := by
      by_contra! hnonneg
      rcases eq_or_lt_of_le hnonneg with h0 | hpos
      · exact hPA (by rw [hline, ← h0, AffineMap.lineMap_apply_zero])
      · have hlt1 : lam / (1 + lam) < 1 := by
          by_contra! hge1
          have hge1' : 1 < lam / (1 + lam) := lt_of_le_of_ne hge1 hne.symm
          have hS' : Sbtw ℝ A B P := by
            have hB : B = AffineMap.lineMap A P ((lam / (1 + lam))⁻¹) := by
              apply eq_of_vsub_eq_zero
              have hv0 : P -ᵥ A = (lam / (1 + lam)) • (B -ᵥ A) := by
                nth_rw 1 [hline]
                exact AffineMap.lineMap_vsub_left A B _
              rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, hv0, smul_smul,
                inv_mul_cancel₀ hpos.ne', one_smul, sub_self]
            rw [hB, sbtw_lineMap_iff]
            refine ⟨fun h ↦ hPA h.symm, inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ hge1'⟩
          exact hAB (hS.wbtw.swap_right_iff.mp hS'.symm.wbtw)
        have hS'' : Sbtw ℝ A P B := by
          rw [hline, sbtw_lineMap_iff]
          exact ⟨hAB, hpos, hlt1⟩
        exact hPA (hS.wbtw.swap_left_iff.mp hS''.wbtw)
    rcases div_neg_iff.mp ht_lt_zero with ⟨hlam_pos, h1_neg⟩ | ⟨hlam_neg, h1_pos⟩
    · linarith
    · exact ⟨by linarith, hlam_neg⟩
  · rintro ⟨hm1, h0⟩
    have h1_pos : 0 < 1 + lam := by linarith
    have hneg_pos : 0 < -lam := neg_pos.mpr h0
    have hneg_lt_one : -lam < 1 := by linarith
    rw [hA, sbtw_lineMap_iff]
    exact ⟨hPB, hneg_pos, hneg_lt_one⟩

/-- On `line[ℝ, A, B]` with `P ≠ B`, `Wbtw ℝ A P B` holds iff `0 ≤ segmentFractionalRatio A B P`. -/
theorem wbtw_iff_segmentFractionalRatio_nonneg {A B P : Pt} (hP : P ∈ line[ℝ, A, B])
    (hPB : P ≠ B) :
    Wbtw ℝ A P B ↔ 0 ≤ segmentFractionalRatio A B P := by
  have hAB : A ≠ B := ne_of_mem_line_ne hP hPB
  set lam := segmentFractionalRatio A B P
  have h1 : 1 + lam ≠ 0 := one_add_segmentFractionalRatio_ne_zero hP hPB
  have hline : AffineMap.lineMap A B (lam / (1 + lam)) = P :=
    lineMap_segmentFractionalRatio hP hPB
  rw [← hline, wbtw_lineMap_iff]
  constructor
  · rintro (rfl | ⟨ht0, ht1⟩)
    · exact False.elim (hAB rfl)
    · by_contra! hneg
      have hdiv : 1 / (1 + lam) = 1 - lam / (1 + lam) := by
        field_simp [h1]
        ring
      have hne0 : 1 / (1 + lam) ≠ 0 := one_div_ne_zero h1
      have h1pos : 0 < 1 / (1 + lam) := lt_of_le_of_ne (by linarith) hne0.symm
      have hden_pos : 0 < 1 + lam := one_div_pos.mp h1pos
      have hlam_nonneg : 0 ≤ lam := (div_nonneg_iff.mp ht0).elim (fun ⟨h, _⟩ ↦ h)
        (fun ⟨_, h⟩ ↦ False.elim (by linarith))
      linarith
  · intro hlam
    right
    have h1pos : 0 < 1 + lam := by linarith
    refine ⟨div_nonneg hlam h1pos.le, ?_⟩
    rw [div_le_one h1pos]
    linarith

/-- On `line[ℝ, A, B]` with `P ≠ B`, `P = A ∨ Sbtw ℝ A P B` holds iff
`0 ≤ segmentFractionalRatio A B P`. -/
theorem eq_left_or_sbtw_iff_segmentFractionalRatio_nonneg {A B P : Pt} (hP : P ∈ line[ℝ, A, B])
    (hPB : P ≠ B) :
    (P = A ∨ Sbtw ℝ A P B) ↔ 0 ≤ segmentFractionalRatio A B P := by
  rw [← wbtw_iff_segmentFractionalRatio_nonneg hP hPB]
  constructor
  · rintro (rfl | hS)
    · exact wbtw_self_left ℝ P B
    · exact hS.wbtw
  · intro hW
    by_cases hPA : P = A
    · exact Or.inl hPA
    · exact Or.inr ⟨hW, hPA, hPB⟩

/-- On `line[ℝ, A, B]` with `P ≠ B`, `Sbtw ℝ A B P` holds iff
`segmentFractionalRatio A B P < -1`. -/
theorem sbtw_right_iff_segmentFractionalRatio_lt_neg_one {A B P : Pt} (hP : P ∈ line[ℝ, A, B])
    (hAB : A ≠ B) (hPB : P ≠ B) :
    Sbtw ℝ A B P ↔ segmentFractionalRatio A B P < -1 := by
  set lam := segmentFractionalRatio A B P
  have h1 : 1 + lam ≠ 0 := one_add_segmentFractionalRatio_ne_zero hP hPB
  have hline : AffineMap.lineMap A B (lam / (1 + lam)) = P :=
    lineMap_segmentFractionalRatio hP hPB
  constructor
  · intro hS
    have hnot_left : ¬ Sbtw ℝ P A B := fun h ↦ hAB (hS.wbtw.swap_left_iff.mp h.symm.wbtw)
    have hnot_mid : ¬ Wbtw ℝ A P B := fun h ↦ hPB.symm (hS.wbtw.swap_right_iff.mp h)
    have hnot_nonneg : ¬ (0 ≤ lam) :=
      mt (wbtw_iff_segmentFractionalRatio_nonneg hP hPB).mpr hnot_mid
    have hnot_Ioo : ¬ (lam ∈ Set.Ioo (-1 : ℝ) 0) :=
      mt (sbtw_left_iff_segmentFractionalRatio_mem_Ioo hP hAB hPB).mpr hnot_left
    have hlt0 : lam < 0 := lt_of_not_ge hnot_nonneg
    rcases lt_trichotomy lam (-1) with hlt | heq | hgt
    · exact hlt
    · exact False.elim (segmentFractionalRatio_ne_neg_one hP hAB hPB heq)
    · exact False.elim (hnot_Ioo ⟨hgt, hlt0⟩)
  · intro hlt
    have hlam_neg : lam < 0 := lt_trans hlt (by norm_num)
    have h1_neg : 1 + lam < 0 := by linarith
    have hPA : P ≠ A := by
      intro h
      have hlt' : segmentFractionalRatio A B P < -1 := hlt
      rw [h, segmentFractionalRatio_left] at hlt'
      linarith
    have hB' : B = AffineMap.lineMap A P ((1 + lam) / lam) := by
      apply eq_of_vsub_eq_zero
      have hv : P -ᵥ A = (lam / (1 + lam)) • (B -ᵥ A) := by
        rw [← hline, AffineMap.lineMap_vsub_left]
      rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, hv, smul_smul]
      have hmul : ((1 + lam) / lam) * (lam / (1 + lam)) = 1 := by
        field_simp [h1, hlam_neg.ne]
      rw [hmul, one_smul, sub_self]
    rw [hB', sbtw_lineMap_iff]
    refine ⟨hPA.symm, div_pos_of_neg_of_neg h1_neg hlam_neg, ?_⟩
    rw [div_lt_one_of_neg hlam_neg]
    linarith

end Betweenness

section OriginFreeAndBijection

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V Pt]

/-- Origin-free frame identity: for `P ∈ line[ℝ, A, B]` with `P ≠ B` and any origin `O`,
$P -_{\mathrm{v}} O = (1 + \lambda)^{-1}(A -_{\mathrm{v}} O) +
(\lambda / (1 + \lambda))(B -_{\mathrm{v}} O)$. -/
theorem vsub_eq_segmentFractionalRatio_weights {A B P : Pt} (hP : P ∈ line[ℝ, A, B])
    (hPB : P ≠ B) (O : Pt) :
    let lam := segmentFractionalRatio A B P
    P -ᵥ O = (1 + lam)⁻¹ • (A -ᵥ O) + (lam / (1 + lam)) • (B -ᵥ O) := by
  intro lam
  have h1 : 1 + lam ≠ 0 := one_add_segmentFractionalRatio_ne_zero hP hPB
  have hv : P -ᵥ A = lam • (B -ᵥ P) := vsub_eq_segmentFractionalRatio_smul hP hPB
  have hrel : (1 + lam) • (P -ᵥ O) = (A -ᵥ O) + lam • (B -ᵥ O) := by
    have hPA : P -ᵥ A = (P -ᵥ O) - (A -ᵥ O) := (vsub_sub_vsub_cancel_right P A O).symm
    have hBP : B -ᵥ P = (B -ᵥ O) - (P -ᵥ O) := (vsub_sub_vsub_cancel_right B P O).symm
    rw [hPA, hBP, smul_sub] at hv
    rw [add_smul, one_smul]
    calc (P -ᵥ O) + lam • (P -ᵥ O)
        = ((P -ᵥ O) - (A -ᵥ O)) + (A -ᵥ O) + lam • (P -ᵥ O) := by abel
      _ = lam • (B -ᵥ O) - lam • (P -ᵥ O) + (A -ᵥ O) + lam • (P -ᵥ O) := by rw [hv]
      _ = (A -ᵥ O) + lam • (B -ᵥ O) := by abel
  apply_fun fun v : V ↦ (1 + lam)⁻¹ • v at hrel
  rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_add, smul_smul,
    show (1 + lam)⁻¹ * lam = lam / (1 + lam) from by ring] at hrel
  exact hrel

/-- One-dimensional coordinate formula: if $A -_{\mathrm{v}} O = x_A e$,
$B -_{\mathrm{v}} O = x_B e$, and $P -_{\mathrm{v}} O = x e$ with $e \ne 0$ and $x \ne x_B$,
then $\lambda_{AB}(P) = (x - x_A) / (x_B - x)$. -/
theorem segmentFractionalRatio_eq_sub_div_sub {O A B P : Pt} {e : V} (he : e ≠ 0)
    {xA xB x : ℝ} (hA : A -ᵥ O = xA • e) (hB : B -ᵥ O = xB • e) (hP : P -ᵥ O = x • e)
    (hxB : x ≠ xB) :
    segmentFractionalRatio A B P = (x - xA) / (xB - x) := by
  have hxb_ne : xB - x ≠ 0 := sub_ne_zero.mpr hxB.symm
  have hPA : P -ᵥ A = (x - xA) • e := by
    rw [← vsub_sub_vsub_cancel_right P A O, hP, hA, sub_smul]
  have hBP : B -ᵥ P = (xB - x) • e := by
    rw [← vsub_sub_vsub_cancel_right B P O, hB, hP, sub_smul]
  have hPB : P ≠ B := by
    intro h
    have h0 : B -ᵥ P = 0 := vsub_eq_zero_iff_eq.mpr h.symm
    rw [hBP, smul_eq_zero] at h0
    exact hxb_ne (h0.resolve_right he)
  have he_norm : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  rw [segmentFractionalRatio_apply, hPA, hBP, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [he_norm, hxb_ne]

/-- One-dimensional bijection between $\{x \in \mathbb{R} \mid x \ne x_B\}$ and
$\{\lambda \in \mathbb{R} \mid \lambda \ne -1\}$ via $x \mapsto (x - x_A) / (x_B - x)$ when
$x_A \ne x_B$. -/
theorem segmentFractionalRatio_bijective_real {xA xB : ℝ} (hxAB : xA ≠ xB) :
    Function.Bijective (fun x : {x : ℝ // x ≠ xB} ↦
      (⟨(x.val - xA) / (xB - x.val), by
        intro h
        have hx : xB - x.val ≠ 0 := sub_ne_zero.mpr x.property.symm
        have heq : x.val - xA = -(xB - x.val) := by
          simpa using (div_eq_iff hx).mp h
        exact hxAB (by linarith)⟩ : {lam : ℝ // lam ≠ -1})) := by
  constructor
  · intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
    simp only [Subtype.mk.injEq] at h
    have h1 : xB - x₁ ≠ 0 := sub_ne_zero.mpr hx₁.symm
    have h2 : xB - x₂ ≠ 0 := sub_ne_zero.mpr hx₂.symm
    have hcross : (x₁ - xA) * (xB - x₂) = (x₂ - xA) * (xB - x₁) :=
      (div_eq_div_iff h1 h2).mp h
    have hfac : (x₁ - x₂) * (xB - xA) = 0 := by linarith
    have hxBA : xB - xA ≠ 0 := sub_ne_zero.mpr hxAB.symm
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hxBA))
  · intro ⟨lam, hlam⟩
    have h1 : 1 + lam ≠ 0 := by
      intro h
      exact hlam (by linarith)
    have hxBA : xB - xA ≠ 0 := sub_ne_zero.mpr hxAB.symm
    refine ⟨⟨(xA + lam * xB) / (1 + lam), ?_⟩, Subtype.ext ?_⟩
    · intro h
      have heq : xA + lam * xB = xB * (1 + lam) := (div_eq_iff h1).mp h
      exact hxAB (by linarith)
    · dsimp only
      have hnum : (xA + lam * xB) / (1 + lam) - xA = lam * (xB - xA) / (1 + lam) := by
        field_simp [h1]
        ring
      have hden : xB - (xA + lam * xB) / (1 + lam) = (xB - xA) / (1 + lam) := by
        field_simp [h1]
        ring
      rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ lam hxBA]

end OriginFreeAndBijection

section Identities

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V Pt]

/-- Equation (2.4.1): $\lambda_{AB}(P) \cdot \lambda_{BA}(P) = 1$ for `P ∈ line[ℝ, A, B]` with
`P ≠ A` and `P ≠ B`. -/
theorem segmentFractionalRatio_mul_symm {A B P : Pt} (hP : P ∈ line[ℝ, A, B])
    (hPA : P ≠ A) (hPB : P ≠ B) :
    segmentFractionalRatio A B P * segmentFractionalRatio B A P = 1 := by
  have h1 : P -ᵥ A = segmentFractionalRatio A B P • (B -ᵥ P) :=
    vsub_eq_segmentFractionalRatio_smul hP hPB
  have hP' : P ∈ line[ℝ, B, A] := by rwa [AffineSubspace.affineSpan_pair_comm]
  have h2 : P -ᵥ B = segmentFractionalRatio B A P • (A -ᵥ P) :=
    vsub_eq_segmentFractionalRatio_smul hP' hPA
  have h1' : P -ᵥ A =
      (segmentFractionalRatio A B P * segmentFractionalRatio B A P) • (P -ᵥ A) := by
    calc P -ᵥ A = segmentFractionalRatio A B P • (-(P -ᵥ B)) := by
          rw [h1, neg_vsub_eq_vsub_rev]
      _ = segmentFractionalRatio A B P • (-(segmentFractionalRatio B A P • (A -ᵥ P))) := by
          rw [h2]
      _ = (segmentFractionalRatio A B P * segmentFractionalRatio B A P) • (-(A -ᵥ P)) := by
          rw [← smul_neg, smul_smul]
      _ = (segmentFractionalRatio A B P * segmentFractionalRatio B A P) • (P -ᵥ A) := by
          rw [neg_vsub_eq_vsub_rev]
  have hv : P -ᵥ A ≠ (0 : V) := vsub_ne_zero.mpr hPA
  have hsub : (segmentFractionalRatio A B P * segmentFractionalRatio B A P - 1) • (P -ᵥ A) = 0 := by
    rw [sub_smul, one_smul, ← h1', sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)

/-- Equation (2.4.2): $\kappa_{AB}(P) + \kappa_{BA}(P) = 1$ for `P ∈ line[ℝ, A, B]` with
`A ≠ B`. -/
theorem segmentIntegralRatio_add_symm {A B P : Pt} (hP : P ∈ line[ℝ, A, B]) (hAB : A ≠ B) :
    segmentIntegralRatio A B P + segmentIntegralRatio B A P = 1 := by
  have hP' : P ∈ line[ℝ, B, A] := by rwa [AffineSubspace.affineSpan_pair_comm]
  have h1 := vsub_eq_segmentIntegralRatio_smul hP
  have h2 := vsub_eq_segmentIntegralRatio_smul hP'
  have hsum : (segmentIntegralRatio A B P + segmentIntegralRatio B A P - 1) • (B -ᵥ A) =
      (0 : V) := by
    rw [sub_smul, add_smul, one_smul, ← h1,
      show B -ᵥ A = -(A -ᵥ B) from (neg_vsub_eq_vsub_rev A B).symm, smul_neg, ← h2]
    calc (P -ᵥ A) + -(P -ᵥ B) - -(A -ᵥ B)
        = (P -ᵥ A) - (P -ᵥ B) + (A -ᵥ B) := by abel
      _ = (B -ᵥ A) + (A -ᵥ B) := by rw [vsub_sub_vsub_cancel_left]
      _ = 0 := by rw [vsub_add_vsub_cancel, vsub_self]
  have hv : B -ᵥ A ≠ (0 : V) := vsub_ne_zero.mpr hAB.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_right hv)

/-- Equation (2.4.3): $\kappa_{AB}(P) = \lambda_{AB}(P) / (1 + \lambda_{AB}(P))$ for
`P ∈ line[ℝ, A, B]` with `P ≠ B`. -/
theorem segmentIntegralRatio_eq_segmentFractionalRatio_div {A B P : Pt}
    (hP : P ∈ line[ℝ, A, B]) (hPB : P ≠ B) :
    segmentIntegralRatio A B P =
      segmentFractionalRatio A B P / (1 + segmentFractionalRatio A B P) := by
  have hAB : A ≠ B := ne_of_mem_line_ne hP hPB
  have hline := lineMap_segmentFractionalRatio hP hPB
  nth_rw 1 [← hline]
  exact segmentIntegralRatio_lineMap hAB _

/-- Equation (2.4.4): $\kappa_{AB}(P)^{-1} - \lambda_{AB}(P)^{-1} = 1$ for
`P ∈ line[ℝ, A, B]` with `P ≠ A` and `P ≠ B`. -/
theorem inv_segmentIntegralRatio_sub_inv_segmentFractionalRatio {A B P : Pt}
    (hP : P ∈ line[ℝ, A, B]) (hPA : P ≠ A) (hPB : P ≠ B) :
    (segmentIntegralRatio A B P)⁻¹ - (segmentFractionalRatio A B P)⁻¹ = 1 := by
  have hlam0 : segmentFractionalRatio A B P ≠ 0 := by
    intro h
    have hv := vsub_eq_segmentFractionalRatio_smul hP hPB
    rw [h, zero_smul] at hv
    exact hPA (vsub_eq_zero_iff_eq.mp hv)
  have h1 : 1 + segmentFractionalRatio A B P ≠ 0 :=
    one_add_segmentFractionalRatio_ne_zero hP hPB
  rw [segmentIntegralRatio_eq_segmentFractionalRatio_div hP hPB, inv_div]
  field_simp [hlam0]
  ring

/-- Equation (2.4.5), first form: $\lambda_{AB}(P) = \kappa_{AB}(P) / (1 - \kappa_{AB}(P))$ for
`P ∈ line[ℝ, A, B]` with `P ≠ B`. -/
theorem segmentFractionalRatio_eq_segmentIntegralRatio_div {A B P : Pt}
    (hP : P ∈ line[ℝ, A, B]) (hPB : P ≠ B) :
    segmentFractionalRatio A B P =
      segmentIntegralRatio A B P / (1 - segmentIntegralRatio A B P) := by
  have h1 : 1 + segmentFractionalRatio A B P ≠ 0 :=
    one_add_segmentFractionalRatio_ne_zero hP hPB
  rw [segmentIntegralRatio_eq_segmentFractionalRatio_div hP hPB]
  field_simp [h1]
  ring

/-- Equation (2.4.5), symmetric form: $\lambda_{AB}(P) = \kappa_{AB}(P) / \kappa_{BA}(P)$ for
`P ∈ line[ℝ, A, B]` with `P ≠ B`. -/
theorem segmentFractionalRatio_eq_segmentIntegralRatio_div_symm {A B P : Pt}
    (hP : P ∈ line[ℝ, A, B]) (hPB : P ≠ B) :
    segmentFractionalRatio A B P =
      segmentIntegralRatio A B P / segmentIntegralRatio B A P := by
  have hAB : A ≠ B := ne_of_mem_line_ne hP hPB
  rw [segmentFractionalRatio_eq_segmentIntegralRatio_div hP hPB,
    ← segmentIntegralRatio_add_symm hP hAB]
  ring_nf

/-- Equation (2.4.6): $\lambda_{AB}(P) = -\kappa_{PB}(A)$. -/
theorem segmentFractionalRatio_eq_neg_segmentIntegralRatio (A B P : Pt) :
    segmentFractionalRatio A B P = -segmentIntegralRatio P B A := by
  rw [segmentFractionalRatio_apply, segmentIntegralRatio_apply,
    show A -ᵥ P = -(P -ᵥ A) from (neg_vsub_eq_vsub_rev P A).symm, inner_neg_left, neg_div,
    neg_neg]

/-- Equation (2.4.7): $\kappa_{AB}(P) = -\lambda_{PB}(A)$. -/
theorem segmentIntegralRatio_eq_neg_segmentFractionalRatio (A B P : Pt) :
    segmentIntegralRatio A B P = -segmentFractionalRatio P B A := by
  rw [segmentIntegralRatio_apply, segmentFractionalRatio_apply,
    show A -ᵥ P = -(P -ᵥ A) from (neg_vsub_eq_vsub_rev P A).symm, inner_neg_left, neg_div,
    neg_neg]

end Identities

section Witnesses

/-- Non-degenerate interior witness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem segmentRatio_witness_sbtw :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
    let P : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    Sbtw ℝ A P B ∧ segmentFractionalRatio A B P = 1 / 2 ∧
      segmentIntegralRatio A B P = 1 / 3 := by
  intro A B P
  have hline : P = AffineMap.lineMap A B (1 / 3 : ℝ) := by
    ext i
    fin_cases i <;> simp [A, B, P, AffineMap.lineMap_apply_module]
  have hAB : A ≠ B := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [A, B] at h0
  have hPB : P ≠ B := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [P, B] at h0
  have hS : Sbtw ℝ A P B := by
    rw [hline, sbtw_lineMap_iff]
    exact ⟨hAB, by norm_num, by norm_num⟩
  have hPmem : P ∈ line[ℝ, A, B] := by
    rw [hline]
    exact AffineMap.lineMap_mem_affineSpan_pair (1 / 3 : ℝ) A B
  have hkappa : segmentIntegralRatio A B P = 1 / 3 := by
    rw [hline]
    exact segmentIntegralRatio_lineMap hAB (1 / 3)
  have hlam : segmentFractionalRatio A B P = 1 / 2 := by
    rw [segmentFractionalRatio_eq_segmentIntegralRatio_div hPmem hPB, hkappa]
    norm_num
  exact ⟨hS, hlam, hkappa⟩

/-- External ray witness on `EuclideanSpace ℝ (Fin 2)` with `segmentFractionalRatio < -1`. -/
theorem segmentRatio_witness_external :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
    let Q : EuclideanSpace ℝ (Fin 2) := !₂[5, 0]
    Sbtw ℝ A B Q ∧ segmentFractionalRatio A B Q = -5 / 2 := by
  intro A B Q
  have hAB : A ≠ B := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [A, B] at h0
  have hQB : Q ≠ B := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [Q, B] at h0
  have hline : Q = AffineMap.lineMap A B (5 / 3 : ℝ) := by
    ext i
    fin_cases i <;> simp [A, B, Q, AffineMap.lineMap_apply_module]
  have hQmem : Q ∈ line[ℝ, A, B] := by
    rw [hline]
    exact AffineMap.lineMap_mem_affineSpan_pair (5 / 3 : ℝ) A B
  have hkappa : segmentIntegralRatio A B Q = 5 / 3 := by
    rw [hline]
    exact segmentIntegralRatio_lineMap hAB (5 / 3)
  have hlam : segmentFractionalRatio A B Q = -5 / 2 := by
    rw [segmentFractionalRatio_eq_segmentIntegralRatio_div hQmem hQB, hkappa]
    norm_num
  have hS : Sbtw ℝ A B Q :=
    (sbtw_right_iff_segmentFractionalRatio_lt_neg_one hQmem hAB hQB).mpr (by rw [hlam]; norm_num)
  exact ⟨hS, hlam⟩

end Witnesses

end EuclideanGeometry
