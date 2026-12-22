module

public import PaperLib.Analysis.Spectral.JointSpectrum.ProjectionLattice
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Joint Spectrum of Orthogonal Projections

Complete characterization of invertibility and the projective joint spectrum of pairs and finite
families of orthogonal projections on finite-dimensional complex Hilbert spaces, together with
explicit positive, mixed, and negative witnesses on `EuclideanSpace ℂ (Fin 3)`.

## Main declarations

* `ContinuousLinearMap.isUnit_iff_ker_eq_bot`: invertibility on a finite-dimensional Hilbert space
  via trivial kernel.
* `IsStarProjection.isUnit_iff_eq_one`,
  `IsStarProjection.isUnit_add_iff_projJoin_eq_one`,
  `IsStarProjection.isUnit_sub_iff_projJoin_eq_one_and_projMeet_eq_zero`.
* `IsStarProjection.jointSpectrum_pair_eq`,
  `IsStarProjection.jointSpectrum_pair_eq_of_iff`: complete characterization of the joint spectrum
  of two orthogonal projections and invariance criterion.
* `IsStarProjection.isUnit_sum_iff_projISup_eq_one`,
  `IsStarProjection.jointSpectrum_eq_univ_iff_projISup_ne_one`,
  `IsStarProjection.jointSpectrum_fin_of_projISup_ne_one`,
  `IsStarProjection.projISup_eq_one_of_jointSpectrum_subset`.
* `ContinuousLinearMap.exists_complementary_projections_fin_three`,
  `ContinuousLinearMap.exists_overlapping_spanning_projections_fin_three`,
  `ContinuousLinearMap.exists_nonspanning_projections_fin_three`.

## References

* Wenhua Qian, Dandan Xiao, Tanghong Tao, Wenming Wu, Xin Yi, *Joint spectrum shrinking maps on
  projections*, arXiv:2212.12895 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace ContinuousLinearMap

/-! ### Part 1: Joint spectrum of orthogonal projections -/

section JointSpectrumProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

omit [CompleteSpace H] in
/-- On a finite-dimensional Hilbert space, a bounded operator is invertible iff its kernel is
trivial. -/
theorem isUnit_iff_ker_eq_bot (T : H →L[ℂ] H) :
    IsUnit T ↔ LinearMap.ker T.toLinearMap = ⊥ := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hTx : (u : H →L[ℂ] H) x = 0 := hx
    calc
      x = ((u⁻¹ * u : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x := by simp
      _ = ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ((u : H →L[ℂ] H) x) := rfl
      _ = 0 := by rw [hTx, map_zero]
  · intro hker
    have hinj : Function.Injective T.toLinearMap := LinearMap.ker_eq_bot.mp hker
    have hsurj : Function.Surjective T.toLinearMap :=
      LinearMap.injective_iff_surjective.mp hinj
    let e : H ≃ₗ[ℂ] H := LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩
    let S : H →L[ℂ] H := ⟨e.symm.toLinearMap, e.symm.toLinearMap.continuous_of_finiteDimensional⟩
    refine ⟨⟨T, S, ?_, ?_⟩, rfl⟩
    · ext x
      exact e.apply_symm_apply x
    · ext x
      exact e.symm_apply_apply x

omit [CompleteSpace H] in
/-- Scaling a bounded operator by a nonzero complex scalar preserves invertibility. -/
theorem isUnit_smul_iff_of_ne_zero {c : ℂ} (hc : c ≠ 0) (T : H →L[ℂ] H) :
    IsUnit (c • T) ↔ IsUnit T := by
  rw [isUnit_iff_ker_eq_bot, isUnit_iff_ker_eq_bot]
  have hker : LinearMap.ker (c • T).toLinearMap = LinearMap.ker T.toLinearMap := by
    ext x
    simp [hc]
  rw [hker]

end JointSpectrumProjections

end ContinuousLinearMap

namespace IsStarProjection

section JointSpectrumProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-- A star projection is invertible iff it equals `1`. -/
theorem isUnit_iff_eq_one {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    IsUnit P ↔ P = 1 := by
  rw [ContinuousLinearMap.isUnit_iff_ker_eq_bot, hP.ker_eq_orthogonal_projRange,
    Submodule.orthogonal_eq_bot_iff]
  exact ⟨fun h ↦ hP.projRange_injective (.one (H →L[ℂ] H)) (by simpa using h),
    fun h ↦ by simp [h]⟩

omit [FiniteDimensional ℂ H] in
/-- For a star projection `P`, `x - P x` is orthogonal to `P.projRange`. -/
theorem sub_mem_orthogonal_projRange {P : H →L[ℂ] H}
    (hP : IsStarProjection P) (x : H) :
    x - P x ∈ P.projRangeᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨y, rfl⟩
  rw [inner_sub_right, sub_eq_zero]
  calc
    ⟪P y, x⟫_ℂ = ⟪(P * P) y, x⟫_ℂ := by rw [hP.isIdempotentElem.eq]
    _ = ⟪P (P y), x⟫_ℂ := rfl
    _ = ⟪P y, (star P) x⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪P y, P x⟫_ℂ := by rw [hP.isSelfAdjoint.star_eq]

omit [FiniteDimensional ℂ H] in
/-- Key identity: if `a, b ≠ 0` and `a • P x + b • Q x = 0` for star projections `P, Q`, then
`P x = Q x`. -/
private lemma apply_eq_of_smul_add_smul_eq_zero {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {x : H} (hx : a • P x + b • Q x = 0) :
    P x = Q x := by
  have hPx_mem : P x ∈ Q.projRange := by
    have h : P x = (-(b / a)) • Q x := by
      have h1 : a • P x = -(b • Q x) := eq_neg_of_add_eq_zero_left hx
      calc
        P x = a⁻¹ • (a • P x) := by rw [inv_smul_smul₀ ha]
        _ = a⁻¹ • (-(b • Q x)) := by rw [h1]
        _ = (-(b / a)) • Q x := by
          rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
    rw [h]
    exact Submodule.smul_mem _ _ ⟨x, rfl⟩
  have hQx_mem : Q x ∈ P.projRange := by
    have h : Q x = (-(a / b)) • P x := by
      have h1 : b • Q x = -(a • P x) := eq_neg_of_add_eq_zero_right hx
      calc
        Q x = b⁻¹ • (b • Q x) := by rw [inv_smul_smul₀ hb]
        _ = b⁻¹ • (-(a • P x)) := by rw [h1]
        _ = (-(a / b)) • P x := by
          rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
    rw [h]
    exact Submodule.smul_mem _ _ ⟨x, rfl⟩
  have hPQ_inner : ⟪P x, Q x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
    have h0 : ⟪P x, x - Q x⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hPx_mem (hQ.sub_mem_orthogonal_projRange x)
    rw [inner_sub_right, sub_eq_zero] at h0
    rw [← h0, hP.inner_apply_self, inner_self_eq_norm_sq_to_K]
    rfl
  have hQP_inner : ⟪Q x, P x⟫_ℂ = ⟪Q x, Q x⟫_ℂ := by
    have h0 : ⟪Q x, x - P x⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hQx_mem (hP.sub_mem_orthogonal_projRange x)
    rw [inner_sub_right, sub_eq_zero] at h0
    rw [← h0, hQ.inner_apply_self, inner_self_eq_norm_sq_to_K]
    rfl
  have hnorm_zero : ⟪P x - Q x, P x - Q x⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hPQ_inner, hQP_inner]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm_zero)

/-- For nonzero scalars `a, b` with `a + b ≠ 0`, the kernel of `a • P + b • Q` equals
`(P.projRange ⊔ Q.projRange)ᗮ`. -/
theorem ker_smul_add_smul_of_add_ne_zero {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    LinearMap.ker (a • P + b • Q).toLinearMap = (P.projRange ⊔ Q.projRange)ᗮ := by
  ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, add_apply,
    smul_apply, smul_apply, ← Submodule.inf_orthogonal,
    Submodule.mem_inf, ← hP.apply_eq_zero_iff, ← hQ.apply_eq_zero_iff]
  constructor
  · intro hx
    have hPQ : P x = Q x := apply_eq_of_smul_add_smul_eq_zero hP hQ ha hb hx
    have hsum : (a + b) • P x = 0 := by
      rw [add_smul]
      rwa [← hPQ] at hx
    have hPx : P x = 0 := (smul_eq_zero.mp hsum).resolve_left hab
    exact ⟨hPx, hPQ ▸ hPx⟩
  · rintro ⟨hPx, hQx⟩
    simp [hPx, hQx]

/-- The kernel of `P - Q` equals `(P.projRange ⊓ Q.projRange) ⊔ (P.projRange ⊔ Q.projRange)ᗮ`. -/
theorem ker_sub {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    LinearMap.ker (P - Q).toLinearMap =
      (P.projRange ⊓ Q.projRange) ⊔ (P.projRange ⊔ Q.projRange)ᗮ := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hPQ : P x = Q x := sub_eq_zero.mp hx
    have hu : P x ∈ P.projRange ⊓ Q.projRange := ⟨⟨x, rfl⟩, ⟨x, hPQ.symm⟩⟩
    have hw : x - P x ∈ (P.projRange ⊔ Q.projRange)ᗮ := by
      rw [← Submodule.inf_orthogonal, Submodule.mem_inf]
      refine ⟨hP.sub_mem_orthogonal_projRange x, ?_⟩
      rw [hPQ]
      exact hQ.sub_mem_orthogonal_projRange x
    have hx_eq : P x + (x - P x) = x := add_sub_cancel _ _
    rw [← hx_eq]
    exact Submodule.add_mem_sup hu hw
  · refine sup_le ?_ ?_
    · rintro x ⟨hxP, hxQ⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
        (hP.mem_projRange_iff x).mp hxP, (hQ.mem_projRange_iff x).mp hxQ, sub_self]
    · intro x hx
      rw [← Submodule.inf_orthogonal, Submodule.mem_inf] at hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
        (hP.apply_eq_zero_iff x).mpr hx.1, (hQ.apply_eq_zero_iff x).mpr hx.2, sub_self]

/-- The sum `P + Q` of two star projections is invertible iff `projJoin P Q = 1`. -/
theorem isUnit_add_iff_projJoin_eq_one {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    IsUnit (P + Q) ↔ ContinuousLinearMap.projJoin P Q = 1 := by
  have h1 : P + Q = (1 : ℂ) • P + (1 : ℂ) • Q := by simp
  rw [h1, ContinuousLinearMap.isUnit_iff_ker_eq_bot,
    hP.ker_smul_add_smul_of_add_ne_zero hQ one_ne_zero one_ne_zero (by norm_num),
    Submodule.orthogonal_eq_bot_iff, ContinuousLinearMap.projJoin_eq_one_iff]

/-- The difference `P - Q` of two star projections is invertible iff `projJoin P Q = 1` and
`projMeet P Q = 0`. -/
theorem isUnit_sub_iff_projJoin_eq_one_and_projMeet_eq_zero
    {P Q : H →L[ℂ] H} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    IsUnit (P - Q) ↔
      ContinuousLinearMap.projJoin P Q = 1 ∧ ContinuousLinearMap.projMeet P Q = 0 := by
  rw [ContinuousLinearMap.isUnit_iff_ker_eq_bot, IsStarProjection.ker_sub hP hQ, sup_eq_bot_iff,
    Submodule.orthogonal_eq_bot_iff, ContinuousLinearMap.projJoin_eq_one_iff,
    ContinuousLinearMap.projMeet_eq_zero_iff, and_comm]

/-- Complete characterization of the joint spectrum of two orthogonal projections on a nontrivial
finite-dimensional complex Hilbert space. -/
theorem jointSpectrum_pair_eq [Nontrivial H] {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (c : Fin 2 → ℂ) :
    c ∈ Algebra.jointSpectrum ℂ ![P, Q] ↔
      (ContinuousLinearMap.projJoin P Q ≠ 1) ∨
      (c 0 = 0 ∧ (c 1 = 0 ∨ Q ≠ 1)) ∨
      (c 1 = 0 ∧ (c 0 = 0 ∨ P ≠ 1)) ∨
      (c 0 + c 1 = 0 ∧ ContinuousLinearMap.projMeet P Q ≠ 0) := by
  rw [Algebra.mem_jointSpectrum_iff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  by_cases ha : c 0 = 0
  · by_cases hb : c 1 = 0
    · simp [ha, hb]
    · have hQjoin : Q = 1 → ContinuousLinearMap.projJoin P Q = 1 := by
        rintro rfl
        rw [ContinuousLinearMap.projJoin_eq_one_iff, ContinuousLinearMap.projRange_one,
          sup_top_eq]
      have hunit : IsUnit (c 1 • Q) ↔ Q = 1 :=
        (ContinuousLinearMap.isUnit_smul_iff_of_ne_zero hb Q).trans hQ.isUnit_iff_eq_one
      simp only [ha, zero_smul, zero_add, hunit, hb, false_or, true_and, false_and, or_false]
      constructor
      · intro hQne
        exact Or.inr hQne
      · rintro (hjoin | hQne)
        · exact fun hQ1 ↦ hjoin (hQjoin hQ1)
        · exact hQne
  · by_cases hb : c 1 = 0
    · have hPjoin : P = 1 → ContinuousLinearMap.projJoin P Q = 1 := by
        rintro rfl
        rw [ContinuousLinearMap.projJoin_eq_one_iff, ContinuousLinearMap.projRange_one,
          top_sup_eq]
      have hunit : IsUnit (c 0 • P) ↔ P = 1 :=
        (ContinuousLinearMap.isUnit_smul_iff_of_ne_zero ha P).trans hP.isUnit_iff_eq_one
      simp only [hb, zero_smul, add_zero, hunit, ha, false_or, true_and, false_and, or_false]
      constructor
      · intro hPne
        exact Or.inr hPne
      · rintro (hjoin | hPne)
        · exact fun hP1 ↦ hjoin (hPjoin hP1)
        · exact hPne
    · by_cases hab : c 0 + c 1 = 0
      · have hneg : c 1 = -c 0 := eq_neg_of_add_eq_zero_right hab
        have hcomb : c 0 • P + c 1 • Q = c 0 • (P - Q) := by
          rw [hneg, neg_smul, ← sub_eq_add_neg, smul_sub]
        have hunit : IsUnit (c 0 • (P - Q)) ↔
            ContinuousLinearMap.projJoin P Q = 1 ∧ ContinuousLinearMap.projMeet P Q = 0 :=
          (ContinuousLinearMap.isUnit_smul_iff_of_ne_zero ha (P - Q)).trans
            (hP.isUnit_sub_iff_projJoin_eq_one_and_projMeet_eq_zero hQ)
        rw [hcomb, hunit, not_and_or]
        simp [ha, hb, hab]
      · have hunit : IsUnit (c 0 • P + c 1 • Q) ↔ ContinuousLinearMap.projJoin P Q = 1 := by
          rw [ContinuousLinearMap.isUnit_iff_ker_eq_bot,
            hP.ker_smul_add_smul_of_add_ne_zero hQ ha hb hab,
            Submodule.orthogonal_eq_bot_iff, ContinuousLinearMap.projJoin_eq_one_iff]
        rw [hunit]
        simp [ha, hb, hab]

/-- Two pairs of star projections with matching `(P = 1)`, `(Q = 1)`, `(P ∨ Q = 1)`, and
(when `P ∨ Q = 1`) `(P ∧ Q = 0)` conditions have identical joint spectra. -/
theorem jointSpectrum_pair_eq_of_iff [Nontrivial H]
    {P Q P' Q' : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hP' : IsStarProjection P') (hQ' : IsStarProjection Q')
    (hP1 : P = 1 ↔ P' = 1) (hQ1 : Q = 1 ↔ Q' = 1)
    (hJoin : ContinuousLinearMap.projJoin P Q = 1 ↔ ContinuousLinearMap.projJoin P' Q' = 1)
    (hMeet : ContinuousLinearMap.projJoin P Q = 1 →
      (ContinuousLinearMap.projMeet P Q = 0 ↔ ContinuousLinearMap.projMeet P' Q' = 0)) :
    Algebra.jointSpectrum ℂ ![P, Q] = Algebra.jointSpectrum ℂ ![P', Q'] := by
  ext c
  rw [hP.jointSpectrum_pair_eq hQ c, hP'.jointSpectrum_pair_eq hQ' c]
  by_cases hj : ContinuousLinearMap.projJoin P Q = 1
  · have hj' : ContinuousLinearMap.projJoin P' Q' = 1 := hJoin.mp hj
    simp only [hj, hj', ne_eq, not_true_eq_false, false_or, hP1, hQ1, hMeet hj]
  · have hj' : ContinuousLinearMap.projJoin P' Q' ≠ 1 := fun h ↦ hj (hJoin.mpr h)
    simp only [hj, hj', ne_eq, not_false_eq_true, true_or]

/-- The kernel of a finite sum `∑ i, P i` of star projections equals `(⨆ i, (P i).projRange)ᗮ`. -/
theorem ker_sum {ι : Type*} [Fintype ι] {P : ι → H →L[ℂ] H}
    (hP : ∀ i, IsStarProjection (P i)) :
    LinearMap.ker (∑ i, P i).toLinearMap = (⨆ i, (P i).projRange)ᗮ := by
  ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sum_apply,
    ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  constructor
  · intro hx i
    have hinner : ⟪∑ j, P j x, x⟫_ℂ = 0 := by rw [hx, inner_zero_left]
    rw [sum_inner] at hinner
    have hre : ∑ j, ‖P j x‖ ^ 2 = 0 := by
      have hre0 : (∑ j, ⟪P j x, x⟫_ℂ).re = 0 := by rw [hinner, Complex.zero_re]
      rw [Complex.re_sum] at hre0
      refine Eq.trans ?_ hre0
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hP j).inner_apply_self x, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsq : ‖P i x‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖P j x‖).mp hre i (Finset.mem_univ i)
    have hzero : P i x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact ((hP i).apply_eq_zero_iff x).mp hzero
  · intro hx
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ((hP i).apply_eq_zero_iff x).mpr (hx i)

/-- The sum `∑ i, P i` of a finite family of star projections is invertible iff `projISup P = 1`. -/
theorem isUnit_sum_iff_projISup_eq_one {ι : Type*} [Fintype ι]
    {P : ι → H →L[ℂ] H} (hP : ∀ i, IsStarProjection (P i)) :
    IsUnit (∑ i, P i) ↔ ContinuousLinearMap.projISup P = 1 := by
  rw [ContinuousLinearMap.isUnit_iff_ker_eq_bot, IsStarProjection.ker_sum hP,
    Submodule.orthogonal_eq_bot_iff, ContinuousLinearMap.projISup_eq_one_iff]

/-- The joint spectrum of a finite family of star projections equals `Set.univ` iff
`projISup P ≠ 1`. -/
theorem jointSpectrum_eq_univ_iff_projISup_ne_one {ι : Type*} [Fintype ι]
    {P : ι → H →L[ℂ] H} (hP : ∀ i, IsStarProjection (P i)) :
    Algebra.jointSpectrum ℂ P = Set.univ ↔ ContinuousLinearMap.projISup P ≠ 1 := by
  constructor
  · intro huniv h1
    have hunit : IsUnit (∑ i, (1 : ℂ) • P i) := by
      simpa using (IsStarProjection.isUnit_sum_iff_projISup_eq_one hP).mpr h1
    have hmem : (fun _ : ι ↦ (1 : ℂ)) ∈ Algebra.jointSpectrum ℂ P := by
      rw [huniv]; trivial
    exact hmem hunit
  · intro hne
    rw [Set.eq_univ_iff_forall]
    intro c
    rw [Algebra.mem_jointSpectrum_iff, ContinuousLinearMap.isUnit_iff_ker_eq_bot]
    have horth_ne : (⨆ i, (P i).projRange)ᗮ ≠ ⊥ := by
      intro hbot
      apply hne
      rw [ContinuousLinearMap.projISup_eq_one_iff]
      exact Submodule.orthogonal_eq_bot_iff.mp hbot
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    intro hker
    apply hx_ne
    have hx_ker : x ∈ LinearMap.ker (∑ i, c i • P i).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [smul_apply]
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf] at hx_mem
      rw [((hP i).apply_eq_zero_iff x).mpr (hx_mem i), smul_zero]
    rw [hker] at hx_ker
    exact hx_ker

/-- If a `Fin k`-tuple of star projections does not have supremum `1`, its joint spectrum is
all of `Fin k → ℂ`. -/
theorem jointSpectrum_fin_of_projISup_ne_one {k : ℕ}
    {P : Fin k → H →L[ℂ] H} (hP : ∀ i, IsStarProjection (P i))
    (hne : ContinuousLinearMap.projISup P ≠ 1) :
    Algebra.jointSpectrum ℂ P = Set.univ :=
  (IsStarProjection.jointSpectrum_eq_univ_iff_projISup_ne_one hP).mpr hne

/-- If `Algebra.jointSpectrum ℂ P' ⊆ Algebra.jointSpectrum ℂ P` for two finite families of star
projections and `projISup P = 1`, then `projISup P' = 1`. -/
theorem projISup_eq_one_of_jointSpectrum_subset {ι : Type*} [Fintype ι]
    {P P' : ι → H →L[ℂ] H} (hP : ∀ i, IsStarProjection (P i))
    (hP' : ∀ i, IsStarProjection (P' i))
    (hsub : Algebra.jointSpectrum ℂ P' ⊆ Algebra.jointSpectrum ℂ P)
    (hsup : ContinuousLinearMap.projISup P = 1) :
    ContinuousLinearMap.projISup P' = 1 := by
  by_contra hne
  have huniv : Algebra.jointSpectrum ℂ P' = Set.univ :=
    (IsStarProjection.jointSpectrum_eq_univ_iff_projISup_ne_one hP').mpr hne
  have hunivP : Algebra.jointSpectrum ℂ P = Set.univ :=
    Set.eq_univ_of_univ_subset (huniv ▸ hsub)
  exact (IsStarProjection.jointSpectrum_eq_univ_iff_projISup_ne_one hP).mp hunivP hsup

end JointSpectrumProjections

end IsStarProjection

namespace ContinuousLinearMap

/-! ### Part 2: Positive and negative witnesses on `EuclideanSpace ℂ (Fin 3)` -/

section Witnesses

private noncomputable abbrev eVec (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single i 1

private lemma eVec_ne_zero (i : Fin 3) : eVec i ≠ 0 := by
  intro h
  have := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x i) h
  simp [eVec] at this

private lemma inner_eVec (i j : Fin 3) :
    ⟪eVec i, eVec j⟫_ℂ = if i = j then 1 else 0 := by
  simp [eVec, EuclideanSpace.inner_single_left]

private lemma span_eVec_zero_one_sup_one_two :
    Submodule.span ℂ ({eVec 0, eVec 1} : Set (EuclideanSpace ℂ (Fin 3))) ⊔
      Submodule.span ℂ ({eVec 1, eVec 2} : Set (EuclideanSpace ℂ (Fin 3))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • eVec 0 + x 1 • eVec 1 + x 2 • eVec 2 := by
    ext i
    fin_cases i <;> simp [eVec]
  rw [hx]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · exact Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · exact Submodule.mem_sup_right
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma span_eVec_zero_sup_one_two :
    (ℂ ∙ eVec 0) ⊔
      Submodule.span ℂ ({eVec 1, eVec 2} : Set (EuclideanSpace ℂ (Fin 3))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • eVec 0 + (x 1 • eVec 1 + x 2 • eVec 2) := by
    ext i
    fin_cases i <;> simp [eVec]
  rw [hx]
  refine Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma span_eVec_zero_inf_one_two :
    (ℂ ∙ eVec 0) ⊓
      Submodule.span ℂ ({eVec 1, eVec 2} : Set (EuclideanSpace ℂ (Fin 3))) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx0, hx12⟩
  change x ∈ ℂ ∙ eVec 0 at hx0
  rw [Submodule.mem_span_singleton] at hx0
  obtain ⟨a, rfl⟩ := hx0
  have horth : ∀ y ∈ Submodule.span ℂ ({eVec 1, eVec 2} : Set (EuclideanSpace ℂ (Fin 3))),
      ⟪eVec 0, y⟫_ℂ = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · simp [inner_eVec]
      · rw [Set.mem_singleton_iff.mp hz]; simp [inner_eVec]
    · simp
    · intro u v _ _ hu hv; rw [inner_add_right, hu, hv, add_zero]
    · intro c u _ hu; rw [inner_smul_right, hu, mul_zero]
  have h0 : ⟪eVec 0, a • eVec 0⟫_ℂ = 0 := horth _ hx12
  rw [inner_smul_right, inner_eVec] at h0
  simp only [↓reduceIte, mul_one] at h0
  rw [h0, zero_smul]

/-- Positive witness on `EuclideanSpace ℂ (Fin 3)`: complementary orthogonal projections `P, Q`
satisfy `IsUnit (P + Q)`, `IsUnit (P - Q)`, `![1, 1] ∉ σ(P, Q)`, `![1, -1] ∉ σ(P, Q)`, while
`![1, 0] ∈ σ(P, Q)`. -/
theorem exists_complementary_projections_fin_three :
    ∃ P Q : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      IsStarProjection P ∧ IsStarProjection Q ∧
      IsUnit (P + Q) ∧ IsUnit (P - Q) ∧
      (![(1 : ℂ), 1] ∉ Algebra.jointSpectrum ℂ ![P, Q]) ∧
      (![(1 : ℂ), -1] ∉ Algebra.jointSpectrum ℂ ![P, Q]) ∧
      (![(1 : ℂ), 0] ∈ Algebra.jointSpectrum ℂ ![P, Q]) := by
  let P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := spanSingletonProj (eVec 0)
  let Q : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (Submodule.span ℂ ({eVec 1, eVec 2} : Set (EuclideanSpace ℂ (Fin 3)))).starProjection
  have hP : IsStarProjection P := spanSingletonProj_isStarProjection (eVec 0)
  have hQ : IsStarProjection Q := isStarProjection_starProjection
  have hjoin : projJoin P Q = 1 := by
    rw [projJoin_eq_one_iff, projRange_spanSingletonProj, projRange_starProjection]
    exact span_eVec_zero_sup_one_two
  have hmeet : projMeet P Q = 0 := by
    rw [projMeet_eq_zero_iff, projRange_spanSingletonProj, projRange_starProjection]
    exact span_eVec_zero_inf_one_two
  have hPne1 : P ≠ 1 := by
    intro h1
    have hrank : P.projRank = 1 := projRank_spanSingletonProj (eVec_ne_zero 0)
    rw [h1, projRank_one, finrank_euclideanSpace_fin] at hrank
    omega
  refine ⟨P, Q, hP, hQ,
    (hP.isUnit_add_iff_projJoin_eq_one hQ).mpr hjoin,
    (hP.isUnit_sub_iff_projJoin_eq_one_and_projMeet_eq_zero hQ).mpr ⟨hjoin, hmeet⟩,
    ?_, ?_, ?_⟩
  · rw [hP.jointSpectrum_pair_eq hQ]
    simp [hjoin, hmeet]
  · rw [hP.jointSpectrum_pair_eq hQ]
    simp [hjoin, hmeet]
  · rw [hP.jointSpectrum_pair_eq hQ]
    simp [hPne1]

/-- Mixed witness on `EuclideanSpace ℂ (Fin 3)`: overlapping spanning orthogonal projections
`P, Q` satisfy `IsUnit (P + Q)` (`![1, 1] ∉ σ(P, Q)`), whereas `¬ IsUnit (P - Q)`
(`![1, -1] ∈ σ(P, Q)`). -/
theorem exists_overlapping_spanning_projections_fin_three :
    ∃ P Q : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      IsStarProjection P ∧ IsStarProjection Q ∧
      IsUnit (P + Q) ∧ ¬ IsUnit (P - Q) ∧
      (![(1 : ℂ), 1] ∉ Algebra.jointSpectrum ℂ ![P, Q]) ∧
      (![(1 : ℂ), -1] ∈ Algebra.jointSpectrum ℂ ![P, Q]) := by
  let P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (Submodule.span ℂ ({eVec 0, eVec 1} : Set (EuclideanSpace ℂ (Fin 3)))).starProjection
  let Q : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (Submodule.span ℂ ({eVec 1, eVec 2} : Set (EuclideanSpace ℂ (Fin 3)))).starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection
  have hQ : IsStarProjection Q := isStarProjection_starProjection
  have hjoin : projJoin P Q = 1 := by
    rw [projJoin_eq_one_iff, projRange_starProjection, projRange_starProjection]
    exact span_eVec_zero_one_sup_one_two
  have hmeet : projMeet P Q ≠ 0 := by
    rw [ne_eq, projMeet_eq_zero_iff, projRange_starProjection, projRange_starProjection]
    intro hbot
    have hmem : eVec 1 ∈
        Submodule.span ℂ ({eVec 0, eVec 1} : Set (EuclideanSpace ℂ (Fin 3))) ⊓
          Submodule.span ℂ ({eVec 1, eVec 2} : Set (EuclideanSpace ℂ (Fin 3))) :=
      ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    rw [hbot] at hmem
    exact eVec_ne_zero 1 hmem
  refine ⟨P, Q, hP, hQ,
    (hP.isUnit_add_iff_projJoin_eq_one hQ).mpr hjoin,
    fun h ↦ hmeet ((hP.isUnit_sub_iff_projJoin_eq_one_and_projMeet_eq_zero hQ).mp h).2,
    ?_, ?_⟩
  · rw [hP.jointSpectrum_pair_eq hQ]
    simp [hjoin]
  · rw [hP.jointSpectrum_pair_eq hQ]
    simp [hmeet]

/-- Negative witness on `EuclideanSpace ℂ (Fin 3)`: two non-spanning rank-`1` orthogonal
projections satisfy `¬ IsUnit (P + Q)` and `Algebra.jointSpectrum ℂ ![P, Q] = Set.univ`. -/
theorem exists_nonspanning_projections_fin_three :
    ∃ P Q : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      IsStarProjection P ∧ IsStarProjection Q ∧
      ¬ IsUnit (P + Q) ∧ Algebra.jointSpectrum ℂ ![P, Q] = Set.univ := by
  let P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := spanSingletonProj (eVec 0)
  let Q : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := spanSingletonProj (eVec 1)
  have hP : IsStarProjection P := spanSingletonProj_isStarProjection (eVec 0)
  have hQ : IsStarProjection Q := spanSingletonProj_isStarProjection (eVec 1)
  have hjoin_ne : projJoin P Q ≠ 1 := by
    intro h1
    have hrank := projRank_projJoin_add_projRank_projMeet P Q
    rw [h1, projRank_one, finrank_euclideanSpace_fin,
      projRank_spanSingletonProj (eVec_ne_zero 0),
      projRank_spanSingletonProj (eVec_ne_zero 1)] at hrank
    omega
  have hsup_ne : projISup ![P, Q] ≠ 1 := by
    intro h1
    apply hjoin_ne
    rw [projJoin_eq_one_iff]
    rw [projISup_eq_one_iff] at h1
    have heq : (⨆ i : Fin 2, (![P, Q] i).projRange) = P.projRange ⊔ Q.projRange := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun i ↦ ?_
        fin_cases i
        · exact le_sup_left
        · exact le_sup_right
      · exact sup_le (le_iSup (fun i : Fin 2 ↦ (![P, Q] i).projRange) 0)
          (le_iSup (fun i : Fin 2 ↦ (![P, Q] i).projRange) 1)
    rwa [← heq]
  refine ⟨P, Q, hP, hQ, fun h ↦ hjoin_ne ((hP.isUnit_add_iff_projJoin_eq_one hQ).mp h),
    IsStarProjection.jointSpectrum_fin_of_projISup_ne_one (fun i ↦ by fin_cases i <;> assumption)
      hsup_ne⟩

end Witnesses

end ContinuousLinearMap
