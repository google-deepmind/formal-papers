module

public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiExists
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiRigidityProof
import PaperLib.Meta.Megatheorem
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersCont

/-!
# Global Measurable Riemann Mapping Theorem and `L^∞` Beltrami Continuity

This module completes on top of the global Beltrami coefficient
and spherical/planar solution API in
`PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic`:

1. **Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples**:
   explicit zero-dilatation and constant-dilatation Lipschitz continuity base cases, together with
   sharpness under standard Lean axioms counterexamples showing that `k < 1` (both existence at `k
   = 1` and uniform
   continuity as `‖c‖ → 1`), shared Beltrami coefficients in Möbius rigidity, and
   `(0, 1, ∞)`-normalization cannot be dropped.
2. **Canonical Ahlfors–Bers–Morrey measurable Riemann mapping and `L^∞` continuity megatheorems
   and consequences**:
   `Complex.ahlforsBersMorrey_measurableRiemann_exists`,
   `Complex.ahlforsBersMorrey_measurableRiemann_mobius_rigidity`, and
   `Complex.ahlforsBers_beltrami_continuity`, together with normalized uniqueness, general Weyl
   holomorphicity, constant-dilatation recovery, unique `(0, 1)`-normalized planar solutions,
   three-point Möbius renormalization, unnormalized planar affine rigidity, affine renormalization
   of compact-support solutions, and compact/spherical Lipschitz projections (both `L^∞` and a.e.).

## Main declarations

- Base cases (under standard Lean axioms) & sharpness counterexamples:
  `Complex.isNormalizedSphericalBeltramiSolution_zero_refl`,
  `Complex.norm_affineBeltramiMap_sub_le`,
  `Complex.exists_lipschitz_const_affineBeltrami_on_compact`,
  `Complex.not_exists_pos_jacobian_spherical_beltrami_const_one`,
  `Complex.isSphericalBeltramiSolution_zero_shiftByOne`,
  `Complex.exists_ne_isSphericalBeltramiSolution_zero`,
  `Complex.exists_mobiusMap_self`,
  `Complex.exists_mobiusMap_shiftByOne_refl`,
  `Complex.exists_mobiusMap_trans_mobiusHomeomorph`,
  `Complex.not_exists_mobiusMap_affineBeltrami_half_refl`,
  `Complex.exists_norm_lt_one_lt_norm_affineBeltramiMap_I`,
  `Complex.not_exists_uniform_bound_affineBeltrami_I`.
- Canonical megatheorems:
  `Complex.ahlforsBersMorrey_measurableRiemann_exists`,
  `Complex.ahlforsBersMorrey_measurableRiemann_mobius_rigidity`,
  `Complex.ahlforsBers_beltrami_continuity`.
- Consequences:
  `Complex.ahlforsBersMorrey_measurableRiemann_unique`,
  `Complex.existsUnique_isNormalizedSphericalBeltramiSolution`,
  `Complex.differentiableOn_planarRestriction_of_ae_eq_zero`,
  `Complex.eq_onePointHomeomorph_affineBeltramiHomeomorph`,
  `Complex.planarRestriction_eq_affineBeltramiMap`,
  `Complex.existsUnique_isNormalizedPlanarBeltramiSolution`,
  `Complex.exists_isSphericalBeltramiSolution_three_points`,
  `Complex.planar_beltrami_eq_affine_of_measurableRiemann`,
  `Complex.planarRestriction_eq_affine_renormalization_of_isCompactBeltramiSolution`,
  `Complex.ahlforsBers_beltrami_compact_lipschitz`,
  `Complex.ahlforsBers_beltrami_compact_lipschitz_of_ae`,
  `Complex.ahlforsBers_beltrami_spherical_lipschitz`,
  `Complex.ahlforsBers_beltrami_spherical_lipschitz_of_ae`.
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory OnePoint
open scoped ComplexConjugate Topology

section StandardAxiomsBaseCasesAndSharpness

/-- Base case (under standard Lean axioms) of the measurable Riemann mapping theorem at `k = 0`, `μ
  =
0`:
`Homeomorph.refl (OnePoint ℂ)` is a `(0, 1, ∞)`-normalized spherical `0`-Beltrami solution whose
planar restriction is holomorphic on every open subset of `ℂ`. -/
theorem isNormalizedSphericalBeltramiSolution_zero_refl :
    IsNormalizedSphericalBeltramiSolution 0 0 (Homeomorph.refl (OnePoint ℂ)) ∧
      ∀ U : Set ℂ, IsOpen U → (∀ᵐ z : ℂ ∂volume.restrict U, (0 : ℂ → ℂ) z = 0) →
        DifferentiableOn ℂ (planarRestriction (Homeomorph.refl (OnePoint ℂ))) U := by
  refine ⟨isSphericalBeltramiSolution_refl, fun U _ _ ↦ ?_⟩
  have h : planarRestriction (Homeomorph.refl (OnePoint ℂ)) = id := funext planarRestriction_refl
  rw [h]
  exact differentiableOn_id

/-- Under standard Lean axioms, pointwise Lipschitz dependence base case for constant dilatations:
for `0 ≤ k < 1`
and `‖c₁‖, ‖c₂‖ ≤ k`, `‖affineBeltramiMap c₁ z - affineBeltramiMap c₂ z‖ ≤
(2 * ‖z‖ / (1 - k) ^ 2) * ‖c₁ - c₂‖`. -/
theorem norm_affineBeltramiMap_sub_le {k : ℝ} (hk : IsBeltramiCoeff k) {c₁ c₂ : ℂ}
    (hc₁ : ‖c₁‖ ≤ k) (hc₂ : ‖c₂‖ ≤ k) (z : ℂ) :
    ‖affineBeltramiMap c₁ z - affineBeltramiMap c₂ z‖ ≤
      (2 * ‖z‖ / (1 - k) ^ 2) * ‖c₁ - c₂‖ := by
  have h1k_pos : 0 < 1 - k := sub_pos.mpr hk.lt_one
  have hden₁ : 1 - k ≤ ‖1 + c₁‖ := by
    have htri : (1 : ℝ) ≤ ‖1 + c₁‖ + ‖c₁‖ := by
      simpa using norm_sub_le (1 + c₁) c₁
    linarith
  have hden₂ : 1 - k ≤ ‖1 + c₂‖ := by
    have htri : (1 : ℝ) ≤ ‖1 + c₂‖ + ‖c₂‖ := by
      simpa using norm_sub_le (1 + c₂) c₂
    linarith
  have h1c₁ : 1 + c₁ ≠ 0 := norm_pos_iff.mp (h1k_pos.trans_le hden₁)
  have h1c₂ : 1 + c₂ ≠ 0 := norm_pos_iff.mp (h1k_pos.trans_le hden₂)
  have hdiff : affineBeltramiMap c₁ z - affineBeltramiMap c₂ z =
      (conj z - z) * (c₁ - c₂) / ((1 + c₁) * (1 + c₂)) := by
    rw [affineBeltramiMap_apply, affineBeltramiMap_apply]
    field_simp [h1c₁, h1c₂]
    ring
  have hden_sq : (1 - k) ^ 2 ≤ ‖1 + c₁‖ * ‖1 + c₂‖ := by
    rw [sq]
    exact mul_le_mul hden₁ hden₂ h1k_pos.le (norm_nonneg _)
  have hnum : ‖conj z - z‖ ≤ 2 * ‖z‖ := by
    have h := norm_sub_le (conj z) z
    rw [norm_conj] at h
    linarith
  rw [hdiff, norm_div, norm_mul, norm_mul]
  calc ‖conj z - z‖ * ‖c₁ - c₂‖ / (‖1 + c₁‖ * ‖1 + c₂‖)
      ≤ (2 * ‖z‖) * ‖c₁ - c₂‖ / (1 - k) ^ 2 :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hnum (norm_nonneg _)) (sq_pos_of_pos h1k_pos) hden_sq
    _ = (2 * ‖z‖ / (1 - k) ^ 2) * ‖c₁ - c₂‖ := by ring

/-- Under standard Lean axioms, compact planar Lipschitz continuity base case for constant
dilatations: on any
compact `K ⊆ ℂ` and `0 ≤ k < 1`, there exists `C_K > 0` such that
`‖affineBeltramiMap c₁ z - affineBeltramiMap c₂ z‖ ≤ C_K * ‖c₁ - c₂‖` for all `‖c₁‖, ‖c₂‖ ≤ k`
and `z ∈ K`. -/
theorem exists_lipschitz_const_affineBeltrami_on_compact {k : ℝ} (hk : IsBeltramiCoeff k)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ C_K > 0, ∀ (c₁ c₂ : ℂ), ‖c₁‖ ≤ k → ‖c₂‖ ≤ k → ∀ z ∈ K,
      ‖affineBeltramiMap c₁ z - affineBeltramiMap c₂ z‖ ≤ C_K * ‖c₁ - c₂‖ := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hK.isBounded
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have h1k_pos : 0 < 1 - k := sub_pos.mpr hk.lt_one
  refine ⟨2 * R' / (1 - k) ^ 2, by positivity, fun c₁ c₂ hc₁ hc₂ z hz ↦ ?_⟩
  have hz_le : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left R 1)
  calc ‖affineBeltramiMap c₁ z - affineBeltramiMap c₂ z‖
      ≤ (2 * ‖z‖ / (1 - k) ^ 2) * ‖c₁ - c₂‖ := norm_affineBeltramiMap_sub_le hk hc₁ hc₂ z
    _ ≤ (2 * R' / (1 - k) ^ 2) * ‖c₁ - c₂‖ := by
        gcongr

/-- standard Lean axioms `k = 1` sharpness counterexample: for the constant function `μ ≡ 1`,
no
homeomorphism `Φ : OnePoint ℂ ≃ₜ OnePoint ℂ` satisfies both a.e. positive complex Jacobian and
the Beltrami equation `∂_{\bar z} f_Φ = μ * ∂_z f_Φ` on `{z : ℂ | Φ z ≠ ∞}`. -/
theorem not_exists_pos_jacobian_spherical_beltrami_const_one :
    ¬ ∃ Φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
        (∀ᵐ z : ℂ ∂volume.restrict {z : ℂ | Φ z ≠ ∞},
          0 < complexJacobian (planarRestriction Φ) z) ∧
        (∀ᵐ z : ℂ ∂volume.restrict {z : ℂ | Φ z ≠ ∞},
          planarWirtingerDerivBar (planarRestriction Φ) z =
            (fun _ : ℂ ↦ (1 : ℂ)) z * planarWirtingerDeriv (planarRestriction Φ) z) := by
  rintro ⟨Φ, hJ, hbel⟩
  let U : Set ℂ := {z : ℂ | Φ z ≠ ∞}
  have hU_open : IsOpen U :=
    (OnePoint.isClosed_infty.isOpen_compl.preimage Φ.continuous).preimage OnePoint.continuous_coe
  have hU_nonempty : U.Nonempty := by
    by_cases h0 : Φ ((0 : ℂ) : OnePoint ℂ) = ∞
    · refine ⟨1, fun h1 ↦ ?_⟩
      exact zero_ne_one (OnePoint.coe_injective (Φ.injective (h0.trans h1.symm)))
    · exact ⟨0, h0⟩
  have hfalse : ∀ᵐ _ : ℂ ∂volume.restrict U, False := by
    filter_upwards [hJ, hbel] with z hzJ hzbel
    rw [one_mul] at hzbel
    rw [complexJacobian_apply, hzbel, sub_self] at hzJ
    exact lt_irrefl 0 hzJ
  have hnull : volume U = 0 := by
    have h0 : volume.restrict U Set.univ = 0 := by simpa using ae_iff.mp hfalse
    simpa using h0
  exact (hU_open.measure_pos volume hU_nonempty).ne' hnull

/-- Under standard Lean axioms, witness that translation by `1` on `OnePoint ℂ` is a general
spherical `0`-Beltrami
solution for `μ = 0`. -/
theorem isSphericalBeltramiSolution_zero_shiftByOne :
    IsSphericalBeltramiSolution 0 0 (onePointHomeomorph (Homeomorph.addRight (1 : ℂ))) := by
  have hdet : (1 : ℂ) * 1 - 1 * 0 ≠ 0 := by norm_num
  have htrans : (Homeomorph.refl (OnePoint ℂ)).trans (mobiusHomeomorph hdet) =
      onePointHomeomorph (Homeomorph.addRight (1 : ℂ)) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [mobiusMap_infty]
    | coe z => simp [mobiusMap_coe]
  rw [← htrans]
  exact isSphericalBeltramiSolution_refl.1.trans_mobiusHomeomorph_of_map_infty rfl hdet

/-- Under standard Lean axioms, normalization sharpness counterexample: `Homeomorph.refl (OnePoint
ℂ)` and
`onePointHomeomorph (Homeomorph.addRight (1 : ℂ))` are distinct general spherical `0`-Beltrami
solutions for `μ = 0`, showing `(0, 1, ∞)`-normalization is necessary for uniqueness. -/
theorem exists_ne_isSphericalBeltramiSolution_zero :
    ∃ Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      IsSphericalBeltramiSolution 0 0 Φ₁ ∧ IsSphericalBeltramiSolution 0 0 Φ₂ ∧ Φ₁ ≠ Φ₂ :=
  ⟨Homeomorph.refl (OnePoint ℂ), onePointHomeomorph (Homeomorph.addRight (1 : ℂ)),
    isSphericalBeltramiSolution_refl.1, isSphericalBeltramiSolution_zero_shiftByOne, fun h ↦ by
      have h0 : ((0 : ℂ) : OnePoint ℂ) = ((0 + 1 : ℂ) : OnePoint ℂ) :=
        congrArg (fun Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ ↦ Ψ ((0 : ℂ) : OnePoint ℂ)) h
      have h01 : (0 : ℂ) = 1 := by simpa using OnePoint.coe_injective h0
      exact zero_ne_one h01⟩

/-- Base case (under standard Lean axioms) for Möbius rigidity: every homeomorphism `Φ : OnePoint ℂ
≃ₜ OnePoint ℂ` is
related to itself by the identity Möbius transformation `(1, 0, 0, 1)`. -/
theorem exists_mobiusMap_self (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ ∀ p : OnePoint ℂ, Φ p = mobiusMap a b c d (Φ p) := by
  refine ⟨1, 0, 0, 1, by norm_num, fun p ↦ ?_⟩
  induction hq : Φ p using OnePoint.rec with
  | infty => simp [mobiusMap_infty]
  | coe z => simp [mobiusMap_coe]

/-- Base case (under standard Lean axioms) for Möbius rigidity at `μ = 0`: the two general spherical
`0`-Beltrami
solutions `Homeomorph.refl (OnePoint ℂ)` and `onePointHomeomorph (Homeomorph.addRight (1 : ℂ))`
are related by the translation Möbius transformation `(1, 1, 0, 1)`. -/
theorem exists_mobiusMap_shiftByOne_refl :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      ∀ p : OnePoint ℂ,
        onePointHomeomorph (Homeomorph.addRight (1 : ℂ)) p =
          mobiusMap a b c d (Homeomorph.refl (OnePoint ℂ) p) := by
  refine ⟨1, 1, 0, 1, by norm_num, fun p ↦ ?_⟩
  induction p using OnePoint.rec with
  | infty => simp [mobiusMap_infty]
  | coe z => simp [mobiusMap_coe]

/-- Base case (under standard Lean axioms) for Möbius rigidity under Möbius post-composition: if `Φ`
is a spherical
`k`-Beltrami solution fixing `∞` and `a * d - b * c ≠ 0`, then `Φ.trans (mobiusHomeomorph hdet)`
is again a spherical `k`-Beltrami solution for `μ` related to `Φ` by `mobiusMap a b c d`. -/
theorem exists_mobiusMap_trans_mobiusHomeomorph {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsSphericalBeltramiSolution k μ Φ)
    (hΦ_inf : Φ ∞ = ∞) {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    IsSphericalBeltramiSolution k μ (Φ.trans (mobiusHomeomorph hdet)) ∧
      ∃ a' b' c' d' : ℂ, a' * d' - b' * c' ≠ 0 ∧
        ∀ p : OnePoint ℂ, (Φ.trans (mobiusHomeomorph hdet)) p = mobiusMap a' b' c' d' (Φ p) :=
  ⟨hΦ.trans_mobiusHomeomorph_of_map_infty hΦ_inf hdet, a, b, c, d, hdet, fun _ ↦ rfl⟩

/-- Sharpness (under standard Lean axioms) counterexample for
`Complex.ahlforsBersMorrey_measurableRiemann_mobius_rigidity`: dropping the
shared-Beltrami-coefficient hypothesis breaks Möbius rigidity. The identity solves `μ₁ = 0`, the
affine Beltrami homeomorphism `affineBeltramiHomeomorph (1 / 2)` solves `μ₂ = 1 / 2` (both
`(0, 1, ∞)`-normalized spherical `(1 / 2)`-Beltrami solutions), yet no nondegenerate Möbius
transformation relates them. -/
theorem not_exists_mobiusMap_affineBeltrami_half_refl :
    IsNormalizedSphericalBeltramiSolution (1 / 2 : ℝ) 0 (Homeomorph.refl (OnePoint ℂ)) ∧
      IsNormalizedSphericalBeltramiSolution (1 / 2 : ℝ) (fun _ ↦ (1 / 2 : ℂ))
        (onePointHomeomorph (affineBeltramiHomeomorph (1 / 2 : ℂ) (by norm_num))) ∧
      ¬ ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
        ∀ p : OnePoint ℂ,
          onePointHomeomorph (affineBeltramiHomeomorph (1 / 2 : ℂ) (by norm_num)) p =
            mobiusMap a b c d (Homeomorph.refl (OnePoint ℂ) p) := by
  have hc_lt : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h12 : IsBeltramiCoeff (1 / 2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have h0_sol :
      IsNormalizedSphericalBeltramiSolution (1 / 2 : ℝ) 0 (Homeomorph.refl (OnePoint ℂ)) := by
    have h0_le : ‖(0 : ℂ)‖ ≤ (1 / 2 : ℝ) := by norm_num
    have heq : onePointHomeomorph (affineBeltramiHomeomorph (0 : ℂ) (by norm_num)) =
        Homeomorph.refl (OnePoint ℂ) := by
      ext p
      induction p using OnePoint.rec with
      | infty => rfl
      | coe z => simp [affineBeltramiMap_apply]
    simpa [heq] using
      isNormalizedSphericalBeltramiSolution_affineBeltramiHomeomorph h12 h0_le
  have hhalf_sol :
      IsNormalizedSphericalBeltramiSolution (1 / 2 : ℝ) (fun _ ↦ (1 / 2 : ℂ))
        (onePointHomeomorph (affineBeltramiHomeomorph (1 / 2 : ℂ) hc_lt)) :=
    isNormalizedSphericalBeltramiSolution_affineBeltramiHomeomorph h12 (by norm_num)
  refine ⟨h0_sol, hhalf_sol, ?_⟩
  rintro ⟨a, b, c, d, hdet, hmob⟩
  have hinf := hmob ∞
  simp only [Homeomorph.refl_apply, id_eq, onePointHomeomorph_apply_infty, mobiusMap_infty] at hinf
  have hc0 : c = 0 := by
    by_contra hne
    rw [ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim] at hinf
    exact OnePoint.infty_ne_coe _ hinf
  subst hc0
  have hd0 : d ≠ 0 := by
    intro hd
    rw [hd, mul_zero, mul_zero, sub_self] at hdet
    exact hdet rfl
  have hmob_coe : ∀ z : ℂ, affineBeltramiMap (1 / 2 : ℂ) z = (a * z + b) / d := by
    intro z
    have hz := hmob (z : OnePoint ℂ)
    simp only [Homeomorph.refl_apply, id_eq, onePointHomeomorph_apply_coe,
      affineBeltramiHomeomorph_apply, mobiusMap_coe, zero_mul, zero_add,
      ite_eq_right_iff.mpr fun hd ↦ (hd0 hd).elim] at hz
    exact OnePoint.coe_injective hz
  have h0 : (0 : ℂ) = b / d := by
    simpa [affineBeltramiMap_apply] using hmob_coe 0
  have hb0 : b = 0 := (div_eq_zero_iff.mp h0.symm).resolve_right hd0
  have h1 : (1 : ℂ) = a / d := by
    have h1' := hmob_coe 1
    rw [hb0, add_zero, mul_one, affineBeltramiMap_apply] at h1'
    have hnum : ((1 : ℂ) + (1 / 2 : ℂ) * starRingEnd ℂ 1) / ((1 : ℂ) + (1 / 2 : ℂ)) = 1 := by
      norm_num
    exact hnum.symm.trans h1'
  have hI := hmob_coe Complex.I
  rw [hb0, add_zero, mul_div_right_comm, ← h1, one_mul, affineBeltramiMap_apply,
    Complex.conj_I] at hI
  have hI_val :
      (Complex.I + (1 / 2 : ℂ) * -Complex.I) / (1 + (1 / 2 : ℂ)) = (1 / 3 : ℂ) * Complex.I := by
    ring
  rw [hI_val] at hI
  have him := congrArg Complex.im hI
  norm_num at him

/-- standard Lean axioms `k < 1` blow-up witness: for every `M : ℝ`, there exists `c : ℂ` with
`‖c‖ < 1` such
that `M < ‖affineBeltramiMap c I‖`. -/
theorem exists_norm_lt_one_lt_norm_affineBeltramiMap_I (M : ℝ) :
    ∃ c : ℂ, ‖c‖ < 1 ∧ M < ‖affineBeltramiMap c I‖ := by
  let t : ℝ := max M 0 + 1
  have ht_pos : 0 < t := by positivity
  have ht1_pos : 0 < t + 1 := by linarith
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = t / (t + 1) := ⟨_, rfl⟩
  have hr_nonneg : 0 ≤ r := hr_def ▸ by positivity
  have hr_lt_one : r < 1 := hr_def ▸ (div_lt_one ht1_pos).mpr (by linarith)
  refine ⟨-(r : ℂ), ?_, ?_⟩
  · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
    exact hr_lt_one
  · have h1r_ne : (1 : ℂ) - (r : ℂ) ≠ 0 := by
      have hsub : ((1 - r : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr_lt_one.ne')
      simpa using hsub
    have hval : affineBeltramiMap (-(r : ℂ)) I = (((1 + r) / (1 - r) : ℝ) : ℂ) * I := by
      rw [affineBeltramiMap_apply, conj_I, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_one]
      have hden : (1 : ℂ) + -(r : ℂ) = 1 - (r : ℂ) := by ring
      rw [hden]
      field_simp [h1r_ne]
    have hratio : (1 + r) / (1 - r) = 2 * t + 1 := by
      rw [hr_def]
      field_simp [ht1_pos.ne']
      ring
    rw [hval, hratio, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      norm_I, mul_one]
    linarith [le_max_left M 0]

/-- standard Lean axioms `k < 1` continuity sharpness counterexample: no uniform bound on
`‖affineBeltramiMap c I‖` holds across all `‖c‖ < 1`, showing that the uniform `k < 1` bound in
Ahlfors–Bers Beltrami continuity cannot be dropped. -/
theorem not_exists_uniform_bound_affineBeltrami_I :
    ¬ ∃ M : ℝ, ∀ c : ℂ, ‖c‖ < 1 → ‖affineBeltramiMap c I‖ ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨c, hc, hgt⟩ := exists_norm_lt_one_lt_norm_affineBeltramiMap_I M
  exact not_le_of_gt hgt (hM c hc)

end StandardAxiomsBaseCasesAndSharpness

section AhlforsBersMeasurableRiemannAndContinuity

/-- **Ahlfors–Bers–Morrey measurable Riemann mapping theorem (existence & Weyl holomorphicity)**:
every global `k`-Beltrami coefficient `μ : ℂ → ℂ` (`0 ≤ k < 1`) admits a `(0, 1, ∞)`-normalized
spherical `k`-Beltrami solution `Φ : OnePoint ℂ ≃ₜ OnePoint ℂ` whose planar restriction is
holomorphic on every open set `U ⊆ ℂ` where `μ = 0` almost everywhere.

Literature: Morrey (1938), Bojarski (1955), Ahlfors–Bers (1960), *Riemann's mapping theorem for
variable metrics*, Ann. of Math. 72(2), 385–404; Astala–Iwaniec–Martin (2009), Theorem 5.3.2. -/
theorem ahlforsBersMorrey_measurableRiemann_exists {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) :
    ∃ Φ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      IsNormalizedSphericalBeltramiSolution k μ Φ ∧
      ∀ U : Set ℂ, IsOpen U → (∀ᵐ z : ℂ ∂volume.restrict U, μ z = 0) →
        DifferentiableOn ℂ (planarRestriction Φ) U :=
  ahlforsBersMorrey_measurableRiemann_exists_proof hμ

/-- **Ahlfors–Bers–Morrey measurable Riemann mapping theorem (`PSL₂(ℂ)` Möbius rigidity)**:
any general spherical `k₂`-Beltrami solution `Ψ` for a global `k₁`-Beltrami coefficient `μ` is
obtained from any `(0, 1, ∞)`-normalized spherical `k₁`-Beltrami solution `Φ` by post-composition
with a nondegenerate Möbius transformation.

Literature: Stoïlow factorization & Ahlfors–Bers (1960), Ann. of Math. 72(2), 385–404;
Astala–Iwaniec–Martin (2009), Theorem 5.5.1. -/
theorem ahlforsBersMorrey_measurableRiemann_mobius_rigidity {k₁ k₂ : ℝ} {μ : ℂ → ℂ}
    {Φ Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hμ : IsGlobalBeltramiCoeff k₁ μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution k₁ μ Φ)
    (hΨ : IsSphericalBeltramiSolution k₂ μ Ψ) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ ∀ p : OnePoint ℂ, Ψ p = mobiusMap a b c d (Φ p) :=
  (fun _ ↦ ahlforsBersMorrey_measurableRiemann_mobius_rigidity_aux hΦ hΨ) hμ

/-- **Ahlfors–Bers `L^∞` Beltrami continuity theorem**: for every `0 ≤ k < 1`, `(0, 1, ∞)`-
normalized spherical `k`-Beltrami solutions depend Lipschitz-continuously on `μ ∈ L^∞(ℂ)` with
respect to both uniform convergence on every compact `K ⊆ ℂ` and the global spherical chordal
metric on `OnePoint ℂ`.

Literature: Ahlfors–Bers (1960), *Riemann's mapping theorem for variable metrics*, Ann. of Math.
72(2), 385–404, Theorems 7–11; Astala–Iwaniec–Martin (2009), Section 5.7. -/
theorem ahlforsBers_beltrami_continuity {k : ℝ} (hk : IsBeltramiCoeff k) :
    (∀ K : Set ℂ, IsCompact K →
      ∃ C_K > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
        0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
        IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
        IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
        eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ →
        ∀ z ∈ K, ‖planarRestriction Φ₁ z - planarRestriction Φ₂ z‖ ≤ C_K * δ) ∧
    (∃ C_sph > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
      0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
      IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
      IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
      eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ →
      ∀ p : OnePoint ℂ, sphericalChordalDist (Φ₁ p) (Φ₂ p) ≤ C_sph * δ) :=
  AhlforsBers.ahlforsBers_beltrami_continuity_proof hk

/-- Normalized uniqueness of spherical Beltrami solutions derived from `PSL₂(ℂ)` Möbius rigidity:
any two `(0, 1, ∞)`-normalized spherical Beltrami solutions for a global `k₁`-Beltrami coefficient
`μ` are equal. -/
theorem ahlforsBersMorrey_measurableRiemann_unique {k₁ k₂ : ℝ} {μ : ℂ → ℂ}
    {Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hμ : IsGlobalBeltramiCoeff k₁ μ)
    (hΦ₁ : IsNormalizedSphericalBeltramiSolution k₁ μ Φ₁)
    (hΦ₂ : IsNormalizedSphericalBeltramiSolution k₂ μ Φ₂) :
    Φ₁ = Φ₂ := by
  obtain ⟨a, b, c, d, hdet, hmob⟩ :=
    ahlforsBersMorrey_measurableRiemann_mobius_rigidity hμ hΦ₁ hΦ₂.1
  have hinf := hmob ∞
  rw [hΦ₁.map_infty, hΦ₂.map_infty, mobiusMap_infty] at hinf
  have hc0 : c = 0 := by
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hinf
    exact OnePoint.infty_ne_coe _ hinf
  have hd_ne : d ≠ 0 := fun hd0 ↦ hdet (by rw [hc0, hd0]; ring)
  have h0 := hmob ((0 : ℂ) : OnePoint ℂ)
  rw [hΦ₁.map_zero, hΦ₂.map_zero, mobiusMap_coe, hc0, mul_zero, mul_zero, zero_add, zero_add,
    ite_eq_right_iff.mpr fun h ↦ (hd_ne h).elim] at h0
  have hb0 : b = 0 := by
    have hbd : (0 : ℂ) = b / d := OnePoint.coe_injective h0
    exact (div_eq_zero_iff.mp hbd.symm).resolve_right hd_ne
  have h1 := hmob ((1 : ℂ) : OnePoint ℂ)
  rw [hΦ₁.map_one, hΦ₂.map_one, mobiusMap_coe, hc0, hb0, zero_mul, mul_one, zero_add, add_zero,
    ite_eq_right_iff.mpr fun h ↦ (hd_ne h).elim] at h1
  have ha_eq_d : a = d := by
    have had : (1 : ℂ) = a / d := OnePoint.coe_injective h1
    exact ((eq_div_iff hd_ne).mp had).symm.trans (one_mul d)
  ext p
  rw [hmob p]
  generalize Φ₁ p = q
  induction q using OnePoint.rec with
  | infty => simp [mobiusMap_infty, hc0]
  | coe z =>
    rw [mobiusMap_coe, hc0, hb0, ha_eq_d, zero_mul, zero_add, add_zero,
      ite_eq_right_iff.mpr fun h ↦ (hd_ne h).elim, mul_div_cancel_left₀ z hd_ne]

/-- Existence and uniqueness of a `(0, 1, ∞)`-normalized spherical `k`-Beltrami solution for every
global `k`-Beltrami coefficient `μ`. -/
theorem existsUnique_isNormalizedSphericalBeltramiSolution {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) :
    ∃! Φ : OnePoint ℂ ≃ₜ OnePoint ℂ, IsNormalizedSphericalBeltramiSolution k μ Φ := by
  obtain ⟨Φ, hΦ, _⟩ := ahlforsBersMorrey_measurableRiemann_exists hμ
  exact ⟨Φ, hΦ, fun Ψ hΨ ↦ ahlforsBersMorrey_measurableRiemann_unique hμ hΨ hΦ⟩

/-- General Weyl holomorphicity for any `(0, 1, ∞)`-normalized spherical Beltrami solution: if `μ`
is a global `k`-Beltrami coefficient vanishing almost everywhere on an open set `U ⊆ ℂ`, then the
planar restriction of any `(0, 1, ∞)`-normalized spherical Beltrami solution `Φ` for `μ` is
holomorphic on `U`. -/
theorem differentiableOn_planarRestriction_of_ae_eq_zero {k k' : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} {U : Set ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution k' μ Φ) (hU : IsOpen U)
    (hzero : ∀ᵐ z : ℂ ∂volume.restrict U, μ z = 0) :
    DifferentiableOn ℂ (planarRestriction Φ) U := by
  obtain ⟨Φ₀, hΦ₀, hhol⟩ := ahlforsBersMorrey_measurableRiemann_exists hμ
  rw [← ahlforsBersMorrey_measurableRiemann_unique hμ hΦ₀ hΦ]
  exact hhol U hU hzero

/-- For `‖c‖ ≤ k < 1` (`0 ≤ k < 1`), every `(0, 1, ∞)`-normalized spherical Beltrami solution for
`fun _ ↦ c` equals `onePointHomeomorph (affineBeltramiHomeomorph c hc)`. -/
theorem eq_onePointHomeomorph_affineBeltramiHomeomorph {k k' : ℝ} {c : ℂ}
    (hk : IsBeltramiCoeff k) (hc_le : ‖c‖ ≤ k) {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hΦ : IsNormalizedSphericalBeltramiSolution k' (fun _ : ℂ ↦ c) Φ) :
    Φ = onePointHomeomorph (affineBeltramiHomeomorph c (hc_le.trans_lt hk.lt_one)) :=
  (ahlforsBersMorrey_measurableRiemann_unique (isGlobalBeltramiCoeff_const hk hc_le)
    (isNormalizedSphericalBeltramiSolution_affineBeltramiHomeomorph hk hc_le) hΦ).symm

/-- Constant-dilatation planar recovery: for any constant `c : ℂ` with `‖c‖ < 1`, the planar
restriction of any `(0, 1, ∞)`-normalized spherical Beltrami solution for `fun _ ↦ c` equals
`affineBeltramiMap c`. -/
theorem planarRestriction_eq_affineBeltramiMap {k : ℝ} {c : ℂ} (hc : ‖c‖ < 1)
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hΦ : IsNormalizedSphericalBeltramiSolution k (fun _ : ℂ ↦ c) Φ) :
    planarRestriction Φ = affineBeltramiMap c := by
  rw [eq_onePointHomeomorph_affineBeltramiHomeomorph ⟨norm_nonneg c, hc⟩ le_rfl hΦ]
  exact funext (affineBeltramiHomeomorph_apply c hc)

/-- Every global `k`-Beltrami coefficient `μ` admits a unique `(0, 1)`-normalized planar
`k`-Beltrami solution `w : ℂ ≃ₜ ℂ`. -/
theorem existsUnique_isNormalizedPlanarBeltramiSolution {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) :
    ∃! w : ℂ ≃ₜ ℂ, IsNormalizedPlanarBeltramiSolution k μ w := by
  obtain ⟨Φ, hΦ, _⟩ := ahlforsBersMorrey_measurableRiemann_exists hμ
  let w : ℂ ≃ₜ ℂ := planarHomeomorphOfFixInfty Φ hΦ.map_infty
  have hw_sol : IsNormalizedPlanarBeltramiSolution k μ w := by
    rw [isNormalizedPlanarBeltramiSolution_iff,
      onePointHomeomorph_planarHomeomorphOfFixInfty Φ hΦ.map_infty]
    exact hΦ
  refine ⟨w, hw_sol, fun w' hw' ↦ ?_⟩
  have heq : onePointHomeomorph w' = onePointHomeomorph w :=
    ahlforsBersMorrey_measurableRiemann_unique hμ hw' hw_sol
  ext z
  exact OnePoint.coe_injective (congrArg (fun Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ ↦ Ψ z) heq)

/-- Any three pairwise distinct target points `q₁, q₂, q₃ : OnePoint ℂ` are attained at `(0, 1, ∞)`
by post-composing the `(0, 1, ∞)`-normalized spherical `k`-Beltrami solution with a Möbius
homeomorphism. -/
theorem exists_isSphericalBeltramiSolution_three_points {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) {q₁ q₂ q₃ : OnePoint ℂ}
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    ∃ (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (a b c d : ℂ) (hdet : a * d - b * c ≠ 0),
      IsNormalizedSphericalBeltramiSolution k μ Φ ∧
      IsSphericalBeltramiSolution k μ (Φ.trans (mobiusHomeomorph hdet)) ∧
      (Φ.trans (mobiusHomeomorph hdet)) ((0 : ℂ) : OnePoint ℂ) = q₁ ∧
      (Φ.trans (mobiusHomeomorph hdet)) ((1 : ℂ) : OnePoint ℂ) = q₂ ∧
      (Φ.trans (mobiusHomeomorph hdet)) ∞ = q₃ := by
  obtain ⟨Φ, hΦ, _⟩ := ahlforsBersMorrey_measurableRiemann_exists hμ
  obtain ⟨a, b, c, d, hdet, hm0, hm1, hminf⟩ := exists_mobius_zero_one_infty_eq h12 h13 h23
  exact ⟨Φ, a, b, c, d, hdet, hΦ, hΦ.1.trans_mobiusHomeomorph_of_map_infty hΦ.map_infty hdet,
    by simp [hΦ.map_zero, hm0], by simp [hΦ.map_one, hm1], by simp [hΦ.map_infty, hminf]⟩

/-- Unnormalized planar affine rigidity: if `Φ` is a `(0, 1, ∞)`-normalized spherical
`k₁`-Beltrami solution for a global `k₁`-Beltrami coefficient `μ` and `w : ℂ ≃ₜ ℂ` is any
unnormalized planar `k₂`-Beltrami solution for `μ`, then `w` is a nondegenerate complex affine
post-composition of `planarRestriction Φ`. -/
theorem planar_beltrami_eq_affine_of_measurableRiemann {k₁ k₂ : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} {w : ℂ ≃ₜ ℂ} (hμ : IsGlobalBeltramiCoeff k₁ μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution k₁ μ Φ)
    (hw : IsPlanarBeltramiSolution k₂ μ w) :
    ∃ A B : ℂ, A ≠ 0 ∧ ∀ z : ℂ, w z = A * planarRestriction Φ z + B := by
  obtain ⟨a, b, c, d, hdet, hmob⟩ :=
    ahlforsBersMorrey_measurableRiemann_mobius_rigidity hμ hΦ hw
  have hinf := hmob ∞
  rw [onePointHomeomorph_apply_infty, hΦ.map_infty, mobiusMap_infty] at hinf
  have hc0 : c = 0 := by
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hinf
    exact OnePoint.infty_ne_coe _ hinf
  subst hc0
  have hd_ne : d ≠ 0 := fun hd0 ↦ hdet (by simp [hd0])
  have ha_ne : a ≠ 0 := fun ha0 ↦ hdet (by simp [ha0])
  refine ⟨a / d, b / d, div_ne_zero ha_ne hd_ne, fun z ↦ ?_⟩
  have hz_ne : Φ z ≠ ∞ := fun h ↦
    OnePoint.coe_ne_infty z (Φ.injective (h.trans hΦ.map_infty.symm))
  have hz := hmob z
  rw [onePointHomeomorph_apply_coe, ← coe_planarRestriction_of_ne_infty hz_ne, mobiusMap_coe,
    zero_mul, zero_add, ite_eq_right_iff.mpr fun h ↦ (hd_ne h).elim] at hz
  have hdiv : w z = (a * planarRestriction Φ z + b) / d := OnePoint.coe_injective hz
  rw [hdiv, add_div, mul_div_right_comm]

/-- Affine renormalization of compactly supported Beltrami solutions conformal at `∞`: if `ρ`
satisfies `IsCompactBeltramiSolution k μ ρ` and `Φ` satisfies
`IsNormalizedSphericalBeltramiSolution k' μ Φ`, then `ρ 1 ≠ ρ 0` and
`planarRestriction Φ z = (ρ z - ρ 0) / (ρ 1 - ρ 0)` for all `z ∈ ℂ`. -/
theorem planarRestriction_eq_affine_renormalization_of_isCompactBeltramiSolution
    {k k' : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hρ : IsCompactBeltramiSolution k μ ρ)
    (hΦ : IsNormalizedSphericalBeltramiSolution k' μ Φ) :
    ρ 1 ≠ ρ 0 ∧ ∀ z : ℂ, planarRestriction Φ z = (ρ z - ρ 0) / (ρ 1 - ρ 0) := by
  refine ⟨ρ.injective.ne one_ne_zero, fun z ↦ ?_⟩
  let km : ℝ := max k k'
  have hkm_lt : km < 1 := max_lt hρ.isCompactBeltramiCoeff.isBeltramiCoeff.lt_one hΦ.1.1.lt_one
  obtain ⟨A, B, hA, haff⟩ := planar_beltrami_eq_affine_of_measurableRiemann
    (hρ.isCompactBeltramiCoeff.isGlobalBeltramiCoeff.mono (le_max_left k k') hkm_lt)
    (hΦ.mono (le_max_right k k') hkm_lt) hρ.isPlanarBeltramiSolution
  rw [haff z, haff 0, haff 1, hΦ.planarRestriction_zero, hΦ.planarRestriction_one]
  field_simp [hA]
  ring

/-- Uniform compact planar Lipschitz continuity of `(0, 1, ∞)`-normalized spherical `k`-Beltrami
solutions with respect to the `L^∞` norm of the Beltrami coefficient. -/
theorem ahlforsBers_beltrami_compact_lipschitz {k : ℝ} (hk : IsBeltramiCoeff k)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ C_K > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
      0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
      IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
      IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
      eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ →
      ∀ z ∈ K, ‖planarRestriction Φ₁ z - planarRestriction Φ₂ z‖ ≤ C_K * δ :=
  (ahlforsBers_beltrami_continuity hk).1 K hK

/-- Uniform compact planar Lipschitz continuity of `(0, 1, ∞)`-normalized spherical `k`-Beltrami
solutions under an almost-everywhere bound `‖μ₁ z - μ₂ z‖ ≤ δ`. -/
theorem ahlforsBers_beltrami_compact_lipschitz_of_ae {k : ℝ} (hk : IsBeltramiCoeff k)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ C_K > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
      0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
      IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
      IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
      (∀ᵐ z : ℂ ∂volume, ‖μ₁ z - μ₂ z‖ ≤ δ) →
      ∀ z ∈ K, ‖planarRestriction Φ₁ z - planarRestriction Φ₂ z‖ ≤ C_K * δ := by
  obtain ⟨C_K, hC, hlip⟩ := ahlforsBers_beltrami_compact_lipschitz hk hK
  refine ⟨C_K, hC, fun μ₁ μ₂ Φ₁ Φ₂ δ hδ hμ₁ hμ₂ hΦ₁ hΦ₂ hδ_ae ↦
    hlip μ₁ μ₂ Φ₁ Φ₂ δ hδ hμ₁ hμ₂ hΦ₁ hΦ₂ ?_⟩
  rw [eLpNorm_exponent_top]
  · exact eLpNormEssSup_le_of_ae_bound hδ_ae
  · exact hμ₁.aestronglyMeasurable.sub hμ₂.aestronglyMeasurable

/-- Global spherical chordal Lipschitz continuity of `(0, 1, ∞)`-normalized spherical `k`-Beltrami
solutions with respect to the `L^∞` norm of the Beltrami coefficient. -/
theorem ahlforsBers_beltrami_spherical_lipschitz {k : ℝ} (hk : IsBeltramiCoeff k) :
    ∃ C_sph > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
      0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
      IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
      IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
      eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ →
      ∀ p : OnePoint ℂ, sphericalChordalDist (Φ₁ p) (Φ₂ p) ≤ C_sph * δ :=
  (ahlforsBers_beltrami_continuity hk).2

/-- Global spherical chordal Lipschitz continuity of `(0, 1, ∞)`-normalized spherical `k`-Beltrami
solutions under an almost-everywhere bound `‖μ₁ z - μ₂ z‖ ≤ δ`. -/
theorem ahlforsBers_beltrami_spherical_lipschitz_of_ae {k : ℝ} (hk : IsBeltramiCoeff k) :
    ∃ C_sph > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
      0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
      IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
      IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
      (∀ᵐ z : ℂ ∂volume, ‖μ₁ z - μ₂ z‖ ≤ δ) →
      ∀ p : OnePoint ℂ, sphericalChordalDist (Φ₁ p) (Φ₂ p) ≤ C_sph * δ := by
  obtain ⟨C_sph, hC, hlip⟩ := ahlforsBers_beltrami_spherical_lipschitz hk
  refine ⟨C_sph, hC, fun μ₁ μ₂ Φ₁ Φ₂ δ hδ hμ₁ hμ₂ hΦ₁ hΦ₂ hδ_ae ↦
    hlip μ₁ μ₂ Φ₁ Φ₂ δ hδ hμ₁ hμ₂ hΦ₁ hΦ₂ ?_⟩
  rw [eLpNorm_exponent_top]
  · exact eLpNormEssSup_le_of_ae_bound hδ_ae
  · exact hμ₁.aestronglyMeasurable.sub hμ₂.aestronglyMeasurable

end AhlforsBersMeasurableRiemannAndContinuity

end Complex
