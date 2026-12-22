module

public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import PaperLib.Analysis.InnerProductSpace.KatoInequality
public import PaperLib.Analysis.PositiveTrace

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Polar Identities, Spectral Power Scaling, and Operator-Norm Continuity of Polar Duality

This module provides the functional-analytic foundation for the geometry of complex Schatten ideals
`TauCeti.SchattenEnd ℂ H p hp`:

1. **Polar decomposition and fractional modulus power intertwining:** the five polar decomposition
   identities `U† X = |X|`, `U† U |X| = |X|`, `U U† X = X`, `X† = |X| U†`, and
   `|X†| = U |X| U†` for any partial isometry `U` with `U |X| = X`, together with
   `U |X|^t = X.polarFactor |X|^t` and `|X|^t U† = |X|^t X.polarFactor†` for `t > 0`.
2. **Spectral power scaling and Schatten--Hölder factorizations:** for any compact positive
   operator `A ≥ 0` and `r > 0`, `(A ^ r).singularValue n = A.singularValue n ^ r`, yielding
   `IsSchatten s hs (A ^ r)` and `‖A ^ r‖_{S^s} = ‖A‖_{S^{r s}}^r` whenever `1 ≤ s` and `1 ≤ r s`.
   For `X, Y ∈ SchattenEnd ℂ H p hp` (`1 < p`) and any bounded operator `U : H →L[ℂ] H`, this
   places `|X|^r` in `S^s` (for `r > 0`, `1 ≤ s`, `r * s = p`), `|X|^{(p-1)/2} U |Y|^{1/2}` in
   Hilbert--Schmidt `B_2(H)`, and `|X|^{p-1} U Y` in trace class `B_1(H)`.
3. **Operator-norm continuity of the polar duality map:** for any `r > 0`, the maps
   `Z ↦ Z.polarFactor ∘L (Z.modulus ^ r)` and `Z ↦ (Z.modulus ^ r) ∘L Z.polarFactor†` are
   continuous in operator norm on `H →L[ℂ] H`.

## Main declarations

- `ContinuousLinearMap.polar_decomp_identities`,
  `ContinuousLinearMap.comp_rpow_modulus_eq_of_comp`,
  `ContinuousLinearMap.rpow_modulus_comp_adjoint_eq_of_comp`,
  `ContinuousLinearMap.rpow_modulus_comp_adjoint_polarFactor_of_nonneg`
- `ContinuousLinearMap.cfc_apply_of_eigenvector`,
  `ContinuousLinearMap.rpow_smul_of_pos`,
  `ContinuousLinearMap.singularValue_rpow_of_isCompact_nonneg`
- `ContinuousLinearMap.gauge_schatten_rpow_of_isCompact_nonneg`,
  `ContinuousLinearMap.isSchatten_rpow_of_isCompact_nonneg`,
  `TauCeti.SchattenEnd.rpow_modulus_mem_schatten`,
  `TauCeti.SchattenEnd.norm_rpow_modulus`,
  `TauCeti.SchattenEnd.rpow_modulus_comp_isHilbertSchmidt`,
  `TauCeti.SchattenEnd.rpow_modulus_sub_one_comp_mem_traceClass`,
  `TauCeti.SchattenEnd.operatorTrace_rpow_modulus_self`
- `ContinuousLinearMap.continuous_modulus_complex`,
  `ContinuousLinearMap.continuous_polarFactor_comp_rpow_modulus`,
  `ContinuousLinearMap.continuous_rpow_modulus_comp_adjoint_polarFactor`

## References

* Tamara Bottazzi, Cristian Conde, *Semi-inner product and angles in Schatten ideals*,
  arXiv:2512.00227 (2025) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter Finset InnerProductSpace Topology
open scoped BigOperators ENNReal InnerProduct InnerProductSpace NNReal

namespace ContinuousLinearMap

section PolarIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Polar decomposition identities:** if `U` is a partial isometry on `H` satisfying
`U ∘L X.modulus = X`, then `U† ∘L X = X.modulus`, `U† ∘L U ∘L X.modulus = X.modulus`,
`U ∘L U† ∘L X = X`, `X† = X.modulus ∘L U†`, and `(X†).modulus = U ∘L X.modulus ∘L U†`. -/
public theorem polar_decomp_identities {X U : H →L[ℂ] H}
    (hU : U.IsPartialIsometry) (hXU : U ∘L X.modulus = X) :
    U† ∘L X = X.modulus ∧
      U† ∘L U ∘L X.modulus = X.modulus ∧
      U ∘L U† ∘L X = X ∧
      X† = X.modulus ∘L U† ∧
      (X†).modulus = U ∘L X.modulus ∘L U† := by
  have hproj : IsStarProjection (U† ∘L U) := hU.isStarProjection_adjoint_comp_self
  have h1 : U† ∘L U ∘L X.modulus = X.modulus := by
    set R : H →L[ℂ] H := (1 - U† ∘L U) ∘L X.modulus
    have hR_gram : R† ∘L R = 0 := by
      have hsub_sa : IsSelfAdjoint (1 - U† ∘L U) :=
        (IsSelfAdjoint.one (H →L[ℂ] H)).sub hproj.isSelfAdjoint
      have hsub_idem : (1 - U† ∘L U) ∘L (1 - U† ∘L U) = 1 - U† ∘L U := by
        have hid := hproj.isIdempotentElem
        rw [IsIdempotentElem, mul_def] at hid
        simp only [sub_comp, comp_sub, one_def, id_comp, comp_id, hid]
        abel
      calc R† ∘L R
          = X.modulus† ∘L (1 - U† ∘L U)† ∘L (1 - U† ∘L U) ∘L X.modulus := by
              simp only [R, adjoint_comp, comp_assoc]
        _ = X.modulus ∘L ((1 - U† ∘L U) ∘L (1 - U† ∘L U)) ∘L X.modulus := by
              rw [adjoint_modulus, hsub_sa.adjoint_eq]
              simp only [comp_assoc]
        _ = X.modulus ∘L (1 - U† ∘L U) ∘L X.modulus := by rw [hsub_idem]
        _ = X.modulus ∘L X.modulus - (X.modulus† ∘L U†) ∘L (U ∘L X.modulus) := by
              simp only [comp_sub, sub_comp, one_def, id_comp, adjoint_modulus, comp_assoc]
        _ = X† ∘L X - X† ∘L X := by
              rw [modulus_comp_modulus, ← adjoint_comp, hXU]
        _ = 0 := sub_self _
    have hR0 : R = 0 := by
      ext x
      have hsq : ‖R x‖ ^ 2 = 0 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← adjoint_inner_right, ← comp_apply, hR_gram,
          zero_apply, inner_zero_right, map_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hsub0 : X.modulus - U† ∘L U ∘L X.modulus = 0 := by
      simpa [R, sub_comp, one_def, id_comp, comp_assoc] using hR0
    exact (sub_eq_zero.mp hsub0).symm
  have h0 : U† ∘L X = X.modulus := by
    calc U† ∘L X = U† ∘L (U ∘L X.modulus) := by conv_lhs => rw [← hXU]
      _ = X.modulus := h1
  have h2 : U ∘L U† ∘L X = X := by
    calc U ∘L (U† ∘L X) = U ∘L X.modulus := by rw [h0]
      _ = X := hXU
  have h3 : X† = X.modulus ∘L U† := by
    calc X† = (U ∘L X.modulus)† := by conv_lhs => rw [← hXU]
      _ = X.modulus† ∘L U† := adjoint_comp _ _
      _ = X.modulus ∘L U† := by rw [adjoint_modulus]
  have h4 : (X†).modulus = U ∘L X.modulus ∘L U† := by
    refine (eq_modulus_iff.2 ⟨X.isPositive_modulus.conj_adjoint U, ?_⟩).symm
    calc (U ∘L X.modulus ∘L U†) ∘L (U ∘L X.modulus ∘L U†)
        = U ∘L (X.modulus ∘L (U† ∘L U ∘L X.modulus)) ∘L U† := by simp only [comp_assoc]
      _ = U ∘L (X.modulus ∘L X.modulus) ∘L U† := by rw [h1]
      _ = (U ∘L X.modulus) ∘L (X.modulus ∘L U†) := by simp only [comp_assoc]
      _ = X ∘L X† := by rw [hXU, ← h3]
      _ = (X†)† ∘L X† := by rw [adjoint_adjoint]
  exact ⟨h0, h1, h2, h3, h4⟩

/-- For any bounded operator `U` with `U ∘L X.modulus = X` and any `t > 0`,
`U ∘L (X.modulus ^ t) = X.polarFactor ∘L (X.modulus ^ t)`. -/
public theorem comp_rpow_modulus_eq_of_comp {X U : H →L[ℂ] H}
    (hXU : U ∘L X.modulus = X) {t : ℝ} (ht : 0 < t) :
    U ∘L (X.modulus ^ t) = X.polarFactor ∘L (X.modulus ^ t) := by
  have hdense : ∀ z ∈ X.modulus.range.topologicalClosure, U z = X.polarFactor z := by
    intro z hz
    have hsub : (X.modulus.range : Set H) ⊆ {w : H | U w = X.polarFactor w} := by
      rintro _ ⟨w, rfl⟩
      exact (comp_apply U X.modulus w ▸ congrFun (congrArg DFunLike.coe hXU) w).trans
        (polarFactor_modulus_apply X w).symm
    exact closure_minimal hsub (isClosed_eq U.continuous X.polarFactor.continuous) hz
  ext x
  refine hdense ((X.modulus ^ t) x) ?_
  rw [topologicalClosure_range_modulus, Submodule.mem_orthogonal]
  intro k hk
  have hk0 : (X.modulus ^ t) k = 0 := (rpow_modulus_apply_eq_zero_iff X ht k).mpr hk
  have hsa : IsSelfAdjoint (X.modulus ^ t) :=
    (CFC.rpow_nonneg (a := X.modulus) (y := t)).isSelfAdjoint
  rw [← hsa.isSymmetric.apply_clm k x, hk0, inner_zero_left]

/-- For any bounded operator `U` with `U ∘L X.modulus = X` and any `t > 0`,
`(X.modulus ^ t) ∘L U† = (X.modulus ^ t) ∘L X.polarFactor†`. -/
public theorem rpow_modulus_comp_adjoint_eq_of_comp {X U : H →L[ℂ] H}
    (hXU : U ∘L X.modulus = X) {t : ℝ} (ht : 0 < t) :
    (X.modulus ^ t) ∘L U† = (X.modulus ^ t) ∘L X.polarFactor† := by
  have hadj := congrArg adjoint (comp_rpow_modulus_eq_of_comp hXU ht)
  have hsa : IsSelfAdjoint (X.modulus ^ t) :=
    (CFC.rpow_nonneg (a := X.modulus) (y := t)).isSelfAdjoint
  simpa only [adjoint_comp, hsa.adjoint_eq] using hadj

/-- For a positive operator `X ≥ 0` and `t > 0`, `(X ^ t) ∘L X.polarFactor† = X ^ t` and
`X.polarFactor ∘L (X ^ t) = X ^ t`. -/
public theorem rpow_modulus_comp_adjoint_polarFactor_of_nonneg {X : H →L[ℂ] H}
    (hX : 0 ≤ X) {t : ℝ} (ht : 0 < t) :
    (X ^ t) ∘L X.polarFactor† = X ^ t ∧ X.polarFactor ∘L (X ^ t) = X ^ t := by
  have hmod : X.modulus = X := (nonneg_iff_isPositive.mp hX).modulus_eq
  have h1 := rpow_modulus_comp_adjoint_eq_of_comp (X := X) (U := 1)
    (by rw [hmod, one_def, id_comp]) ht
  rw [hmod, adjoint_one, one_def, comp_id] at h1
  have hsa : IsSelfAdjoint (X ^ t) := (CFC.rpow_nonneg (a := X) (y := t)).isSelfAdjoint
  have h2 := congrArg adjoint h1
  rw [adjoint_comp, adjoint_adjoint, hsa.adjoint_eq] at h2
  exact ⟨h1.symm, h2.symm⟩

end PolarIdentities

section CompactPositiveRpow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma continuousOn_rpow_Ici {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun r : ℝ ↦ r ^ t) (Set.Ici 0) :=
  continuousOn_id.rpow_const fun r hr ↦ by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
    · exact Or.inr ht
    · exact Or.inl hpos.ne'

private lemma spectrum_subset_Icc_of_le_norm {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {M : ℝ} (hM : ‖A‖ ≤ M) : spectrum ℝ A ⊆ Set.Icc (-M) M := fun r hr ↦
  abs_le.mp <| (by simpa [Real.norm_eq_abs] using
    IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ) A hr hA : |r| ≤ ‖A‖).trans hM

omit [CompleteSpace H] in
private lemma aeval_apply_of_apply_eq_smul {A : H →L[ℂ] H} {v : H} {μ : ℝ}
    (hAv : A v = (μ : ℂ) • v) (p : Polynomial ℝ) :
    Polynomial.aeval A p v = ((p.eval μ : ℝ) : ℂ) • v := by
  have halg : ∀ (r : ℝ) (x : H), (algebraMap ℝ (H →L[ℂ] H) r) x = (r : ℂ) • x := by
    intro r x
    rw [Algebra.algebraMap_eq_smul_one]
    simp [Complex.coe_smul]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, add_apply, hp, hq, Polynomial.eval_add, Complex.ofReal_add, add_smul]
  | monomial n a =>
      have hpow : (A ^ n) v = ((μ ^ n : ℝ) : ℂ) • v := by
        induction n with
        | zero => simp [one_def]
        | succ n ih =>
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
              map_smul, hAv, smul_smul, ← Complex.ofReal_mul, ← pow_succ]
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, halg, hpow, smul_smul, ← Complex.ofReal_mul]

/-- Evaluating the real continuous functional calculus `cfc f A` on an eigenvector `v ≠ 0` of a
self-adjoint operator `A` with real eigenvalue `μ` yields `(f μ : ℂ) • v`. -/
public theorem cfc_apply_of_eigenvector {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {v : H} (hv : v ≠ 0) {μ : ℝ} (hAv : A v = (μ : ℂ) • v)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ A)) :
    cfc f A v = (f μ : ℂ) • v := by
  have hspec : μ ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have hker : (algebraMap ℝ (H →L[ℂ] H) μ - A) v = 0 := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_def, id_apply,
        ← Complex.coe_smul, hAv, sub_self]
    have hinv : u.inv (u.val v) = v := by
      rw [← comp_apply, ← mul_def, u.inv_val, one_apply_eq_self]
    rw [hu, hker, map_zero] at hinv
    exact hv hinv.symm
  let fS : C((spectrum ℝ A : Set ℝ), ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g, hg⟩ := fS.exists_restrict_eq (spectrum.isClosed ℝ A)
  have hg_eq : ∀ r ∈ spectrum ℝ A, g r = f r := fun r hr ↦
    congrFun (congrArg DFunLike.coe hg) ⟨r, hr⟩
  rw [cfc_congr (g := g) fun r hr ↦ (hg_eq r hr).symm, ← hg_eq μ hspec, ← sub_eq_zero]
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  have hsub := spectrum_subset_Icc_of_le_norm hA (le_add_of_nonneg_right zero_le_one)
  set δ : ℝ := ε / (2 * (‖v‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-(‖A‖ + 1)) (‖A‖ + 1) g
    g.continuous.continuousOn δ hδ
  have hnorm_cfc : ‖cfc g A - Polynomial.aeval A p‖ ≤ δ := by
    rw [← cfc_polynomial p A hA, ← cfc_sub (fun r ↦ g r) (fun r ↦ p.eval r) A
      g.continuous.continuousOn p.continuous.continuousOn]
    exact norm_cfc_le hδ.le fun r hr ↦ by
      simpa [Real.norm_eq_abs, abs_sub_comm] using (hp r (hsub hr)).le
  have hval : ‖((p.eval μ : ℝ) : ℂ) • v - ((g μ : ℝ) : ℂ) • v‖ ≤ δ * ‖v‖ := by
    rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hp μ (hsub hspec)).le (norm_nonneg v)
  calc ‖cfc g A v - ((g μ : ℝ) : ℂ) • v‖
      = ‖(cfc g A - Polynomial.aeval A p) v +
          (((p.eval μ : ℝ) : ℂ) • v - ((g μ : ℝ) : ℂ) • v)‖ := by
          rw [sub_apply, aeval_apply_of_apply_eq_smul hAv p]; abel_nf
    _ ≤ ‖(cfc g A - Polynomial.aeval A p) v‖ +
          ‖((p.eval μ : ℝ) : ℂ) • v - ((g μ : ℝ) : ℂ) • v‖ :=
          norm_add_le _ _
    _ ≤ δ * ‖v‖ + δ * ‖v‖ :=
          add_le_add ((le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hnorm_cfc (norm_nonneg v)))
            hval
    _ ≤ 2 * (‖v‖ + 1) * δ := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma cfc_apply_eq_zero_of_apply_eq_zero {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ A)) (hf0 : f 0 = 0)
    {x : H} (hx : A x = 0) : cfc f A x = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hAx : A x = ((0 : ℝ) : ℂ) • x := by simp [hx]
    simpa [hf0] using cfc_apply_of_eigenvector hA hx0 hAx hf

/-- Scaling of positive real powers of positive operators: `(a • A) ^ t = (a ^ t) • (A ^ t)` for
`0 < a : ℝ`, `0 ≤ A`, and `0 ≤ t`. -/
public theorem rpow_smul_of_pos {A : H →L[ℂ] H} (hA : 0 ≤ A) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) :
    (a • A) ^ t = (a ^ t) • (A ^ t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [CFC.rpow_zero _ (smul_nonneg ha.le hA), CFC.rpow_zero _ hA, Real.rpow_zero, one_smul]
  have haA : 0 ≤ a • A := smul_nonneg ha.le hA
  rw [← sub_eq_zero]
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  set M : ℝ := max ‖a • A‖ (a * ‖A‖) + 1
  have hM1 : ‖a • A‖ ≤ M := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hM2 : a * ‖A‖ ≤ M := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  set g : ℝ → ℝ := fun r ↦ max r 0 ^ t
  have hg_cont : Continuous g :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr ht
  set δ : ℝ := ε / (2 * (a ^ t + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M g hg_cont.continuousOn δ hδ
  have hp1 : ‖(a • A) ^ t - Polynomial.aeval (a • A) p‖ ≤ δ := by
    rw [CFC.rpow_eq_cfc_real haA, ← cfc_polynomial p (a • A) haA.isSelfAdjoint,
      ← cfc_sub (fun r : ℝ ↦ r ^ t) (fun r ↦ p.eval r) (a • A)
        ((continuousOn_rpow_Ici ht).mono (spectrum_nonneg_of_nonneg haA))
        p.continuous.continuousOn]
    refine norm_cfc_le hδ.le fun r hr ↦ ?_
    have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg haA hr
    have hrM : r ∈ Set.Icc (-M) M := spectrum_subset_Icc_of_le_norm haA.isSelfAdjoint hM1 hr
    have hgr : g r = r ^ t := by simp [g, max_eq_left hr0]
    simpa [Real.norm_eq_abs, abs_sub_comm, hgr] using (hp r hrM).le
  let q : Polynomial ℝ := p.comp (Polynomial.C a * Polynomial.X)
  have hq_aeval : Polynomial.aeval (a • A) p = Polynomial.aeval A q := by
    rw [Polynomial.aeval_comp]
    congr 1
    simp [Algebra.smul_def]
  have hp2 : ‖Polynomial.aeval A q - (a ^ t) • (A ^ t)‖ ≤ δ := by
    have hsmul_cfc : (a ^ t) • (A ^ t) = cfc (fun r : ℝ ↦ a ^ t * r ^ t) A := by
      rw [CFC.rpow_eq_cfc_real hA, ← cfc_smul (a ^ t) (fun r : ℝ ↦ r ^ t) A
        ((continuousOn_rpow_Ici ht).mono (spectrum_nonneg_of_nonneg hA))]
      rfl
    rw [← cfc_polynomial q A hA.isSelfAdjoint, hsmul_cfc,
      ← cfc_sub (fun r ↦ q.eval r) (fun r : ℝ ↦ a ^ t * r ^ t) A
        q.continuous.continuousOn
        (continuousOn_const.mul ((continuousOn_rpow_Ici ht).mono (spectrum_nonneg_of_nonneg hA)))]
    refine norm_cfc_le hδ.le fun r hr ↦ ?_
    have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg hA hr
    have harM : a * r ∈ Set.Icc (-M) M := by
      have hr_norm : r ≤ ‖A‖ :=
        (spectrum_subset_Icc_of_le_norm hA.isSelfAdjoint le_rfl hr).2
      refine ⟨by linarith [mul_nonneg ha.le hr0, norm_nonneg (a • A)],
        (mul_le_mul_of_nonneg_left hr_norm ha.le).trans hM2⟩
    have hgr : g (a * r) = a ^ t * r ^ t := by
      simp [g, max_eq_left (mul_nonneg ha.le hr0), Real.mul_rpow ha.le hr0]
    have hqe : q.eval r = p.eval (a * r) := by simp [q]
    rw [Real.norm_eq_abs, hqe, ← hgr]
    exact (hp (a * r) harM).le
  calc ‖(a • A) ^ t - (a ^ t) • (A ^ t)‖
      = ‖((a • A) ^ t - Polynomial.aeval (a • A) p) +
          (Polynomial.aeval A q - (a ^ t) • (A ^ t))‖ := by
          rw [hq_aeval]; abel_nf
    _ ≤ ‖(a • A) ^ t - Polynomial.aeval (a • A) p‖ +
          ‖Polynomial.aeval A q - (a ^ t) • (A ^ t)‖ := norm_add_le _ _
    _ ≤ δ + δ := add_le_add hp1 hp2
    _ ≤ 2 * (a ^ t + 1) * δ := by nlinarith [Real.rpow_nonneg ha.le t]
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma decreasingRearrangement_rpow {ι : Type*} {f : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf_bdd : BddAbove (Set.range f)) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    TauCeti.decreasingRearrangement (fun i ↦ f i ^ r) n =
      TauCeti.decreasingRearrangement f n ^ r := by
  have hpow_bdd : BddAbove (Set.range fun i ↦ f i ^ r) := by
    obtain ⟨M, hM⟩ := hf_bdd
    refine ⟨max M (0 : ℝ) ^ r, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact Real.rpow_le_rpow (hf0 i) ((hM (Set.mem_range_self i)).trans (le_max_left M 0)) hr.le
  set x : ℝ := TauCeti.decreasingRearrangement f n
  have hx0 : 0 ≤ x := TauCeti.decreasingRearrangement_nonneg n
  refine le_antisymm ?_ ?_
  · have hfin := TauCeti.finite_setOf_decreasingRearrangement_lt hf_bdd n
    refine TauCeti.decreasingRearrangement_le_of_card_le (Real.rpow_nonneg hx0 r)
      (s := hfin.toFinset)
      (TauCeti.card_le_of_forall_decreasingRearrangement_lt hf_bdd fun i hi ↦ by simpa using hi)
      fun i hi ↦ ?_
    have hle : f i ≤ x := by simpa using hi
    exact Real.rpow_le_rpow (hf0 i) hle hr.le
  · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact ha0.le.trans (TauCeti.decreasingRearrangement_nonneg n)
    have har : a ^ (1 / r) < x := by
      calc a ^ (1 / r)
          < (x ^ r) ^ (1 / r) := Real.rpow_lt_rpow ha0 ha (one_div_pos.mpr hr)
        _ = x := by rw [← Real.rpow_mul hx0, mul_one_div_cancel hr.ne', Real.rpow_one]
    obtain ⟨u, hu_card, hu_lt⟩ :=
      (TauCeti.lt_decreasingRearrangement_iff hf_bdd (Real.rpow_nonneg ha0 _) n).mp har
    refine TauCeti.le_decreasingRearrangement hpow_bdd hu_card fun i hi ↦ ?_
    have h1 : a ^ (1 / r) ≤ f i := (hu_lt i hi).le
    calc a = (a ^ (1 / r)) ^ r := by
          rw [← Real.rpow_mul ha0, one_div_mul_cancel hr.ne', Real.rpow_one]
      _ ≤ f i ^ r := Real.rpow_le_rpow (Real.rpow_nonneg ha0 _) h1 hr.le

/-- **Singular values of positive real powers of compact positive operators:** for `0 ≤ A`,
`IsCompactOperator A`, and `0 < r`, `(A ^ r).singularValue n = A.singularValue n ^ r`. -/
public theorem singularValue_rpow_of_isCompact_nonneg {A : H →L[ℂ] H}
    (hA : 0 ≤ A) (hAc : IsCompactOperator A) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (A ^ r).singularValue n = A.singularValue n ^ r := by
  classical
  obtain ⟨ι, u, ev, -, hu, hev_pos, hev_null, hAu, -, hhasSum, -⟩ :=
    exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg hA hAc
  have hrange : Orthonormal ℂ ((↑) : Set.range u → H) :=
    ⟨by rintro ⟨_, i, rfl⟩; exact hu.1 i,
     by
       rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne
       exact hu.2 fun hij ↦ hne (Subtype.ext (congrArg u hij))⟩
  obtain ⟨B, b, hB_sub, hb_coe⟩ := hrange.exists_hilbertBasis_extension
  let emb : ι → B := fun i ↦ ⟨u i, hB_sub ⟨i, rfl⟩⟩
  have hb_emb (i : ι) : b (emb i) = u i := by rw [hb_coe]
  have hA_off (β : B) (hβ : β ∉ Set.range emb) : A (b β) = 0 := by
    have hzero : HasSum (fun _ : ι ↦ (0 : H)) (A (b β)) := by
      refine (hhasSum.mapL (ContinuousLinearMap.apply ℂ H (b β))).congr_fun fun i ↦ ?_
      have horth : ⟪u i, b β⟫_ℂ = 0 := by
        rw [← hb_emb i]
        exact b.orthonormal.2 (fun h ↦ hβ ⟨i, h⟩)
      simp [rankOne_apply, horth]
    exact hzero.unique hasSum_zero
  have hA_sa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (spectrum ℝ A) :=
    (continuousOn_rpow_Ici hr.le).mono fun x hx ↦ spectrum_nonneg_of_nonneg hA hx
  have hAr_emb (i : ι) : (A ^ r) (b (emb i)) = ((ev i ^ r : ℝ) : ℂ) • u i := by
    rw [hb_emb i, CFC.rpow_eq_cfc_real hA]
    have hu_ne : u i ≠ 0 := by
      intro h0
      have h1 := hu.1 i
      rw [h0, norm_zero] at h1
      exact one_ne_zero h1.symm
    exact cfc_apply_of_eigenvector hA_sa hu_ne (hAu i) hcont
  have hAr_off (β : B) (hβ : β ∉ Set.range emb) : (A ^ r) (b β) = 0 := by
    rw [CFC.rpow_eq_cfc_real hA]
    exact cfc_apply_eq_zero_of_apply_eq_zero hA_sa hcont (Real.zero_rpow hr.ne') (hA_off β hβ)
  have hA_pair : Pairwise fun β₁ β₂ : B ↦ ⟪A (b β₁), A (b β₂)⟫_ℂ = 0 := by
    intro β₁ β₂ hne
    by_cases h1 : β₁ ∈ Set.range emb
    · obtain ⟨i, rfl⟩ := h1
      by_cases h2 : β₂ ∈ Set.range emb
      · obtain ⟨j, rfl⟩ := h2
        rw [hb_emb, hb_emb, hAu, hAu, inner_smul_left, inner_smul_right,
          hu.2 (fun h ↦ hne (congrArg emb h)), mul_zero, mul_zero]
      · rw [hA_off β₂ h2, inner_zero_right]
    · rw [hA_off β₁ h1, inner_zero_left]
  have hAr_pair : Pairwise fun β₁ β₂ : B ↦ ⟪(A ^ r) (b β₁), (A ^ r) (b β₂)⟫_ℂ = 0 := by
    intro β₁ β₂ hne
    by_cases h1 : β₁ ∈ Set.range emb
    · obtain ⟨i, rfl⟩ := h1
      by_cases h2 : β₂ ∈ Set.range emb
      · obtain ⟨j, rfl⟩ := h2
        rw [hAr_emb, hAr_emb, inner_smul_left, inner_smul_right,
          hu.2 (fun h ↦ hne (congrArg emb h)), mul_zero, mul_zero]
      · rw [hAr_off β₂ h2, inner_zero_right]
    · rw [hAr_off β₁ h1, inner_zero_left]
  have hnorm_eq (β : B) : ‖(A ^ r) (b β)‖ = ‖A (b β)‖ ^ r := by
    by_cases h1 : β ∈ Set.range emb
    · obtain ⟨i, rfl⟩ := h1
      rw [hAr_emb i, hb_emb i, hAu i, norm_smul, norm_smul, hu.1 i, mul_one, mul_one]
      simp [abs_of_nonneg (hev_pos i).le, abs_of_nonneg (Real.rpow_nonneg (hev_pos i).le r)]
    · rw [hAr_off β h1, hA_off β h1, norm_zero, Real.zero_rpow hr.ne']
  have hbdd : BddAbove (Set.range fun β : B ↦ ‖A (b β)‖) := ⟨‖A‖, by
    rintro _ ⟨β, rfl⟩
    simpa [b.orthonormal.1 β] using A.le_opNorm (b β)⟩
  rw [← NNReal.coe_inj, NNReal.coe_rpow,
    b.singularValue_eq_decreasingRearrangement hAr_pair n,
    b.singularValue_eq_decreasingRearrangement hA_pair n]
  simp_rw [hnorm_eq]
  exact decreasingRearrangement_rpow (fun _ ↦ norm_nonneg _) hbdd hr n

end CompactPositiveRpow

section SchattenRpow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Schatten gauge of positive real powers:** if `0 ≤ A`, `IsCompactOperator A`, `0 < r`,
`1 ≤ s`, and `1 ≤ r * s`, then
`(schatten ℂ s hs).gauge (A ^ r) = (schatten ℂ (r * s) hrs).gauge A ^ r`. -/
public theorem gauge_schatten_rpow_of_isCompact_nonneg {A : H →L[ℂ] H}
    (hA : 0 ≤ A) (hAc : IsCompactOperator A) {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hrs : 1 ≤ r * s) :
    (TauCeti.OperatorIdealFamily.schatten ℂ s hs).gauge (A ^ r) =
      (TauCeti.OperatorIdealFamily.schatten ℂ (r * s) hrs).gauge A ^ r := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rw [TauCeti.OperatorIdealFamily.gauge_schatten, TauCeti.OperatorIdealFamily.gauge_schatten]
  simp_rw [ContinuousLinearMap.singularValue_rpow_of_isCompact_nonneg hA hAc hr,
    ENNReal.coe_rpow_of_nonneg _ hr.le, ← ENNReal.rpow_mul]
  congr 1
  field_simp [hr.ne', hs0.ne']

/-- **Schatten membership of positive real powers:** if `0 ≤ A`, `IsCompactOperator A`, `0 < r`,
`1 ≤ s`, and `IsSchatten (r * s) hrs A`, then `IsSchatten s hs (A ^ r)`. -/
public theorem isSchatten_rpow_of_isCompact_nonneg {A : H →L[ℂ] H}
    (hA : 0 ≤ A) (hAc : IsCompactOperator A) {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hrs : 1 ≤ r * s) (hAm : TauCeti.IsSchatten (r * s) hrs A) :
    TauCeti.IsSchatten s hs (A ^ r) := by
  have hAm' : (TauCeti.OperatorIdealFamily.schatten ℂ (r * s) hrs).gauge A < ⊤ := by
    simpa only [TauCeti.OperatorIdealFamily.operatorGauge_apply] using
      TauCeti.OperatorGauge.mem_finiteSubmodule.mp hAm
  refine TauCeti.OperatorGauge.mem_finiteSubmodule.mpr ?_
  rw [TauCeti.OperatorIdealFamily.operatorGauge_apply,
    gauge_schatten_rpow_of_isCompact_nonneg hA hAc hr hs hrs]
  exact ENNReal.rpow_lt_top_of_nonneg hr.le hAm'.ne

end SchattenRpow

end ContinuousLinearMap

namespace TauCeti.SchattenEnd

section SchattenEndRpow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma schatten_congr {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (h : p₁ = p₂) :
    OperatorIdealFamily.schatten ℂ p₁ hp₁ = OperatorIdealFamily.schatten ℂ p₂ hp₂ := by
  subst h
  rfl

/-- For `X ∈ SchattenEnd ℂ H p hp` and `r > 0`, `1 ≤ s` with `r * s = p`, the fractional modulus
power `|X| ^ r` lies in the Schatten `s` ideal. -/
public theorem rpow_modulus_mem_schatten {p : ℝ} {hp : 1 ≤ p} (X : SchattenEnd ℂ H p hp)
    {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s) (hrs : r * s = p) :
    IsSchatten s hs (X.toContinuousLinearMap.modulus ^ r) := by
  have hrs1 : 1 ≤ r * s := hrs ▸ hp
  have hmod_mem : IsSchatten (r * s) hrs1 X.toContinuousLinearMap.modulus := by
    refine OperatorGauge.mem_finiteSubmodule.mpr ?_
    rw [OperatorIdealFamily.operatorGauge_apply, gauge_schatten_modulus, schatten_congr hrs1 hp hrs,
      ← OperatorIdealFamily.operatorGauge_apply]
    exact OperatorGauge.mem_finiteSubmodule.mp X.mem_finiteSubmodule
  have hmod_comp : IsCompactOperator X.toContinuousLinearMap.modulus :=
    isCompactOperator_of_gauge_schatten_lt_top hrs1
      (by simpa only [OperatorIdealFamily.operatorGauge_apply] using
        OperatorGauge.mem_finiteSubmodule.mp hmod_mem)
  exact ContinuousLinearMap.isSchatten_rpow_of_isCompact_nonneg
    X.toContinuousLinearMap.modulus_nonneg hmod_comp hr hs hrs1 hmod_mem

/-- For `X ∈ SchattenEnd ℂ H p hp` and `r > 0`, `1 ≤ s` with `r * s = p`, the Schatten `s` norm
of `|X| ^ r` equals `‖X‖ ^ r`. -/
public theorem norm_rpow_modulus {p : ℝ} {hp : 1 ≤ p} (X : SchattenEnd ℂ H p hp)
    {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s) (hrs : r * s = p) :
    ((OperatorIdealFamily.schatten ℂ s hs).gauge
      (X.toContinuousLinearMap.modulus ^ r)).toReal = ‖X‖ ^ r := by
  have hrs1 : 1 ≤ r * s := hrs ▸ hp
  have hmod_mem : IsSchatten (r * s) hrs1 X.toContinuousLinearMap.modulus := by
    refine OperatorGauge.mem_finiteSubmodule.mpr ?_
    rw [OperatorIdealFamily.operatorGauge_apply, gauge_schatten_modulus, schatten_congr hrs1 hp hrs,
      ← OperatorIdealFamily.operatorGauge_apply]
    exact OperatorGauge.mem_finiteSubmodule.mp X.mem_finiteSubmodule
  have hmod_comp : IsCompactOperator X.toContinuousLinearMap.modulus :=
    isCompactOperator_of_gauge_schatten_lt_top hrs1
      (by simpa only [OperatorIdealFamily.operatorGauge_apply] using
        OperatorGauge.mem_finiteSubmodule.mp hmod_mem)
  rw [ContinuousLinearMap.gauge_schatten_rpow_of_isCompact_nonneg
    X.toContinuousLinearMap.modulus_nonneg hmod_comp hr hs
    hrs1, ← ENNReal.toReal_rpow, gauge_schatten_modulus, schatten_congr hrs1 hp hrs,
    SchattenSpace.norm_def]

/-- For `1 < p`, `X, Y ∈ SchattenEnd ℂ H p hp`, and any bounded operator `U : H →L[ℂ] H`, the
product `|X|^{(p-1)/2} ∘L U ∘L |Y|^{1/2}` is Hilbert--Schmidt. -/
public theorem rpow_modulus_comp_isHilbertSchmidt {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) (U : H →L[ℂ] H) :
    ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).IsHilbertSchmidt := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  set s₁ : ℝ := 2 * p / (p - 1)
  set s₂ : ℝ := 2 * p
  have hs₁ : 1 ≤ s₁ := by
    rw [le_div_iff₀ hp1_pos]
    linarith
  have hs₂ : 1 ≤ s₂ := by linarith
  have hX_mem : IsSchatten s₁ hs₁ (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) :=
    rpow_modulus_mem_schatten X (half_pos hp1_pos) hs₁ (by
      dsimp only [s₁]
      field_simp [hp1_pos.ne'])
  have hY_mem : IsSchatten s₂ hs₂ (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ)) :=
    rpow_modulus_mem_schatten Y (by norm_num) hs₂ (by
      dsimp only [s₂]
      field_simp [hp0.ne'])
  have hUX_mem : IsSchatten s₁ hs₁ ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U) :=
    OperatorIdealFamily.comp_right_mem_finiteSubmodule hX_mem U
  have h2_mem : IsSchatten 2 one_le_two
      (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U) ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) :=
    OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hs₁ hs₂ one_le_two (by
      dsimp only [s₁, s₂]
      field_simp [hp0.ne', hp1_pos.ne']
      ring) hUX_mem hY_mem
  rw [ContinuousLinearMap.comp_assoc] at h2_mem
  exact (mem_schatten_two_iff_isHilbertSchmidt _).mp h2_mem

/-- For `1 < p`, `X, Y ∈ SchattenEnd ℂ H p hp`, and any bounded operator `U : H →L[ℂ] H`, the
product `|X|^{p-1} ∘L U ∘L Y` is trace class. -/
public theorem rpow_modulus_sub_one_comp_mem_traceClass {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) (U : H →L[ℂ] H) :
    (X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U ∘L Y.toContinuousLinearMap ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  set q : ℝ := p / (p - 1)
  have hq : 1 ≤ q := by
    rw [le_div_iff₀ hp1_pos]
    linarith
  have hX_mem : IsSchatten q hq (X.toContinuousLinearMap.modulus ^ (p - 1)) :=
    rpow_modulus_mem_schatten X hp1_pos hq (by
      dsimp only [q]
      field_simp [hp1_pos.ne'])
  have hXU_mem : IsSchatten q hq ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U) :=
    OperatorIdealFamily.comp_right_mem_finiteSubmodule hX_mem U
  have h1_mem : IsSchatten 1 le_rfl
      (((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U) ∘L Y.toContinuousLinearMap) :=
    OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hq hp le_rfl (by
      dsimp only [q]
      field_simp [hp0.ne', hp1_pos.ne']
      ring) hXU_mem Y.mem_finiteSubmodule
  rw [ContinuousLinearMap.comp_assoc] at h1_mem
  rwa [← OperatorIdealFamily.schatten_one]

/-- For `1 ≤ p` and `X : SchattenEnd ℂ H p hp`, `(X.toContinuousLinearMap.modulus ^ p)` is trace
class and its canonical trace equals `(‖X‖ ^ p : ℂ)`. -/
public theorem operatorTrace_rpow_modulus_self {p : ℝ} {hp : 1 ≤ p} (X : SchattenEnd ℂ H p hp) :
    (X.toContinuousLinearMap.modulus ^ p).operatorTrace = ((‖X‖ ^ p : ℝ) : ℂ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set P : H →L[ℂ] H := X.toContinuousLinearMap.modulus ^ p
  have hP_pos : ContinuousLinearMap.IsPositive P :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.rpow_nonneg)
  have hP_tc : P ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [← OperatorIdealFamily.schatten_one]
    exact rpow_modulus_mem_schatten X hp0 le_rfl (mul_one p)
  have hnorm : ((OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge P).toReal = ‖X‖ ^ p :=
    norm_rpow_modulus X hp0 le_rfl (mul_one p)
  rw [hP_pos.operatorTrace_eq_ofReal_re, hP_pos.re_operatorTrace_eq_nuclearENorm_toReal hP_tc,
    ← OperatorIdealFamily.gauge_traceClass, ← OperatorIdealFamily.schatten_one]
  exact congrArg Complex.ofReal hnorm

end SchattenEndRpow

end TauCeti.SchattenEnd

namespace ContinuousLinearMap

section Continuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Over `ℂ`, the operator modulus `T ↦ |T| = √(T† T)` is continuous in operator norm. -/
public theorem continuous_modulus_complex : Continuous (modulus : (H →L[ℂ] H) → H →L[ℂ] H) := by
  have hg : Continuous fun T : H →L[ℂ] H ↦ T† ∘L T :=
    (adjoint (𝕜 := ℂ) (E := H) (F := H)).continuous.mul continuous_id
  refine (CFC.continuousOn_sqrt.comp_continuous hg fun T ↦ ?_).congr fun T ↦ ?_
  · exact nonneg_iff_isPositive.2 T.isPositive_adjoint_comp_self
  · exact (modulus_eq_sqrt T).symm

private lemma continuous_aeval_modulus (q : Polynomial ℝ) :
    Continuous fun T : H →L[ℂ] H ↦ Polynomial.aeval T.modulus q := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add]
      exact hp₁.add hp₂
  | monomial n a =>
      simp only [Polynomial.aeval_monomial]
      exact continuous_const.mul (continuous_modulus_complex.pow n)

/-- For every positive exponent `r > 0`, the map `Z ↦ Z.polarFactor ∘L (Z.modulus ^ r)` is
continuous in operator norm on `H →L[ℂ] H`. -/
public theorem continuous_polarFactor_comp_rpow_modulus {r : ℝ} (hr : 0 < r) :
    Continuous fun Z : H →L[ℂ] H ↦ Z.polarFactor ∘L (Z.modulus ^ r) := by
  rw [Metric.continuous_iff]
  intro X ε hε
  set M : ℝ := ‖X‖ + 2
  have hM_nn : 0 ≤ M := by positivity
  set g : ℝ → ℝ := fun t ↦ max t 0 ^ r
  have hg_cont : Continuous g :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hr.le
  obtain ⟨p₀, hp₀⟩ := exists_polynomial_near_of_continuousOn (-M) M g hg_cont.continuousOn
    (ε / 6) (by positivity)
  set q : Polynomial ℝ := p₀ - Polynomial.C (p₀.eval 0)
  have hq_root : q.IsRoot 0 := by simp [q]
  let q1 : Polynomial ℝ := q /ₘ Polynomial.X
  have hq_eq : Polynomial.X * q1 = q := by
    simpa only [Polynomial.C_0, sub_zero] using
      Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hq_root
  have hcont_q1 : Continuous fun Z : H →L[ℂ] H ↦ Z ∘L Polynomial.aeval Z.modulus q1 :=
    continuous_id.mul (continuous_aeval_modulus q1)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuous_iff.mp hcont_q1 X (ε / 3) (by positivity)
  refine ⟨min 1 δ₁, lt_min one_pos hδ₁, fun Z hZX ↦ ?_⟩
  have happrox : ∀ W : H →L[ℂ] H, ‖W - X‖ < 1 →
      ‖W.polarFactor ∘L (W.modulus ^ r) - W ∘L Polynomial.aeval W.modulus q1‖ ≤ ε / 3 := by
    intro W hWX
    have hW_norm : ‖W.modulus‖ ≤ M := by
      rw [W.norm_modulus]
      have h1 : ‖W‖ - ‖X‖ ≤ ‖W - X‖ := norm_sub_norm_le W X
      linarith
    have hq_aeval : W.polarFactor ∘L Polynomial.aeval W.modulus q =
        W ∘L Polynomial.aeval W.modulus q1 := by
      rw [← hq_eq, map_mul, Polynomial.aeval_X, mul_def, ← comp_assoc,
        W.polarFactor_comp_modulus]
    have hcfc_le : ‖(W.modulus ^ r) - Polynomial.aeval W.modulus q‖ ≤ ε / 3 := by
      rw [CFC.rpow_eq_cfc_real W.modulus_nonneg,
        ← cfc_polynomial q W.modulus W.isSelfAdjoint_modulus,
        ← cfc_sub (fun t : ℝ ↦ t ^ r) (fun t ↦ q.eval t) W.modulus
          ((continuousOn_rpow_Ici hr.le).mono (spectrum_nonneg_of_nonneg W.modulus_nonneg))
          q.continuous.continuousOn]
      refine norm_cfc_le (by positivity) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg W.modulus_nonneg ht
      have htM : t ∈ Set.Icc (-M) M :=
        spectrum_subset_Icc_of_le_norm W.isSelfAdjoint_modulus hW_norm ht
      have h0M : (0 : ℝ) ∈ Set.Icc (-M) M := ⟨by linarith, hM_nn⟩
      have hgt : g t = t ^ r := by simp [g, max_eq_left ht0]
      have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow hr.ne']
      have hqt : q.eval t = p₀.eval t - p₀.eval 0 := by simp [q]
      rw [Real.norm_eq_abs, abs_sub_comm, hqt]
      calc |p₀.eval t - p₀.eval 0 - t ^ r|
          = |(p₀.eval t - g t) - (p₀.eval 0 - g 0)| := by rw [hgt, hg0]; ring_nf
        _ ≤ |p₀.eval t - g t| + |p₀.eval 0 - g 0| := abs_sub _ _
        _ ≤ ε / 6 + ε / 6 := add_le_add (hp₀ t htM).le (hp₀ 0 h0M).le
        _ = ε / 3 := by ring
    rw [← hq_aeval, ← comp_sub]
    calc ‖W.polarFactor ∘L ((W.modulus ^ r) - Polynomial.aeval W.modulus q)‖
        ≤ ‖W.polarFactor‖ * ‖(W.modulus ^ r) - Polynomial.aeval W.modulus q‖ :=
          opNorm_comp_le _ _
      _ ≤ 1 * (ε / 3) :=
          mul_le_mul (norm_polarFactor_le_one W) hcfc_le (norm_nonneg _) zero_le_one
      _ = ε / 3 := one_mul _
  have hZ_lt : ‖Z - X‖ < 1 := (dist_eq_norm Z X ▸ hZX).trans_le (min_le_left _ _)
  have hZ_q1 : ‖Z ∘L Polynomial.aeval Z.modulus q1 - X ∘L Polynomial.aeval X.modulus q1‖ < ε / 3 :=
    by simpa [dist_eq_norm] using hδ₁_spec (a := Z) (hZX.trans_le (min_le_right _ _))
  have h1 := happrox Z hZ_lt
  have h2 := happrox X (by simp)
  have htri1 : ‖(Z.polarFactor ∘L (Z.modulus ^ r) - Z ∘L Polynomial.aeval Z.modulus q1) +
      (Z ∘L Polynomial.aeval Z.modulus q1 - X ∘L Polynomial.aeval X.modulus q1)‖ ≤
      ‖Z.polarFactor ∘L (Z.modulus ^ r) - Z ∘L Polynomial.aeval Z.modulus q1‖ +
      ‖Z ∘L Polynomial.aeval Z.modulus q1 - X ∘L Polynomial.aeval X.modulus q1‖ :=
    norm_add_le _ _
  have htri2 := norm_add_le
    ((Z.polarFactor ∘L (Z.modulus ^ r) - Z ∘L Polynomial.aeval Z.modulus q1) +
      (Z ∘L Polynomial.aeval Z.modulus q1 - X ∘L Polynomial.aeval X.modulus q1))
    (X ∘L Polynomial.aeval X.modulus q1 - X.polarFactor ∘L (X.modulus ^ r))
  rw [dist_eq_norm]
  calc ‖Z.polarFactor ∘L (Z.modulus ^ r) - X.polarFactor ∘L (X.modulus ^ r)‖
      = ‖(Z.polarFactor ∘L (Z.modulus ^ r) - Z ∘L Polynomial.aeval Z.modulus q1) +
          (Z ∘L Polynomial.aeval Z.modulus q1 - X ∘L Polynomial.aeval X.modulus q1) +
          (X ∘L Polynomial.aeval X.modulus q1 - X.polarFactor ∘L (X.modulus ^ r))‖ := by abel_nf
    _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [norm_sub_rev (X ∘L Polynomial.aeval X.modulus q1)] at htri2
          linarith
    _ = ε := by ring

/-- For every positive exponent `r > 0`, the adjoint duality map
`Z ↦ (Z.modulus ^ r) ∘L Z.polarFactor†` is continuous in operator norm on `H →L[ℂ] H`. -/
public theorem continuous_rpow_modulus_comp_adjoint_polarFactor {r : ℝ} (hr : 0 < r) :
    Continuous fun Z : H →L[ℂ] H ↦ (Z.modulus ^ r) ∘L Z.polarFactor† := by
  have heq : (fun Z : H →L[ℂ] H ↦ (Z.modulus ^ r) ∘L Z.polarFactor†) =
      fun Z : H →L[ℂ] H ↦ (Z.polarFactor ∘L (Z.modulus ^ r))† := by
    ext1 Z
    have hsa : IsSelfAdjoint (Z.modulus ^ r) := (CFC.rpow_nonneg).isSelfAdjoint
    rw [adjoint_comp, hsa.adjoint_eq]
  rw [heq]
  exact (adjoint (𝕜 := ℂ) (E := H) (F := H)).continuous.comp
    (continuous_polarFactor_comp_rpow_modulus hr)

end Continuity

end ContinuousLinearMap
