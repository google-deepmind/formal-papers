module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Matrix.Order

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Fictitious Space Preconditioning and Matrix Interaction Multiplicities

Infinite-dimensional Hilbert-space and finite-dimensional symmetric positive-definite matrix theory
of the Griebel–Oswald Fictitious Space Lemma (Nepomnyaschikh 1991; Griebel–Oswald 1995) together
with the Dolean–Jolivet–Nataf matrix interaction-multiplicity quadratic bound and partition-of-unity
positivity:

1. **Hilbert-space Fictitious Space Lemma (`InnerProductSpace`)**: for real Hilbert spaces `H`, `HD`
   (with zero finite-dimensionality assumptions), operator `fictitiousSpaceOp A Binv R =
   R ∘L Binv ∘L R.adjoint ∘L A`, variational identity, `a`-self-adjointness, nonnegativity,
   continuity upper bounds, surjectivity and stable-decomposition lower bounds, two-sided Rayleigh
   and squared `a`-energy sandwiches, real eigenvalue containment in `[c_T, c_R]`, topological
   isomorphism `fictitiousSpaceEquiv : H ≃L[ℝ] H` via Lax–Milgram with inverse `a`-energy bounds,
   and canonical `IsCoercive.continuousLinearEquivOfBilin` specializations.
2. **SPD matrix Fictitious Space conditioning (`Matrix`)**: preconditioner inverse
   `fictitiousSpacePrecondInv R B = R * B⁻¹ * Rᵀ` and symmetrized operator
   `fictitiousSpaceSymmMatrix R B A = CFC.sqrt A * (R * B⁻¹ * Rᵀ) * CFC.sqrt A`, two-sided
   `A`-quadratic sandwich, positive definiteness, characteristic polynomial and real spectrum
   invariance, and spectral condition number identity and bound
   `sSup (spectrum ℝ (R * B⁻¹ * Rᵀ * A)) / sInf (spectrum ℝ (R * B⁻¹ * Rᵀ * A)) =
   κ₂(A^{1/2} R B⁻¹ Rᵀ A^{1/2}) ≤ c_T⁻¹ * c_R`.
3. **Matrix interaction multiplicity (`Matrix.interactionMultiplicity`)**: maximum block
   interaction count `sup_i #{j | Q_jᵀ A Q_i ≠ 0}`, quadratic sum estimate
   `(∑_i Q_i U_i)ᵀ A (∑_i Q_i U_i) ≤ k̃_0 ∑_i U_iᵀ (Q_iᵀ A Q_i) U_i`, automatic positivity
   `1 ≤ k_0` under an algebraic partition of unity `∑_i R_iᵀ D_i R_i = 1`, and `Fin 2` positive,
   attainment, and non-surjective rank-deficiency witnesses.

## Main declarations

- **Hilbert-space Fictitious Space Lemma (`InnerProductSpace`)**:
  `InnerProductSpace.fictitiousSpaceOp`, `InnerProductSpace.fictitiousSpaceOp_self`,
  `InnerProductSpace.fictitiousSpaceOp_symm`, `InnerProductSpace.fictitiousSpaceOp_nonneg`,
  `InnerProductSpace.surjective_of_stable_decomposition`,
  `InnerProductSpace.fictitiousSpaceOp_upper_bound`,
  `InnerProductSpace.fictitiousSpaceOp_energy_sq_le`,
  `InnerProductSpace.fictitiousSpaceOp_lower_bound`,
  `InnerProductSpace.le_fictitiousSpaceOp_energy_sq`,
  `InnerProductSpace.fictitiousSpaceOp_spectral_sandwich`,
  `InnerProductSpace.fictitiousSpaceOp_energy_sq_sandwich`,
  `InnerProductSpace.fictitiousSpaceOp_eigenvalue_mem_Icc`,
  `InnerProductSpace.fictitiousSpaceEquiv`,
  `InnerProductSpace.fictitiousSpaceEquiv_symm_energy_le`,
  `InnerProductSpace.fictitiousSpaceEquiv_symm_energy_sandwich`,
  `InnerProductSpace.fictitiousSpaceOp_laxMilgram_sandwich`,
  `InnerProductSpace.fictitiousSpaceLaxMilgramEquiv`,
  `InnerProductSpace.fictitiousSpaceLaxMilgramEquiv_symm_energy_le`.
- **Matrix Fictitious Space & spectral conditioning (`Matrix`)**:
  `Matrix.fictitiousSpacePrecondInv`, `Matrix.fictitiousSpaceSymmMatrix`,
  `Matrix.isSymm_fictitiousSpacePrecondInv`, `Matrix.posSemidef_fictitiousSpacePrecondInv`,
  `Matrix.posDef_fictitiousSpacePrecondInv_of_surjective`,
  `Matrix.isSymm_fictitiousSpaceSymmMatrix`, `Matrix.posSemidef_fictitiousSpaceSymmMatrix`,
  `Matrix.sqrt_mul_fictitiousSpacePrecondInv_mul`,
  `Matrix.conj_sqrt_fictitiousSpacePrecondInv_mul`,
  `Matrix.charpoly_fictitiousSpacePrecondInv_mul_eq_symm`,
  `Matrix.spectrum_fictitiousSpacePrecondInv_mul_eq_symm`,
  `Matrix.fictitiousSpacePrecondInv_lower_bound`,
  `Matrix.fictitiousSpacePrecondInv_upper_bound`,
  `Matrix.fictitiousSpacePrecondInv_quadratic_sandwich`,
  `Matrix.posDef_fictitiousSpacePrecondInv`, `Matrix.posDef_fictitiousSpaceSymmMatrix`,
  `Matrix.eigenvalue_mem_Icc_fictitiousSpacePrecondInv_mul`,
  `Matrix.spectrum_nonempty_fictitiousSpacePrecondInv_mul`,
  `Matrix.le_sInf_spectrum_fictitiousSpacePrecondInv_mul`,
  `Matrix.sSup_spectrum_fictitiousSpacePrecondInv_mul_le`,
  `Matrix.sSup_div_sInf_spectrum_fictitiousSpacePrecondInv_mul_eq_spectralCond`,
  `Matrix.spectralCond_fictitiousSpaceSymmMatrix_le`,
  `Matrix.sSup_div_sInf_spectrum_fictitiousSpacePrecondInv_mul_le`.
- **Interaction multiplicity & witnesses (`Matrix`)**:
  `Matrix.interactionMultiplicity`, `Matrix.card_filter_le_interactionMultiplicity`,
  `Matrix.exists_card_filter_eq_interactionMultiplicity`,
  `Matrix.dotProduct_sum_mulVec_le_interactionMultiplicity`,
  `Matrix.PosDef.dotProduct_sum_mulVec_le_interactionMultiplicity`,
  `Matrix.one_le_interactionMultiplicity_of_partition_of_unity`,
  `Matrix.exists_fictitiousSpace_and_interactionMultiplicity_witness_fin_two`,
  `Matrix.exists_not_posDef_fictitiousSpacePrecondInv_of_not_surjective_fin_two`.

## References

* Niall Bootland, Victorita Dolean, Frédéric Nataf, Pierre-Henri Tournier, *A robust and
  adaptive GenEO-type domain decomposition preconditioner for $\mathbf{H}(\mathbf{curl})$
  problems in three-dimensional general topologies*, arXiv:2311.18783 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped InnerProductSpace MatrixOrder

/-! ### 1. Infinite-Dimensional Hilbert-Space Fictitious Space Lemma -/

namespace InnerProductSpace

section BilinHelpers

private lemma clm_bilin_cauchy_schwarz_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E →L[ℝ] E →L[ℝ] ℝ} (hsym : ∀ x y, c x y = c y x) (hpsd : ∀ x, 0 ≤ c x x)
    (x y : E) : (c x y) ^ 2 ≤ c x x * c y y := by
  have hquad : ∀ t : ℝ, 0 ≤ c x x + 2 * t * c x y + t ^ 2 * c y y := fun t ↦ by
    have h := hpsd (x + t • y)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym y x] at h
    linarith
  by_cases hy : c y y = 0
  · have hxy : c x y = 0 := by
      by_contra hne
      have h := hquad (-(c x x + 1) / (2 * c x y))
      rw [hy, mul_zero, add_zero] at h
      have hcancel : 2 * (-(c x x + 1) / (2 * c x y)) * c x y = -(c x x + 1) := by
        field_simp [hne]
      linarith
    rw [hxy, hy, mul_zero, zero_pow two_ne_zero]
  · have hypos : 0 < c y y := lt_of_le_of_ne (hpsd y) (Ne.symm hy)
    have hmul := mul_nonneg (hquad (-c x y / c y y)) hypos.le
    have hid : (c x x + 2 * (-c x y / c y y) * c x y + (-c x y / c y y) ^ 2 * c y y) * c y y =
        c x x * c y y - (c x y) ^ 2 := by field_simp [hypos.ne']; ring
    linarith

private lemma isCoercive_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E →L[ℝ] E →L[ℝ] ℝ} (hc : IsCoercive c) (x : E) : 0 ≤ c x x := by
  rcases hc with ⟨C, hC, h⟩
  exact le_trans (by positivity) (h x)

/-- Surjectivity of `R : HD →L[ℝ] H` follows automatically from any stable-decomposition
hypothesis. -/
theorem surjective_of_stable_decomposition {H HD : Type*}
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    [SeminormedAddCommGroup HD] [NormedSpace ℝ HD]
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : HD →L[ℝ] HD →L[ℝ] ℝ} {R : HD →L[ℝ] H} {c_T : ℝ}
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) :
    Function.Surjective R :=
  fun u ↦ let ⟨uD, hR, _⟩ := hstab u; ⟨uD, hR⟩

end BilinHelpers

section HilbertFictitiousSpace

variable {H HD : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup HD] [InnerProductSpace ℝ HD] [CompleteSpace HD]

/-- The **Hilbert-space fictitious space preconditioned operator**
`R ∘L Binv ∘L R.adjoint ∘L A : H →L[ℝ] H` associated with bounded operators `A : H →L[ℝ] H`,
`Binv : HD →L[ℝ] HD`, and transfer `R : HD →L[ℝ] H`. -/
noncomputable def fictitiousSpaceOp (A : H →L[ℝ] H) (Binv : HD →L[ℝ] HD) (R : HD →L[ℝ] H) :
    H →L[ℝ] H :=
  R.comp (Binv.comp (R.adjoint.comp A))

/-- Definitional expansion of `InnerProductSpace.fictitiousSpaceOp`. -/
theorem fictitiousSpaceOp_def (A : H →L[ℝ] H) (Binv : HD →L[ℝ] HD) (R : HD →L[ℝ] H) :
    fictitiousSpaceOp A Binv R = R.comp (Binv.comp (R.adjoint.comp A)) := by rfl

@[simp, grind =]
theorem fictitiousSpaceOp_apply (A : H →L[ℝ] H) (Binv : HD →L[ℝ] HD) (R : HD →L[ℝ] H) (u : H) :
    fictitiousSpaceOp A Binv R u = R (Binv (R.adjoint (A u))) := by rfl

@[simp, grind =]
theorem fictitiousSpaceOp_zero_left (Binv : HD →L[ℝ] HD) (R : HD →L[ℝ] H) :
    fictitiousSpaceOp (0 : H →L[ℝ] H) Binv R = 0 := by ext u; simp

@[simp, grind =]
theorem fictitiousSpaceOp_zero_mid (A : H →L[ℝ] H) (R : HD →L[ℝ] H) :
    fictitiousSpaceOp A (0 : HD →L[ℝ] HD) R = 0 := by ext u; simp

@[simp, grind =]
theorem fictitiousSpaceOp_zero_right (A : H →L[ℝ] H) (Binv : HD →L[ℝ] HD) :
    fictitiousSpaceOp A Binv (0 : HD →L[ℝ] H) = 0 := by ext u; simp

variable {a : H →L[ℝ] H →L[ℝ] ℝ} {b : HD →L[ℝ] HD →L[ℝ] ℝ}
  {A : H →L[ℝ] H} {B : HD ≃L[ℝ] HD} {R : HD →L[ℝ] H}

/-- Diagonal variational identity `a (T u) u = b (B⁻¹ (R* (A u))) (B⁻¹ (R* (A u)))` for symmetric
`a` and Riesz operators `A`, `B`. -/
theorem fictitiousSpaceOp_self (ha_symm : ∀ u v, a u v = a v u)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD) (u : H) :
    a (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) u =
      b (B.symm (R.adjoint (A u))) (B.symm (R.adjoint (A u))) := by
  set w : HD := B.symm (R.adjoint (A u))
  change a (R w) u = b w w
  rw [ha_symm, ← hA u (R w), ← R.adjoint_inner_left w (A u),
    ← B.apply_symm_apply (R.adjoint (A u))]
  exact hB w w

/-- `a`-self-adjointness `a (T u) v = a u (T v)` when both `a` and `b` are symmetric. -/
theorem fictitiousSpaceOp_symm (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD) (u v : H) :
    a (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) v =
      a u (fictitiousSpaceOp A B.symm.toContinuousLinearMap R v) := by
  set wu : HD := B.symm (R.adjoint (A u))
  set wv : HD := B.symm (R.adjoint (A v))
  have hL : a (R wu) v = b wv wu := by
    rw [ha_symm, ← hA v (R wu), ← R.adjoint_inner_left wu (A v),
      ← B.apply_symm_apply (R.adjoint (A v)), hB wv wu]
  have hR : a u (R wv) = b wu wv := by
    rw [← hA u (R wv), ← R.adjoint_inner_left wv (A u),
      ← B.apply_symm_apply (R.adjoint (A u)), hB wu wv]
  change a (R wu) v = a u (R wv)
  rw [hL, hR, hb_symm]

/-- Nonnegativity `0 ≤ a (T u) u` for symmetric `a` and positive-semidefinite `b`. -/
theorem fictitiousSpaceOp_nonneg (ha_symm : ∀ u v, a u v = a v u)
    (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD) (u : H) :
    0 ≤ a (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) u := by
  rw [fictitiousSpaceOp_self ha_symm hA hB]
  exact hb_psd _

/-- **Fictitious Space continuity upper bound**: if `a (R uD) (R uD) ≤ c_R * b uD uD` with
`0 ≤ c_R`, then `a (T u) u ≤ c_R * a u u` for all `u : H`. -/
theorem fictitiousSpaceOp_upper_bound (ha_symm : ∀ u v, a u v = a v u)
    (ha_psd : ∀ u, 0 ≤ a u u) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_R : ℝ} (hcR : 0 ≤ c_R) (hcont : ∀ uD : HD, a (R uD) (R uD) ≤ c_R * b uD uD) (u : H) :
    a (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) u ≤ c_R * a u u := by
  set T := fictitiousSpaceOp A B.symm.toContinuousLinearMap R
  have hT_nonneg : 0 ≤ a (T u) u := fictitiousSpaceOp_nonneg ha_symm hb_psd hA hB u
  by_cases h0 : a (T u) u = 0
  · rw [h0]; exact mul_nonneg hcR (ha_psd u)
  · have hpos : 0 < a (T u) u := lt_of_le_of_ne hT_nonneg (Ne.symm h0)
    have hself : a (T u) (T u) ≤ c_R * a (T u) u := by
      rw [fictitiousSpaceOp_self ha_symm hA hB]
      exact hcont (B.symm (R.adjoint (A u)))
    have hcs := clm_bilin_cauchy_schwarz_sq ha_symm ha_psd (T u) u
    nlinarith [mul_le_mul_of_nonneg_right hself (ha_psd u)]

/-- **Squared `a`-energy upper bound**: under the continuity bound `a (R uD) (R uD) ≤ c_R * b uD uD`
(`0 ≤ c_R`), `a (T u) (T u) ≤ c_R ^ 2 * a u u` for all `u : H`. -/
theorem fictitiousSpaceOp_energy_sq_le (ha_symm : ∀ u v, a u v = a v u)
    (ha_psd : ∀ u, 0 ≤ a u u) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_R : ℝ} (hcR : 0 ≤ c_R) (hcont : ∀ uD : HD, a (R uD) (R uD) ≤ c_R * b uD uD) (u : H) :
    a (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u)
      (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) ≤ c_R ^ 2 * a u u := by
  set T := fictitiousSpaceOp A B.symm.toContinuousLinearMap R
  have h1 : a (T u) (T u) ≤ c_R * a (T u) u := by
    rw [fictitiousSpaceOp_self ha_symm hA hB]
    exact hcont (B.symm (R.adjoint (A u)))
  have h2 := mul_le_mul_of_nonneg_left
    (fictitiousSpaceOp_upper_bound ha_symm ha_psd hb_psd hA hB hcR hcont u) hcR
  linarith [show c_R * (c_R * a u u) = c_R ^ 2 * a u u by ring]

/-- **Fictitious Space stable-decomposition lower bound**: if every `u : H` admits `uD : HD` with
`R uD = u` and `c_T * b uD uD ≤ a u u` (`0 ≤ c_T`), then `c_T * a u u ≤ a (T u) u`. -/
theorem fictitiousSpaceOp_lower_bound (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T : ℝ} (hcT : 0 ≤ c_T)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) (u : H) :
    c_T * a u u ≤ a (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) u := by
  obtain ⟨uD, hRuD, hbuD⟩ := hstab u
  set T := fictitiousSpaceOp A B.symm.toContinuousLinearMap R
  set w : HD := B.symm (R.adjoint (A u))
  have ha_u : 0 ≤ a u u := le_trans (mul_nonneg hcT (hb_psd uD)) hbuD
  have hT_nonneg : 0 ≤ a (T u) u := fictitiousSpaceOp_nonneg ha_symm hb_psd hA hB u
  by_cases h0 : a u u = 0
  · rw [h0, mul_zero]; exact hT_nonneg
  · have hpos : 0 < a u u := lt_of_le_of_ne ha_u (Ne.symm h0)
    have hpair : a u u = b w uD := by
      conv_lhs => arg 2; rw [← hRuD]
      rw [← hA u (R uD), ← R.adjoint_inner_left uD (A u),
        ← B.apply_symm_apply (R.adjoint (A u)), hB w uD]
    have hcs : (a u u) ^ 2 ≤ a (T u) u * b uD uD := by
      rw [hpair, fictitiousSpaceOp_self ha_symm hA hB]
      exact clm_bilin_cauchy_schwarz_sq hb_symm hb_psd w uD
    nlinarith [mul_le_mul_of_nonneg_left hcs hcT, mul_le_mul_of_nonneg_left hbuD hT_nonneg]

/-- **Squared `a`-energy lower bound**: under the stable-decomposition bound (`0 ≤ c_T`),
`c_T ^ 2 * a u u ≤ a (T u) (T u)` for all `u : H`. -/
theorem le_fictitiousSpaceOp_energy_sq (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T : ℝ} (hcT : 0 ≤ c_T)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) (u : H) :
    c_T ^ 2 * a u u ≤ a (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u)
      (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) := by
  have ha_psd : ∀ v : H, 0 ≤ a v v := fun v ↦
    let ⟨vD, _, hvD⟩ := hstab v; le_trans (mul_nonneg hcT (hb_psd vD)) hvD
  set T := fictitiousSpaceOp A B.symm.toContinuousLinearMap R
  by_cases h0 : a u u = 0
  · rw [h0, mul_zero]; exact ha_psd (T u)
  · have hpos : 0 < a u u := lt_of_le_of_ne (ha_psd u) (Ne.symm h0)
    have hlo := fictitiousSpaceOp_lower_bound ha_symm hb_symm hb_psd hA hB hcT hstab u
    have hsq : (c_T * a u u) ^ 2 ≤ (a (T u) u) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hcT (ha_psd u)) hlo 2
    have hcs := clm_bilin_cauchy_schwarz_sq ha_symm ha_psd (T u) u
    nlinarith

/-- **Griebel–Oswald Fictitious Space Lemma (two-sided Rayleigh sandwich)** on general real Hilbert
spaces: continuity (`c_R ≥ 0`) and stable decomposition (`c_T ≥ 0`) yield
`c_T * a u u ≤ a (T u) u ≤ c_R * a u u` for all `u : H`. -/
theorem fictitiousSpaceOp_spectral_sandwich (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T c_R : ℝ} (hcT : 0 ≤ c_T) (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : HD, a (R uD) (R uD) ≤ c_R * b uD uD)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) (u : H) :
    c_T * a u u ≤ a (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) u ∧
      a (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) u ≤ c_R * a u u := by
  have ha_psd : ∀ v : H, 0 ≤ a v v := fun v ↦
    let ⟨vD, _, hvD⟩ := hstab v; le_trans (mul_nonneg hcT (hb_psd vD)) hvD
  exact ⟨fictitiousSpaceOp_lower_bound ha_symm hb_symm hb_psd hA hB hcT hstab u,
    fictitiousSpaceOp_upper_bound ha_symm ha_psd hb_psd hA hB hcR hcont u⟩

/-- **Two-sided squared `a`-energy sandwich** on general real Hilbert spaces:
`c_T ^ 2 * a u u ≤ a (T u) (T u) ≤ c_R ^ 2 * a u u` for all `u : H`. -/
theorem fictitiousSpaceOp_energy_sq_sandwich (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T c_R : ℝ} (hcT : 0 ≤ c_T) (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : HD, a (R uD) (R uD) ≤ c_R * b uD uD)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) (u : H) :
    c_T ^ 2 * a u u ≤ a (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u)
        (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) ∧
      a (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u)
        (fictitiousSpaceOp A B.symm.toContinuousLinearMap R u) ≤ c_R ^ 2 * a u u := by
  have ha_psd : ∀ v : H, 0 ≤ a v v := fun v ↦
    let ⟨vD, _, hvD⟩ := hstab v; le_trans (mul_nonneg hcT (hb_psd vD)) hvD
  exact ⟨le_fictitiousSpaceOp_energy_sq ha_symm hb_symm hb_psd hA hB hcT hstab u,
    fictitiousSpaceOp_energy_sq_le ha_symm ha_psd hb_psd hA hB hcR hcont u⟩

/-- Every real eigenpair `(μ, u)` (`u ≠ 0`, `T u = μ • u`) of `fictitiousSpaceOp` satisfies
`μ ∈ Set.Icc c_T c_R` when `a` is coercive. -/
theorem fictitiousSpaceOp_eigenvalue_mem_Icc (ha : IsCoercive a)
    (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T c_R : ℝ} (hcT : 0 ≤ c_T) (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : HD, a (R uD) (R uD) ≤ c_R * b uD uD)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u)
    {μ : ℝ} {u : H} (hu : u ≠ 0)
    (heig : fictitiousSpaceOp A B.symm.toContinuousLinearMap R u = μ • u) :
    μ ∈ Set.Icc c_T c_R := by
  rcases ha with ⟨α, hα, hcoer⟩
  have hu_pos : 0 < a u u :=
    lt_of_lt_of_le (mul_pos (mul_pos hα (norm_pos_iff.mpr hu)) (norm_pos_iff.mpr hu)) (hcoer u)
  obtain ⟨hlo, hhi⟩ :=
    fictitiousSpaceOp_spectral_sandwich ha_symm hb_symm hb_psd hA hB hcT hcR hcont hstab u
  rw [heig, map_smul, smul_apply, smul_eq_mul] at hlo hhi
  exact ⟨le_of_mul_le_mul_right hlo hu_pos, le_of_mul_le_mul_right hhi hu_pos⟩

private lemma fictitiousSpaceOp_ker_and_range (ha : IsCoercive a)
    (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T : ℝ} (hcT : 0 < c_T)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) :
    LinearMap.ker (fictitiousSpaceOp A B.symm.toContinuousLinearMap R).toLinearMap = ⊥ ∧
      LinearMap.range (fictitiousSpaceOp A B.symm.toContinuousLinearMap R).toLinearMap = ⊤ := by
  let T : H →L[ℝ] H := fictitiousSpaceOp A B.symm.toContinuousLinearMap R
  let aT : H →L[ℝ] H →L[ℝ] ℝ := a.comp T
  have haT : IsCoercive aT := by
    rcases ha with ⟨α, hα, hcoer⟩
    refine ⟨c_T * α, mul_pos hcT hα, fun u ↦ ?_⟩
    have hlo := fictitiousSpaceOp_lower_bound ha_symm hb_symm hb_psd hA hB hcT.le hstab u
    calc c_T * α * ‖u‖ * ‖u‖ = c_T * (α * ‖u‖ * ‖u‖) := by ring
      _ ≤ c_T * a u u := mul_le_mul_of_nonneg_left (hcoer u) hcT.le
      _ ≤ aT u u := hlo
  let Ea : H ≃L[ℝ] H := ha.continuousLinearEquivOfBilin
  let EaT : H ≃L[ℝ] H := haT.continuousLinearEquivOfBilin
  have hEa_eq : ∀ w : H, Ea w = A w := fun w ↦
    ext_inner_right ℝ fun v ↦ by rw [ha.continuousLinearEquivOfBilin_apply, hA w v]
  have hT_eq : ∀ u : H, T u = (EaT.trans Ea.symm) u := fun u ↦ by
    have hEaT : EaT u = Ea (T u) :=
      ext_inner_right ℝ fun v ↦ by
        rw [haT.continuousLinearEquivOfBilin_apply, hEa_eq (T u), hA (T u) v]; rfl
    simp [ContinuousLinearEquiv.trans_apply, hEaT]
  exact ⟨LinearMap.ker_eq_bot.mpr fun u v huv ↦ (EaT.trans Ea.symm).injective
      (by rwa [← hT_eq u, ← hT_eq v]),
    LinearMap.range_eq_top.mpr fun v ↦ ⟨(EaT.trans Ea.symm).symm v,
      by change T _ = v; rw [hT_eq, ContinuousLinearEquiv.apply_symm_apply]⟩⟩

/-- **Topological linear isomorphism of the Fictitious Space operator** on an arbitrary real
Hilbert space `H` when `a` is coercive and `0 < c_T`: upgrades
`fictitiousSpaceOp A B.symm.toContinuousLinearMap R` to `H ≃L[ℝ] H` via Lax–Milgram. -/
noncomputable def fictitiousSpaceEquiv (ha : IsCoercive a)
    (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T : ℝ} (hcT : 0 < c_T)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) : H ≃L[ℝ] H := by
  exact ContinuousLinearEquiv.ofBijective (fictitiousSpaceOp A B.symm.toContinuousLinearMap R)
    (fictitiousSpaceOp_ker_and_range ha ha_symm hb_symm hb_psd hA hB hcT hstab).1
    (fictitiousSpaceOp_ker_and_range ha ha_symm hb_symm hb_psd hA hB hcT hstab).2

@[simp, grind =]
theorem fictitiousSpaceEquiv_apply (ha : IsCoercive a)
    (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T : ℝ} (hcT : 0 < c_T)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) (u : H) :
    fictitiousSpaceEquiv ha ha_symm hb_symm hb_psd hA hB hcT hstab u =
      fictitiousSpaceOp A B.symm.toContinuousLinearMap R u := by rfl

@[simp]
theorem toContinuousLinearMap_fictitiousSpaceEquiv (ha : IsCoercive a)
    (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T : ℝ} (hcT : 0 < c_T)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) :
    (fictitiousSpaceEquiv ha ha_symm hb_symm hb_psd hA hB hcT hstab).toContinuousLinearMap =
      fictitiousSpaceOp A B.symm.toContinuousLinearMap R := by
  ext u; exact fictitiousSpaceEquiv_apply ha ha_symm hb_symm hb_psd hA hB hcT hstab u

/-- **Inverse `a`-energy bound for `fictitiousSpaceEquiv`**: for `0 < c_T` and every `v : H`,
`a (T_equiv.symm v) (T_equiv.symm v) ≤ c_T⁻¹ ^ 2 * a v v`. -/
theorem fictitiousSpaceEquiv_symm_energy_le (ha : IsCoercive a)
    (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T : ℝ} (hcT : 0 < c_T)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) (v : H) :
    let Teq := fictitiousSpaceEquiv ha ha_symm hb_symm hb_psd hA hB hcT hstab
    a (Teq.symm v) (Teq.symm v) ≤ c_T⁻¹ ^ 2 * a v v := by
  intro Teq
  have hlo := le_fictitiousSpaceOp_energy_sq ha_symm hb_symm hb_psd hA hB hcT.le hstab (Teq.symm v)
  have hTeq : fictitiousSpaceOp A B.symm.toContinuousLinearMap R (Teq.symm v) = v :=
    Teq.apply_symm_apply v
  rw [hTeq] at hlo
  have hmul := mul_le_mul_of_nonneg_left hlo (sq_nonneg c_T⁻¹)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hcT.ne', one_pow, one_mul] at hmul

/-- **Two-sided inverse `a`-energy sandwich** when both `0 < c_T` and `0 < c_R`:
`c_R⁻¹ ^ 2 * a v v ≤ a (T_equiv.symm v) (T_equiv.symm v) ≤ c_T⁻¹ ^ 2 * a v v`. -/
theorem fictitiousSpaceEquiv_symm_energy_sandwich (ha : IsCoercive a)
    (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ uD vD, b uD vD = b vD uD) (hb_psd : ∀ uD, 0 ≤ b uD uD)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = a u v) (hB : ∀ uD vD, ⟪B uD, vD⟫_ℝ = b uD vD)
    {c_T c_R : ℝ} (hcT : 0 < c_T) (hcR : 0 < c_R)
    (hcont : ∀ uD : HD, a (R uD) (R uD) ≤ c_R * b uD uD)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) (v : H) :
    let Teq := fictitiousSpaceEquiv ha ha_symm hb_symm hb_psd hA hB hcT hstab
    c_R⁻¹ ^ 2 * a v v ≤ a (Teq.symm v) (Teq.symm v) ∧
      a (Teq.symm v) (Teq.symm v) ≤ c_T⁻¹ ^ 2 * a v v := by
  intro Teq
  refine ⟨?_, fictitiousSpaceEquiv_symm_energy_le ha ha_symm hb_symm hb_psd hA hB hcT hstab v⟩
  have hhi := fictitiousSpaceOp_energy_sq_le ha_symm (isCoercive_nonneg ha) hb_psd hA hB hcR.le
    hcont (Teq.symm v)
  have hTeq : fictitiousSpaceOp A B.symm.toContinuousLinearMap R (Teq.symm v) = v :=
    Teq.apply_symm_apply v
  rw [hTeq] at hhi
  have hmul := mul_le_mul_of_nonneg_left hhi (sq_nonneg c_R⁻¹)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hcR.ne', one_pow, one_mul] at hmul

/-- **Canonical Lax–Milgram specialization of the Fictitious Space Lemma** for coercive symmetric
bilinear forms `ha : IsCoercive a` and `hb : IsCoercive b`. -/
theorem fictitiousSpaceOp_laxMilgram_sandwich (ha : IsCoercive a) (hb : IsCoercive b)
    (ha_symm : ∀ u v, a u v = a v u) (hb_symm : ∀ uD vD, b uD vD = b vD uD)
    {c_T c_R : ℝ} (hcT : 0 ≤ c_T) (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : HD, a (R uD) (R uD) ≤ c_R * b uD uD)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) (u : H) :
    let T := fictitiousSpaceOp ha.continuousLinearEquivOfBilin.toContinuousLinearMap
      hb.continuousLinearEquivOfBilin.symm.toContinuousLinearMap R
    c_T * a u u ≤ a (T u) u ∧ a (T u) u ≤ c_R * a u u :=
  fictitiousSpaceOp_spectral_sandwich (A := ha.continuousLinearEquivOfBilin.toContinuousLinearMap)
    (B := hb.continuousLinearEquivOfBilin) ha_symm hb_symm (isCoercive_nonneg hb)
    (fun v w ↦ ha.continuousLinearEquivOfBilin_apply v w)
    (fun uD vD ↦ hb.continuousLinearEquivOfBilin_apply uD vD) hcT hcR hcont hstab u

/-- **Canonical Lax–Milgram topological isomorphism** `H ≃L[ℝ] H` for coercive symmetric bilinear
forms `ha : IsCoercive a`, `hb : IsCoercive b`, and `0 < c_T`. -/
noncomputable def fictitiousSpaceLaxMilgramEquiv (ha : IsCoercive a) (hb : IsCoercive b)
    (ha_symm : ∀ u v, a u v = a v u) (hb_symm : ∀ uD vD, b uD vD = b vD uD)
    {c_T : ℝ} (hcT : 0 < c_T)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) : H ≃L[ℝ] H := by
  exact fictitiousSpaceEquiv (A := ha.continuousLinearEquivOfBilin.toContinuousLinearMap)
    (B := hb.continuousLinearEquivOfBilin) ha ha_symm hb_symm (isCoercive_nonneg hb)
    (fun v w ↦ ha.continuousLinearEquivOfBilin_apply v w)
    (fun uD vD ↦ hb.continuousLinearEquivOfBilin_apply uD vD) hcT hstab

/-- **Inverse `a`-energy bound for `fictitiousSpaceLaxMilgramEquiv`**. -/
theorem fictitiousSpaceLaxMilgramEquiv_symm_energy_le (ha : IsCoercive a) (hb : IsCoercive b)
    (ha_symm : ∀ u v, a u v = a v u) (hb_symm : ∀ uD vD, b uD vD = b vD uD)
    {c_T : ℝ} (hcT : 0 < c_T)
    (hstab : ∀ u : H, ∃ uD : HD, R uD = u ∧ c_T * b uD uD ≤ a u u) (v : H) :
    let Teq := fictitiousSpaceLaxMilgramEquiv (R := R) ha hb ha_symm hb_symm hcT hstab
    a (Teq.symm v) (Teq.symm v) ≤ c_T⁻¹ ^ 2 * a v v :=
  fictitiousSpaceEquiv_symm_energy_le (A := ha.continuousLinearEquivOfBilin.toContinuousLinearMap)
    (B := hb.continuousLinearEquivOfBilin) ha ha_symm hb_symm (isCoercive_nonneg hb)
    (fun u w ↦ ha.continuousLinearEquivOfBilin_apply u w)
    (fun uD vD ↦ hb.continuousLinearEquivOfBilin_apply uD vD) hcT hstab v

end HilbertFictitiousSpace

end InnerProductSpace

/-! ### 2. Finite-Dimensional SPD Matrix Fictitious Space Conditioning -/

namespace Matrix

section MatrixFictitiousSpacePrecond

private lemma dotProduct_mulVec_transpose {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : q → ℝ) (y : p → ℝ) : (M *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← transpose_transpose M, vecMul_transpose,
    transpose_transpose, dotProduct_comm]

/-- The **matrix fictitious space preconditioner inverse** `R * B⁻¹ * Rᵀ : Matrix n n K`. -/
noncomputable def fictitiousSpacePrecondInv {n m K : Type*} [Fintype m] [DecidableEq m]
    [CommRing K] (R : Matrix n m K) (B : Matrix m m K) : Matrix n n K :=
  R * B⁻¹ * Rᵀ

/-- Definitional expansion of `Matrix.fictitiousSpacePrecondInv`. -/
theorem fictitiousSpacePrecondInv_def {n m K : Type*} [Fintype m] [DecidableEq m]
    [CommRing K] (R : Matrix n m K) (B : Matrix m m K) :
    fictitiousSpacePrecondInv R B = R * B⁻¹ * Rᵀ := by rfl

@[simp, grind =]
theorem fictitiousSpacePrecondInv_zero_left {n m K : Type*} [Fintype m] [DecidableEq m]
    [CommRing K] (B : Matrix m m K) :
    fictitiousSpacePrecondInv (0 : Matrix n m K) B = 0 := by
  simp [fictitiousSpacePrecondInv_def]

@[simp, grind =]
theorem fictitiousSpacePrecondInv_one_right {n m K : Type*} [Fintype m] [DecidableEq m]
    [CommRing K] (R : Matrix n m K) :
    fictitiousSpacePrecondInv R (1 : Matrix m m K) = R * Rᵀ := by
  simp [fictitiousSpacePrecondInv_def]

/-- Symmetry of `Matrix.fictitiousSpacePrecondInv R B` when `B` is symmetric. -/
theorem isSymm_fictitiousSpacePrecondInv {n m K : Type*} [Fintype m] [DecidableEq m]
    [CommRing K] (R : Matrix n m K) {B : Matrix m m K} (hB : B.IsSymm) :
    (fictitiousSpacePrecondInv R B).IsSymm := by
  rw [IsSymm, fictitiousSpacePrecondInv_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, hB.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `Matrix.fictitiousSpacePrecondInv R B` for positive-definite `B`.
-/
theorem posSemidef_fictitiousSpacePrecondInv {n m : Type*} [Finite n] [Fintype m] [DecidableEq m]
    (R : Matrix n m ℝ) {B : Matrix m m ℝ} (hB : B.PosDef) :
    (fictitiousSpacePrecondInv R B).PosSemidef := by
  have := Fintype.ofFinite n
  rw [fictitiousSpacePrecondInv_def, show R * B⁻¹ * Rᵀ = R * B⁻¹ * Rᴴ by
    rw [conjTranspose_eq_transpose_of_trivial]]
  exact hB.inv.posSemidef.mul_mul_conjTranspose_same R

/-- Positive definiteness of `Matrix.fictitiousSpacePrecondInv R B` whenever `B.PosDef` and
`R.mulVec` is surjective. -/
theorem posDef_fictitiousSpacePrecondInv_of_surjective {n m : Type*} [Finite n] [Fintype m]
    [DecidableEq m] {R : Matrix n m ℝ} {B : Matrix m m ℝ} (hB : B.PosDef)
    (hsurj : Function.Surjective R.mulVec) :
    (fictitiousSpacePrecondInv R B).PosDef := by
  have := Fintype.ofFinite n
  have hinj : Function.Injective Rᵀ.mulVec := fun x y hxy ↦ by
    obtain ⟨uD, huD⟩ := hsurj (x - y)
    have hdot : (x - y) ⬝ᵥ (x - y) = 0 := by
      calc (x - y) ⬝ᵥ (x - y) = (R *ᵥ uD) ⬝ᵥ (x - y) := by rw [huD]
        _ = uD ⬝ᵥ (Rᵀ *ᵥ (x - y)) := dotProduct_mulVec_transpose R uD (x - y)
        _ = 0 := by rw [mulVec_sub, hxy, sub_self, dotProduct_zero]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)
  rw [fictitiousSpacePrecondInv_def, show R * B⁻¹ * Rᵀ = (Rᵀ)ᴴ * B⁻¹ * Rᵀ by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]]
  exact hB.inv.conjTranspose_mul_mul_same hinj

end MatrixFictitiousSpacePrecond

section MatrixFictitiousSpaceSpectral

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

private lemma euclidean_fictitiousSpaceOp_apply {R : Matrix n m ℝ} {B : Matrix m m ℝ}
    {A : Matrix n n ℝ} (hB : B.PosDef) (u : n → ℝ) :
    let _ := Classical.decEq n
    let Aclm := toEuclideanCLM (𝕜 := ℝ) A
    let Bclm := B.toEuclideanCLE hB.det_pos.ne'
    let Rclm := R.toEuclideanLin.toContinuousLinearMap
    (InnerProductSpace.fictitiousSpaceOp Aclm Bclm.symm.toContinuousLinearMap Rclm
        (WithLp.toLp 2 u)).ofLp =
      (fictitiousSpacePrecondInv R B * A) *ᵥ u := by
  classical
  let Aclm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := toEuclideanCLM (𝕜 := ℝ) A
  let Bclm : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m := B.toEuclideanCLE hB.det_pos.ne'
  let Rclm : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ n := R.toEuclideanLin.toContinuousLinearMap
  have hRadj : ∀ y : EuclideanSpace ℝ n, (Rclm.adjoint y).ofLp = Rᵀ *ᵥ y.ofLp := fun y ↦ by
    have hadj : Rclm.adjoint = (Rᵀ.toEuclideanLin).toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun z ↦ ext_inner_left ℝ fun w ↦ ?_
      rw [Rclm.adjoint_inner_right]
      change ⟪R.toEuclideanLin w, z⟫_ℝ = ⟪w, Rᵀ.toEuclideanLin z⟫_ℝ
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
        conjTranspose_eq_transpose_of_trivial]
    exact congrArg WithLp.ofLp (DFunLike.congr_fun hadj y)
  change (R.toEuclideanLin (Bclm.symm (Rclm.adjoint (Aclm (WithLp.toLp 2 u))))).ofLp = _
  rw [toEuclideanCLE_symm_apply]
  change R *ᵥ (B⁻¹ *ᵥ (Rclm.adjoint (Aclm (WithLp.toLp 2 u))).ofLp) = _
  rw [hRadj]
  change R *ᵥ (B⁻¹ *ᵥ (Rᵀ *ᵥ (A *ᵥ u))) = _
  simp only [fictitiousSpacePrecondInv_def, mulVec_mulVec, Matrix.mul_assoc]

/-- **Matrix Fictitious Space lower quadratic bound**: under `A.PosDef`, `B.PosDef`, and stable
decomposition (`c_T ≥ 0`), `c_T * (u ⬝ᵥ (A *ᵥ u)) ≤ u ⬝ᵥ ((A * (R * B⁻¹ * Rᵀ * A)) *ᵥ u)`. -/
theorem fictitiousSpacePrecondInv_lower_bound {R : Matrix n m ℝ}
    {B : Matrix m m ℝ} {A : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c_T : ℝ} (hcT : 0 ≤ c_T)
    (hstab : ∀ u : n → ℝ, ∃ uD : m → ℝ, R *ᵥ uD = u ∧ c_T * (uD ⬝ᵥ (B *ᵥ uD)) ≤ u ⬝ᵥ (A *ᵥ u))
    (u : n → ℝ) :
    c_T * (u ⬝ᵥ (A *ᵥ u)) ≤ u ⬝ᵥ ((A * (fictitiousSpacePrecondInv R B * A)) *ᵥ u) := by
  classical
  let H := EuclideanSpace ℝ n
  let HD := EuclideanSpace ℝ m
  let Aclm : H →L[ℝ] H := toEuclideanCLM (𝕜 := ℝ) A
  let Bclm : HD ≃L[ℝ] HD := B.toEuclideanCLE hB.det_pos.ne'
  let Rclm : HD →L[ℝ] H := R.toEuclideanLin.toContinuousLinearMap
  let a : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ (E := H)).toContinuousLinearMap.comp Aclm
  let b : HD →L[ℝ] HD →L[ℝ] ℝ :=
    (innerSL ℝ (E := HD)).toContinuousLinearMap.comp Bclm.toContinuousLinearMap
  have ha_eq : ∀ x y : H, a x y = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := fun x y ↦ by
    change ⟪Aclm x, y⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)
    rw [toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hA.isHermitian.isSymm.dotProduct_mulVec_comm
  have hb_eq : ∀ x y : HD, b x y = x.ofLp ⬝ᵥ (B *ᵥ y.ofLp) := fun x y ↦ by
    change ⟪Bclm x, y⟫_ℝ = x.ofLp ⬝ᵥ (B *ᵥ y.ofLp)
    rw [toEuclideanCLE_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hB.isHermitian.isSymm.dotProduct_mulVec_comm
  have hlo := InnerProductSpace.fictitiousSpaceOp_lower_bound (A := Aclm) (B := Bclm) (R := Rclm)
    (fun x y ↦ by rw [ha_eq, ha_eq, hA.isHermitian.isSymm.dotProduct_mulVec_comm])
    (fun x y ↦ by rw [hb_eq, hb_eq, hB.isHermitian.isSymm.dotProduct_mulVec_comm])
    (fun x ↦ by
      rw [hb_eq]; simpa only [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hcT
    (fun x ↦ let ⟨uD, hR, hbnd⟩ := hstab x.ofLp
      ⟨WithLp.toLp 2 uD, WithLp.ofLp_injective 2 hR, by rw [ha_eq, hb_eq]; exact hbnd⟩)
    (WithLp.toLp 2 u)
  have hTop : (InnerProductSpace.fictitiousSpaceOp Aclm Bclm.symm.toContinuousLinearMap Rclm
      (WithLp.toLp 2 u)).ofLp = (fictitiousSpacePrecondInv R B * A) *ᵥ u :=
    euclidean_fictitiousSpaceOp_apply hB u
  rw [ha_eq, ha_eq, hTop, WithLp.ofLp_toLp,
    dotProduct_comm ((fictitiousSpacePrecondInv R B * A) *ᵥ u) (A *ᵥ u),
    dotProduct_mulVec_transpose A u, hA.isHermitian.isSymm.eq, mulVec_mulVec] at hlo
  exact hlo

/-- **Matrix Fictitious Space upper quadratic bound**: under `A.PosDef`, `B.PosDef`, and continuity
(`c_R ≥ 0`), `u ⬝ᵥ ((A * (R * B⁻¹ * Rᵀ * A)) *ᵥ u) ≤ c_R * (u ⬝ᵥ (A *ᵥ u))`. -/
theorem fictitiousSpacePrecondInv_upper_bound {R : Matrix n m ℝ}
    {B : Matrix m m ℝ} {A : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c_R : ℝ} (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : m → ℝ, (R *ᵥ uD) ⬝ᵥ (A *ᵥ (R *ᵥ uD)) ≤ c_R * (uD ⬝ᵥ (B *ᵥ uD)))
    (u : n → ℝ) :
    u ⬝ᵥ ((A * (fictitiousSpacePrecondInv R B * A)) *ᵥ u) ≤ c_R * (u ⬝ᵥ (A *ᵥ u)) := by
  classical
  let H := EuclideanSpace ℝ n
  let HD := EuclideanSpace ℝ m
  let Aclm : H →L[ℝ] H := toEuclideanCLM (𝕜 := ℝ) A
  let Bclm : HD ≃L[ℝ] HD := B.toEuclideanCLE hB.det_pos.ne'
  let Rclm : HD →L[ℝ] H := R.toEuclideanLin.toContinuousLinearMap
  let a : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ (E := H)).toContinuousLinearMap.comp Aclm
  let b : HD →L[ℝ] HD →L[ℝ] ℝ :=
    (innerSL ℝ (E := HD)).toContinuousLinearMap.comp Bclm.toContinuousLinearMap
  have ha_eq : ∀ x y : H, a x y = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := fun x y ↦ by
    change ⟪Aclm x, y⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)
    rw [toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hA.isHermitian.isSymm.dotProduct_mulVec_comm
  have hb_eq : ∀ x y : HD, b x y = x.ofLp ⬝ᵥ (B *ᵥ y.ofLp) := fun x y ↦ by
    change ⟪Bclm x, y⟫_ℝ = x.ofLp ⬝ᵥ (B *ᵥ y.ofLp)
    rw [toEuclideanCLE_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hB.isHermitian.isSymm.dotProduct_mulVec_comm
  have hR_ofLp : ∀ w : HD, (Rclm w).ofLp = R *ᵥ w.ofLp := fun _ ↦ rfl
  have hhi := InnerProductSpace.fictitiousSpaceOp_upper_bound
    (fun x y ↦ by rw [ha_eq, ha_eq, hA.isHermitian.isSymm.dotProduct_mulVec_comm])
    (fun x ↦ by
      rw [ha_eq]; simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg _)
    (fun x ↦ by
      rw [hb_eq]; simpa only [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hcR
    (fun uD ↦ by rw [ha_eq, hb_eq, hR_ofLp]; exact hcont uD.ofLp)
    (WithLp.toLp 2 u)
  have hTop : (InnerProductSpace.fictitiousSpaceOp Aclm Bclm.symm.toContinuousLinearMap Rclm
      (WithLp.toLp 2 u)).ofLp = (fictitiousSpacePrecondInv R B * A) *ᵥ u :=
    euclidean_fictitiousSpaceOp_apply hB u
  rw [ha_eq, ha_eq, hTop, WithLp.ofLp_toLp,
    dotProduct_comm ((fictitiousSpacePrecondInv R B * A) *ᵥ u) (A *ᵥ u),
    dotProduct_mulVec_transpose A u, hA.isHermitian.isSymm.eq, mulVec_mulVec] at hhi
  exact hhi

/-- **Matrix Fictitious Space two-sided quadratic sandwich**: for `A.PosDef`, `B.PosDef`,
continuity bound `c_R ≥ 0`, and stable-decomposition bound `c_T ≥ 0`, every `u : n → ℝ` satisfies
`c_T * (u ⬝ᵥ (A *ᵥ u)) ≤ u ⬝ᵥ ((A * (fictitiousSpacePrecondInv R B * A)) *ᵥ u) ≤
c_R * (u ⬝ᵥ (A *ᵥ u))`. -/
theorem fictitiousSpacePrecondInv_quadratic_sandwich {R : Matrix n m ℝ}
    {B : Matrix m m ℝ} {A : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c_T c_R : ℝ} (hcT : 0 ≤ c_T) (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : m → ℝ, (R *ᵥ uD) ⬝ᵥ (A *ᵥ (R *ᵥ uD)) ≤ c_R * (uD ⬝ᵥ (B *ᵥ uD)))
    (hstab : ∀ u : n → ℝ, ∃ uD : m → ℝ, R *ᵥ uD = u ∧ c_T * (uD ⬝ᵥ (B *ᵥ uD)) ≤ u ⬝ᵥ (A *ᵥ u))
    (u : n → ℝ) :
    c_T * (u ⬝ᵥ (A *ᵥ u)) ≤ u ⬝ᵥ ((A * (fictitiousSpacePrecondInv R B * A)) *ᵥ u) ∧
      u ⬝ᵥ ((A * (fictitiousSpacePrecondInv R B * A)) *ᵥ u) ≤ c_R * (u ⬝ᵥ (A *ᵥ u)) :=
  ⟨fictitiousSpacePrecondInv_lower_bound hA hB hcT hstab u,
    fictitiousSpacePrecondInv_upper_bound hA hB hcR hcont u⟩

/-- Positive definiteness of `fictitiousSpacePrecondInv R B` under `B.PosDef` and stable
decomposition. -/
theorem posDef_fictitiousSpacePrecondInv {R : Matrix n m ℝ} {B : Matrix m m ℝ}
    {A : Matrix n n ℝ} (hB : B.PosDef) {c_T : ℝ}
    (hstab : ∀ u : n → ℝ, ∃ uD : m → ℝ, R *ᵥ uD = u ∧ c_T * (uD ⬝ᵥ (B *ᵥ uD)) ≤ u ⬝ᵥ (A *ᵥ u)) :
    (fictitiousSpacePrecondInv R B).PosDef :=
  posDef_fictitiousSpacePrecondInv_of_surjective hB fun u ↦ let ⟨uD, hR, _⟩ := hstab u; ⟨uD, hR⟩

/-- Every real eigenpair `(μ, u)` (`u ≠ 0`) of `fictitiousSpacePrecondInv R B * A` lies in
`[c_T, c_R]` under the continuity and stable-decomposition bounds. -/
theorem eigenvalue_mem_Icc_fictitiousSpacePrecondInv_mul {R : Matrix n m ℝ}
    {B : Matrix m m ℝ} {A : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c_T c_R : ℝ} (hcT : 0 ≤ c_T) (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : m → ℝ, (R *ᵥ uD) ⬝ᵥ (A *ᵥ (R *ᵥ uD)) ≤ c_R * (uD ⬝ᵥ (B *ᵥ uD)))
    (hstab : ∀ u : n → ℝ, ∃ uD : m → ℝ, R *ᵥ uD = u ∧ c_T * (uD ⬝ᵥ (B *ᵥ uD)) ≤ u ⬝ᵥ (A *ᵥ u))
    {μ : ℝ} {u : n → ℝ} (hu : u ≠ 0)
    (heig : (fictitiousSpacePrecondInv R B * A) *ᵥ u = μ • u) :
    μ ∈ Set.Icc c_T c_R := by
  have hpos : 0 < u ⬝ᵥ (A *ᵥ u) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hu
  obtain ⟨hlo, hhi⟩ := fictitiousSpacePrecondInv_quadratic_sandwich hA hB hcT hcR hcont hstab u
  rw [← mulVec_mulVec, heig, mulVec_smul, dotProduct_smul, smul_eq_mul] at hlo hhi
  exact ⟨le_of_mul_le_mul_right hlo hpos, le_of_mul_le_mul_right hhi hpos⟩

section DecidableN

variable [DecidableEq n]

/-- The **symmetrized fictitious space matrix**
`S_FS = A^{1/2} * (R * B⁻¹ * Rᵀ) * A^{1/2}` (using `CFC.sqrt A`), symmetric and similar to
`R * B⁻¹ * Rᵀ * A` when `A` is positive definite. -/
noncomputable def fictitiousSpaceSymmMatrix (R : Matrix n m ℝ) (B : Matrix m m ℝ)
    (A : Matrix n n ℝ) : Matrix n n ℝ :=
  CFC.sqrt A * fictitiousSpacePrecondInv R B * CFC.sqrt A

/-- Definitional expansion of `Matrix.fictitiousSpaceSymmMatrix`. -/
theorem fictitiousSpaceSymmMatrix_def (R : Matrix n m ℝ) (B : Matrix m m ℝ) (A : Matrix n n ℝ) :
    fictitiousSpaceSymmMatrix R B A =
      CFC.sqrt A * fictitiousSpacePrecondInv R B * CFC.sqrt A := by rfl

@[simp, grind =]
theorem fictitiousSpaceSymmMatrix_zero_left (B : Matrix m m ℝ) (A : Matrix n n ℝ) :
    fictitiousSpaceSymmMatrix (0 : Matrix n m ℝ) B A = 0 := by
  simp [fictitiousSpaceSymmMatrix_def]

/-- Symmetry of `Matrix.fictitiousSpaceSymmMatrix R B A` when `B` is symmetric. -/
theorem isSymm_fictitiousSpaceSymmMatrix (R : Matrix n m ℝ) {B : Matrix m m ℝ}
    (hB : B.IsSymm) (A : Matrix n n ℝ) :
    (fictitiousSpaceSymmMatrix R B A).IsSymm := by
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [IsSymm, fictitiousSpaceSymmMatrix_def, transpose_mul, transpose_mul, htr,
    (isSymm_fictitiousSpacePrecondInv R hB).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `Matrix.fictitiousSpaceSymmMatrix R B A` for `B.PosDef`. -/
theorem posSemidef_fictitiousSpaceSymmMatrix (R : Matrix n m ℝ) {B : Matrix m m ℝ}
    (hB : B.PosDef) (A : Matrix n n ℝ) :
    (fictitiousSpaceSymmMatrix R B A).PosSemidef := by
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [fictitiousSpaceSymmMatrix_def,
    show CFC.sqrt A * fictitiousSpacePrecondInv R B * CFC.sqrt A =
      CFC.sqrt A * fictitiousSpacePrecondInv R B * (CFC.sqrt A)ᴴ by
        rw [conjTranspose_eq_transpose_of_trivial, htr]]
  exact (posSemidef_fictitiousSpacePrecondInv R hB).mul_mul_conjTranspose_same (CFC.sqrt A)

/-- Intertwining identity `A^{1/2} * (R * B⁻¹ * Rᵀ * A) = S_FS * A^{1/2}` for `A.PosSemidef`. -/
theorem sqrt_mul_fictitiousSpacePrecondInv_mul (R : Matrix n m ℝ) (B : Matrix m m ℝ)
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    CFC.sqrt A * (fictitiousSpacePrecondInv R B * A) =
      fictitiousSpaceSymmMatrix R B A * CFC.sqrt A := by
  rw [fictitiousSpaceSymmMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- Explicit similarity `A^{1/2} * (R * B⁻¹ * Rᵀ * A) * A^{-1/2} = S_FS` for `A.PosDef`. -/
theorem conj_sqrt_fictitiousSpacePrecondInv_mul (R : Matrix n m ℝ) (B : Matrix m m ℝ)
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    CFC.sqrt A * (fictitiousSpacePrecondInv R B * A) * (CFC.sqrt A)⁻¹ =
      fictitiousSpaceSymmMatrix R B A := by
  have hdet := (isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  rw [sqrt_mul_fictitiousSpacePrecondInv_mul R B hA.posSemidef, Matrix.mul_assoc,
    mul_nonsing_inv (CFC.sqrt A) hdet, Matrix.mul_one]

/-- Characteristic polynomial equality `(R * B⁻¹ * Rᵀ * A).charpoly = S_FS.charpoly` for
`A.PosSemidef`. -/
theorem charpoly_fictitiousSpacePrecondInv_mul_eq_symm (R : Matrix n m ℝ) (B : Matrix m m ℝ)
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (fictitiousSpacePrecondInv R B * A).charpoly =
      (fictitiousSpaceSymmMatrix R B A).charpoly := by
  rw [fictitiousSpaceSymmMatrix_def,
    show fictitiousSpacePrecondInv R B * A =
      (fictitiousSpacePrecondInv R B * CFC.sqrt A) * CFC.sqrt A by
        rw [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.nonneg],
    charpoly_mul_comm, Matrix.mul_assoc]

/-- Real spectrum equality `spectrum ℝ (R * B⁻¹ * Rᵀ * A) = spectrum ℝ S_FS` for `A.PosDef`. -/
theorem spectrum_fictitiousSpacePrecondInv_mul_eq_symm (R : Matrix n m ℝ) (B : Matrix m m ℝ)
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    spectrum ℝ (fictitiousSpacePrecondInv R B * A) =
      spectrum ℝ (fictitiousSpaceSymmMatrix R B A) := by
  have hdet := (isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  let S := CFC.sqrt A
  let e : Matrix n n ℝ ≃ₐ[ℝ] Matrix n n ℝ :=
    { toFun := fun X ↦ S * X * S⁻¹, invFun := fun X ↦ S⁻¹ * X * S
      left_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]; rw [nonsing_inv_mul S hdet, Matrix.mul_one]
        rw [← Matrix.mul_assoc, nonsing_inv_mul S hdet, Matrix.one_mul]
      right_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]; rw [mul_nonsing_inv S hdet, Matrix.mul_one]
        rw [← Matrix.mul_assoc, mul_nonsing_inv S hdet, Matrix.one_mul]
      map_mul' := fun X Y ↦ by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc S⁻¹ S, nonsing_inv_mul S hdet, Matrix.one_mul]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul] }
  simpa only [e, S, AlgEquiv.coe_mk, Equiv.coe_fn_mk,
    conj_sqrt_fictitiousSpacePrecondInv_mul R B hA]
    using (AlgEquiv.spectrum_eq e (fictitiousSpacePrecondInv R B * A)).symm

private lemma dotProduct_fictitiousSpaceSymmMatrix_eq {R : Matrix n m ℝ} {B : Matrix m m ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (y : n → ℝ) :
    let u := (CFC.sqrt A)⁻¹ *ᵥ y
    y ⬝ᵥ (fictitiousSpaceSymmMatrix R B A *ᵥ y) =
        u ⬝ᵥ ((A * (fictitiousSpacePrecondInv R B * A)) *ᵥ u) ∧
      y ⬝ᵥ y = u ⬝ᵥ (A *ᵥ u) := by
  have hdet := (isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  intro u
  have hy : CFC.sqrt A *ᵥ u = y := by
    rw [mulVec_mulVec, mul_nonsing_inv (CFC.sqrt A) hdet, one_mulVec]
  rw [← hy]
  refine ⟨?_, by rw [dotProduct_mulVec_transpose, htr, mulVec_mulVec, hsq]⟩
  rw [dotProduct_mulVec_transpose, htr, mulVec_mulVec, mulVec_mulVec, fictitiousSpaceSymmMatrix_def]
  congr 2
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A), hsq]

/-- Positive definiteness of `fictitiousSpaceSymmMatrix R B A` under `A.PosDef`, `B.PosDef`, and
stable decomposition. -/
theorem posDef_fictitiousSpaceSymmMatrix {R : Matrix n m ℝ} {B : Matrix m m ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) {c_T : ℝ}
    (hstab : ∀ u : n → ℝ, ∃ uD : m → ℝ, R *ᵥ uD = u ∧ c_T * (uD ⬝ᵥ (B *ᵥ uD)) ≤ u ⬝ᵥ (A *ᵥ u)) :
    (fictitiousSpaceSymmMatrix R B A).PosDef := by
  have hP := posDef_fictitiousSpacePrecondInv hB hstab
  have hunit := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [fictitiousSpaceSymmMatrix_def,
    show CFC.sqrt A * fictitiousSpacePrecondInv R B * CFC.sqrt A =
      (CFC.sqrt A)ᴴ * fictitiousSpacePrecondInv R B * CFC.sqrt A by
        rw [conjTranspose_eq_transpose_of_trivial, htr]]
  exact hP.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hunit)

section NonemptySpectral

variable [Nonempty n]

private lemma isSymm_sInf_sSup_spectrum_eq {S : Matrix n n ℝ} (hS : S.IsSymm) :
    (spectrum ℝ S).Nonempty ∧
      sInf (spectrum ℝ S) = hS.minEigenvalue ∧
      sSup (spectrum ℝ S) = hS.maxEigenvalue := by
  let hH := isHermitian_iff_isSymm.mpr hS
  have hspec : spectrum ℝ S = Set.range hH.eigenvalues := hH.spectrum_real_eq_range_eigenvalues
  have hfin : (spectrum ℝ S).Finite := hspec ▸ Set.finite_range _
  have hne : (spectrum ℝ S).Nonempty := hspec ▸ Set.range_nonempty _
  have hmem_of_eig : ∀ {μ : ℝ} {v : n → ℝ}, v ≠ 0 → S *ᵥ v = μ • v → μ ∈ spectrum ℝ S := by
    intro μ v hv heig
    rw [spectrum.mem_iff]
    intro hunit
    have hinj := mulVec_injective_iff_isUnit.mpr hunit
    apply hv (hinj ?_)
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, heig, sub_self,
      mulVec_zero]
  have hbounds : ∀ μ ∈ spectrum ℝ S, μ ∈ Set.Icc hS.minEigenvalue hS.maxEigenvalue := by
    rw [hspec]; rintro _ ⟨i, rfl⟩
    exact hS.eigenvalue_mem_Icc_of_mulVec_eq_smul
      ((WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero i))
      (hH.mulVec_eigenvectorBasis i)
  obtain ⟨vmin, hvmin1, hvmin_eig⟩ := hS.exists_unit_eigenvector_minEigenvalue
  obtain ⟨vmax, hvmax1, hvmax_eig⟩ := hS.exists_unit_eigenvector_maxEigenvalue
  have hvmin_ne : vmin ≠ 0 := fun h0 ↦ by simp [h0] at hvmin1
  have hvmax_ne : vmax ≠ 0 := fun h0 ↦ by simp [h0] at hvmax1
  refine ⟨hne, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact csInf_le hfin.bddBelow (hmem_of_eig hvmin_ne hvmin_eig)
  · exact le_csInf hne fun μ hμ ↦ (hbounds μ hμ).1
  · exact csSup_le hne fun μ hμ ↦ (hbounds μ hμ).2
  · exact le_csSup hfin.bddAbove (hmem_of_eig hvmax_ne hvmax_eig)

/-- Nonemptiness of `spectrum ℝ (fictitiousSpacePrecondInv R B * A)` on a nonempty index type for
`A.PosDef` and `B.IsSymm`. -/
theorem spectrum_nonempty_fictitiousSpacePrecondInv_mul (R : Matrix n m ℝ) {B : Matrix m m ℝ}
    (hB : B.IsSymm) {A : Matrix n n ℝ} (hA : A.PosDef) :
    (spectrum ℝ (fictitiousSpacePrecondInv R B * A)).Nonempty := by
  rw [spectrum_fictitiousSpacePrecondInv_mul_eq_symm R B hA]
  exact (isSymm_sInf_sSup_spectrum_eq (isSymm_fictitiousSpaceSymmMatrix R hB A)).1

/-- Lower spectral bound `c_T ≤ sInf (spectrum ℝ (fictitiousSpacePrecondInv R B * A))` on a
nonempty index type. -/
theorem le_sInf_spectrum_fictitiousSpacePrecondInv_mul {R : Matrix n m ℝ} {B : Matrix m m ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) {c_T : ℝ} (hcT : 0 ≤ c_T)
    (hstab : ∀ u : n → ℝ, ∃ uD : m → ℝ, R *ᵥ uD = u ∧ c_T * (uD ⬝ᵥ (B *ᵥ uD)) ≤ u ⬝ᵥ (A *ᵥ u)) :
    c_T ≤ sInf (spectrum ℝ (fictitiousSpacePrecondInv R B * A)) := by
  have hS := isSymm_fictitiousSpaceSymmMatrix R hB.isHermitian.isSymm A
  rw [spectrum_fictitiousSpacePrecondInv_mul_eq_symm R B hA, (isSymm_sInf_sSup_spectrum_eq hS).2.1]
  refine hS.le_minEigenvalue_of_forall_dotProduct_le fun y ↦ ?_
  obtain ⟨h1, h2⟩ := dotProduct_fictitiousSpaceSymmMatrix_eq (R := R) (B := B) hA y
  rw [h1, h2]
  exact fictitiousSpacePrecondInv_lower_bound hA hB hcT hstab _

/-- Upper spectral bound `sSup (spectrum ℝ (fictitiousSpacePrecondInv R B * A)) ≤ c_R` on a
nonempty index type. -/
theorem sSup_spectrum_fictitiousSpacePrecondInv_mul_le {R : Matrix n m ℝ} {B : Matrix m m ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) {c_R : ℝ} (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : m → ℝ, (R *ᵥ uD) ⬝ᵥ (A *ᵥ (R *ᵥ uD)) ≤ c_R * (uD ⬝ᵥ (B *ᵥ uD))) :
    sSup (spectrum ℝ (fictitiousSpacePrecondInv R B * A)) ≤ c_R := by
  have hS := isSymm_fictitiousSpaceSymmMatrix R hB.isHermitian.isSymm A
  rw [spectrum_fictitiousSpacePrecondInv_mul_eq_symm R B hA, (isSymm_sInf_sSup_spectrum_eq hS).2.2]
  refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun y ↦ ?_
  obtain ⟨h1, h2⟩ := dotProduct_fictitiousSpaceSymmMatrix_eq (R := R) (B := B) hA y
  rw [h1, h2]
  exact fictitiousSpacePrecondInv_upper_bound hA hB hcR hcont _

/-- Exact identification of the spectral ratio of `fictitiousSpacePrecondInv R B * A` with the
Euclidean spectral condition number `κ₂(fictitiousSpaceSymmMatrix R B A)`. -/
theorem sSup_div_sInf_spectrum_fictitiousSpacePrecondInv_mul_eq_spectralCond
    {R : Matrix n m ℝ} {B : Matrix m m ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hSymm : (fictitiousSpaceSymmMatrix R B A).PosDef) :
    sSup (spectrum ℝ (fictitiousSpacePrecondInv R B * A)) /
        sInf (spectrum ℝ (fictitiousSpacePrecondInv R B * A)) =
      hSymm.spectralCond := by
  obtain ⟨_, hinf, hsup⟩ := isSymm_sInf_sSup_spectrum_eq hSymm.isHermitian.isSymm
  rw [spectrum_fictitiousSpacePrecondInv_mul_eq_symm R B hA, hinf, hsup, PosDef.spectralCond_def]

/-- **Spectral condition number bound for `fictitiousSpaceSymmMatrix`**:
`κ₂(A^{1/2} R B⁻¹ Rᵀ A^{1/2}) ≤ c_T⁻¹ * c_R` for `0 < c_T` and `0 ≤ c_R`. -/
theorem spectralCond_fictitiousSpaceSymmMatrix_le {R : Matrix n m ℝ} {B : Matrix m m ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) {c_T c_R : ℝ} (hcT : 0 < c_T)
    (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : m → ℝ, (R *ᵥ uD) ⬝ᵥ (A *ᵥ (R *ᵥ uD)) ≤ c_R * (uD ⬝ᵥ (B *ᵥ uD)))
    (hstab : ∀ u : n → ℝ, ∃ uD : m → ℝ, R *ᵥ uD = u ∧ c_T * (uD ⬝ᵥ (B *ᵥ uD)) ≤ u ⬝ᵥ (A *ᵥ u)) :
    (posDef_fictitiousSpaceSymmMatrix hA hB hstab).spectralCond ≤ c_T⁻¹ * c_R := by
  have hle := (posDef_fictitiousSpaceSymmMatrix hA hB hstab).spectralCond_le_of_rayleigh_bounds
    hcT
    (fun y ↦ by
      obtain ⟨h1, h2⟩ := dotProduct_fictitiousSpaceSymmMatrix_eq (R := R) (B := B) hA y
      rw [h1, h2]
      exact fictitiousSpacePrecondInv_lower_bound hA hB hcT.le hstab _)
    (fun y ↦ by
      obtain ⟨h1, h2⟩ := dotProduct_fictitiousSpaceSymmMatrix_eq (R := R) (B := B) hA y
      rw [h1, h2]
      exact fictitiousSpacePrecondInv_upper_bound hA hB hcR hcont _)
  exact hle.trans_eq (by rw [div_eq_inv_mul])

/-- **Spectral condition number bound for `fictitiousSpacePrecondInv R B * A`**:
`sSup (spectrum ℝ (R * B⁻¹ * Rᵀ * A)) / sInf (spectrum ℝ (R * B⁻¹ * Rᵀ * A)) ≤ c_T⁻¹ * c_R`. -/
theorem sSup_div_sInf_spectrum_fictitiousSpacePrecondInv_mul_le {R : Matrix n m ℝ}
    {B : Matrix m m ℝ} {A : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) {c_T c_R : ℝ}
    (hcT : 0 < c_T) (hcR : 0 ≤ c_R)
    (hcont : ∀ uD : m → ℝ, (R *ᵥ uD) ⬝ᵥ (A *ᵥ (R *ᵥ uD)) ≤ c_R * (uD ⬝ᵥ (B *ᵥ uD)))
    (hstab : ∀ u : n → ℝ, ∃ uD : m → ℝ, R *ᵥ uD = u ∧ c_T * (uD ⬝ᵥ (B *ᵥ uD)) ≤ u ⬝ᵥ (A *ᵥ u)) :
    sSup (spectrum ℝ (fictitiousSpacePrecondInv R B * A)) /
        sInf (spectrum ℝ (fictitiousSpacePrecondInv R B * A)) ≤
      c_T⁻¹ * c_R := by
  rw [sSup_div_sInf_spectrum_fictitiousSpacePrecondInv_mul_eq_spectralCond hA
    (posDef_fictitiousSpaceSymmMatrix hA hB hstab)]
  exact spectralCond_fictitiousSpaceSymmMatrix_le hA hB hcT hcR hcont hstab

end NonemptySpectral

end DecidableN

end MatrixFictitiousSpaceSpectral

/-! ### 3. Matrix Interaction Multiplicity and Partition-of-Unity Lower Bound -/

section InteractionMultiplicity

/-- The **matrix interaction multiplicity** `k̃_0(A, Q) = sup_i #{j | Q_jᵀ * A * Q_i ≠ 0}` of a
finite family of rectangular prolongation matrices `Q : ∀ i, Matrix n (m i) R` with respect to
`A : Matrix n n R`. -/
noncomputable def interactionMultiplicity {ι n R : Type*} [Fintype ι] [Fintype n]
    [Mul R] [AddCommMonoid R] {m : ι → Type*}
    (A : Matrix n n R) (Q : ∀ i, Matrix n (m i) R) : ℕ :=
  Finset.univ.sup fun i ↦
    (@Finset.filter ι (fun j ↦ (Q j)ᵀ * A * Q i ≠ 0) (fun _ ↦ Classical.propDecidable _)
      Finset.univ).card

/-- Definitional expansion of `Matrix.interactionMultiplicity`. -/
theorem interactionMultiplicity_def {ι n R : Type*} [Fintype ι] [Fintype n]
    [Mul R] [AddCommMonoid R] {m : ι → Type*}
    (A : Matrix n n R) (Q : ∀ i, Matrix n (m i) R) :
    interactionMultiplicity A Q =
      Finset.univ.sup fun i ↦
        (@Finset.filter ι (fun j ↦ (Q j)ᵀ * A * Q i ≠ 0) (fun _ ↦ Classical.propDecidable _)
          Finset.univ).card := by rfl

@[simp, grind =]
theorem interactionMultiplicity_empty {ι n R : Type*} [Fintype ι] [IsEmpty ι] [Fintype n]
    [Mul R] [AddCommMonoid R] {m : ι → Type*}
    (A : Matrix n n R) (Q : ∀ i, Matrix n (m i) R) :
    interactionMultiplicity A Q = 0 := by
  simp [interactionMultiplicity_def]

@[simp, grind =]
theorem interactionMultiplicity_zero_left {ι n R : Type*} [Fintype ι] [Fintype n]
    [NonUnitalNonAssocSemiring R] {m : ι → Type*} (Q : ∀ i, Matrix n (m i) R) :
    interactionMultiplicity (0 : Matrix n n R) Q = 0 := by
  rw [interactionMultiplicity_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ ↦ ?_)
  rw [@Finset.filter_false_of_mem _ _ (fun _ ↦ Classical.propDecidable _) _
    (fun j _ hne ↦ hne (by simp))]
  simp

@[simp, grind =]
theorem interactionMultiplicity_zero_right {ι n R : Type*} [Fintype ι] [Fintype n]
    [NonUnitalNonAssocSemiring R] {m : ι → Type*} (A : Matrix n n R) :
    interactionMultiplicity A (fun i ↦ (0 : Matrix n (m i) R)) = 0 := by
  rw [interactionMultiplicity_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ ↦ ?_)
  rw [@Finset.filter_false_of_mem _ _ (fun _ ↦ Classical.propDecidable _) _
    (fun j _ hne ↦ hne (by simp))]
  simp

/-- Each block's interaction count is bounded by `Matrix.interactionMultiplicity A Q`. -/
theorem card_filter_le_interactionMultiplicity {ι n R : Type*} [Fintype ι] [Fintype n]
    [Mul R] [AddCommMonoid R] {m : ι → Type*}
    (A : Matrix n n R) (Q : ∀ i, Matrix n (m i) R) (i : ι)
    [DecidablePred fun j ↦ (Q j)ᵀ * A * Q i ≠ 0] :
    (Finset.univ.filter fun j ↦ (Q j)ᵀ * A * Q i ≠ 0).card ≤ interactionMultiplicity A Q := by
  rw [interactionMultiplicity_def]
  convert Finset.le_sup (f := fun k ↦
    (@Finset.filter ι (fun j ↦ (Q j)ᵀ * A * Q k ≠ 0) (fun _ ↦ Classical.propDecidable _)
      Finset.univ).card) (Finset.mem_univ i)

/-- On a nonempty index type `ι`, `Matrix.interactionMultiplicity A Q` is attained at some index
`i : ι`. -/
theorem exists_card_filter_eq_interactionMultiplicity {ι n R : Type*} [Fintype ι] [Nonempty ι]
    [Fintype n] [Mul R] [AddCommMonoid R] {m : ι → Type*}
    (A : Matrix n n R) (Q : ∀ i, Matrix n (m i) R) :
    ∃ i : ι, (@Finset.filter ι (fun j ↦ (Q j)ᵀ * A * Q i ≠ 0)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card = interactionMultiplicity A Q := by
  rw [interactionMultiplicity_def]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k ↦ (@Finset.filter ι (fun j ↦ (Q j)ᵀ * A * Q k ≠ 0)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card)
  exact ⟨i, hi.symm⟩

/-- **Dolean–Jolivet–Nataf interaction-multiplicity quadratic bound**: for any positive-semidefinite
matrix `A : Matrix n n ℝ`, rectangular matrices `Q : ∀ i, Matrix n (m i) ℝ`, and local vectors
`U : ∀ i, m i → ℝ`,
`(∑ i, Q i *ᵥ U i) ⬝ᵥ (A *ᵥ ∑ i, Q i *ᵥ U i) ≤
  (interactionMultiplicity A Q : ℝ) * ∑ i, U i ⬝ᵥ (((Q i)ᵀ * A * Q i) *ᵥ U i)`. -/
theorem dotProduct_sum_mulVec_le_interactionMultiplicity {ι n : Type*} [Fintype ι] [Fintype n]
    {m : ι → Type*} [∀ i, Fintype (m i)] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (Q : ∀ i, Matrix n (m i) ℝ) (U : ∀ i, m i → ℝ) :
    (∑ i, Q i *ᵥ U i) ⬝ᵥ (A *ᵥ ∑ i, Q i *ᵥ U i) ≤
      (interactionMultiplicity A Q : ℝ) * ∑ i, U i ⬝ᵥ (((Q i)ᵀ * A * Q i) *ᵥ U i) := by
  classical
  let v : ι → n → ℝ := fun i ↦ Q i *ᵥ U i
  let ε : ι → ι → ℝ := fun j i ↦ if (Q j)ᵀ * A * Q i ≠ 0 then 1 else 0
  have hA_symm : A.IsSymm := hA.isHermitian.isSymm
  have hquad_eq : ∀ j i, v j ⬝ᵥ (A *ᵥ v i) = U j ⬝ᵥ (((Q j)ᵀ * A * Q i) *ᵥ U i) := fun j i ↦ by
    simp only [v]
    rw [dotProduct_mulVec_transpose (Q j), mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hv_nonneg : ∀ i, 0 ≤ v i ⬝ᵥ (A *ᵥ v i) := fun i ↦ by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (v i)
  have htr_prod : ∀ j i, ((Q j)ᵀ * A * Q i)ᵀ = (Q i)ᵀ * A * Q j := fun j i ↦ by
    rw [transpose_mul, transpose_mul, transpose_transpose, hA_symm.eq, Matrix.mul_assoc]
  have hε_symm : ∀ j i, ε j i = ε i j := fun j i ↦ by
    have hiff : (Q j)ᵀ * A * Q i ≠ 0 ↔ (Q i)ᵀ * A * Q j ≠ 0 := by
      refine ⟨fun h h0 ↦ h ?_, fun h h0 ↦ h ?_⟩
      · rw [← transpose_transpose ((Q j)ᵀ * A * Q i), htr_prod j i, h0, transpose_zero]
      · rw [← transpose_transpose ((Q i)ᵀ * A * Q j), htr_prod i j, h0, transpose_zero]
    simp only [ε, hiff]
  have hpair : ∀ j i,
      v j ⬝ᵥ (A *ᵥ v i) ≤ ε j i * ((v j ⬝ᵥ (A *ᵥ v j) + v i ⬝ᵥ (A *ᵥ v i)) / 2) := fun j i ↦ by
    by_cases hne : (Q j)ᵀ * A * Q i ≠ 0
    · have hε1 : ε j i = 1 := by simp [ε, hne]
      rw [hε1, one_mul]
      have hdiff : 0 ≤ (v j - v i) ⬝ᵥ (A *ᵥ (v j - v i)) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (v j - v i)
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hA_symm.dotProduct_mulVec_comm (x := v i) (y := v j)] at hdiff
      linarith
    · push Not at hne
      have hε0 : ε j i = 0 := by simp [ε, hne]
      rw [hquad_eq, hne, zero_mulVec, dotProduct_zero, hε0, zero_mul]
  have hsum_ε : ∀ i, ∑ j, ε j i ≤ (interactionMultiplicity A Q : ℝ) := fun i ↦ by
    have hcard : ∑ j, ε j i = ((Finset.univ.filter fun j ↦ (Q j)ᵀ * A * Q i ≠ 0).card : ℝ) := by
      simp only [ε, Finset.sum_boole]
    rw [hcard]
    exact Nat.cast_le.mpr (card_filter_le_interactionMultiplicity A Q i)
  change (∑ j, v j) ⬝ᵥ (A *ᵥ ∑ i, v i) ≤ _
  calc (∑ j, v j) ⬝ᵥ (A *ᵥ ∑ i, v i)
      = ∑ j, ∑ i, v j ⬝ᵥ (A *ᵥ v i) := by
          rw [mulVec_sum, sum_dotProduct]
          exact Finset.sum_congr rfl fun j _ ↦ dotProduct_sum (v j) _ _
    _ ≤ ∑ j, ∑ i, ε j i * ((v j ⬝ᵥ (A *ᵥ v j) + v i ⬝ᵥ (A *ᵥ v i)) / 2) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hpair j i
    _ = ∑ j, (∑ i, ε i j) * (v j ⬝ᵥ (A *ᵥ v j)) := by
          have hswap : ∑ j, ∑ i, ε j i * (v i ⬝ᵥ (A *ᵥ v i) / 2) =
              ∑ j, ∑ i, ε i j * (v j ⬝ᵥ (A *ᵥ v j) / 2) := Finset.sum_comm
          simp_rw [add_div, mul_add, Finset.sum_add_distrib]
          rw [hswap]
          simp_rw [hε_symm, ← Finset.sum_mul]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (interactionMultiplicity A Q : ℝ) * ∑ j, v j ⬝ᵥ (A *ᵥ v j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hsum_ε j) (hv_nonneg j)
    _ = (interactionMultiplicity A Q : ℝ) * ∑ i, U i ⬝ᵥ (((Q i)ᵀ * A * Q i) *ᵥ U i) := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hquad_eq i i

/-- Positive-definite corollary of `Matrix.dotProduct_sum_mulVec_le_interactionMultiplicity`. -/
theorem PosDef.dotProduct_sum_mulVec_le_interactionMultiplicity {ι n : Type*} [Fintype ι]
    [Fintype n] {m : ι → Type*} [∀ i, Fintype (m i)] {A : Matrix n n ℝ} (hA : A.PosDef)
    (Q : ∀ i, Matrix n (m i) ℝ) (U : ∀ i, m i → ℝ) :
    (∑ i, Q i *ᵥ U i) ⬝ᵥ (A *ᵥ ∑ i, Q i *ᵥ U i) ≤
      (interactionMultiplicity A Q : ℝ) * ∑ i, U i ⬝ᵥ (((Q i)ᵀ * A * Q i) *ᵥ U i) :=
  Matrix.dotProduct_sum_mulVec_le_interactionMultiplicity hA.posSemidef Q U

/-- **Partition-of-unity positivity of interaction multiplicity**: on a nonempty finite index type
`n`, if `A.PosDef` and `∑ i, (R i)ᵀ * D i * R i = 1`, then
`1 ≤ interactionMultiplicity A (fun i ↦ (R i)ᵀ)`. -/
theorem one_le_interactionMultiplicity_of_partition_of_unity {ι n : Type*} [Fintype ι]
    [Fintype n] [DecidableEq n] [Nonempty n] {m : ι → Type*} [∀ i, Fintype (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {R : ∀ i, Matrix (m i) n ℝ}
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hpou : ∑ i, (R i)ᵀ * D i * R i = 1) :
    1 ≤ interactionMultiplicity A (fun i ↦ (R i)ᵀ) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty n›
  let e : n → ℝ := Pi.single x₀ 1
  have he_ne : e ≠ 0 := fun h0 ↦
    (one_ne_zero (α := ℝ)) (by simpa [e] using congr_fun h0 x₀)
  have hsum : ∑ i, ((R i)ᵀ * D i * R i) *ᵥ e = e := by
    rw [← sum_mulVec, hpou, one_mulVec]
  obtain ⟨i, _, hi_ne⟩ : ∃ i ∈ Finset.univ, ((R i)ᵀ * D i * R i) *ᵥ e ≠ 0 := by
    by_contra hall; push Not at hall
    exact he_ne (hsum ▸ Finset.sum_eq_zero hall)
  let w : m i → ℝ := (D i * R i) *ᵥ e
  have hw_ne : (R i)ᵀ *ᵥ w ≠ 0 := by
    rwa [Matrix.mul_assoc, ← mulVec_mulVec] at hi_ne
  have hpos : 0 < w ⬝ᵥ ((((R i)ᵀ)ᵀ * A * (R i)ᵀ) *ᵥ w) := by
    have h1 : 0 < ((R i)ᵀ *ᵥ w) ⬝ᵥ (A *ᵥ ((R i)ᵀ *ᵥ w)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hw_ne
    rwa [dotProduct_mulVec_transpose (R i)ᵀ, mulVec_mulVec, mulVec_mulVec] at h1
  have hmat_ne : ((R i)ᵀ)ᵀ * A * (R i)ᵀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hmem : i ∈ Finset.univ.filter (fun j ↦ ((R j)ᵀ)ᵀ * A * (R i)ᵀ ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmat_ne⟩
  exact le_trans (Finset.card_pos.mpr ⟨i, hmem⟩)
    (card_filter_le_interactionMultiplicity A (fun j ↦ (R j)ᵀ) i)

end InteractionMultiplicity

/-! ### 4. Concrete `Fin 2` Positive, Attainment, and Non-Surjective Separation Witnesses -/

section Witnesses

private def fslWitnessQ : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ
  | 0 => Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  | 1 => Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- **Positive `Fin 2` witness for the Fictitious Space Lemma and `interactionMultiplicity`**:
for `A = diagonal ![2, 3]` and coordinate prolongations `Q 0`, `Q 1`, verifies
`interactionMultiplicity A Q = 1`, partition-of-unity positivity, exact attainment of the quadratic
interaction bound, and exact Fictitious Space condition-number bound `κ₂(S_FS) ≤ 3 / 2`. -/
theorem exists_fictitiousSpace_and_interactionMultiplicity_witness_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (Q : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ B.PosDef ∧ A ≠ 1 ∧
      interactionMultiplicity A Q = 1 ∧
      (∑ i : Fin 2, Q i * (1 : Matrix (Fin 1) (Fin 1) ℝ) * (Q i)ᵀ = 1) ∧
      (∀ U : Fin 2 → Fin 1 → ℝ,
        (∑ i, Q i *ᵥ U i) ⬝ᵥ (A *ᵥ ∑ i, Q i *ᵥ U i) =
          (interactionMultiplicity A Q : ℝ) * ∑ i, U i ⬝ᵥ (((Q i)ᵀ * A * Q i) *ᵥ U i)) ∧
      ∃ hSymm : (fictitiousSpaceSymmMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) B A).PosDef,
        sSup (spectrum ℝ (fictitiousSpacePrecondInv (1 : Matrix (Fin 2) (Fin 2) ℝ) B * A)) /
            sInf (spectrum ℝ (fictitiousSpacePrecondInv (1 : Matrix (Fin 2) (Fin 2) ℝ) B * A)) =
          hSymm.spectralCond ∧
        hSymm.spectralCond ≤ 3 / 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2]
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA_ne : A ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [A] at h00
  have hpou :
      ∑ i : Fin 2, fslWitnessQ i * (1 : Matrix (Fin 1) (Fin 1) ℝ) * (fslWitnessQ i)ᵀ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [fslWitnessQ, Fin.sum_univ_two, Matrix.mul_apply]
  have hk_ge : 1 ≤ interactionMultiplicity A fslWitnessQ := by
    simpa only [transpose_transpose] using
      one_le_interactionMultiplicity_of_partition_of_unity hA
        (R := fun i ↦ (fslWitnessQ i)ᵀ) (D := fun _ ↦ 1) (by simpa using hpou)
  have hk_le : interactionMultiplicity A fslWitnessQ ≤ 1 := by
    rw [interactionMultiplicity_def, Finset.sup_le_iff]
    intro i _
    let flt := @Finset.filter (Fin 2) (fun j ↦ (fslWitnessQ j)ᵀ * A * fslWitnessQ i ≠ 0)
      (fun _ ↦ Classical.propDecidable _) Finset.univ
    have hsub : flt ⊆ {i} := fun j hj ↦ by
      rw [Finset.mem_singleton]
      by_contra hji
      have hne : (fslWitnessQ j)ᵀ * A * fslWitnessQ i ≠ 0 :=
        (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hj |>.2
      apply hne
      ext r c; fin_cases r; fin_cases c
      fin_cases i <;> fin_cases j <;>
        first | exact (hji rfl).elim | simp [fslWitnessQ, A, Matrix.mul_apply]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hk_eq : interactionMultiplicity A fslWitnessQ = 1 := le_antisymm hk_le hk_ge
  have hquad_att : ∀ U : Fin 2 → Fin 1 → ℝ,
      (∑ i, fslWitnessQ i *ᵥ U i) ⬝ᵥ (A *ᵥ ∑ i, fslWitnessQ i *ᵥ U i) =
        (interactionMultiplicity A fslWitnessQ : ℝ) *
          ∑ i, U i ⬝ᵥ (((fslWitnessQ i)ᵀ * A * fslWitnessQ i) *ᵥ U i) := fun U ↦ by
    rw [hk_eq, Nat.cast_one, one_mul]
    simp [fslWitnessQ, A, Fin.sum_univ_two, mulVec, dotProduct, Matrix.mul_apply]
  have hcont : ∀ uD : Fin 2 → ℝ,
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ uD) ⬝ᵥ (A *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ uD)) ≤
        (3 / 2 : ℝ) * (uD ⬝ᵥ (B *ᵥ uD)) := fun uD ↦ by
    simp only [one_mulVec, A, B, mulVec_diagonal, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (uD 0), sq_nonneg (uD 1)]
  have hstab : ∀ u : Fin 2 → ℝ, ∃ uD : Fin 2 → ℝ,
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ uD = u ∧
        (1 : ℝ) * (uD ⬝ᵥ (B *ᵥ uD)) ≤ u ⬝ᵥ (A *ᵥ u) := fun u ↦
    ⟨u, one_mulVec u, by
      simp only [one_mul, A, B, mulVec_diagonal, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (u 1)]⟩
  have hSymm := posDef_fictitiousSpaceSymmMatrix hA hB hstab
  refine ⟨A, B, fslWitnessQ, hA, hB, hA_ne, hk_eq, hpou, hquad_att, hSymm,
    sSup_div_sInf_spectrum_fictitiousSpacePrecondInv_mul_eq_spectralCond hA hSymm, ?_⟩
  simpa using spectralCond_fictitiousSpaceSymmMatrix_le hA hB one_pos (by norm_num) hcont hstab

/-- **Sharpness counterexample for non-surjective transfer in the Fictitious Space Lemma**:
with `A = 1`, `B = 1`, and rank-deficient `R : Matrix (Fin 2) (Fin 1) ℝ`, the continuity bound
holds with `c_R = 1`, yet `R.mulVec` is not surjective, `0 ∈ spectrum ℝ (R * B⁻¹ * Rᵀ * A)`, and
neither `fictitiousSpacePrecondInv R B` nor `fictitiousSpaceSymmMatrix R B A` is positive definite.
-/
theorem exists_not_posDef_fictitiousSpacePrecondInv_of_not_surjective_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (R : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ B.PosDef ∧
      (∀ uD : Fin 1 → ℝ, (R *ᵥ uD) ⬝ᵥ (A *ᵥ (R *ᵥ uD)) ≤ 1 * (uD ⬝ᵥ (B *ᵥ uD))) ∧
      ¬ Function.Surjective R.mulVec ∧
      (0 : ℝ) ∈ spectrum ℝ (fictitiousSpacePrecondInv R B * A) ∧
      ¬ (fictitiousSpacePrecondInv R B).PosDef ∧
      ¬ (fictitiousSpaceSymmMatrix R B A).PosDef := by
  let R : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hcont : ∀ uD : Fin 1 → ℝ,
      (R *ᵥ uD) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (R *ᵥ uD)) ≤
        1 * (uD ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ uD)) := fun uD ↦ by
    simp [R, mulVec, dotProduct]
  have hnsurj : ¬ Function.Surjective R.mulVec := fun hsurj ↦ by
    obtain ⟨uD, huD⟩ := hsurj ![0, 1]
    have h1 := congr_fun huD 1
    simp [R, mulVec, dotProduct] at h1
  have hP_eq : fictitiousSpacePrecondInv R (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    rw [fictitiousSpacePrecondInv_one_right]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply]
  have hP_e2 : fictitiousSpacePrecondInv R (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (![0, 1] : Fin 2 → ℝ) =
      0 := by
    rw [hP_eq]
    ext i; fin_cases i <;> simp [mulVec, dotProduct]
  have h0_mem : (0 : ℝ) ∈ spectrum ℝ
      (fictitiousSpacePrecondInv R (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1) := by
    rw [Matrix.mul_one, spectrum.mem_iff]
    intro hunit
    have hinj := mulVec_injective_iff_isUnit.mpr hunit
    have hzero : (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) 0 -
        fictitiousSpacePrecondInv R 1) *ᵥ (![0, 1] : Fin 2 → ℝ) =
        (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) 0 -
        fictitiousSpacePrecondInv R 1) *ᵥ 0 := by
      rw [map_zero, zero_sub, neg_mulVec, mulVec_zero, hP_e2, neg_zero]
    have hbad := congr_fun (hinj hzero) 1
    norm_num at hbad
  have hnot_pd : ¬ (fictitiousSpacePrecondInv R (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    fun hpd ↦ by
      have hpos := hpd.dotProduct_mulVec_pos (x := (![0, 1] : Fin 2 → ℝ))
        (fun h0 ↦ by have := congr_fun h0 1; norm_num at this)
      rw [hP_e2, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
  refine ⟨1, 1, R, PosDef.one, PosDef.one, hcont, hnsurj, h0_mem, hnot_pd, ?_⟩
  rwa [fictitiousSpaceSymmMatrix_def, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]

end Witnesses

end Matrix
