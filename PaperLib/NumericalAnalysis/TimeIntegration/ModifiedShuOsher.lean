module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun

/-!
# Modified Shu–Osher Representations and Internal Stability

Algebraic nilpotency and finite Neumann-series inversion for strictly lower-triangular matrices over
rings and commutative rings, modified Shu–Osher representations `(α, β, v, α_{S+1}, β_{S+1},
v_{S+1})` of explicit Runge–Kutta methods, convex-functional strong stability preservation (SSP)
under CFL step-size bounds, exact Butcher tableau equivalence, Ketcheson complex internal-stability
vectors and perturbation error identities on complex normed spaces, and canonical 3-stage Shu–Osher
witnesses and non-SSP counterexamples.

## Main declarations

- `Matrix.IsStrictlyLower`, `Matrix.pow_apply_eq_zero_of_isStrictlyLower`,
  `Matrix.pow_eq_zero_of_isStrictlyLower`, `Matrix.isStrictlyLower_mul_lower`,
  `Matrix.mul_neumannInv_of_isStrictlyLower`, `Matrix.neumannInv_mul_of_isStrictlyLower`,
  `Matrix.det_one_sub_eq_one_of_isStrictlyLower`, `Matrix.isUnit_det_one_sub_of_isStrictlyLower`,
  `Matrix.inv_one_sub_eq_sum_pow_of_isStrictlyLower`:
  strictly lower-triangular nilpotency and finite Neumann inverse identities.
- `ModifiedShuOsherTableau`, `ModifiedShuOsherTableau.IsExplicit`,
  `ModifiedShuOsherTableau.HasRowSumOne`, `ModifiedShuOsherTableau.HasSSPCoeff`,
  `ModifiedShuOsherTableau.stages`, `ModifiedShuOsherTableau.step`,
  `ModifiedShuOsherTableau.perturbedStages`, `ModifiedShuOsherTableau.perturbedStep`,
  `ModifiedShuOsherTableau.stages_convex_le_of_hasSSPCoeff`,
  `ModifiedShuOsherTableau.step_convex_le_of_hasSSPCoeff`:
  modified Shu–Osher tableaux, unperturbed and stage-perturbed evaluation, and convex SSP bounds.
- `ModifiedShuOsherTableau.toButcherTableau`,
  `ModifiedShuOsherTableau.toButcherTableau_isExplicit`,
  `ModifiedShuOsherTableau.toButcherTableau_isNodeConsistent`,
  `ModifiedShuOsherTableau.stages_eq_explicitStages_toButcherTableau`,
  `ModifiedShuOsherTableau.step_eq_explicitStep_toButcherTableau`:
  conversion to Butcher form and exact equivalence with `ButcherTableau.explicitStages` and
  `ButcherTableau.explicitStep`.
- `ModifiedShuOsherTableau.internalStabilityMatrix`,
  `ModifiedShuOsherTableau.internalStabilityVec`,
  `ModifiedShuOsherTableau.det_internalStabilityPencil_eq_one`,
  `ModifiedShuOsherTableau.internalStabilityVec_dotProduct_v_add_outV_eq_stabilityFunction`,
  `ModifiedShuOsherTableau.perturbedStages_sub_stages_eq`,
  `ModifiedShuOsherTableau.perturbedStep_sub_step_eq`,
  `ModifiedShuOsherTableau.norm_perturbedStep_sub_step_le`:
  Ketcheson internal stability functions, relation to `ButcherTableau.stabilityFunction`, and exact
  stage-perturbation amplification bounds on complex normed spaces.
- `shuOsherRK3Modified`, `shuOsherRK3Modified_isExplicit`,
  `shuOsherRK3Modified_hasRowSumOne`, `shuOsherRK3Modified_hasSSPCoeff_one`,
  `not_shuOsherRK3Modified_hasSSPCoeff_of_one_lt`, `shuOsherRK3Modified_toButcherTableau`,
  `shuOsherRK3Modified_step_eq_shuOsherStages`,
  `shuOsherRK3Modified_internal_perturbation_witness`,
  `ModifiedShuOsherTableau.not_hasSSPCoeff_of_outAlpha_zero_outBeta_one`,
  `nonSSPExplicitModifiedTableau`: canonical 3-stage SSP-RK3 modified Shu–Osher witness, internal
  amplification / damping witness, and non-SSP explicit separation witness.

## References

* Daniel Doehring, Gregor J. Gassner, Manuel Torrilhon, *Many-Stage Optimal Stabilized
  Runge-Kutta Methods for Hyperbolic Partial Differential Equations*, arXiv:2402.12140 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

/-! ### Strictly Lower-Triangular Nilpotency and Finite Neumann Inversion -/

namespace Matrix

section StrictlyLowerZero
variable {s : ℕ} {K : Type*} [Zero K]

/-- A square matrix `N : Matrix (Fin s) (Fin s) K` is strictly lower-triangular if all entries on
or above the main diagonal vanish (`N i j = 0` whenever `i ≤ j`). -/
def IsStrictlyLower (N : Matrix (Fin s) (Fin s) K) : Prop :=
  ∀ i j : Fin s, i ≤ j → N i j = 0

/-- Definitional unfolding of `Matrix.IsStrictlyLower`. -/
lemma isStrictlyLower_def (N : Matrix (Fin s) (Fin s) K) :
    N.IsStrictlyLower = ∀ i j : Fin s, i ≤ j → N i j = 0 := rfl

/-- Characterization of `Matrix.IsStrictlyLower`. -/
@[simp, grind =] lemma isStrictlyLower_iff {N : Matrix (Fin s) (Fin s) K} :
    N.IsStrictlyLower ↔ ∀ i j : Fin s, i ≤ j → N i j = 0 := Iff.rfl

/-- The zero matrix is strictly lower-triangular. -/
theorem isStrictlyLower_zero : (0 : Matrix (Fin s) (Fin s) K).IsStrictlyLower :=
  fun _ _ _ ↦ rfl

/-- Entrywise zero-preserving mapping preserves `Matrix.IsStrictlyLower`. -/
theorem IsStrictlyLower.map {K' : Type*} [Zero K'] {N : Matrix (Fin s) (Fin s) K}
    (hN : N.IsStrictlyLower) {f : K → K'} (hf : f 0 = 0) : (N.map f).IsStrictlyLower :=
  fun i j hij ↦ by simp [hN i j hij, hf]

end StrictlyLowerZero

section StrictlyLowerAddSMul

/-- Addition preserves `Matrix.IsStrictlyLower`. -/
theorem IsStrictlyLower.add {s : ℕ} {K : Type*} [AddZeroClass K]
    {N₁ N₂ : Matrix (Fin s) (Fin s) K} (h₁ : N₁.IsStrictlyLower) (h₂ : N₂.IsStrictlyLower) :
    (N₁ + N₂).IsStrictlyLower :=
  fun i j hij ↦ by simp [h₁ i j hij, h₂ i j hij]

/-- Scalar multiplication preserves `Matrix.IsStrictlyLower`. -/
theorem IsStrictlyLower.smul {s : ℕ} {R K : Type*} [Monoid R] [AddCommMonoid K]
    [DistribMulAction R K] (r : R) {N : Matrix (Fin s) (Fin s) K} (hN : N.IsStrictlyLower) :
    (r • N).IsStrictlyLower :=
  fun i j hij ↦ by simp [hN i j hij]

end StrictlyLowerAddSMul

section StrictlyLowerSemiring
variable {s : ℕ} {K : Type*} [Semiring K]

/-- Powers of a strictly lower-triangular matrix vanish above the `k`-th subdiagonal:
`(N ^ k) i j = 0` whenever `i.1 < j.1 + k`. -/
theorem pow_apply_eq_zero_of_isStrictlyLower {N : Matrix (Fin s) (Fin s) K}
    (hN : N.IsStrictlyLower) :
    ∀ {k : ℕ} {i j : Fin s}, i.val < j.val + k → (N ^ k) i j = 0
  | 0, i, j, hij => by
    simp [Matrix.one_apply_ne (Fin.ne_of_lt (Fin.lt_def.mpr hij))]
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases le_or_gt m j with hmj | hjm
    · simp [hN m j hmj]
    · simp [pow_apply_eq_zero_of_isStrictlyLower hN (k := k) (i := i) (j := m) (by omega)]

/-- Every strictly lower-triangular `s × s` matrix is nilpotent of index at most `s`. -/
theorem pow_eq_zero_of_isStrictlyLower {N : Matrix (Fin s) (Fin s) K} (hN : N.IsStrictlyLower) :
    N ^ s = 0 := by
  ext i j
  exact pow_apply_eq_zero_of_isStrictlyLower hN (Nat.lt_of_lt_of_le i.isLt
      (Nat.le_add_left s j.val))

/-- Positive powers of a strictly lower-triangular matrix remain strictly lower-triangular. -/
theorem isStrictlyLower_pow_of_pos {N : Matrix (Fin s) (Fin s) K} (hN : N.IsStrictlyLower)
    {k : ℕ} (hk : 0 < k) : (N ^ k).IsStrictlyLower := fun i j hij ↦
  pow_apply_eq_zero_of_isStrictlyLower hN (by have : i.val ≤ j.val := Fin.le_def.mp hij; omega)

/-- The product `L * N` of a lower-triangular matrix `L` (`∀ i j, i < j → L i j = 0`) and a
strictly lower-triangular matrix `N` is strictly lower-triangular. -/
theorem isStrictlyLower_mul_lower {L N : Matrix (Fin s) (Fin s) K}
    (hL : ∀ i j : Fin s, i < j → L i j = 0) (hN : N.IsStrictlyLower) :
    (L * N).IsStrictlyLower := fun i j hij ↦ by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rcases lt_or_ge i m with him | hmi
  · simp [hL i m him]
  · simp [hN m j (hmi.trans hij)]

/-- The product `N * L` of a strictly lower-triangular matrix `N` and a lower-triangular matrix
`L` (`∀ i j, i < j → L i j = 0`) is strictly lower-triangular. -/
theorem isStrictlyLower_mul_of_isLower_right {N L : Matrix (Fin s) (Fin s) K}
    (hN : N.IsStrictlyLower) (hL : ∀ i j : Fin s, i < j → L i j = 0) :
    (N * L).IsStrictlyLower := fun i j hij ↦ by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rcases le_or_gt i m with him | hmi
  · simp [hN i m him]
  · simp [hL m j (hmi.trans_le hij)]

end StrictlyLowerSemiring

section StrictlyLowerRing
variable {s : ℕ} {K : Type*} [Ring K]

/-- Left finite Neumann inverse identity for strictly lower-triangular matrices over any ring:
`(1 - N) * (∑ k ∈ Finset.range s, N ^ k) = 1`. -/
theorem mul_neumannInv_of_isStrictlyLower {N : Matrix (Fin s) (Fin s) K} (hN : N.IsStrictlyLower) :
    (1 - N) * (∑ k ∈ Finset.range s, N ^ k) = 1 := by
  rw [mul_neg_geom_sum, pow_eq_zero_of_isStrictlyLower hN, sub_zero]

/-- Right finite Neumann inverse identity for strictly lower-triangular matrices over any ring:
`(∑ k ∈ Finset.range s, N ^ k) * (1 - N) = 1`. -/
theorem neumannInv_mul_of_isStrictlyLower {N : Matrix (Fin s) (Fin s) K} (hN : N.IsStrictlyLower) :
    (∑ k ∈ Finset.range s, N ^ k) * (1 - N) = 1 := by
  rw [geom_sum_mul_neg, pow_eq_zero_of_isStrictlyLower hN, sub_zero]

end StrictlyLowerRing

section StrictlyLowerCommRing
variable {s : ℕ} {K : Type*} [CommRing K]

/-- Every unipotent lower-triangular matrix `1 - N` (`N.IsStrictlyLower`) has determinant `1`. -/
theorem det_one_sub_eq_one_of_isStrictlyLower {N : Matrix (Fin s) (Fin s) K}
    (hN : N.IsStrictlyLower) : (1 - N).det = 1 := by
  have hlow : (1 - N).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp [Matrix.one_apply_ne hij'.ne, hN i j hij'.le]
  rw [Matrix.det_of_isLowerTriangular (1 - N) hlow]
  exact Finset.prod_eq_one fun i _ ↦ by simp [hN i i le_rfl]

/-- For every strictly lower-triangular matrix `N`, `(1 - N).det` is a unit. -/
theorem isUnit_det_one_sub_of_isStrictlyLower {N : Matrix (Fin s) (Fin s) K}
    (hN : N.IsStrictlyLower) : IsUnit (1 - N).det := by
  rw [det_one_sub_eq_one_of_isStrictlyLower hN]
  exact isUnit_one

/-- Exact finite Neumann expansion `(1 - N)⁻¹ = ∑ k ∈ Finset.range s, N ^ k` for any strictly
lower-triangular matrix over a commutative ring. -/
theorem inv_one_sub_eq_sum_pow_of_isStrictlyLower {N : Matrix (Fin s) (Fin s) K}
    (hN : N.IsStrictlyLower) : (1 - N)⁻¹ = ∑ k ∈ Finset.range s, N ^ k :=
  Matrix.inv_eq_right_inv (mul_neumannInv_of_isStrictlyLower hN)

/-- The inverse `(1 - N)⁻¹` of a unipotent strictly lower-triangular perturbation is lower
triangular (`(1 - N)⁻¹ i j = 0` for `i < j`). -/
theorem isLower_inv_one_sub_of_isStrictlyLower {N : Matrix (Fin s) (Fin s) K}
    (hN : N.IsStrictlyLower) {i j : Fin s} (hij : i < j) : (1 - N)⁻¹ i j = 0 := by
  rw [inv_one_sub_eq_sum_pow_of_isStrictlyLower hN, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k _ ↦ pow_apply_eq_zero_of_isStrictlyLower hN
    (Nat.lt_of_lt_of_le (Fin.lt_def.mp hij) (Nat.le_add_right j.val k))

end StrictlyLowerCommRing

end Matrix

/-! ### Modified Shu–Osher Tableaux -/

/-- An `s`-stage modified Shu–Osher representation `(α, β, v, α_{S+1}, β_{S+1}, v_{S+1})` of a
Runge–Kutta method, separating direct initial-state contributions `v, outV` from internal stage
combinations `α, outAlpha` and forward-Euler derivative terms `β, outBeta`. -/
@[ext]
structure ModifiedShuOsherTableau (s : ℕ) where
  /-- Internal stage convex/combination matrix `α ∈ ℝ^{s × s}`. -/
  alpha : Matrix (Fin s) (Fin s) ℝ
  /-- Internal stage derivative coefficient matrix `β ∈ ℝ^{s × s}`. -/
  beta : Matrix (Fin s) (Fin s) ℝ
  /-- Direct initial-state weights `v ∈ ℝ^s` for internal stages. -/
  v : Fin s → ℝ
  /-- Output stage combination weights `α_{S+1} ∈ ℝ^s`. -/
  outAlpha : Fin s → ℝ
  /-- Output stage derivative weights `β_{S+1} ∈ ℝ^s`. -/
  outBeta : Fin s → ℝ
  /-- Direct initial-state weight `v_{S+1} ∈ ℝ` for the step output. -/
  outV : ℝ

namespace ButcherTableau

/-- A Butcher tableau `T` is explicit iff `T.matrix` is strictly lower-triangular. -/
theorem isExplicit_iff_isStrictlyLower {s : ℕ} {T : ButcherTableau s} :
    T.IsExplicit ↔ T.matrix.IsStrictlyLower := by
  rw [ButcherTableau.isExplicit_iff, Matrix.isStrictlyLower_iff]

end ButcherTableau

namespace ModifiedShuOsherTableau

section Predicates
variable {s : ℕ}

/-- A modified Shu–Osher tableau `M` is explicit if both `M.alpha` and `M.beta` are strictly
lower-triangular (`i ≤ j → M.alpha i j = 0` and `M.beta i j = 0`). -/
def IsExplicit (M : ModifiedShuOsherTableau s) : Prop :=
  M.alpha.IsStrictlyLower ∧ M.beta.IsStrictlyLower

/-- Definitional unfolding of `ModifiedShuOsherTableau.IsExplicit`. -/
lemma isExplicit_def (M : ModifiedShuOsherTableau s) :
    M.IsExplicit = (M.alpha.IsStrictlyLower ∧ M.beta.IsStrictlyLower) := rfl

/-- Characterization of `ModifiedShuOsherTableau.IsExplicit`. -/
@[simp, grind =] lemma isExplicit_iff {M : ModifiedShuOsherTableau s} :
    M.IsExplicit ↔ M.alpha.IsStrictlyLower ∧ M.beta.IsStrictlyLower := Iff.rfl

/-- Every stage row (including the output row) has total state weight `1`:
`v_i + ∑_j α_{ij} = 1` for all `i : Fin s` and `outV + ∑_j outAlpha_j = 1`. -/
def HasRowSumOne (M : ModifiedShuOsherTableau s) : Prop :=
  (∀ i : Fin s, M.v i + ∑ j : Fin s, M.alpha i j = 1) ∧
    M.outV + ∑ j : Fin s, M.outAlpha j = 1

/-- Definitional unfolding of `ModifiedShuOsherTableau.HasRowSumOne`. -/
lemma hasRowSumOne_def (M : ModifiedShuOsherTableau s) :
    M.HasRowSumOne =
      ((∀ i : Fin s, M.v i + ∑ j : Fin s, M.alpha i j = 1) ∧
        M.outV + ∑ j : Fin s, M.outAlpha j = 1) := rfl

/-- Characterization of `ModifiedShuOsherTableau.HasRowSumOne`. -/
@[simp, grind =] lemma hasRowSumOne_iff {M : ModifiedShuOsherTableau s} :
    M.HasRowSumOne ↔
      (∀ i : Fin s, M.v i + ∑ j : Fin s, M.alpha i j = 1) ∧
        M.outV + ∑ j : Fin s, M.outAlpha j = 1 := Iff.rfl

/-- `M.HasSSPCoeff c` holds when `c ≥ 0`, all weights `v, outV, α, β, outAlpha, outBeta` are
non-negative, and `c * β ≤ α` entrywise on both internal stages and the output stage. -/
def HasSSPCoeff (M : ModifiedShuOsherTableau s) (c : ℝ) : Prop :=
  0 ≤ c ∧ (∀ i : Fin s, 0 ≤ M.v i) ∧ 0 ≤ M.outV ∧
    (∀ i j : Fin s, 0 ≤ M.alpha i j ∧ 0 ≤ M.beta i j ∧ c * M.beta i j ≤ M.alpha i j) ∧
    (∀ j : Fin s, 0 ≤ M.outAlpha j ∧ 0 ≤ M.outBeta j ∧ c * M.outBeta j ≤ M.outAlpha j)

/-- Definitional unfolding of `ModifiedShuOsherTableau.HasSSPCoeff`. -/
lemma hasSSPCoeff_def (M : ModifiedShuOsherTableau s) (c : ℝ) :
    M.HasSSPCoeff c =
      (0 ≤ c ∧ (∀ i : Fin s, 0 ≤ M.v i) ∧ 0 ≤ M.outV ∧
        (∀ i j : Fin s, 0 ≤ M.alpha i j ∧ 0 ≤ M.beta i j ∧ c * M.beta i j ≤ M.alpha i j) ∧
        (∀ j : Fin s, 0 ≤ M.outAlpha j ∧ 0 ≤ M.outBeta j ∧ c * M.outBeta j ≤ M.outAlpha j)) :=
  rfl

/-- Characterization of `ModifiedShuOsherTableau.HasSSPCoeff`. -/
@[simp, grind =] lemma hasSSPCoeff_iff {M : ModifiedShuOsherTableau s} {c : ℝ} :
    M.HasSSPCoeff c ↔
      0 ≤ c ∧ (∀ i : Fin s, 0 ≤ M.v i) ∧ 0 ≤ M.outV ∧
        (∀ i j : Fin s, 0 ≤ M.alpha i j ∧ 0 ≤ M.beta i j ∧ c * M.beta i j ≤ M.alpha i j) ∧
        (∀ j : Fin s, 0 ≤ M.outAlpha j ∧ 0 ≤ M.outBeta j ∧ c * M.outBeta j ≤ M.outAlpha j) :=
  Iff.rfl

/-- Downward monotonicity of the SSP CFL coefficient: if `M.HasSSPCoeff c₂` and `0 ≤ c₁ ≤ c₂`,
then `M.HasSSPCoeff c₁`. -/
theorem HasSSPCoeff.mono {M : ModifiedShuOsherTableau s} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc : c₁ ≤ c₂) (hM : M.HasSSPCoeff c₂) : M.HasSSPCoeff c₁ :=
  ⟨hc₁, hM.2.1, hM.2.2.1,
    fun i j ↦ ⟨(hM.2.2.2.1 i j).1, (hM.2.2.2.1 i j).2.1,
      (mul_le_mul_of_nonneg_right hc (hM.2.2.2.1 i j).2.1).trans (hM.2.2.2.1 i j).2.2⟩,
    fun j ↦ ⟨(hM.2.2.2.2 j).1, (hM.2.2.2.2 j).2.1,
      (mul_le_mul_of_nonneg_right hc (hM.2.2.2.2 j).2.1).trans (hM.2.2.2.2 j).2.2⟩⟩

/-- For an explicit, row-sum-one modified Shu–Osher tableau (`s ≥ 1`), `M.v 0 = 1`. -/
theorem v_zero_eq_one [NeZero s] {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    (hRow : M.HasRowSumOne) : M.v 0 = 1 := by
  have hsum : (∑ j : Fin s, M.alpha 0 j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hM.1 0 j (Fin.zero_le j)
  linarith [hRow.1 0]

/-- If `M.outAlpha (Fin.last s) = 0` and `M.outBeta (Fin.last s) = 1`, then `M` cannot satisfy
`HasSSPCoeff c` for any positive CFL coefficient `c > 0`. -/
theorem not_hasSSPCoeff_of_outAlpha_zero_outBeta_one (M : ModifiedShuOsherTableau (s + 1))
    (hα : M.outAlpha (Fin.last s) = 0) (hβ : M.outBeta (Fin.last s) = 1) :
    ∀ c > 0, ¬ M.HasSSPCoeff c := by
  intro c hc hssp
  have hle := (hssp.2.2.2.2 (Fin.last s)).2.2
  rw [hα, hβ, mul_one] at hle
  linarith

end Predicates

/-! ### Stage Evaluation, Perturbed Stages, and Convex SSP Preservation -/

section StageEvaluation
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Recursive internal stages `Y_i` of a modified Shu–Osher tableau `M` computed over any real
module `E` by well-founded recursion on `i.1`. -/
def stages (M : ModifiedShuOsherTableau s) (F : E → E) (h : ℝ) (u : E) : Fin s → E
  | i =>
    M.v i • u +
      ∑ j : Fin s,
        if _ : j.val < i.val then
          M.alpha i j • M.stages F h u j + (h * M.beta i j) • F (M.stages F h u j)
        else 0
termination_by i => i.val

/-- Definitional unfolding of `ModifiedShuOsherTableau.stages`. -/
lemma stages_def (M : ModifiedShuOsherTableau s) (F : E → E) (h : ℝ) (u : E) :
    M.stages F h u = fun i ↦
      M.v i • u +
        ∑ j : Fin s,
          if j.val < i.val then
            M.alpha i j • M.stages F h u j + (h * M.beta i j) • F (M.stages F h u j)
          else 0 := by
  ext i
  conv_lhs => rw [stages]
  simp only [dite_eq_ite]

/-- Componentwise recursive formula for `ModifiedShuOsherTableau.stages`. -/
@[grind =] lemma stages_apply (M : ModifiedShuOsherTableau s) (F : E → E) (h : ℝ) (u : E)
    (i : Fin s) :
    M.stages F h u i =
      M.v i • u +
        ∑ j : Fin s,
          if j.val < i.val then
            M.alpha i j • M.stages F h u j + (h * M.beta i j) • F (M.stages F h u j)
          else 0 :=
  congrFun (M.stages_def F h u) i

/-- Stage `0` of `ModifiedShuOsherTableau.stages` always equals `M.v 0 • u`. -/
@[simp, grind =] lemma stages_zero_apply [NeZero s] (M : ModifiedShuOsherTableau s) (F : E → E)
    (h : ℝ) (u : E) : M.stages F h u 0 = M.v 0 • u := by
  rw [stages_apply]; simp

/-- Under `M.IsExplicit` and `M.HasRowSumOne`, stage `0` equals the initial state `u`. -/
theorem stages_zero [NeZero s] {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    (hRow : M.HasRowSumOne) (F : E → E) (h : ℝ) (u : E) : M.stages F h u 0 = u := by
  rw [stages_zero_apply, v_zero_eq_one hM hRow, one_smul]

/-- Unperturbed one-step output of a modified Shu–Osher tableau `M` over any real module `E`. -/
def step (M : ModifiedShuOsherTableau s) (F : E → E) (h : ℝ) (u : E) : E :=
  M.outV • u +
    ∑ j : Fin s, (M.outAlpha j • M.stages F h u j + (h * M.outBeta j) • F (M.stages F h u j))

/-- Definitional unfolding of `ModifiedShuOsherTableau.step`. -/
lemma step_def (M : ModifiedShuOsherTableau s) (F : E → E) (h : ℝ) (u : E) :
    M.step F h u =
      M.outV • u +
        ∑ j : Fin s,
          (M.outAlpha j • M.stages F h u j + (h * M.outBeta j) • F (M.stages F h u j)) := rfl

/-- Evaluation formula for `ModifiedShuOsherTableau.step`. -/
@[simp, grind =] lemma step_apply (M : ModifiedShuOsherTableau s) (F : E → E) (h : ℝ) (u : E) :
    M.step F h u =
      M.outV • u +
        ∑ j : Fin s,
          (M.outAlpha j • M.stages F h u j + (h * M.outBeta j) • F (M.stages F h u j)) := rfl

/-- Stage-perturbed internal stages `Ỹ_i` of a modified Shu–Osher tableau `M` with additive stage
perturbations `e : Fin s → E`. -/
def perturbedStages (M : ModifiedShuOsherTableau s) (F : E → E) (h : ℝ) (u : E)
    (e : Fin s → E) : Fin s → E
  | i =>
    M.v i • u +
      (∑ j : Fin s,
        if _ : j.val < i.val then
          M.alpha i j • M.perturbedStages F h u e j +
            (h * M.beta i j) • F (M.perturbedStages F h u e j)
        else 0) + e i
termination_by i => i.val

/-- Definitional unfolding of `ModifiedShuOsherTableau.perturbedStages`. -/
lemma perturbedStages_def (M : ModifiedShuOsherTableau s) (F : E → E) (h : ℝ) (u : E)
    (e : Fin s → E) :
    M.perturbedStages F h u e = fun i ↦
      M.v i • u +
        (∑ j : Fin s,
          if j.val < i.val then
            M.alpha i j • M.perturbedStages F h u e j +
              (h * M.beta i j) • F (M.perturbedStages F h u e j)
          else 0) + e i := by
  ext i
  conv_lhs => rw [perturbedStages]
  simp only [dite_eq_ite]

/-- Componentwise recursive formula for `ModifiedShuOsherTableau.perturbedStages`. -/
@[grind =] lemma perturbedStages_apply (M : ModifiedShuOsherTableau s) (F : E → E) (h : ℝ) (u : E)
    (e : Fin s → E) (i : Fin s) :
    M.perturbedStages F h u e i =
      M.v i • u +
        (∑ j : Fin s,
          if j.val < i.val then
            M.alpha i j • M.perturbedStages F h u e j +
              (h * M.beta i j) • F (M.perturbedStages F h u e j)
          else 0) + e i :=
  congrFun (M.perturbedStages_def F h u e) i

/-- Zero stage perturbation recovers `ModifiedShuOsherTableau.stages`. -/
@[simp, grind =] theorem perturbedStages_zero (M : ModifiedShuOsherTableau s) (F : E → E)
    (h : ℝ) (u : E) : M.perturbedStages F h u 0 = M.stages F h u := by
  ext i
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k →
      M.perturbedStages F h u 0 m = M.stages F h u m from hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [perturbedStages_apply, stages_apply, Pi.zero_apply, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < m.val
    · simp [hj, ih j.val (hm ▸ hj) j rfl]
    · simp [hj]

/-- Perturbed one-step output of a modified Shu–Osher tableau `M` with internal stage perturbations
`e : Fin s → E` and final readout perturbation `eOut : E`. -/
def perturbedStep (M : ModifiedShuOsherTableau s) (F : E → E) (h : ℝ) (u : E)
    (e : Fin s → E) (eOut : E) : E :=
  M.outV • u +
    (∑ j : Fin s,
      (M.outAlpha j • M.perturbedStages F h u e j +
        (h * M.outBeta j) • F (M.perturbedStages F h u e j))) + eOut

/-- Definitional unfolding of `ModifiedShuOsherTableau.perturbedStep`. -/
lemma perturbedStep_def (M : ModifiedShuOsherTableau s) (F : E → E) (h : ℝ) (u : E)
    (e : Fin s → E) (eOut : E) :
    M.perturbedStep F h u e eOut =
      M.outV • u +
        (∑ j : Fin s,
          (M.outAlpha j • M.perturbedStages F h u e j +
            (h * M.outBeta j) • F (M.perturbedStages F h u e j))) + eOut := rfl

/-- Evaluation formula for `ModifiedShuOsherTableau.perturbedStep`. -/
@[simp, grind =] lemma perturbedStep_apply (M : ModifiedShuOsherTableau s) (F : E → E) (h : ℝ)
    (u : E) (e : Fin s → E) (eOut : E) :
    M.perturbedStep F h u e eOut =
      M.outV • u +
        (∑ j : Fin s,
          (M.outAlpha j • M.perturbedStages F h u e j +
            (h * M.outBeta j) • F (M.perturbedStages F h u e j))) + eOut := rfl

/-- Zero internal and readout perturbations recover `ModifiedShuOsherTableau.step`. -/
@[grind =] theorem perturbedStep_zero (M : ModifiedShuOsherTableau s) (F : E → E)
    (h : ℝ) (u : E) : M.perturbedStep F h u 0 0 = M.step F h u := by
  simp [perturbedStep_apply, step_apply]

end StageEvaluation

section StrongStabilityPreservation
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma convex_combo_forwardEuler_le {J : E → ℝ} {F : E → E} {τ_FE h c0 : ℝ}
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ y : E, J (forwardEulerStep F τ y) ≤ J y)
    (hτ_FE : 0 ≤ τ_FE) (hh_nonneg : 0 ≤ h) (hh_le : h ≤ c0 * τ_FE)
    {v0 : ℝ} (hv0 : 0 ≤ v0) {α β : Fin s → ℝ}
    (hα : ∀ j : Fin s, 0 ≤ α j) (hβ : ∀ j : Fin s, 0 ≤ β j)
    (hcfl : ∀ j : Fin s, c0 * β j ≤ α j) (hsum : v0 + ∑ j : Fin s, α j = 1)
    {u : E} {Y : Fin s → E} (hY : ∀ j : Fin s, J (Y j) ≤ J u) :
    J (v0 • u + ∑ j : Fin s, (α j • Y j + (h * β j) • F (Y j))) ≤ J u := by
  let τ : Fin s → ℝ := fun j ↦ if α j = 0 then 0 else h * β j / α j
  have hterm : ∀ j : Fin s,
      α j • Y j + (h * β j) • F (Y j) = α j • forwardEulerStep F (τ j) (Y j) := fun j ↦ by
    by_cases hα0 : α j = 0
    · have hβ0 : h * β j = 0 := by
        have h1 : h * β j ≤ τ_FE * (c0 * β j) :=
          (mul_le_mul_of_nonneg_right hh_le (hβ j)).trans_eq (by ring)
        have h2 : τ_FE * (c0 * β j) ≤ 0 := by
          simpa [hα0] using mul_le_mul_of_nonneg_left (hcfl j) hτ_FE
        exact le_antisymm (h1.trans h2) (mul_nonneg hh_nonneg (hβ j))
      simp [τ, hα0, hβ0]
    · simp only [τ, hα0, ↓reduceIte, forwardEulerStep_apply, smul_add, smul_smul]
      rw [mul_div_cancel₀ _ hα0]
  let w : Option (Fin s) → E := fun | none => u | some j => forwardEulerStep F (τ j) (Y j)
  let wt : Option (Fin s) → ℝ := fun | none => v0 | some j => α j
  have hwt_nn : ∀ x ∈ (Finset.univ : Finset (Option (Fin s))), 0 ≤ wt x := fun x _ ↦
    match x with | none => hv0 | some j => hα j
  have hwt_sum : ∑ x : Option (Fin s), wt x = 1 := by simpa [wt] using hsum
  have hcombo : v0 • u + ∑ j : Fin s, (α j • Y j + (h * β j) • F (Y j)) =
      ∑ x : Option (Fin s), wt x • w x := by
    rw [Fintype.sum_option]
    exact congrArg (v0 • u + ·) (Finset.sum_congr rfl fun j _ ↦ hterm j)
  have hjensen := hJ.map_sum_le (p := w) hwt_nn hwt_sum (fun _ _ ↦ Set.mem_univ _)
  have hbound : ∑ x : Option (Fin s), wt x • J (w x) ≤ ∑ x : Option (Fin s), wt x • J u := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rcases x with _ | j
    · exact le_rfl
    · simp only [wt, w, smul_eq_mul]
      rcases (hα j).eq_or_lt with hα0 | hα_pos
      · simp [← hα0]
      · have hτ_mem : τ j ∈ Set.Icc 0 τ_FE := by
          simp only [τ, hα_pos.ne', ↓reduceIte, Set.mem_Icc]
          refine ⟨div_nonneg (mul_nonneg hh_nonneg (hβ j)) hα_pos.le,
            (div_le_iff₀ hα_pos).mpr ?_⟩
          calc
            h * β j ≤ (c0 * τ_FE) * β j := mul_le_mul_of_nonneg_right hh_le (hβ j)
            _ = τ_FE * (c0 * β j) := by ring
            _ ≤ τ_FE * α j := mul_le_mul_of_nonneg_left (hcfl j) hτ_FE
        exact mul_le_mul_of_nonneg_left ((hFE (τ j) hτ_mem (Y j)).trans (hY j)) hα_pos.le
  rw [hcombo]
  refine hjensen.trans (hbound.trans_eq ?_)
  simp_rw [smul_eq_mul, ← Finset.sum_mul, hwt_sum, one_mul]

/-- **Modified Shu–Osher Internal-Stage Strong Stability**: if `J : E → ℝ` is convex, forward
Euler stabilizes `J` on `[0, τ_FE]` (`0 ≤ τ_FE`), and `M` is explicit with row sums `1` and SSP
coefficient `c`, then for `0 ≤ h ≤ c * τ_FE` every internal stage satisfies
`J (M.stages F h u i) ≤ J u`. -/
theorem stages_convex_le_of_hasSSPCoeff {M : ModifiedShuOsherTableau s} {J : E → ℝ} {F : E → E}
    {τ_FE h c : ℝ} (hM : M.IsExplicit) (hRow : M.HasRowSumOne) (hSSP : M.HasSSPCoeff c)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ y : E, J (forwardEulerStep F τ y) ≤ J y)
    (hτ_FE : 0 ≤ τ_FE) (hh_nonneg : 0 ≤ h) (hh_le : h ≤ c * τ_FE) (u : E) (i : Fin s) :
    J (M.stages F h u i) ≤ J u := by
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k → J (M.stages F h u m) ≤ J u from hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [stages_apply]
    have hstage_eq :
        (∑ j : Fin s, if j.val < m.val then
            M.alpha m j • M.stages F h u j + (h * M.beta m j) • F (M.stages F h u j) else 0) =
          ∑ j : Fin s,
            (M.alpha m j • (if j.val < m.val then M.stages F h u j else u) +
              (h * M.beta m j) • F (if j.val < m.val then M.stages F h u j else u)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.val < m.val
      · simp [hj]
      · have hmj : m ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
        simp [hj, hM.1 m j hmj, hM.2 m j hmj]
    rw [hstage_eq]
    refine convex_combo_forwardEuler_le hJ hFE hτ_FE hh_nonneg hh_le (hSSP.2.1 m)
      (fun j ↦ (hSSP.2.2.2.1 m j).1) (fun j ↦ (hSSP.2.2.2.1 m j).2.1)
      (fun j ↦ (hSSP.2.2.2.1 m j).2.2) (hRow.1 m) fun j ↦ ?_
    by_cases hj : j.val < m.val
    · simpa [hj] using ih j.val (hm ▸ hj) j rfl
    · simp [hj]

/-- **Modified Shu–Osher Step Strong Stability**: under the hypotheses of
`stages_convex_le_of_hasSSPCoeff`, the output state satisfies `J (M.step F h u) ≤ J u`. -/
theorem step_convex_le_of_hasSSPCoeff {M : ModifiedShuOsherTableau s} {J : E → ℝ} {F : E → E}
    {τ_FE h c : ℝ} (hM : M.IsExplicit) (hRow : M.HasRowSumOne) (hSSP : M.HasSSPCoeff c)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ y : E, J (forwardEulerStep F τ y) ≤ J y)
    (hτ_FE : 0 ≤ τ_FE) (hh_nonneg : 0 ≤ h) (hh_le : h ≤ c * τ_FE) (u : E) :
    J (M.step F h u) ≤ J u := by
  rw [step_apply]
  exact convex_combo_forwardEuler_le hJ hFE hτ_FE hh_nonneg hh_le hSSP.2.2.1
    (fun j ↦ (hSSP.2.2.2.2 j).1) (fun j ↦ (hSSP.2.2.2.2 j).2.1)
    (fun j ↦ (hSSP.2.2.2.2 j).2.2) hRow.2
    (stages_convex_le_of_hasSSPCoeff hM hRow hSSP hJ hFE hτ_FE hh_nonneg hh_le u)

end StrongStabilityPreservation

/-! ### Butcher Tableau Conversion and Exact Equivalence -/

section ButcherConversion
variable {s : ℕ}

/-- Conversion of a modified Shu–Osher tableau `M` to its classical Butcher tableau
`A = (I - α)⁻¹ β`, `b = β_{S+1} + α_{S+1}ᵀ A`, `c = A 1`. -/
noncomputable def toButcherTableau (M : ModifiedShuOsherTableau s) : ButcherTableau s where
  matrix := (1 - M.alpha)⁻¹ * M.beta
  weights := M.outBeta + Matrix.vecMul M.outAlpha ((1 - M.alpha)⁻¹ * M.beta)
  nodes := ((1 - M.alpha)⁻¹ * M.beta) *ᵥ 1

/-- Definitional unfolding of `ModifiedShuOsherTableau.toButcherTableau`. -/
lemma toButcherTableau_def (M : ModifiedShuOsherTableau s) :
    M.toButcherTableau =
      ⟨(1 - M.alpha)⁻¹ * M.beta,
        M.outBeta + Matrix.vecMul M.outAlpha ((1 - M.alpha)⁻¹ * M.beta),
        ((1 - M.alpha)⁻¹ * M.beta) *ᵥ 1⟩ := rfl

/-- Matrix field of `M.toButcherTableau`. -/
@[simp, grind =] lemma toButcherTableau_matrix (M : ModifiedShuOsherTableau s) :
    M.toButcherTableau.matrix = (1 - M.alpha)⁻¹ * M.beta := rfl

/-- Weights field of `M.toButcherTableau`. -/
@[simp, grind =] lemma toButcherTableau_weights (M : ModifiedShuOsherTableau s) :
    M.toButcherTableau.weights =
      M.outBeta + Matrix.vecMul M.outAlpha ((1 - M.alpha)⁻¹ * M.beta) := rfl

/-- Nodes field of `M.toButcherTableau`. -/
@[simp, grind =] lemma toButcherTableau_nodes (M : ModifiedShuOsherTableau s) :
    M.toButcherTableau.nodes = ((1 - M.alpha)⁻¹ * M.beta) *ᵥ 1 := rfl

/-- If `M` is an explicit modified Shu–Osher tableau, then `M.toButcherTableau` is explicit. -/
theorem toButcherTableau_isExplicit {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit) :
    M.toButcherTableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff_isStrictlyLower, toButcherTableau_matrix]
  exact Matrix.isStrictlyLower_mul_lower
    (fun _ _ hij ↦ Matrix.isLower_inv_one_sub_of_isStrictlyLower hM.1 hij) hM.2

/-- For every modified Shu–Osher tableau `M`, `M.toButcherTableau` is node-consistent. -/
theorem toButcherTableau_isNodeConsistent (M : ModifiedShuOsherTableau s) :
    M.toButcherTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  simp [Matrix.mulVec, dotProduct]

section ModuleEquivalence
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma sum_smul_sum_smul {C D : Matrix (Fin s) (Fin s) ℝ} (X : Fin s → E) (i : Fin s) :
    (∑ k : Fin s, C i k • ∑ j : Fin s, D k j • X j) =
      ∑ j : Fin s, (C * D) i j • X j := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_smul]

private lemma explicitStages_toButcherTableau_eq {M : ModifiedShuOsherTableau s}
    (hM : M.IsExplicit) (F : E → E) (h : ℝ) (u : E) (j : Fin s) :
    M.toButcherTableau.explicitStages F h u j =
      u + ∑ k : Fin s, M.toButcherTableau.matrix j k •
        (h • F (M.toButcherTableau.explicitStages F h u k)) := by
  have hsol := ButcherTableau.isStageSolution_iff_forall.mp
    (M.toButcherTableau.isStageSolution_explicitStages (toButcherTableau_isExplicit hM) F h u) j
  rw [← hsol, Finset.smul_sum]
  exact congrArg (u + ·) (Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _)

private lemma eq_stages_of_stageEq {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    {F : E → E} {h : ℝ} {u : E} {Y : Fin s → E}
    (hY : ∀ i : Fin s,
      Y i = M.v i • u + ∑ j : Fin s, (M.alpha i j • Y j + (h * M.beta i j) • F (Y j))) :
    Y = M.stages F h u := by
  ext i
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k → Y m = M.stages F h u m from hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [hY m, stages_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < m.val
    · simp [hj, ih j.val (hm ▸ hj) j rfl]
    · have hmj : m ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
      simp [hj, hM.1 m j hmj, hM.2 m j hmj]

/-- Exact stage equivalence: for any explicit, row-sum-one modified Shu–Osher tableau `M`,
`M.stages F h u = M.toButcherTableau.explicitStages F h u` over every real module `E`. -/
theorem stages_eq_explicitStages_toButcherTableau {M : ModifiedShuOsherTableau s}
    (hM : M.IsExplicit) (hRow : M.HasRowSumOne) (F : E → E) (h : ℝ) (u : E) :
    M.stages F h u = M.toButcherTableau.explicitStages F h u := by
  symm
  have hinv : (1 - M.alpha) * (1 - M.alpha)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_one_sub_of_isStrictlyLower hM.1)
  have hmulA : (1 - M.alpha) * M.toButcherTableau.matrix = M.beta := by
    rw [toButcherTableau_matrix, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  refine eq_stages_of_stageEq hM fun i ↦ ?_
  have hleft : M.toButcherTableau.explicitStages F h u i -
      ∑ j : Fin s, M.alpha i j • M.toButcherTableau.explicitStages F h u j =
      ∑ j : Fin s, (1 - M.alpha) i j • M.toButcherTableau.explicitStages F h u j := by
    simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hright :
      (∑ j : Fin s, (1 - M.alpha) i j • M.toButcherTableau.explicitStages F h u j) =
        M.v i • u +
          ∑ k : Fin s, (h * M.beta i k) • F (M.toButcherTableau.explicitStages F h u k) := by
    calc
      (∑ j : Fin s, (1 - M.alpha) i j • M.toButcherTableau.explicitStages F h u j)
          = ∑ j : Fin s, (1 - M.alpha) i j •
              (u + ∑ k : Fin s, M.toButcherTableau.matrix j k •
                (h • F (M.toButcherTableau.explicitStages F h u k))) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [explicitStages_toButcherTableau_eq hM F h u j]
      _ = (∑ j : Fin s, (1 - M.alpha) i j) • u +
            ∑ k : Fin s, ((1 - M.alpha) * M.toButcherTableau.matrix) i k •
              (h • F (M.toButcherTableau.explicitStages F h u k)) := by
            simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, sum_smul_sum_smul]
      _ = M.v i • u +
            ∑ k : Fin s, (h * M.beta i k) • F (M.toButcherTableau.explicitStages F h u k) := by
            have hsum_v : (∑ j : Fin s, (1 - M.alpha) i j) = M.v i := by
              have h1 : (∑ j : Fin s, (1 : Matrix (Fin s) (Fin s) ℝ) i j) = 1 := by
                simp [Matrix.one_apply]
              simp_rw [Matrix.sub_apply, Finset.sum_sub_distrib, h1]
              linarith [hRow.1 i]
            rw [hsum_v, hmulA]
            exact congrArg (M.v i • u + ·)
              (Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm])
  have hfinal := eq_add_of_sub_eq (hleft.trans hright)
  rw [hfinal, add_assoc, add_comm (∑ k : Fin s, _), ← Finset.sum_add_distrib]

/-- Exact step equivalence: for any explicit, row-sum-one modified Shu–Osher tableau `M`,
`M.step F h u = M.toButcherTableau.explicitStep F h u` over every real module `E`. -/
theorem step_eq_explicitStep_toButcherTableau {M : ModifiedShuOsherTableau s}
    (hM : M.IsExplicit) (hRow : M.HasRowSumOne) (F : E → E) (h : ℝ) (u : E) :
    M.step F h u = M.toButcherTableau.explicitStep F h u := by
  rw [step_apply, stages_eq_explicitStages_toButcherTableau hM hRow,
    ButcherTableau.explicitStep_eq_add_smul, toButcherTableau_weights]
  have hsum_alpha :
      (∑ j : Fin s, M.outAlpha j • M.toButcherTableau.explicitStages F h u j) =
        (∑ j : Fin s, M.outAlpha j) • u +
          ∑ k : Fin s, (M.outAlpha ᵥ* M.toButcherTableau.matrix) k •
            (h • F (M.toButcherTableau.explicitStages F h u k)) := by
    calc
      (∑ j : Fin s, M.outAlpha j • M.toButcherTableau.explicitStages F h u j)
          = ∑ j : Fin s, M.outAlpha j •
              (u + ∑ k : Fin s, M.toButcherTableau.matrix j k •
                (h • F (M.toButcherTableau.explicitStages F h u k))) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [explicitStages_toButcherTableau_eq hM F h u j]
      _ = (∑ j : Fin s, M.outAlpha j) • u +
            ∑ k : Fin s, (M.outAlpha ᵥ* M.toButcherTableau.matrix) k •
              (h • F (M.toButcherTableau.explicitStages F h u k)) := by
            simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.smul_sum,
              smul_smul]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.vecMul_eq_sum, Finset.sum_apply]
            simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.sum_smul, mul_assoc]
  rw [Finset.sum_add_distrib, hsum_alpha]
  have hu : M.outV • u + (∑ j : Fin s, M.outAlpha j) • u = u := by
    rw [← add_smul, hRow.2, one_smul]
  have hF :
      (∑ k : Fin s, (M.outAlpha ᵥ* M.toButcherTableau.matrix) k •
            (h • F (M.toButcherTableau.explicitStages F h u k))) +
          ∑ j : Fin s, (h * M.outBeta j) • F (M.toButcherTableau.explicitStages F h u j) =
        h • ∑ k : Fin s, (M.outBeta k + (M.outAlpha ᵥ* M.toButcherTableau.matrix) k) •
          F (M.toButcherTableau.explicitStages F h u k) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [smul_smul, ← add_smul]
    exact congrArg (· • F (M.toButcherTableau.explicitStages F h u k)) (by ring)
  calc
    M.outV • u + ((∑ j : Fin s, M.outAlpha j) • u +
        ∑ k : Fin s, (M.outAlpha ᵥ* M.toButcherTableau.matrix) k •
          (h • F (M.toButcherTableau.explicitStages F h u k)) +
        ∑ j : Fin s, (h * M.outBeta j) • F (M.toButcherTableau.explicitStages F h u j))
        = (M.outV • u + (∑ j : Fin s, M.outAlpha j) • u) +
            ((∑ k : Fin s, (M.outAlpha ᵥ* M.toButcherTableau.matrix) k •
              (h • F (M.toButcherTableau.explicitStages F h u k))) +
              ∑ j : Fin s, (h * M.outBeta j) •
                F (M.toButcherTableau.explicitStages F h u j)) := by abel
    _ = u + h • ∑ k : Fin s, (M.outBeta k + (M.outAlpha ᵥ* M.toButcherTableau.matrix) k) •
          F (M.toButcherTableau.explicitStages F h u k) := by rw [hu, hF]

end ModuleEquivalence

end ButcherConversion

/-! ### Complex Linear Internal Stability Functions and Perturbation Estimates -/

section InternalStability
variable {s : ℕ}

/-- Complex internal-stage resolvent matrix `(1 - α - z β)⁻¹` of a modified Shu–Osher
tableau `M` at `z : ℂ`. -/
noncomputable def internalStabilityMatrix (M : ModifiedShuOsherTableau s) (z : ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  (1 - M.alpha.map Complex.ofReal - z • M.beta.map Complex.ofReal)⁻¹

/-- Definitional unfolding of `ModifiedShuOsherTableau.internalStabilityMatrix`. -/
lemma internalStabilityMatrix_def (M : ModifiedShuOsherTableau s) (z : ℂ) :
    M.internalStabilityMatrix z =
      (1 - M.alpha.map Complex.ofReal - z • M.beta.map Complex.ofReal)⁻¹ := rfl

/-- Complex internal-stability amplification vector
`p(z) = (α_{S+1} + z β_{S+1})ᵀ (1 - α - z β)⁻¹` of a modified Shu–Osher tableau `M` at `z : ℂ`. -/
noncomputable def internalStabilityVec (M : ModifiedShuOsherTableau s) (z : ℂ) : Fin s → ℂ :=
  Matrix.vecMul (fun j ↦ (M.outAlpha j : ℂ) + z * (M.outBeta j : ℂ))
    (1 - M.alpha.map Complex.ofReal - z • M.beta.map Complex.ofReal)⁻¹

/-- Definitional unfolding of `ModifiedShuOsherTableau.internalStabilityVec`. -/
lemma internalStabilityVec_def (M : ModifiedShuOsherTableau s) (z : ℂ) :
    M.internalStabilityVec z =
      Matrix.vecMul (fun j ↦ (M.outAlpha j : ℂ) + z * (M.outBeta j : ℂ))
        (1 - M.alpha.map Complex.ofReal - z • M.beta.map Complex.ofReal)⁻¹ := rfl

/-- Componentwise formula for `ModifiedShuOsherTableau.internalStabilityVec`. -/
@[grind =] lemma internalStabilityVec_apply (M : ModifiedShuOsherTableau s) (z : ℂ)
    (j : Fin s) :
    M.internalStabilityVec z j =
      ∑ i : Fin s, ((M.outAlpha i : ℂ) + z * (M.outBeta i : ℂ)) *
        M.internalStabilityMatrix z i j := by
  rw [internalStabilityVec_def, Matrix.vecMul_eq_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, internalStabilityMatrix_def]

private lemma isStrictlyLower_complex_pencil_pert {M : ModifiedShuOsherTableau s}
    (hM : M.IsExplicit) (z : ℂ) :
    (M.alpha.map Complex.ofReal + z • M.beta.map Complex.ofReal).IsStrictlyLower :=
  (hM.1.map Complex.ofReal_zero).add ((hM.2.map Complex.ofReal_zero).smul z)

/-- For an explicit modified Shu–Osher tableau `M`, the complex stage stability matrix
`1 - α - z β` has determinant `1` for every `z : ℂ`. -/
theorem det_internalStabilityPencil_eq_one {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    (z : ℂ) :
    (1 - M.alpha.map Complex.ofReal - z • M.beta.map Complex.ofReal).det = 1 := by
  rw [sub_sub]
  exact Matrix.det_one_sub_eq_one_of_isStrictlyLower (isStrictlyLower_complex_pencil_pert hM z)

/-- For an explicit modified Shu–Osher tableau `M`, `(1 - α - z β).det` is a unit in `ℂ`. -/
theorem isUnit_det_internalStabilityPencil {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    (z : ℂ) :
    IsUnit (1 - M.alpha.map Complex.ofReal - z • M.beta.map Complex.ofReal).det := by
  rw [det_internalStabilityPencil_eq_one hM z]
  exact isUnit_one

/-- Exact finite Neumann expansion of `M.internalStabilityMatrix z` for explicit `M`. -/
theorem internalStabilityMatrix_eq_sum_pow {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    (z : ℂ) :
    M.internalStabilityMatrix z =
      ∑ k ∈ Finset.range s, (M.alpha.map Complex.ofReal + z • M.beta.map Complex.ofReal) ^ k := by
  rw [internalStabilityMatrix_def, sub_sub]
  exact Matrix.inv_one_sub_eq_sum_pow_of_isStrictlyLower (isStrictlyLower_complex_pencil_pert hM z)

/-- Left inverse identity `(1 - α - z β) * M.internalStabilityMatrix z = 1` for explicit `M`. -/
theorem mul_internalStabilityMatrix {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    (z : ℂ) :
    (1 - M.alpha.map Complex.ofReal - z • M.beta.map Complex.ofReal) *
      M.internalStabilityMatrix z = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_internalStabilityPencil hM z)

/-- Right inverse identity `M.internalStabilityMatrix z * (1 - α - z β) = 1` for explicit `M`. -/
theorem internalStabilityMatrix_mul {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    (z : ℂ) :
    M.internalStabilityMatrix z *
      (1 - M.alpha.map Complex.ofReal - z • M.beta.map Complex.ofReal) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_internalStabilityPencil hM z)

private lemma map_ofReal_mul (A B : Matrix (Fin s) (Fin s) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_one :
    (1 : Matrix (Fin s) (Fin s) ℝ).map Complex.ofReal = (1 : Matrix (Fin s) (Fin s) ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- **Relation to the Linear Stability Function**: for every explicit, row-sum-one modified
Shu–Osher tableau `M` and every `z : ℂ`,
`p(z) ⬝ᵥ v + v_{S+1} = R_{M.toButcherTableau}(z)`. -/
theorem internalStabilityVec_dotProduct_v_add_outV_eq_stabilityFunction
    {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit) (hRow : M.HasRowSumOne) (z : ℂ) :
    (M.internalStabilityVec z ⬝ᵥ fun i ↦ (M.v i : ℂ)) + (M.outV : ℂ) =
      M.toButcherTableau.stabilityFunction z := by
  let T := M.toButcherTableau
  have hT_sl : T.matrix.IsStrictlyLower :=
    ButcherTableau.isExplicit_iff_isStrictlyLower.mp (toButcherTableau_isExplicit hM)
  have hz_sl : (z • T.complexMatrix).IsStrictlyLower := by
    refine Matrix.IsStrictlyLower.smul z ?_
    rw [ButcherTableau.complexMatrix_def]
    exact hT_sl.map Complex.ofReal_zero
  have hdet_pencil : (T.stabilityPencil z).det = 1 := by
    rw [ButcherTableau.stabilityPencil_def]
    exact Matrix.det_one_sub_eq_one_of_isStrictlyLower hz_sl
  rw [ButcherTableau.stabilityFunction_of_det_ne_zero T (by rw [hdet_pencil]; exact one_ne_zero)]
  let A_C : Matrix (Fin s) (Fin s) ℂ := M.alpha.map Complex.ofReal
  let B_C : Matrix (Fin s) (Fin s) ℂ := M.beta.map Complex.ofReal
  let P : Matrix (Fin s) (Fin s) ℂ := 1 - A_C - z • B_C
  have hinv_alpha : ((1 - M.alpha)⁻¹).map Complex.ofReal = (1 - A_C)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    have h1a : (1 - M.alpha).map Complex.ofReal = 1 - A_C := by
      ext i j; by_cases hij : i = j <;> simp [A_C, hij]
    rw [← h1a, ← map_ofReal_mul,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_one_sub_of_isStrictlyLower hM.1), map_ofReal_one]
  have hT_mat : T.complexMatrix = (1 - A_C)⁻¹ * B_C := by
    rw [ButcherTableau.complexMatrix_def]
    change ((1 - M.alpha)⁻¹ * M.beta).map Complex.ofReal = (1 - A_C)⁻¹ * B_C
    rw [map_ofReal_mul, hinv_alpha]
  have h1A_inv : (1 - A_C) * (1 - A_C)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_one_sub_of_isStrictlyLower
      (hM.1.map Complex.ofReal_zero))
  have hprod_P : (1 - A_C) * T.stabilityPencil z = P := by
    rw [ButcherTableau.stabilityPencil_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      hT_mat, ← Matrix.mul_assoc, h1A_inv, Matrix.one_mul]
  have hT_inv : (T.stabilityPencil z)⁻¹ = P⁻¹ * (1 - A_C) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.mul_assoc, hprod_P,
      Matrix.nonsing_inv_mul _ (isUnit_det_internalStabilityPencil hM z)]
  have hv_eq : (1 - A_C) *ᵥ (1 : Fin s → ℂ) = fun i ↦ (M.v i : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    have hrow_c : (M.v i : ℂ) + ∑ j : Fin s, (M.alpha i j : ℂ) = 1 := by exact_mod_cast hRow.1 i
    simp only [Pi.sub_apply, Pi.one_apply, Matrix.mulVec, dotProduct, mul_one, A_C,
      Matrix.map_apply]
    exact (eq_sub_of_add_eq hrow_c).symm
  let w : Fin s → ℂ := (T.stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ)
  have hw_eq : w = P⁻¹ *ᵥ fun i ↦ (M.v i : ℂ) := by
    dsimp only [w]
    rw [hT_inv, ← Matrix.mulVec_mulVec, hv_eq]
  have h1_eq : (1 : Fin s → ℂ) = w - z • (T.complexMatrix *ᵥ w) := by
    have hp : T.stabilityPencil z *ᵥ w = 1 := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (by rw [hdet_pencil]; exact isUnit_one),
        Matrix.one_mulVec]
    rw [← hp, ButcherTableau.stabilityPencil_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
  let outA_C : Fin s → ℂ := fun j ↦ (M.outAlpha j : ℂ)
  let outB_C : Fin s → ℂ := fun j ↦ (M.outBeta j : ℂ)
  have houtA_dot : outA_C ⬝ᵥ (1 : Fin s → ℂ) =
      outA_C ⬝ᵥ w - z * (Matrix.vecMul outA_C T.complexMatrix ⬝ᵥ w) := by
    conv_lhs => rw [h1_eq]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nth_rw 2 [Matrix.dotProduct_mulVec]
  have houtA_one : (M.outV : ℂ) + outA_C ⬝ᵥ (1 : Fin s → ℂ) = 1 := by
    have hrow2 : (M.outV : ℂ) + ∑ j : Fin s, (M.outAlpha j : ℂ) = 1 := by exact_mod_cast hRow.2
    simpa [outA_C, dotProduct] using hrow2
  have hweights_eq : T.complexWeights = outB_C + Matrix.vecMul outA_C T.complexMatrix := by
    ext j
    simp [T, ButcherTableau.complexWeights_apply, toButcherTableau_weights, outB_C, outA_C,
      Matrix.vecMul_eq_sum]
  have hstab_lhs : (M.internalStabilityVec z ⬝ᵥ fun i ↦ (M.v i : ℂ)) + (M.outV : ℂ) =
      (outA_C + z • outB_C) ⬝ᵥ w + (M.outV : ℂ) := by
    rw [internalStabilityVec_def, ← Matrix.dotProduct_mulVec]
    change ((outA_C + z • outB_C) ⬝ᵥ (P⁻¹ *ᵥ fun i ↦ (M.v i : ℂ))) + (M.outV : ℂ) = _
    rw [hw_eq]
  rw [hstab_lhs, add_dotProduct, smul_dotProduct, smul_eq_mul, hweights_eq, add_dotProduct]
  linear_combination houtA_one - houtA_dot

end InternalStability

section PerturbationNormed
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma real_smul_add_real_beta_smul (a r b : ℝ) (μ : ℂ) (x y : E) :
    (a • x + (r * b) • (μ • x)) - (a • y + (r * b) • (μ • y)) =
      ((a : ℂ) + (r : ℂ) * μ * (b : ℂ)) • (x - y) := by
  rw [← Complex.coe_smul a, ← Complex.coe_smul a, ← Complex.coe_smul (r * b),
    ← Complex.coe_smul (r * b), smul_smul, smul_smul]
  push_cast
  rw [show ((r : ℂ) * (b : ℂ) * μ) = (r : ℂ) * μ * (b : ℂ) by ring, add_smul, smul_sub, smul_sub]
  abel

/-- Exact internal-stage perturbation formula on complex normed spaces for `F = fun y ↦ μ • y`:
`M.perturbedStages F h u e k - M.stages F h u k = ∑ i : Fin s, (1 - α - h μ β)⁻¹_{k, i} • e_i`. -/
theorem perturbedStages_sub_stages_eq {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    (μ : ℂ) (h : ℝ) (u : E) (e : Fin s → E) (k : Fin s) :
    M.perturbedStages (fun y ↦ μ • y) h u e k - M.stages (fun y ↦ μ • y) h u k =
      ∑ i : Fin s, M.internalStabilityMatrix (h * μ) k i • e i := by
  let F : E → E := fun y ↦ μ • y
  let z : ℂ := (h : ℂ) * μ
  let P : Matrix (Fin s) (Fin s) ℂ :=
    1 - M.alpha.map Complex.ofReal - z • M.beta.map Complex.ofReal
  let δ : Fin s → E := fun i ↦ M.perturbedStages F h u e i - M.stages F h u i
  have hδ : ∀ i : Fin s, (∑ j : Fin s, P i j • δ j) = e i := fun i ↦ by
    have hrec : δ i =
        (∑ j : Fin s, ((M.alpha i j : ℂ) + z * (M.beta i j : ℂ)) • δ j) + e i := by
      dsimp only [δ]
      rw [perturbedStages_apply, stages_apply]
      have hdiff_sum :
          (∑ j : Fin s, if j.val < i.val then
              M.alpha i j • M.perturbedStages F h u e j +
                (h * M.beta i j) • F (M.perturbedStages F h u e j)
            else 0) -
          (∑ j : Fin s, if j.val < i.val then
              M.alpha i j • M.stages F h u j +
                (h * M.beta i j) • F (M.stages F h u j)
            else 0) =
          ∑ j : Fin s, ((M.alpha i j : ℂ) + z * (M.beta i j : ℂ)) • δ j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.val < i.val
        · simp only [hj, ↓reduceIte, F, δ, z]
          exact real_smul_add_real_beta_smul (M.alpha i j) h (M.beta i j) μ _ _
        · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
          simp [hj, hM.1 i j hij, hM.2 i j hij]
      rw [← hdiff_sum]
      abel
    have hP_sum : (∑ j : Fin s, P i j • δ j) =
        δ i - ∑ j : Fin s, ((M.alpha i j : ℂ) + z * (M.beta i j : ℂ)) • δ j := by
      simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, sub_smul,
        Finset.sum_sub_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, add_smul, Finset.sum_add_distrib]
      abel
    rw [hP_sum, hrec]
    abel
  have hmul := internalStabilityMatrix_mul hM z
  calc
    δ k = ∑ j : Fin s, (1 : Matrix (Fin s) (Fin s) ℂ) k j • δ j := by simp [Matrix.one_apply]
    _ = ∑ j : Fin s, (M.internalStabilityMatrix z * P) k j • δ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← hmul]
    _ = ∑ j : Fin s, (∑ i : Fin s, M.internalStabilityMatrix z k i * P i j) • δ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply]
    _ = ∑ i : Fin s, M.internalStabilityMatrix z k i • ∑ j : Fin s, P i j • δ j := by
        simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
    _ = ∑ i : Fin s, M.internalStabilityMatrix z k i • e i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hδ i]

/-- **Ketcheson Internal-Stability Perturbation Identity**: for an explicit modified Shu–Osher
tableau `M` applied to `F = fun y ↦ μ • y` (`μ : ℂ`) with real step `h`, the step error equals
`(∑ j, M.internalStabilityVec (h * μ) j • e j) + eOut`. -/
theorem perturbedStep_sub_step_eq {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    (μ : ℂ) (h : ℝ) (u : E) (e : Fin s → E) (eOut : E) :
    M.perturbedStep (fun y ↦ μ • y) h u e eOut - M.step (fun y ↦ μ • y) h u =
      (∑ j : Fin s, M.internalStabilityVec (h * μ) j • e j) + eOut := by
  let F : E → E := fun y ↦ μ • y
  let z : ℂ := (h : ℂ) * μ
  let δ : Fin s → E := fun k ↦ M.perturbedStages F h u e k - M.stages F h u k
  have hsum :
      (∑ k : Fin s, (M.outAlpha k • M.perturbedStages F h u e k +
          (h * M.outBeta k) • F (M.perturbedStages F h u e k))) -
        (∑ k : Fin s, (M.outAlpha k • M.stages F h u k +
          (h * M.outBeta k) • F (M.stages F h u k))) =
        ∑ k : Fin s, ((M.outAlpha k : ℂ) + z * (M.outBeta k : ℂ)) • δ k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact real_smul_add_real_beta_smul (M.outAlpha k) h (M.outBeta k) μ _ _
  have hdiff : M.perturbedStep F h u e eOut - M.step F h u =
      (∑ k : Fin s, ((M.outAlpha k : ℂ) + z * (M.outBeta k : ℂ)) • δ k) + eOut := by
    rw [perturbedStep_apply, step_apply, ← hsum]
    abel
  rw [hdiff]
  congr 1
  calc
    (∑ k : Fin s, ((M.outAlpha k : ℂ) + z * (M.outBeta k : ℂ)) • δ k)
        = ∑ k : Fin s, ((M.outAlpha k : ℂ) + z * (M.outBeta k : ℂ)) •
            ∑ j : Fin s, M.internalStabilityMatrix z k j • e j :=
          Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [δ, F]
            rw [perturbedStages_sub_stages_eq hM μ h u e k]
    _ = ∑ j : Fin s, M.internalStabilityVec z j • e j := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [internalStabilityVec_apply, Finset.sum_smul]

/-- **Ketcheson Internal-Stability Norm Estimate**: under the hypotheses of
`perturbedStep_sub_step_eq`, the step error is bounded by
`(∑ j, ‖M.internalStabilityVec (h * μ) j‖ * ‖e j‖) + ‖eOut‖`. -/
theorem norm_perturbedStep_sub_step_le {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    (μ : ℂ) (h : ℝ) (u : E) (e : Fin s → E) (eOut : E) :
    ‖M.perturbedStep (fun y ↦ μ • y) h u e eOut - M.step (fun y ↦ μ • y) h u‖ ≤
      (∑ j : Fin s, ‖M.internalStabilityVec (h * μ) j‖ * ‖e j‖) + ‖eOut‖ := by
  rw [perturbedStep_sub_step_eq hM μ h u e eOut]
  refine (norm_add_le _ _).trans ?_
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul]

end PerturbationNormed

end ModifiedShuOsherTableau

/-! ### Canonical `shuOsherRK3Modified` Witness and Non-SSP Separation -/

section CanonicalWitnesses

/-- The canonical 3-stage, 3rd-order Strong Stability Preserving Runge–Kutta scheme in modified
Shu–Osher form (`v = (1, 0, 3/4)`, `outV = 1/3`, `α_{10} = β_{10} = 1`, `α_{21} = β_{21} = 1/4`,
`α_{32} = β_{32} = 2/3`). -/
noncomputable def shuOsherRK3Modified : ModifiedShuOsherTableau 3 where
  alpha := Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 | 2, 1 => 1 / 4 | _, _ => 0
  beta := Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 | 2, 1 => 1 / 4 | _, _ => 0
  v := fun i ↦ match i.val with | 0 => 1 | 1 => 0 | _ => 3 / 4
  outAlpha := fun j ↦ match j.val with | 2 => 2 / 3 | _ => 0
  outBeta := fun j ↦ match j.val with | 2 => 2 / 3 | _ => 0
  outV := 1 / 3

/-- Definitional unfolding of `shuOsherRK3Modified`. -/
lemma shuOsherRK3Modified_def : shuOsherRK3Modified =
    ⟨Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 | 2, 1 => 1 / 4 | _, _ => 0,
      Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 | 2, 1 => 1 / 4 | _, _ => 0,
      fun i ↦ match i.val with | 0 => 1 | 1 => 0 | _ => 3 / 4,
      fun j ↦ match j.val with | 2 => 2 / 3 | _ => 0,
      fun j ↦ match j.val with | 2 => 2 / 3 | _ => 0,
      1 / 3⟩ := rfl

@[simp, grind =] lemma shuOsherRK3Modified_alpha_of_le {i j : Fin 3} (hij : i ≤ j) :
    shuOsherRK3Modified.alpha i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [shuOsherRK3Modified]

@[simp, grind =] lemma shuOsherRK3Modified_beta_of_le {i j : Fin 3} (hij : i ≤ j) :
    shuOsherRK3Modified.beta i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [shuOsherRK3Modified]

@[simp, grind =] lemma shuOsherRK3Modified_alpha_one_zero :
    shuOsherRK3Modified.alpha 1 0 = 1 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_alpha_two_zero :
    shuOsherRK3Modified.alpha 2 0 = 0 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_alpha_two_one :
    shuOsherRK3Modified.alpha 2 1 = 1 / 4 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_beta_one_zero :
    shuOsherRK3Modified.beta 1 0 = 1 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_beta_two_zero :
    shuOsherRK3Modified.beta 2 0 = 0 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_beta_two_one :
    shuOsherRK3Modified.beta 2 1 = 1 / 4 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_v_zero : shuOsherRK3Modified.v 0 = 1 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_v_one : shuOsherRK3Modified.v 1 = 0 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_v_two : shuOsherRK3Modified.v 2 = 3 / 4 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_outAlpha_zero :
    shuOsherRK3Modified.outAlpha 0 = 0 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_outAlpha_one :
    shuOsherRK3Modified.outAlpha 1 = 0 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_outAlpha_two :
    shuOsherRK3Modified.outAlpha 2 = 2 / 3 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_outBeta_zero :
    shuOsherRK3Modified.outBeta 0 = 0 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_outBeta_one :
    shuOsherRK3Modified.outBeta 1 = 0 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_outBeta_two :
    shuOsherRK3Modified.outBeta 2 = 2 / 3 := rfl

@[simp, grind =] lemma shuOsherRK3Modified_outV : shuOsherRK3Modified.outV = 1 / 3 := rfl

/-- `shuOsherRK3Modified` is explicit. -/
theorem shuOsherRK3Modified_isExplicit : shuOsherRK3Modified.IsExplicit :=
  ⟨fun _ _ hij ↦ shuOsherRK3Modified_alpha_of_le hij,
    fun _ _ hij ↦ shuOsherRK3Modified_beta_of_le hij⟩

/-- `shuOsherRK3Modified` has stage and output row sums equal to `1`. -/
theorem shuOsherRK3Modified_hasRowSumOne : shuOsherRK3Modified.HasRowSumOne := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_three]; fin_cases i <;> norm_num
  · rw [Fin.sum_univ_three]; norm_num

/-- `shuOsherRK3Modified` has optimal SSP CFL coefficient `c = 1`. -/
theorem shuOsherRK3Modified_hasSSPCoeff_one : shuOsherRK3Modified.HasSSPCoeff 1 := by
  refine ⟨zero_le_one, fun i ↦ ?_, by norm_num, fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> fin_cases j <;> norm_num [shuOsherRK3Modified]
  · fin_cases j <;> norm_num

/-- Optimality of the CFL coefficient `c = 1`: `shuOsherRK3Modified` violates `HasSSPCoeff c` for
every `c > 1`. -/
theorem not_shuOsherRK3Modified_hasSSPCoeff_of_one_lt {c : ℝ} (hc : 1 < c) :
    ¬ shuOsherRK3Modified.HasSSPCoeff c := by
  intro hssp
  have hle := (hssp.2.2.2.1 1 0).2.2
  simp only [shuOsherRK3Modified_beta_one_zero, shuOsherRK3Modified_alpha_one_zero, mul_one] at hle
  linarith

private lemma shuOsherRK3Modified_inv_one_sub_alpha :
    (1 - shuOsherRK3Modified.alpha)⁻¹ =
      Matrix.of fun i j : Fin 3 ↦ match i.val, j.val with
        | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 / 4 | 2, 1 => 1 / 4 | 2, 2 => 1
        | _, _ => 0 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [shuOsherRK3Modified, Matrix.one_apply]

/-- Converting `shuOsherRK3Modified` to a Butcher tableau recovers `shuOsherRK3Tableau`
identically. -/
theorem shuOsherRK3Modified_toButcherTableau :
    shuOsherRK3Modified.toButcherTableau = shuOsherRK3Tableau := by
  ext i j
  · rw [ModifiedShuOsherTableau.toButcherTableau_matrix, shuOsherRK3Modified_inv_one_sub_alpha,
      Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [shuOsherRK3Modified, shuOsherRK3Tableau_matrix_one_zero,
        shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
        shuOsherRK3Tableau_matrix_of_le]
  · rw [ModifiedShuOsherTableau.toButcherTableau_weights, Pi.add_apply, Matrix.vecMul_eq_sum,
      Fin.sum_univ_three, shuOsherRK3Modified_inv_one_sub_alpha]
    fin_cases i <;>
      simp [shuOsherRK3Modified, Matrix.mul_apply, Fin.sum_univ_three,
        shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
        shuOsherRK3Tableau_weights_two]
    all_goals norm_num
  · rw [ModifiedShuOsherTableau.toButcherTableau_nodes, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, shuOsherRK3Modified_inv_one_sub_alpha]
    fin_cases i <;>
      simp [shuOsherRK3Modified, Matrix.mul_apply, Fin.sum_univ_three,
        shuOsherRK3Tableau_nodes_zero, shuOsherRK3Tableau_nodes_one,
        shuOsherRK3Tableau_nodes_two]
    norm_num

/-- For every real module `E`, vector field `F : E → E`, step `h : ℝ`, and initial state `u : E`,
`shuOsherRK3Modified.step F h u` coincides identically with `shuOsherStages ... 3`. -/
theorem shuOsherRK3Modified_step_eq_shuOsherStages {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (h : ℝ) (u : E) :
    shuOsherRK3Modified.step F h u =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F h u 3 := by
  rw [ModifiedShuOsherTableau.step_eq_explicitStep_toButcherTableau
      shuOsherRK3Modified_isExplicit shuOsherRK3Modified_hasRowSumOne,
    shuOsherRK3Modified_toButcherTableau, shuOsherStages_three_eq_stageOut]
  change shuOsherRK3Tableau.stageOut F h u (shuOsherRK3Tableau.explicitStages F h u) =
    shuOsherRK3Tableau.stageOut F h u _
  congr 1
  exact (shuOsherRK3Tableau.eq_explicitStages_of_isStageSolution shuOsherRK3Tableau_isExplicit
    (shuOsherRK3Tableau_isStageSolution F h u)).symm

private lemma shuOsherRK3Modified_internalStabilityMatrix_eq (z : ℂ) :
    shuOsherRK3Modified.internalStabilityMatrix z =
      Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => 1
        | 1, 0 => 1 + z
        | 1, 1 => 1
        | 2, 0 => (1 + z) ^ 2 / 4
        | 2, 1 => (1 + z) / 4
        | 2, 2 => 1
        | _, _ => 0 := by
  rw [ModifiedShuOsherTableau.internalStabilityMatrix_def]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [shuOsherRK3Modified] <;> ring

private lemma shuOsherRK3Modified_internalStabilityVec_eval (z : ℂ) (j : Fin 3) :
    shuOsherRK3Modified.internalStabilityVec z j =
      (2 / 3 : ℂ) * (1 + z) * shuOsherRK3Modified.internalStabilityMatrix z 2 j := by
  rw [ModifiedShuOsherTableau.internalStabilityVec_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, shuOsherRK3Modified_outAlpha_zero, shuOsherRK3Modified_outBeta_zero,
    shuOsherRK3Modified_outAlpha_one, shuOsherRK3Modified_outBeta_one,
    shuOsherRK3Modified_outAlpha_two, shuOsherRK3Modified_outBeta_two,
    Complex.ofReal_zero, mul_zero, add_zero, zero_mul, zero_add]
  push_cast
  ring

/-- Exact component `0` of `shuOsherRK3Modified.internalStabilityVec z`: `(1 + z) ^ 3 / 6`. -/
@[simp, grind =] theorem shuOsherRK3Modified_internalStabilityVec_zero (z : ℂ) :
    shuOsherRK3Modified.internalStabilityVec z 0 = (1 + z) ^ 3 / 6 := by
  rw [shuOsherRK3Modified_internalStabilityVec_eval,
    shuOsherRK3Modified_internalStabilityMatrix_eq]
  simp; ring

/-- Exact component `1` of `shuOsherRK3Modified.internalStabilityVec z`: `(1 + z) ^ 2 / 6`. -/
@[simp, grind =] theorem shuOsherRK3Modified_internalStabilityVec_one (z : ℂ) :
    shuOsherRK3Modified.internalStabilityVec z 1 = (1 + z) ^ 2 / 6 := by
  rw [shuOsherRK3Modified_internalStabilityVec_eval,
    shuOsherRK3Modified_internalStabilityMatrix_eq]
  simp; ring

/-- Exact component `2` of `shuOsherRK3Modified.internalStabilityVec z`: `2 * (1 + z) / 3`. -/
@[simp, grind =] theorem shuOsherRK3Modified_internalStabilityVec_two (z : ℂ) :
    shuOsherRK3Modified.internalStabilityVec z 2 = 2 * (1 + z) / 3 := by
  rw [shuOsherRK3Modified_internalStabilityVec_eval,
    shuOsherRK3Modified_internalStabilityMatrix_eq]
  simp; ring

/-- Exact annihilation of the internal stability vector of `shuOsherRK3Modified` at `z = -1`. -/
theorem shuOsherRK3Modified_internalStabilityVec_neg_one :
    shuOsherRK3Modified.internalStabilityVec (-1) = 0 := by
  ext j; fin_cases j <;> simp

/-- **Internal-Stability Amplification and Damping Witness**: on every nontrivial complex normed
space `E`, perturbing stage `0` of `shuOsherRK3Modified` by `e₀ ≠ 0` amplifies the output error by
`4 / 3 > 1` at `h = 1, μ = 1`, whereas at `h = 1, μ = -1` internal stage perturbations vanish
completely from the step output (`perturbedStep - step = eOut`). -/
theorem shuOsherRK3Modified_internal_perturbation_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Nontrivial E] (u eOut : E) :
    ∃ e₀ : E, e₀ ≠ 0 ∧
      let e : Fin 3 → E := fun j ↦ if j = 0 then e₀ else 0
      ‖shuOsherRK3Modified.perturbedStep (fun y ↦ (1 : ℂ) • y) 1 u e eOut -
          shuOsherRK3Modified.step (fun y ↦ (1 : ℂ) • y) 1 u‖ =
        ‖(4 / 3 : ℂ) • e₀ + eOut‖ ∧
      shuOsherRK3Modified.perturbedStep (fun y ↦ (-1 : ℂ) • y) 1 u e eOut -
          shuOsherRK3Modified.step (fun y ↦ (-1 : ℂ) • y) 1 u = eOut := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  refine ⟨e₀, he₀, ?_⟩
  dsimp only
  let e : Fin 3 → E := fun j ↦ if j = 0 then e₀ else 0
  have h1 := ModifiedShuOsherTableau.perturbedStep_sub_step_eq
    shuOsherRK3Modified_isExplicit (1 : ℂ) 1 u e eOut
  have hm1 := ModifiedShuOsherTableau.perturbedStep_sub_step_eq
    shuOsherRK3Modified_isExplicit (-1 : ℂ) 1 u e eOut
  rw [Fin.sum_univ_three] at h1 hm1
  have h1_simp :
      (shuOsherRK3Modified.internalStabilityVec ((1 : ℝ) * (1 : ℂ)) 0 • e 0 +
          shuOsherRK3Modified.internalStabilityVec ((1 : ℝ) * (1 : ℂ)) 1 • e 1 +
          shuOsherRK3Modified.internalStabilityVec ((1 : ℝ) * (1 : ℂ)) 2 • e 2) + eOut =
        (4 / 3 : ℂ) • e₀ + eOut := by
    simp only [e, ↓reduceIte, Fin.reduceEq, Complex.ofReal_one, mul_one,
      shuOsherRK3Modified_internalStabilityVec_zero, smul_zero, add_zero]
    norm_num
  have hm1_simp :
      (shuOsherRK3Modified.internalStabilityVec ((1 : ℝ) * (-1 : ℂ)) 0 • e 0 +
          shuOsherRK3Modified.internalStabilityVec ((1 : ℝ) * (-1 : ℂ)) 1 • e 1 +
          shuOsherRK3Modified.internalStabilityVec ((1 : ℝ) * (-1 : ℂ)) 2 • e 2) + eOut = eOut := by
    simp [e]
  exact ⟨by rw [h1, h1_simp], by rw [hm1, hm1_simp]⟩

/-- Explicit row-sum-one 2-stage modified Shu–Osher tableau with `outAlpha (Fin.last 1) = 0` and
`outBeta (Fin.last 1) = 1`, witnessing failure of `HasSSPCoeff c` for every `c > 0`. -/
def nonSSPExplicitModifiedTableau : ModifiedShuOsherTableau 2 where
  alpha := 0
  beta := Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 | _, _ => 0
  v := fun _ ↦ 1
  outAlpha := fun _ ↦ 0
  outBeta := fun j ↦ match j.val with | 1 => 1 | _ => 0
  outV := 1

/-- Definitional unfolding of `nonSSPExplicitModifiedTableau`. -/
lemma nonSSPExplicitModifiedTableau_def : nonSSPExplicitModifiedTableau =
    ⟨0, Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 | _, _ => 0,
      fun _ ↦ 1, fun _ ↦ 0, fun j ↦ match j.val with | 1 => 1 | _ => 0, 1⟩ := rfl

/-- `nonSSPExplicitModifiedTableau` is explicit and has row sums `1`, yet satisfies `HasSSPCoeff c`
for no positive CFL number `c > 0`. -/
theorem nonSSPExplicitModifiedTableau_witness :
    nonSSPExplicitModifiedTableau.IsExplicit ∧
      nonSSPExplicitModifiedTableau.HasRowSumOne ∧
      ∀ c > 0, ¬ nonSSPExplicitModifiedTableau.HasSSPCoeff c := by
  refine ⟨⟨Matrix.isStrictlyLower_zero, fun i j hij ↦ ?_⟩, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [nonSSPExplicitModifiedTableau]
  · simp [nonSSPExplicitModifiedTableau]
  · simp [nonSSPExplicitModifiedTableau]
  · exact ModifiedShuOsherTableau.not_hasSSPCoeff_of_outAlpha_zero_outBeta_one
      nonSSPExplicitModifiedTableau rfl rfl

end CanonicalWitnesses
