module

public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Energy-Space Completion and the Reid--Krein--Lax Theorem

Given a bounded positive operator `S : H →L[𝕜] H` (`0 ≤ S`) on a complete Hilbert space `H` over
`𝕜` (`[RCLike 𝕜]`), the positive semidefinite energy form `(x, y) ↦ ⟪x, S y⟫_𝕜` defines a
seminorm `x ↦ Real.sqrt (RCLike.re ⟪x, S x⟫_𝕜)`. Its canonical Hilbert-space completion is
realized concretely inside `H` as the closed subspace
`EnergySpace S := (LinearMap.range (CFC.sqrt S).toLinearMap).topologicalClosure`, equipped with
the dense-range energy embedding `energyEmbedding S : H →L[𝕜] EnergySpace S` given by
`x ↦ ⟨CFC.sqrt S x, _⟩`, which satisfies
`⟪energyEmbedding S x, energyEmbedding S y⟫_𝕜 = ⟪x, S y⟫_𝕜`.

When a bounded operator `K : H →L[𝕜] H` is symmetrizable with respect to `S`, meaning
`S ∘L K = K† ∘L S`, the Reid--Krein--Lax theorem shows that `K` descends to a unique bounded
self-adjoint operator `energyExtension hS K hSK : EnergySpace S →L[𝕜] EnergySpace S` satisfying
`energyExtension hS K hSK (energyEmbedding S x) = energyEmbedding S (K x)` and
`‖energyExtension hS K hSK‖ ≤ ‖K‖`. The key a priori estimate
`‖energyEmbedding S (K x)‖ ≤ ‖K‖ * ‖energyEmbedding S x‖` is proved purely by dyadic
Cauchy--Schwarz iteration without any extra compactness or invertibility assumptions.

For a uniformly bounded family of positive operators `S i : H i →L[𝕜] H i`, the Hilbert direct sum
`lp.mapCLM 2 S hM hSM` is positive, its continuous-functional-calculus square root is the direct
sum of the square roots `CFC.sqrt (S i)`, and its energy space is canonically linearly isometrically
equivalent to `lp (fun i ↦ EnergySpace (S i)) 2`, intertwining both `energyEmbedding` and
`energyExtension` coordinatewise.

## Main declarations

* `ContinuousLinearMap.energyInner`, `ContinuousLinearMap.energyNormSq`,
  `ContinuousLinearMap.energyNorm`: energy sesquilinear form, quadratic form, and seminorm,
  together with nonnegativity, upper bounds, conjugate symmetry, and Cauchy--Schwarz.
* `ContinuousLinearMap.energySubspace`, `ContinuousLinearMap.EnergySpace`,
  `ContinuousLinearMap.energyEmbedding`: canonical Hilbert energy-space completion and dense-range
  embedding, with inner-product, norm, operator-norm, and injectivity APIs.
* `ContinuousLinearMap.norm_energyEmbedding_apply_le`,
  `ContinuousLinearMap.energyExtension`: the Reid--Krein--Lax symmetrizable operator theorem,
  establishing boundedness, operator-norm contraction `‖energyExtension hS K hSK‖ ≤ ‖K‖`,
  self-adjointness, uniqueness, algebraic functoriality, and approximate-eigenpair residual bounds.
* `lp.nonneg_mapCLM`, `lp.cfc_sqrt_mapCLM`, `ContinuousLinearMap.energySpaceLpEquiv`:
  Hilbert direct-sum positivity, square-root compatibility, and linear isometric equivalence
  between the energy space of a direct sum and the direct sum of energy spaces.
* `ContinuousLinearMap.exists_nonSelfAdjoint_symmetrizable_fin_two`,
  `ContinuousLinearMap.exists_not_bounded_energyEmbedding_fin_two`: concrete positive and
  hypothesis-sharpness witnesses on `EuclideanSpace ℂ (Fin 2)`.
-/

public section

noncomputable section

open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### Energy sesquilinear form and seminorm -/

section EnergyForm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The energy sesquilinear pairing `⟪x, S y⟫_𝕜` associated with a bounded operator `S`. -/
def energyInner (S : H →L[𝕜] H) (x y : H) : 𝕜 :=
  ⟪x, S y⟫_𝕜

theorem energyInner_def (S : H →L[𝕜] H) (x y : H) :
    energyInner S x y = ⟪x, S y⟫_𝕜 := by
  rfl

@[simp, grind =]
theorem energyInner_zero_left (S : H →L[𝕜] H) (y : H) : energyInner S 0 y = 0 := by
  simp [energyInner_def]

@[simp, grind =]
theorem energyInner_zero_right (S : H →L[𝕜] H) (x : H) : energyInner S x 0 = 0 := by
  simp [energyInner_def]

@[simp, grind =]
theorem energyInner_add_left (S : H →L[𝕜] H) (x₁ x₂ y : H) :
    energyInner S (x₁ + x₂) y = energyInner S x₁ y + energyInner S x₂ y := by
  simp [energyInner_def, inner_add_left]

@[simp, grind =]
theorem energyInner_add_right (S : H →L[𝕜] H) (x y₁ y₂ : H) :
    energyInner S x (y₁ + y₂) = energyInner S x y₁ + energyInner S x y₂ := by
  simp [energyInner_def, inner_add_right]

@[simp, grind =]
theorem energyInner_smul_left (S : H →L[𝕜] H) (c : 𝕜) (x y : H) :
    energyInner S (c • x) y = conj c * energyInner S x y := by
  simp [energyInner_def, inner_smul_left]

@[simp, grind =]
theorem energyInner_smul_right (S : H →L[𝕜] H) (c : 𝕜) (x y : H) :
    energyInner S x (c • y) = c * energyInner S x y := by
  simp [energyInner_def, inner_smul_right]

/-- The real energy quadratic form `RCLike.re ⟪x, S x⟫_𝕜` associated with `S`. -/
def energyNormSq (S : H →L[𝕜] H) (x : H) : ℝ :=
  RCLike.re ⟪x, S x⟫_𝕜

theorem energyNormSq_def (S : H →L[𝕜] H) (x : H) :
    energyNormSq S x = RCLike.re ⟪x, S x⟫_𝕜 := by
  rfl

@[simp, grind =]
theorem energyNormSq_zero (S : H →L[𝕜] H) : energyNormSq S 0 = 0 := by
  simp [energyNormSq_def]

@[simp, grind =]
theorem energyNormSq_smul (S : H →L[𝕜] H) (c : 𝕜) (x : H) :
    energyNormSq S (c • x) = ‖c‖ ^ 2 * energyNormSq S x := by
  rw [energyNormSq_def, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, energyNormSq_def]

/-- The energy seminorm `Real.sqrt (energyNormSq S x)` associated with `S`. -/
def energyNorm (S : H →L[𝕜] H) (x : H) : ℝ :=
  Real.sqrt (energyNormSq S x)

theorem energyNorm_def (S : H →L[𝕜] H) (x : H) :
    energyNorm S x = Real.sqrt (energyNormSq S x) := by
  rfl

@[simp, grind =]
theorem energyNorm_zero (S : H →L[𝕜] H) : energyNorm S 0 = 0 := by
  simp [energyNorm_def]

theorem energyNorm_nonneg (S : H →L[𝕜] H) (x : H) : 0 ≤ energyNorm S x :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem energyNorm_smul (S : H →L[𝕜] H) (c : 𝕜) (x : H) :
    energyNorm S (c • x) = ‖c‖ * energyNorm S x := by
  rw [energyNorm_def, energyNormSq_smul, Real.sqrt_mul (sq_nonneg ‖c‖),
    Real.sqrt_sq (norm_nonneg c), energyNorm_def]

/-- For a positive operator `S`, the energy quadratic form is nonnegative everywhere. -/
theorem energyNormSq_nonneg {S : H →L[𝕜] H} (hS : 0 ≤ S) (x : H) :
    0 ≤ energyNormSq S x :=
  (nonneg_iff_isPositive.mp hS).re_inner_nonneg_right x

/-- Squaring the energy seminorm of a positive operator recovers the energy quadratic form. -/
theorem energyNorm_sq {S : H →L[𝕜] H} (hS : 0 ≤ S) (x : H) :
    energyNorm S x ^ 2 = energyNormSq S x :=
  Real.sq_sqrt (energyNormSq_nonneg hS x)

/-- Upper bound `energyNormSq S x ≤ ‖S‖ * ‖x‖ ^ 2`. -/
theorem energyNormSq_le (S : H →L[𝕜] H) (x : H) :
    energyNormSq S x ≤ ‖S‖ * ‖x‖ ^ 2 := by
  rw [energyNormSq_def]
  calc RCLike.re ⟪x, S x⟫_𝕜 ≤ ‖⟪x, S x⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖x‖ * ‖S x‖ := norm_inner_le_norm x (S x)
    _ ≤ ‖x‖ * (‖S‖ * ‖x‖) := mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg x)
    _ = ‖S‖ * ‖x‖ ^ 2 := by ring

/-- Upper bound `energyNorm S x ≤ Real.sqrt ‖S‖ * ‖x‖`. -/
theorem energyNorm_le (S : H →L[𝕜] H) (x : H) :
    energyNorm S x ≤ Real.sqrt ‖S‖ * ‖x‖ := by
  rw [energyNorm_def]
  calc Real.sqrt (energyNormSq S x)
      ≤ Real.sqrt (‖S‖ * ‖x‖ ^ 2) := Real.sqrt_le_sqrt (energyNormSq_le S x)
    _ = Real.sqrt ‖S‖ * Real.sqrt (‖x‖ ^ 2) := Real.sqrt_mul (norm_nonneg S) _
    _ = Real.sqrt ‖S‖ * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]

/-- Conjugate symmetry of `energyInner` for a positive operator `S`. -/
theorem energyInner_conj {S : H →L[𝕜] H} (hS : 0 ≤ S) (x y : H) :
    conj (energyInner S x y) = energyInner S y x := by
  rw [energyInner_def, energyInner_def, inner_conj_symm,
    (nonneg_iff_isPositive.mp hS).inner_left_eq_inner_right]

end EnergyForm

/-! ### Canonical Hilbert energy-space completion -/

section EnergyCompletion

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

attribute [local instance] realAlgebra realIsScalarTower

/-- The closed subspace `overline{ran(S^{1/2})} ⊆ H` realizing the Hilbert completion of `H`
with respect to the energy seminorm induced by `S`. -/
@[expose]
def energySubspace (S : H →L[𝕜] H) : Submodule 𝕜 H :=
  (LinearMap.range (CFC.sqrt S).toLinearMap).topologicalClosure

theorem energySubspace_def (S : H →L[𝕜] H) :
    energySubspace S = (LinearMap.range (CFC.sqrt S).toLinearMap).topologicalClosure :=
  rfl

/-- Canonical Hilbert energy space associated with a bounded operator `S : H →L[𝕜] H`,
realized as the closed Hilbert subspace `energySubspace S ⊆ H`. -/
abbrev EnergySpace (S : H →L[𝕜] H) : Type _ :=
  energySubspace S

/-- The canonical Hilbert energy space is complete, being a closed subspace of `H`. -/
instance instCompleteSpaceEnergySpace (S : H →L[𝕜] H) : CompleteSpace (EnergySpace S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The canonical continuous linear map `H →L[𝕜] EnergySpace S` sending `x` to `CFC.sqrt S x`. -/
def energyEmbedding (S : H →L[𝕜] H) : H →L[𝕜] EnergySpace S :=
  (CFC.sqrt S).codRestrict (energySubspace S) fun x ↦
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)

@[simp, grind =]
theorem coe_energyEmbedding (S : H →L[𝕜] H) (x : H) :
    ((energyEmbedding S x : EnergySpace S) : H) = CFC.sqrt S x := by
  rfl

/-- The canonical energy embedding has dense range in `EnergySpace S`. -/
theorem denseRange_energyEmbedding (S : H →L[𝕜] H) :
    DenseRange (energyEmbedding S) :=
  denseRange_codRestrict_topologicalClosure (CFC.sqrt S)

/-- For `0 ≤ S`, `energyEmbedding S` is an isometry from the energy pairing `⟪x, S y⟫_𝕜` to the
Hilbert inner product on `EnergySpace S`. -/
theorem inner_energyEmbedding {S : H →L[𝕜] H} (hS : 0 ≤ S) (x y : H) :
    ⟪energyEmbedding S x, energyEmbedding S y⟫_𝕜 = ⟪x, S y⟫_𝕜 := by
  have hsqrt_pos : (CFC.sqrt S).IsPositive := nonneg_iff_isPositive.mp (CFC.sqrt_nonneg S)
  change ⟪CFC.sqrt S x, CFC.sqrt S y⟫_𝕜 = ⟪x, S y⟫_𝕜
  rw [hsqrt_pos.inner_left_eq_inner_right, ← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self S hS]

/-- Cauchy--Schwarz inequality for the energy sesquilinear pairing of a positive operator `S`. -/
theorem norm_energyInner_le {S : H →L[𝕜] H} (hS : 0 ≤ S) (x y : H) :
    ‖energyInner S x y‖ ≤ energyNorm S x * energyNorm S y := by
  have hnorm (z : H) : ‖energyEmbedding S z‖ = energyNorm S z := by
    have hsq : ‖energyEmbedding S z‖ ^ 2 = energyNormSq S z := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_energyEmbedding hS, energyNormSq_def]
    rw [energyNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [energyInner_def, ← inner_energyEmbedding hS, ← hnorm x, ← hnorm y]
  exact norm_inner_le_norm (energyEmbedding S x) (energyEmbedding S y)

/-- Squared norm of `energyEmbedding S x` equals `RCLike.re ⟪x, S x⟫_𝕜`. -/
theorem norm_energyEmbedding_sq {S : H →L[𝕜] H} (hS : 0 ≤ S) (x : H) :
    ‖energyEmbedding S x‖ ^ 2 = RCLike.re ⟪x, S x⟫_𝕜 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_energyEmbedding hS]

/-- Norm of `energyEmbedding S x` equals `energyNorm S x`. -/
theorem norm_energyEmbedding {S : H →L[𝕜] H} (hS : 0 ≤ S) (x : H) :
    ‖energyEmbedding S x‖ = energyNorm S x := by
  rw [energyNorm_def, energyNormSq_def, ← norm_energyEmbedding_sq hS x,
    Real.sqrt_sq (norm_nonneg _)]

/-- Pointwise norm bound `‖energyEmbedding S x‖ ≤ Real.sqrt ‖S‖ * ‖x‖`. -/
theorem norm_energyEmbedding_le {S : H →L[𝕜] H} (hS : 0 ≤ S) (x : H) :
    ‖energyEmbedding S x‖ ≤ Real.sqrt ‖S‖ * ‖x‖ := by
  rw [norm_energyEmbedding hS]
  exact energyNorm_le S x

/-- Operator-norm bound `‖energyEmbedding S‖ ≤ Real.sqrt ‖S‖`. -/
theorem opNorm_energyEmbedding_le {S : H →L[𝕜] H} (hS : 0 ≤ S) :
    ‖energyEmbedding S‖ ≤ Real.sqrt ‖S‖ :=
  opNorm_le_bound _ (Real.sqrt_nonneg _) (norm_energyEmbedding_le hS)

/-- If `0 ≤ S` and `S` has trivial kernel, then `energyEmbedding S` is injective. -/
theorem energyEmbedding_injective_of_ker_eq_bot {S : H →L[𝕜] H} (hS : 0 ≤ S)
    (hker : LinearMap.ker S.toLinearMap = ⊥) :
    Function.Injective (energyEmbedding S) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hsqrt : CFC.sqrt S x = 0 := congrArg Subtype.val hx
  have hSx : S x = 0 := by
    have hmul : (CFC.sqrt S * CFC.sqrt S) x = S x := by
      rw [CFC.sqrt_mul_sqrt_self S hS]
    rw [← hmul, mul_apply_eq_comp, hsqrt, map_zero]
  have hmem : x ∈ LinearMap.ker S.toLinearMap := hSx
  rwa [hker, Submodule.mem_bot] at hmem

end EnergyCompletion

/-! ### Reid--Krein--Lax symmetrizable operator theorem -/

section ReidKreinLax

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

attribute [local instance] realAlgebra realIsScalarTower

/-- Inductively lift Plemelj symmetrization `S ∘L K = K† ∘L S` to all powers `K ^ n`. -/
private theorem comp_pow_eq_adjoint_pow_comp {S K : H →L[𝕜] H} (hSK : S ∘L K = K† ∘L S) (n : ℕ) :
    S ∘L (K ^ n) = ((K†) ^ n) ∘L S := by
  induction n with
  | zero =>
    simp only [pow_zero, one_def, comp_id, id_comp]
  | succ n ih =>
    calc S ∘L (K ^ (n + 1)) = (S ∘L (K ^ n)) ∘L K := by rw [pow_succ, mul_def, comp_assoc]
      _ = (((K†) ^ n) ∘L S) ∘L K := by rw [ih]
      _ = ((K†) ^ n) ∘L (S ∘L K) := by rw [comp_assoc]
      _ = ((K†) ^ n) ∘L (K† ∘L S) := by rw [hSK]
      _ = (((K†) ^ n) ∘L K†) ∘L S := by rw [comp_assoc]
      _ = ((K†) ^ (n + 1)) ∘L S := by rw [pow_succ, mul_def]

/-- Dyadic Cauchy--Schwarz step: if `0 ≤ S` and `S ∘L K = K† ∘L S`, then for every `k : ℕ`,
`(‖energyEmbedding S ((K ^ k) x)‖ ^ 2) ^ 2 ≤
  ‖energyEmbedding S x‖ ^ 2 * ‖energyEmbedding S ((K ^ (2 * k)) x)‖ ^ 2`. -/
private theorem energyEmbedding_pow_sq_le {S K : H →L[𝕜] H} (hS : 0 ≤ S)
    (hSK : S ∘L K = K† ∘L S) (k : ℕ) (x : H) :
    (‖energyEmbedding S ((K ^ k) x)‖ ^ 2) ^ 2 ≤
      ‖energyEmbedding S x‖ ^ 2 * ‖energyEmbedding S ((K ^ (2 * k)) x)‖ ^ 2 := by
  have hinner :
      ⟪energyEmbedding S x, energyEmbedding S ((K ^ (2 * k)) x)⟫_𝕜 =
        ⟪energyEmbedding S ((K ^ k) x), energyEmbedding S ((K ^ k) x)⟫_𝕜 := by
    rw [inner_energyEmbedding hS, inner_energyEmbedding hS]
    calc ⟪x, S ((K ^ (2 * k)) x)⟫_𝕜
        = ⟪x, (S ∘L (K ^ (2 * k))) x⟫_𝕜 := rfl
      _ = ⟪x, ((S ∘L (K ^ k)) ∘L (K ^ k)) x⟫_𝕜 := by
          rw [two_mul, pow_add, mul_def, comp_assoc]
      _ = ⟪x, ((((K†) ^ k) ∘L S) ∘L (K ^ k)) x⟫_𝕜 := by
          rw [comp_pow_eq_adjoint_pow_comp hSK k]
      _ = ⟪x, ((K ^ k)† ∘L (S ∘L (K ^ k))) x⟫_𝕜 := by
          rw [comp_assoc, ← star_eq_adjoint, ← star_pow, star_eq_adjoint]
      _ = ⟪(K ^ k) x, S ((K ^ k) x)⟫_𝕜 := by
          rw [comp_apply, adjoint_inner_right, comp_apply]
  have hre_le : ‖energyEmbedding S ((K ^ k) x)‖ ^ 2 ≤
      ‖energyEmbedding S x‖ * ‖energyEmbedding S ((K ^ (2 * k)) x)‖ := by
    have hnorm_inner :
        ‖⟪energyEmbedding S x, energyEmbedding S ((K ^ (2 * k)) x)⟫_𝕜‖ =
          ‖energyEmbedding S ((K ^ k) x)‖ ^ 2 := by
      rw [hinner, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)]
    rw [← hnorm_inner]
    exact norm_inner_le_norm _ _
  calc (‖energyEmbedding S ((K ^ k) x)‖ ^ 2) ^ 2
      ≤ (‖energyEmbedding S x‖ * ‖energyEmbedding S ((K ^ (2 * k)) x)‖) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hre_le 2
    _ = ‖energyEmbedding S x‖ ^ 2 * ‖energyEmbedding S ((K ^ (2 * k)) x)‖ ^ 2 := mul_pow _ _ 2

/-- Iterated dyadic Cauchy--Schwarz inequality: for every `m : ℕ`,
`a₁ ^ (2 ^ m) ≤ a₀ ^ (2 ^ m - 1) * a_{2 ^ m}` where `a_k = ‖energyEmbedding S ((K ^ k) x)‖ ^ 2`. -/
private theorem energyEmbedding_dyadic_pow_le {S K : H →L[𝕜] H} (hS : 0 ≤ S)
    (hSK : S ∘L K = K† ∘L S) (x : H) (m : ℕ) :
    (‖energyEmbedding S (K x)‖ ^ 2) ^ (2 ^ m) ≤
      (‖energyEmbedding S x‖ ^ 2) ^ (2 ^ m - 1) *
        ‖energyEmbedding S ((K ^ (2 ^ m)) x)‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hstep : (‖energyEmbedding S ((K ^ (2 ^ m)) x)‖ ^ 2) ^ 2 ≤
        ‖energyEmbedding S x‖ ^ 2 * ‖energyEmbedding S ((K ^ (2 ^ (m + 1))) x)‖ ^ 2 := by
      simpa [pow_succ', two_mul] using energyEmbedding_pow_sq_le hS hSK (2 ^ m) x
    calc (‖energyEmbedding S (K x)‖ ^ 2) ^ (2 ^ (m + 1))
        = ((‖energyEmbedding S (K x)‖ ^ 2) ^ (2 ^ m)) ^ 2 := by
          rw [Nat.pow_succ, pow_mul]
      _ ≤ ((‖energyEmbedding S x‖ ^ 2) ^ (2 ^ m - 1) *
            ‖energyEmbedding S ((K ^ (2 ^ m)) x)‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih 2
      _ = (‖energyEmbedding S x‖ ^ 2) ^ (2 * (2 ^ m - 1)) *
            (‖energyEmbedding S ((K ^ (2 ^ m)) x)‖ ^ 2) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ m - 1) 2]
      _ ≤ (‖energyEmbedding S x‖ ^ 2) ^ (2 * (2 ^ m - 1)) *
            (‖energyEmbedding S x‖ ^ 2 * ‖energyEmbedding S ((K ^ (2 ^ (m + 1))) x)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (‖energyEmbedding S x‖ ^ 2) ^ (2 * (2 ^ m - 1) + 1) *
            ‖energyEmbedding S ((K ^ (2 ^ (m + 1))) x)‖ ^ 2 := by
          rw [← mul_assoc, ← pow_succ]
      _ = (‖energyEmbedding S x‖ ^ 2) ^ (2 ^ (m + 1) - 1) *
            ‖energyEmbedding S ((K ^ (2 ^ (m + 1))) x)‖ ^ 2 := by
          congr 2
          omega

/-- **Reid--Krein--Lax a priori energy bound**: if `0 ≤ S` and `S ∘L K = K† ∘L S`, then
`‖energyEmbedding S (K x)‖ ≤ ‖K‖ * ‖energyEmbedding S x‖` for every `x : H`. -/
theorem norm_energyEmbedding_apply_le {S : H →L[𝕜] H} (hS : 0 ≤ S)
    (K : H →L[𝕜] H) (hSK : S ∘L K = K† ∘L S) (x : H) :
    ‖energyEmbedding S (K x)‖ ≤ ‖K‖ * ‖energyEmbedding S x‖ := by
  set a₀ : ℝ := ‖energyEmbedding S x‖ ^ 2
  set a₁ : ℝ := ‖energyEmbedding S (K x)‖ ^ 2
  set B : ℝ := ‖S‖ * ‖x‖ ^ 2
  have ha₀ : 0 ≤ a₀ := sq_nonneg _
  have hB : 0 ≤ B := by positivity
  -- Show `a₁ ≤ ‖K‖ ^ 2 * a₀`; taking square roots gives the claim.
  have hsq : a₁ ≤ ‖K‖ ^ 2 * a₀ := by
    by_contra hlt
    push Not at hlt
    have ha₁_pos : 0 < a₁ := lt_of_le_of_lt (by positivity) hlt
    -- First handle the degenerate case `a₀ = 0`: dyadic bound forces `a₁ ^ 2 ≤ 0`.
    by_cases ha₀0 : a₀ = 0
    · have h1 := energyEmbedding_dyadic_pow_le hS hSK x 1
      have h1' : a₁ ^ 2 ≤ a₀ * ‖energyEmbedding S ((K ^ 2) x)‖ ^ 2 := by
        simpa [a₀, a₁] using h1
      rw [ha₀0, zero_mul] at h1'
      linarith [sq_pos_of_pos ha₁_pos]
    · have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀ (Ne.symm ha₀0)
      -- Second handle `‖K‖ = 0`: then `K = 0`, contradicting `a₁ > 0`.
      by_cases hK0 : ‖K‖ = 0
      · have hK_eq : K = 0 := norm_eq_zero.mp hK0
        have : a₁ = 0 := by simp [a₁, hK_eq]
        linarith
      · have hK_pos : 0 < ‖K‖ := lt_of_le_of_ne (norm_nonneg K) (Ne.symm hK0)
        set r : ℝ := a₁ / (‖K‖ ^ 2 * a₀)
        have hr : 1 < r := (one_lt_div (by positivity)).mpr hlt
        -- For every `m`, `r ^ (2 ^ m) ≤ B / a₀`.
        have hpow_le (m : ℕ) : r ^ (2 ^ m) ≤ B / a₀ := by
          have hdyad := energyEmbedding_dyadic_pow_le hS hSK x m
          have htail : ‖energyEmbedding S ((K ^ (2 ^ m)) x)‖ ^ 2 ≤
              B * (‖K‖ ^ 2) ^ (2 ^ m) := by
            calc ‖energyEmbedding S ((K ^ (2 ^ m)) x)‖ ^ 2
                = energyNormSq S ((K ^ (2 ^ m)) x) := norm_energyEmbedding_sq hS _
              _ ≤ ‖S‖ * ‖(K ^ (2 ^ m)) x‖ ^ 2 := energyNormSq_le S _
              _ ≤ ‖S‖ * (‖K ^ (2 ^ m)‖ * ‖x‖) ^ 2 := by
                  gcongr
                  exact (K ^ (2 ^ m)).le_opNorm x
              _ ≤ ‖S‖ * (‖K‖ ^ (2 ^ m) * ‖x‖) ^ 2 := by
                  gcongr
                  exact norm_pow_le' K (Nat.pos_of_ne_zero (by positivity))
              _ = B * (‖K‖ ^ 2) ^ (2 ^ m) := by
                  rw [mul_pow, ← pow_mul, mul_comm (2 ^ m) 2, pow_mul]
                  ring
          have hbound : a₁ ^ (2 ^ m) ≤ a₀ ^ (2 ^ m - 1) * (B * (‖K‖ ^ 2) ^ (2 ^ m)) :=
            hdyad.trans (mul_le_mul_of_nonneg_left htail (by positivity))
          have hpos_den : 0 < (‖K‖ ^ 2 * a₀) ^ (2 ^ m) := by positivity
          rw [div_pow, div_le_iff₀ hpos_den]
          have hsub : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          calc a₁ ^ (2 ^ m)
              ≤ a₀ ^ (2 ^ m - 1) * (B * (‖K‖ ^ 2) ^ (2 ^ m)) := hbound
            _ = (B / a₀) * (‖K‖ ^ 2 * a₀) ^ (2 ^ m) := by
                rw [mul_pow]
                have ha₀_pow : a₀ ^ (2 ^ m) = a₀ * a₀ ^ (2 ^ m - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel hsub]
                rw [ha₀_pow]
                field_simp [ha₀_pos.ne']
        -- Choose `N` large enough so that `r ^ (2 ^ N) > B / a₀`.
        obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (B / a₀) hr
        have hlt_pow : B / a₀ < r ^ (2 ^ N) :=
          hN.trans_le (pow_le_pow_right₀ hr.le (Nat.le_of_lt Nat.lt_two_pow_self))
        linarith [hpow_le N]
  have hsq' : ‖energyEmbedding S (K x)‖ ^ 2 ≤ (‖K‖ * ‖energyEmbedding S x‖) ^ 2 := by
    rw [mul_pow]
    exact hsq
  calc ‖energyEmbedding S (K x)‖
      = Real.sqrt (‖energyEmbedding S (K x)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((‖K‖ * ‖energyEmbedding S x‖) ^ 2) := Real.sqrt_le_sqrt hsq'
    _ = ‖K‖ * ‖energyEmbedding S x‖ := Real.sqrt_sq (by positivity)

/-- **Reid--Krein--Lax energy-space extension**: given `0 ≤ S` and `K : H →L[𝕜] H` satisfying
`S ∘L K = K† ∘L S`, `energyExtension hS K hSK` is the unique bounded self-adjoint operator on
`EnergySpace S` extending `energyEmbedding S x ↦ energyEmbedding S (K x)`. -/
def energyExtension {S : H →L[𝕜] H} (hS : 0 ≤ S) (K : H →L[𝕜] H)
    (hSK : S ∘L K = K† ∘L S) : EnergySpace S →L[𝕜] EnergySpace S :=
  LinearMap.mkContinuous
    (((energyEmbedding S ∘L K : H →L[𝕜] EnergySpace S) : H →ₗ[𝕜] EnergySpace S).extendOfNorm
      (energyEmbedding S : H →ₗ[𝕜] EnergySpace S)).toLinearMap
    ‖K‖ fun u ↦
      ((energyEmbedding S ∘L K : H →L[𝕜] EnergySpace S).toLinearMap.extendOfNorm
        (energyEmbedding S : H →ₗ[𝕜] EnergySpace S)).le_of_opNorm_le
        (LinearMap.opNorm_extendOfNorm_le
          (f := (energyEmbedding S ∘L K : H →L[𝕜] EnergySpace S).toLinearMap)
          (e := (energyEmbedding S : H →L[𝕜] EnergySpace S).toLinearMap)
          (denseRange_energyEmbedding S) (norm_nonneg K)
          (norm_energyEmbedding_apply_le hS K hSK)) u

/-- Intertwining equation: `energyExtension hS K hSK` sends `energyEmbedding S x` to
`energyEmbedding S (K x)`. -/
@[simp, grind =]
theorem energyExtension_energyEmbedding {S : H →L[𝕜] H} (hS : 0 ≤ S) (K : H →L[𝕜] H)
    (hSK : S ∘L K = K† ∘L S) (x : H) :
    energyExtension hS K hSK (energyEmbedding S x) = energyEmbedding S (K x) :=
  LinearMap.extendOfNorm_eq (f := (energyEmbedding S ∘L K : H →L[𝕜] EnergySpace S).toLinearMap)
    (e := (energyEmbedding S : H →L[𝕜] EnergySpace S).toLinearMap)
    (denseRange_energyEmbedding S) ⟨‖K‖, norm_energyEmbedding_apply_le hS K hSK⟩ x

/-- Intertwining equation at the operator level. -/
theorem energyExtension_comp_energyEmbedding {S : H →L[𝕜] H} (hS : 0 ≤ S) (K : H →L[𝕜] H)
    (hSK : S ∘L K = K† ∘L S) :
    energyExtension hS K hSK ∘L energyEmbedding S = energyEmbedding S ∘L K := by
  ext x
  exact congrArg Subtype.val (energyExtension_energyEmbedding hS K hSK x)

/-- **Operator-norm contraction bound**: `‖energyExtension hS K hSK‖ ≤ ‖K‖`. -/
theorem opNorm_energyExtension_le {S : H →L[𝕜] H} (hS : 0 ≤ S) (K : H →L[𝕜] H)
    (hSK : S ∘L K = K† ∘L S) :
    ‖energyExtension hS K hSK‖ ≤ ‖K‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg K) _

/-- **Uniqueness of the energy-space extension**: any bounded operator `T` on `EnergySpace S`
satisfying `T ∘L energyEmbedding S = energyEmbedding S ∘L K` equals `energyExtension hS K hSK`. -/
theorem eq_energyExtension_of_comp {S : H →L[𝕜] H} (hS : 0 ≤ S) (K : H →L[𝕜] H)
    (hSK : S ∘L K = K† ∘L S) {T : EnergySpace S →L[𝕜] EnergySpace S}
    (hT : T ∘L energyEmbedding S = energyEmbedding S ∘L K) :
    T = energyExtension hS K hSK := by
  ext u
  have heq : (T : EnergySpace S → EnergySpace S) = energyExtension hS K hSK :=
    (denseRange_energyEmbedding S).equalizer T.continuous (energyExtension hS K hSK).continuous
      (funext fun x ↦ by
        change T (energyEmbedding S x) = energyExtension hS K hSK (energyEmbedding S x)
        have hx := DFunLike.congr_fun hT x
        simpa only [comp_apply, energyExtension_energyEmbedding hS K hSK] using hx)
  exact congrArg Subtype.val (congrFun heq u)

/-- **Self-adjointness of `energyExtension hS K hSK`** on the Hilbert space `EnergySpace S`. -/
theorem isSelfAdjoint_energyExtension {S : H →L[𝕜] H} (hS : 0 ≤ S) (K : H →L[𝕜] H)
    (hSK : S ∘L K = K† ∘L S) :
    IsSelfAdjoint (energyExtension hS K hSK) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro u v
  set E := energyExtension hS K hSK
  have hdense := denseRange_energyEmbedding S
  -- First prove symmetry when `u = energyEmbedding S x` and `v = energyEmbedding S y`.
  have hbase (x y : H) :
      ⟪E (energyEmbedding S x), energyEmbedding S y⟫_𝕜 =
        ⟪energyEmbedding S x, E (energyEmbedding S y)⟫_𝕜 := by
    simp only [E, energyExtension_energyEmbedding hS K hSK, inner_energyEmbedding hS]
    calc ⟪K x, S y⟫_𝕜 = ⟪x, (K† ∘L S) y⟫_𝕜 := by rw [comp_apply, adjoint_inner_right]
      _ = ⟪x, (S ∘L K) y⟫_𝕜 := by rw [hSK]
      _ = ⟪x, S (K y)⟫_𝕜 := rfl
  -- Extend from `v = energyEmbedding S y` to arbitrary `v` by continuity.
  have hright (x : H) (w : EnergySpace S) :
      ⟪E (energyEmbedding S x), w⟫_𝕜 = ⟪energyEmbedding S x, E w⟫_𝕜 := by
    have hcont₁ : Continuous (fun w : EnergySpace S ↦ ⟪E (energyEmbedding S x), w⟫_𝕜) :=
      continuous_const.inner continuous_id
    have hcont₂ : Continuous (fun w : EnergySpace S ↦ ⟪energyEmbedding S x, E w⟫_𝕜) :=
      continuous_const.inner E.continuous
    exact congrFun (hdense.equalizer hcont₁ hcont₂ (funext (hbase x))) w
  -- Extend from `u = energyEmbedding S x` to arbitrary `u` by continuity.
  have hcont₁ : Continuous (fun z : EnergySpace S ↦ ⟪E z, v⟫_𝕜) :=
    E.continuous.inner continuous_const
  have hcont₂ : Continuous (fun z : EnergySpace S ↦ ⟪z, E v⟫_𝕜) :=
    continuous_id.inner continuous_const
  exact congrFun (hdense.equalizer hcont₁ hcont₂ (funext fun x ↦ hright x v)) u

/-- The energy extension of the identity operator is the identity on `EnergySpace S`. -/
@[simp]
theorem energyExtension_id {S : H →L[𝕜] H} (hS : 0 ≤ S)
    (h1 : S ∘L (1 : H →L[𝕜] H) = (1 : H →L[𝕜] H)† ∘L S) :
    energyExtension hS (1 : H →L[𝕜] H) h1 = 1 :=
  (eq_energyExtension_of_comp hS 1 h1 (by ext x; simp)).symm

/-- Real scalar multiplication commutes with `energyExtension`. -/
theorem energyExtension_smul {S : H →L[𝕜] H} (hS : 0 ≤ S) (c : ℝ) (K : H →L[𝕜] H)
    (hSK : S ∘L K = K† ∘L S)
    (hcSK : S ∘L ((c : 𝕜) • K) = ((c : 𝕜) • K)† ∘L S) :
    energyExtension hS ((c : 𝕜) • K) hcSK = (c : 𝕜) • energyExtension hS K hSK := by
  refine (eq_energyExtension_of_comp hS ((c : 𝕜) • K) hcSK ?_).symm
  ext x
  simp only [comp_apply, smul_apply, energyExtension_energyEmbedding hS K hSK, map_smul]

/-- Addition commutes with `energyExtension`. -/
theorem energyExtension_add {S : H →L[𝕜] H} (hS : 0 ≤ S) {K₁ K₂ : H →L[𝕜] H}
    (h₁ : S ∘L K₁ = K₁† ∘L S) (h₂ : S ∘L K₂ = K₂† ∘L S)
    (h₁₂ : S ∘L (K₁ + K₂) = (K₁ + K₂)† ∘L S) :
    energyExtension hS (K₁ + K₂) h₁₂ =
      energyExtension hS K₁ h₁ + energyExtension hS K₂ h₂ := by
  refine (eq_energyExtension_of_comp hS (K₁ + K₂) h₁₂ ?_).symm
  ext x
  simp only [comp_apply, add_apply, energyExtension_energyEmbedding hS K₁ h₁,
    energyExtension_energyEmbedding hS K₂ h₂, map_add]

/-- Subtraction commutes with `energyExtension`. -/
theorem energyExtension_sub {S : H →L[𝕜] H} (hS : 0 ≤ S) {K₁ K₂ : H →L[𝕜] H}
    (h₁ : S ∘L K₁ = K₁† ∘L S) (h₂ : S ∘L K₂ = K₂† ∘L S)
    (h₁₂ : S ∘L (K₁ - K₂) = (K₁ - K₂)† ∘L S) :
    energyExtension hS (K₁ - K₂) h₁₂ =
      energyExtension hS K₁ h₁ - energyExtension hS K₂ h₂ := by
  refine (eq_energyExtension_of_comp hS (K₁ - K₂) h₁₂ ?_).symm
  ext x
  simp only [comp_apply, sub_apply, energyExtension_energyEmbedding hS K₁ h₁,
    energyExtension_energyEmbedding hS K₂ h₂, map_sub]

/-- Shifted intertwining relation for `energyExtension hS K hSK - (c : 𝕜) • 1`. -/
theorem energyExtension_sub_smul {S : H →L[𝕜] H} (hS : 0 ≤ S) (K : H →L[𝕜] H)
    (hSK : S ∘L K = K† ∘L S) (c : ℝ) (x : H) :
    (energyExtension hS K hSK - (c : 𝕜) • 1) (energyEmbedding S x) =
      energyEmbedding S ((K - (c : 𝕜) • 1) x) := by
  simp only [sub_apply, smul_apply, one_def, id_apply,
    energyExtension_energyEmbedding hS K hSK, map_sub, map_smul]

/-- Approximate-eigenpair residual bound in the energy norm: for any real scalar `c`,
`‖(energyExtension hS K hSK - (c : 𝕜) • 1) (energyEmbedding S x)‖ ≤`
`Real.sqrt ‖S‖ * ‖(K - (c : 𝕜) • 1) x‖`. -/
theorem norm_energyExtension_sub_smul_energyEmbedding_le {S : H →L[𝕜] H} (hS : 0 ≤ S)
    (K : H →L[𝕜] H) (hSK : S ∘L K = K† ∘L S) (c : ℝ) (x : H) :
    ‖(energyExtension hS K hSK - (c : 𝕜) • 1) (energyEmbedding S x)‖ ≤
      Real.sqrt ‖S‖ * ‖(K - (c : 𝕜) • 1) x‖ := by
  rw [energyExtension_sub_smul hS K hSK c x]
  exact norm_energyEmbedding_le hS _

end ReidKreinLax

end ContinuousLinearMap

/-! ### Hilbert direct-sum compatibility (`lp` with `p = 2`) -/

section HilbertSum

variable {ι 𝕜 : Type*} [RCLike 𝕜] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)] [∀ i, CompleteSpace (H i)]

namespace lp

/-- A uniformly bounded Hilbert direct sum of positive operators is positive. -/
theorem nonneg_mapCLM (S : ∀ i, H i →L[𝕜] H i) (hS : ∀ i, 0 ≤ S i) {M : ℝ}
    (hM : 0 ≤ M) (hSM : ∀ i, ‖S i‖ ≤ M) :
    0 ≤ lp.mapCLM 2 S hM hSM := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨(lp.isSelfAdjoint_mapCLM_iff S hM hSM).mpr fun i ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (hS i)).isSelfAdjoint, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf, lp.inner_eq_tsum]
  have hre : RCLike.re (∑' i, ⟪(lp.mapCLM 2 S hM hSM x) i, x i⟫_𝕜) =
      ∑' i, RCLike.re ⟪(lp.mapCLM 2 S hM hSM x) i, x i⟫_𝕜 := by
    simpa only [RCLike.reCLM_apply] using
      RCLike.reCLM.map_tsum (lp.summable_inner (lp.mapCLM 2 S hM hSM x) x)
  rw [hre]
  refine tsum_nonneg fun i ↦ ?_
  simpa using (ContinuousLinearMap.nonneg_iff_isPositive.mp (hS i)).re_inner_nonneg_left (x i)

/-- The continuous-functional-calculus square root of a uniformly bounded Hilbert direct sum of
positive operators is the direct sum of the coordinate square roots. -/
theorem cfc_sqrt_mapCLM (S : ∀ i, H i →L[𝕜] H i) (hS : ∀ i, 0 ≤ S i) {M : ℝ}
    (hM : 0 ≤ M) (hSM : ∀ i, ‖S i‖ ≤ M)
    [Algebra ℝ (lp H 2 →L[𝕜] lp H 2)] [IsScalarTower ℝ 𝕜 (lp H 2 →L[𝕜] lp H 2)]
    [∀ i, Algebra ℝ (H i →L[𝕜] H i)] [∀ i, IsScalarTower ℝ 𝕜 (H i →L[𝕜] H i)]
    (hsqrtM : ∀ i, ‖CFC.sqrt (S i)‖ ≤ Real.sqrt M) :
    CFC.sqrt (lp.mapCLM 2 S hM hSM) =
      lp.mapCLM 2 (fun i ↦ CFC.sqrt (S i)) (Real.sqrt_nonneg M) hsqrtM := by
  refine CFC.sqrt_unique ?_ (lp.nonneg_mapCLM (fun i ↦ CFC.sqrt (S i))
    (fun i ↦ CFC.sqrt_nonneg (S i)) (Real.sqrt_nonneg M) hsqrtM)
  rw [ContinuousLinearMap.mul_def, ← lp.mapCLM_comp (T := fun i ↦ CFC.sqrt (S i))
    (S := fun i ↦ CFC.sqrt (S i)) (Real.sqrt_nonneg M) hsqrtM (Real.sqrt_nonneg M) hsqrtM
    hM (fun i ↦ by
      rw [← ContinuousLinearMap.mul_def, CFC.sqrt_mul_sqrt_self (S i) (hS i)]
      exact hSM i)]
  refine lp.mapCLM_congr (funext fun i ↦ ?_) hM _ hM hSM
  rw [← ContinuousLinearMap.mul_def, CFC.sqrt_mul_sqrt_self (S i) (hS i)]

end lp

namespace ContinuousLinearMap

attribute [local instance] realAlgebra realIsScalarTower

/-- Helper norm bound `‖CFC.sqrt (S i)‖ ≤ Real.sqrt M` from `0 ≤ S i` and `‖S i‖ ≤ M`. -/
private theorem norm_cfc_sqrt_le {i : ι} {S : H i →L[𝕜] H i} (hS : 0 ≤ S) {M : ℝ}
    (hSM : ‖S‖ ≤ M) :
    ‖CFC.sqrt S‖ ≤ Real.sqrt M := by
  refine opNorm_le_bound _ (Real.sqrt_nonneg M) fun x ↦ ?_
  have h1 : ‖CFC.sqrt S x‖ ≤ Real.sqrt ‖S‖ * ‖x‖ := norm_energyEmbedding_le hS x
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hSM) (norm_nonneg x))

/-- Forward linear map `EnergySpace (lp.mapCLM 2 S hM hSM) → lp (fun i ↦ EnergySpace (S i)) 2`. -/
private def energySpaceLpToFun (S : ∀ i, H i →L[𝕜] H i) (hS : ∀ i, 0 ≤ S i) {M : ℝ}
    (hM : 0 ≤ M) (hSM : ∀ i, ‖S i‖ ≤ M)
    (u : EnergySpace (lp.mapCLM 2 S hM hSM)) : lp (fun i ↦ EnergySpace (S i)) 2 :=
  ⟨fun i ↦ ⟨(u : lp H 2) i, by
    have hsqrtM : ∀ j, ‖CFC.sqrt (S j)‖ ≤ Real.sqrt M :=
      fun j ↦ norm_cfc_sqrt_le (hS j) (hSM j)
    have hmem : (u : lp H 2) ∈
        closure (LinearMap.range (CFC.sqrt (lp.mapCLM 2 S hM hSM)).toLinearMap : Set (lp H 2)) :=
      (Submodule.topologicalClosure_coe
        (LinearMap.range (CFC.sqrt (lp.mapCLM 2 S hM hSM)).toLinearMap)).symm ▸ u.property
    rw [energySubspace_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    have hcont : Continuous (lp.evalCLM 𝕜 H 2 i) := (lp.evalCLM 𝕜 H 2 i).continuous
    have himg : lp.evalCLM 𝕜 H 2 i (u : lp H 2) ∈
        closure ((lp.evalCLM 𝕜 H 2 i) '' (LinearMap.range
          (CFC.sqrt (lp.mapCLM 2 S hM hSM)).toLinearMap : Set (lp H 2))) :=
      image_closure_subset_closure_image hcont ⟨(u : lp H 2), hmem, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨x i, ?_⟩
    simp only [coe_coe, lp.evalCLM_apply]
    rw [lp.cfc_sqrt_mapCLM S hS hM hSM hsqrtM]
    simp⟩,
    (u : lp H 2).memℓp.mono' fun _ ↦ le_rfl⟩

/-- Inverse linear map `lp (fun i ↦ EnergySpace (S i)) 2 → EnergySpace (lp.mapCLM 2 S hM hSM)`. -/
private def energySpaceLpInvFun (S : ∀ i, H i →L[𝕜] H i) (hS : ∀ i, 0 ≤ S i) {M : ℝ}
    (hM : 0 ≤ M) (hSM : ∀ i, ‖S i‖ ≤ M)
    (v : lp (fun i ↦ EnergySpace (S i)) 2) : EnergySpace (lp.mapCLM 2 S hM hSM) :=
  ⟨⟨fun i ↦ (v i : H i), v.memℓp.mono' fun _ ↦ le_rfl⟩, by
    classical
    have hsqrtM : ∀ j, ‖CFC.sqrt (S j)‖ ≤ Real.sqrt M :=
      fun j ↦ norm_cfc_sqrt_le (hS j) (hSM j)
    set w : lp H 2 := ⟨fun i ↦ (v i : H i), v.memℓp.mono' fun _ ↦ le_rfl⟩
    have hsingle (i : ι) :
        lp.single 2 i (w i) ∈ energySubspace (lp.mapCLM 2 S hM hSM) := by
      have hwi : w i ∈ closure (LinearMap.range (CFC.sqrt (S i)).toLinearMap : Set (H i)) :=
        (Submodule.topologicalClosure_coe (LinearMap.range (CFC.sqrt (S i)).toLinearMap)).symm ▸
          (v i).property
      rw [energySubspace_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      have hcont : Continuous (lp.single (E := H) 2 i) := (lp.isometry_single (p := 2) i).continuous
      have himg : lp.single 2 i (w i) ∈
          closure ((lp.single (E := H) 2 i) '' (LinearMap.range (CFC.sqrt (S i)).toLinearMap :
            Set (H i))) :=
        image_closure_subset_closure_image hcont ⟨w i, hwi, rfl⟩
      refine closure_mono ?_ himg
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨lp.single 2 i x, ?_⟩
      simp only [coe_coe]
      rw [lp.cfc_sqrt_mapCLM S hS hM hSM hsqrtM, lp.mapCLM_single]
    have hhas : HasSum (fun i ↦ lp.single 2 i (w i)) w := lp.hasSum_single (by simp) w
    have hclosed : IsClosed (energySubspace (lp.mapCLM 2 S hM hSM) : Set (lp H 2)) :=
      Submodule.isClosed_topologicalClosure _
    exact hclosed.mem_of_tendsto hhas
      (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun i _ ↦ hsingle i)⟩

/-- **Hilbert direct-sum compatibility of energy spaces**: the energy space of a uniformly bounded
direct sum `lp.mapCLM 2 S hM hSM` of positive operators is canonically linearly isometrically
equivalent to the Hilbert direct sum `lp (fun i ↦ EnergySpace (S i)) 2`. -/
def energySpaceLpEquiv (S : ∀ i, H i →L[𝕜] H i) (hS : ∀ i, 0 ≤ S i) {M : ℝ}
    (hM : 0 ≤ M) (hSM : ∀ i, ‖S i‖ ≤ M) :
    EnergySpace (lp.mapCLM 2 S hM hSM) ≃ₗᵢ[𝕜] lp (fun i ↦ EnergySpace (S i)) 2 where
  toFun := energySpaceLpToFun S hS hM hSM
  invFun := energySpaceLpInvFun S hS hM hSM
  left_inv u := by ext i; rfl
  right_inv v := by ext i; rfl
  map_add' u₁ u₂ := by ext i; rfl
  map_smul' c u := by ext i; rfl
  norm_map' u := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h1 := lp.norm_rpow_eq_tsum hp (energySpaceLpToFun S hS hM hSM u)
    have h2 := lp.norm_rpow_eq_tsum hp (u : lp H 2)
    have heq : ‖energySpaceLpToFun S hS hM hSM u‖ ^ (2 : ℝ) = ‖(u : lp H 2)‖ ^ (2 : ℝ) := by
      simpa only [ENNReal.toReal_ofNat] using h1.trans h2.symm
    have hsq : ‖energySpaceLpToFun S hS hM hSM u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast heq
    calc ‖energySpaceLpToFun S hS hM hSM u‖
        = Real.sqrt (‖energySpaceLpToFun S hS hM hSM u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖u‖ ^ 2) := by rw [hsq]
      _ = ‖u‖ := Real.sqrt_sq (norm_nonneg _)

@[simp, grind =]
theorem coe_energySpaceLpEquiv_apply (S : ∀ i, H i →L[𝕜] H i) (hS : ∀ i, 0 ≤ S i) {M : ℝ}
    (hM : 0 ≤ M) (hSM : ∀ i, ‖S i‖ ≤ M)
    (u : EnergySpace (lp.mapCLM 2 S hM hSM)) (i : ι) :
    ((energySpaceLpEquiv S hS hM hSM u i : EnergySpace (S i)) : H i) = (u : lp H 2) i := by
  rfl

@[simp, grind =]
theorem coe_energySpaceLpEquiv_symm_apply (S : ∀ i, H i →L[𝕜] H i) (hS : ∀ i, 0 ≤ S i) {M : ℝ}
    (hM : 0 ≤ M) (hSM : ∀ i, ‖S i‖ ≤ M)
    (v : lp (fun i ↦ EnergySpace (S i)) 2) (i : ι) :
    (((energySpaceLpEquiv S hS hM hSM).symm v : EnergySpace (lp.mapCLM 2 S hM hSM)) : lp H 2) i =
      (v i : H i) := by
  rfl

/-- `energySpaceLpEquiv` intertwines `energyEmbedding` coordinatewise. -/
theorem energySpaceLpEquiv_energyEmbedding (S : ∀ i, H i →L[𝕜] H i) (hS : ∀ i, 0 ≤ S i) {M : ℝ}
    (hM : 0 ≤ M) (hSM : ∀ i, ‖S i‖ ≤ M) (x : lp H 2) (i : ι) :
    energySpaceLpEquiv S hS hM hSM (energyEmbedding (lp.mapCLM 2 S hM hSM) x) i =
      energyEmbedding (S i) (x i) := by
  have hsqrtM : ∀ j, ‖CFC.sqrt (S j)‖ ≤ Real.sqrt M :=
    fun j ↦ norm_cfc_sqrt_le (hS j) (hSM j)
  apply Subtype.ext
  change (CFC.sqrt (lp.mapCLM 2 S hM hSM) x) i = CFC.sqrt (S i) (x i)
  rw [lp.cfc_sqrt_mapCLM S hS hM hSM hsqrtM]
  simp

/-- `energySpaceLpEquiv` intertwines `energyExtension` of a uniformly bounded direct sum of
symmetrizable operators with the direct sum of their coordinate energy extensions. -/
theorem energySpaceLpEquiv_energyExtension (S K : ∀ i, H i →L[𝕜] H i) (hS : ∀ i, 0 ≤ S i)
    {M N : ℝ} (hM : 0 ≤ M) (hSM : ∀ i, ‖S i‖ ≤ M)
    (hN : 0 ≤ N) (hKN : ∀ i, ‖K i‖ ≤ N)
    (hSK : ∀ i, S i ∘L K i = (K i)† ∘L S i)
    (hSK_sum : lp.mapCLM 2 S hM hSM ∘L lp.mapCLM 2 K hN hKN =
      (lp.mapCLM 2 K hN hKN)† ∘L lp.mapCLM 2 S hM hSM)
    (hEN : ∀ i, ‖energyExtension (hS i) (K i) (hSK i)‖ ≤ N)
    (u : EnergySpace (lp.mapCLM 2 S hM hSM)) :
    energySpaceLpEquiv S hS hM hSM
        (energyExtension (lp.nonneg_mapCLM S hS hM hSM) (lp.mapCLM 2 K hN hKN) hSK_sum u) =
      lp.mapCLM 2 (fun i ↦ energyExtension (hS i) (K i) (hSK i)) hN hEN
        (energySpaceLpEquiv S hS hM hSM u) := by
  set e := energySpaceLpEquiv S hS hM hSM
  set lhs : EnergySpace (lp.mapCLM 2 S hM hSM) →L[𝕜] lp (fun i ↦ EnergySpace (S i)) 2 :=
    (e : EnergySpace (lp.mapCLM 2 S hM hSM) →L[𝕜] lp (fun i ↦ EnergySpace (S i)) 2) ∘L
      energyExtension (lp.nonneg_mapCLM S hS hM hSM) (lp.mapCLM 2 K hN hKN) hSK_sum
  set rhs : EnergySpace (lp.mapCLM 2 S hM hSM) →L[𝕜] lp (fun i ↦ EnergySpace (S i)) 2 :=
    lp.mapCLM 2 (fun i ↦ energyExtension (hS i) (K i) (hSK i)) hN hEN ∘L
      (e : EnergySpace (lp.mapCLM 2 S hM hSM) →L[𝕜] lp (fun i ↦ EnergySpace (S i)) 2)
  have heq : (lhs : EnergySpace (lp.mapCLM 2 S hM hSM) → lp (fun i ↦ EnergySpace (S i)) 2) = rhs :=
    (denseRange_energyEmbedding (lp.mapCLM 2 S hM hSM)).equalizer lhs.continuous rhs.continuous
      (funext fun x ↦ by
        ext i
        change ((e (energyExtension (lp.nonneg_mapCLM S hS hM hSM) (lp.mapCLM 2 K hN hKN) hSK_sum
          (energyEmbedding (lp.mapCLM 2 S hM hSM) x)) i : EnergySpace (S i)) : H i) =
          ((energyExtension (hS i) (K i) (hSK i)
            (e (energyEmbedding (lp.mapCLM 2 S hM hSM) x) i) : EnergySpace (S i)) : H i)
        rw [energyExtension_energyEmbedding,
          energySpaceLpEquiv_energyEmbedding S hS hM hSM,
          energySpaceLpEquiv_energyEmbedding S hS hM hSM,
          energyExtension_energyEmbedding]
        simp)
  exact congrFun heq u

end ContinuousLinearMap

end HilbertSum

/-! ### Nontriviality and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

namespace ContinuousLinearMap

/-- Matrix-induced operator on `EuclideanSpace ℂ (Fin 2)`. -/
private def finTwoCLM (a b c d : ℂ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d)).toContinuousLinearMap

private theorem finTwoCLM_apply_zero (a b c d : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    finTwoCLM a b c d x 0 = a * x 0 + b * x 1 := by
  simp [finTwoCLM, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem finTwoCLM_apply_one (a b c d : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    finTwoCLM a b c d x 1 = c * x 0 + d * x 1 := by
  simp [finTwoCLM, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem adjoint_finTwoCLM (a b c d : ℂ) :
    (finTwoCLM a b c d)† = finTwoCLM (conj a) (conj c) (conj b) (conj d) := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def]
  change y.ofLp 0 * conj (finTwoCLM (conj a) (conj c) (conj b) (conj d) x 0) +
      y.ofLp 1 * conj (finTwoCLM (conj a) (conj c) (conj b) (conj d) x 1) =
    finTwoCLM a b c d y 0 * conj (x.ofLp 0) + finTwoCLM a b c d y 1 * conj (x.ofLp 1)
  rw [finTwoCLM_apply_zero, finTwoCLM_apply_one, finTwoCLM_apply_zero, finTwoCLM_apply_one]
  simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  change y.ofLp 0 * (a * conj (x.ofLp 0) + c * conj (x.ofLp 1)) +
      y.ofLp 1 * (b * conj (x.ofLp 0) + d * conj (x.ofLp 1)) =
    (a * y.ofLp 0 + b * y.ofLp 1) * conj (x.ofLp 0) +
      (c * y.ofLp 0 + d * y.ofLp 1) * conj (x.ofLp 1)
  ring

private theorem nonneg_diag_finTwoCLM {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ finTwoCLM (a : ℂ) 0 0 (d : ℂ) := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isSelfAdjoint_iff', adjoint_finTwoCLM]
    ext v i
    fin_cases i
    · change finTwoCLM (conj (a : ℂ)) (conj 0) (conj 0) (conj (d : ℂ)) v 0 =
        finTwoCLM (a : ℂ) 0 0 (d : ℂ) v 0
      rw [finTwoCLM_apply_zero, finTwoCLM_apply_zero]
      simp
    · change finTwoCLM (conj (a : ℂ)) (conj 0) (conj 0) (conj (d : ℂ)) v 1 =
        finTwoCLM (a : ℂ) 0 0 (d : ℂ) v 1
      rw [finTwoCLM_apply_one, finTwoCLM_apply_one]
      simp
  · rw [reApplyInnerSelf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change 0 ≤ RCLike.re (x 0 * conj (finTwoCLM (a : ℂ) 0 0 (d : ℂ) x 0) +
      x 1 * conj (finTwoCLM (a : ℂ) 0 0 (d : ℂ) x 1))
    rw [finTwoCLM_apply_zero, finTwoCLM_apply_one]
    have hre (z : ℂ) : RCLike.re (z * conj z) = ‖z‖ ^ 2 := by
      rw [mul_comm, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hterm (r : ℝ) (z : ℂ) :
        z * conj ((r : ℂ) * z) = (RCLike.ofReal r : ℂ) * (z * conj z) := by
      simp only [map_mul, Complex.conj_ofReal]
      change z * ((r : ℂ) * conj z) = (r : ℂ) * (z * conj z)
      ring
    have h0 : x 0 * conj ((a : ℂ) * x 0 + 0 * x 1) =
        (RCLike.ofReal a : ℂ) * (x 0 * conj (x 0)) := by
      simpa only [zero_mul, add_zero] using hterm a (x 0)
    have h1 : x 1 * conj (0 * x 0 + (d : ℂ) * x 1) =
        (RCLike.ofReal d : ℂ) * (x 1 * conj (x 1)) := by
      simpa only [zero_mul, zero_add] using hterm d (x 1)
    rw [h0, h1, map_add, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, hre (x 0), hre (x 1)]
    positivity

/-- **Positive nontriviality witness**: on `EuclideanSpace ℂ (Fin 2)`, `S = diag(1, 1/4)` and
`K = [[1, 1], [4, 1]]` satisfy `0 ≤ S`, `K ≠ K†`, and Plemelj symmetrization `S ∘L K = K† ∘L S`,
yielding a genuinely non-self-adjoint operator whose Reid--Krein--Lax extension on `EnergySpace S`
is self-adjoint. -/
theorem exists_nonSelfAdjoint_symmetrizable_fin_two :
    ∃ (S K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (hS : 0 ≤ S) (hSK : S ∘L K = K† ∘L S),
      K ≠ K† ∧ IsSelfAdjoint (energyExtension hS K hSK) := by
  set S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    finTwoCLM ((1 : ℝ) : ℂ) 0 0 (((1 / 4 : ℝ) : ℂ))
  set K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := finTwoCLM 1 1 4 1
  have hS : 0 ≤ S := nonneg_diag_finTwoCLM (by norm_num) (by norm_num)
  have hSK : S ∘L K = K† ∘L S := by
    rw [adjoint_finTwoCLM]
    ext x i
    fin_cases i
    · change S (K x) 0 = finTwoCLM (conj 1) (conj 4) (conj 1) (conj 1) (S x) 0
      rw [finTwoCLM_apply_zero, finTwoCLM_apply_zero, finTwoCLM_apply_one,
        finTwoCLM_apply_zero, finTwoCLM_apply_zero, finTwoCLM_apply_one]
      simp only [map_one, map_ofNat, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    · change S (K x) 1 = finTwoCLM (conj 1) (conj 4) (conj 1) (conj 1) (S x) 1
      rw [finTwoCLM_apply_one, finTwoCLM_apply_zero, finTwoCLM_apply_one,
        finTwoCLM_apply_one, finTwoCLM_apply_zero, finTwoCLM_apply_one]
      simp only [map_one, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
  have hne : K ≠ K† := by
    intro h
    rw [adjoint_finTwoCLM] at h
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have h0 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T e₁ 0) h
    change K e₁ 0 = finTwoCLM (conj 1) (conj 4) (conj 1) (conj 1) e₁ 0 at h0
    rw [finTwoCLM_apply_zero, finTwoCLM_apply_zero] at h0
    have he0 : e₁ 0 = 0 := by simp [e₁]
    have he1 : e₁ 1 = 1 := by simp [e₁]
    rw [he0, he1] at h0
    simp only [map_ofNat, mul_zero, zero_add, mul_one] at h0
    norm_num at h0
  exact ⟨S, K, hS, hSK, hne, isSelfAdjoint_energyExtension hS K hSK⟩

/-- **Sharpness witness (necessity of Plemelj symmetry)**: on `EuclideanSpace ℂ (Fin 2)`,
`S = diag(1, 0) ≥ 0` and the nilpotent shift `K = [[0, 1], [0, 0]]` violate `S ∘L K = K† ∘L S`,
and `energyEmbedding S (K e₁)` has norm `1` while `energyEmbedding S e₁` has norm `0`, so no
bounded operator `T` on `EnergySpace S` can satisfy
`T ∘L energyEmbedding S = energyEmbedding S ∘L K`. -/
theorem exists_not_bounded_energyEmbedding_fin_two :
    ∃ (S K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (x : EuclideanSpace ℂ (Fin 2)),
      0 ≤ S ∧ ‖energyEmbedding S x‖ = 0 ∧ ‖energyEmbedding S (K x)‖ = 1 ∧
        ¬ ∃ T : EnergySpace S →L[ℂ] EnergySpace S,
          T ∘L energyEmbedding S = energyEmbedding S ∘L K := by
  set S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    finTwoCLM ((1 : ℝ) : ℂ) 0 0 ((0 : ℝ) : ℂ)
  set K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := finTwoCLM 0 1 0 0
  set e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hS : 0 ≤ S := nonneg_diag_finTwoCLM (by norm_num) le_rfl
  have he0 : e₁ 0 = 0 := by simp [e₁]
  have he1 : e₁ 1 = 1 := by simp [e₁]
  have hnorm0 : ‖energyEmbedding S e₁‖ = 0 := by
    have hsq : ‖energyEmbedding S e₁‖ ^ 2 = 0 := by
      rw [norm_energyEmbedding_sq hS e₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      change RCLike.re (S e₁ 0 * conj (e₁ 0) + S e₁ 1 * conj (e₁ 1)) = 0
      rw [finTwoCLM_apply_zero, finTwoCLM_apply_one, he0, he1]
      simp
    exact sq_eq_zero_iff.mp hsq
  have hnorm1 : ‖energyEmbedding S (K e₁)‖ = 1 := by
    have hsq : ‖energyEmbedding S (K e₁)‖ ^ 2 = 1 := by
      rw [norm_energyEmbedding_sq hS (K e₁), EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      change RCLike.re (S (K e₁) 0 * conj (K e₁ 0) + S (K e₁) 1 * conj (K e₁ 1)) = 1
      rw [finTwoCLM_apply_zero, finTwoCLM_apply_one, finTwoCLM_apply_zero, finTwoCLM_apply_one,
        he0, he1]
      simp
    calc ‖energyEmbedding S (K e₁)‖
        = Real.sqrt (‖energyEmbedding S (K e₁)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt 1 := by rw [hsq]
      _ = 1 := Real.sqrt_one
  have hnoT : ¬ ∃ T : EnergySpace S →L[ℂ] EnergySpace S,
      T ∘L energyEmbedding S = energyEmbedding S ∘L K := by
    rintro ⟨T, hT⟩
    have h0 : energyEmbedding S e₁ = 0 := norm_eq_zero.mp hnorm0
    have h1 : energyEmbedding S (K e₁) = 0 := by
      have := DFunLike.congr_fun hT e₁
      simpa only [comp_apply, h0, map_zero] using this.symm
    rw [h1, norm_zero] at hnorm1
    norm_num at hnorm1
  exact ⟨S, K, e₁, hS, hnorm0, hnorm1, hnoT⟩

end ContinuousLinearMap

end Witnesses
