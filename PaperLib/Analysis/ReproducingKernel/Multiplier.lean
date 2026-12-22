module

public import PaperLib.Analysis.ReproducingKernel.Berezin
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Fourier.Hardy.Toeplitz

/-!
# Closed-Graph Multipliers and Berezin Sets on Reproducing Kernel Hilbert Spaces

This module develops bounded multiplication operators on general scalar reproducing kernel Hilbert
spaces (`RKHS 𝕜 H X 𝕜`), their Berezin symbols and Berezin sets, matrix Berezin sets on finite-
dimensional Euclidean spaces `EuclideanSpace 𝕜 (Fin n)`, and polynomial multiplier membership on
`TauCeti.HardySpace` (`H²(𝔻)`):

1. **Closed-graph multiplication operators and intrinsic multipliers (`RKHS`)**:
   `RKHS.IsScalarMultiplier`, the intrinsic multiplier submodule `RKHS.multipliers`, automatic
   boundedness of `RKHS.mulOp` via the closed graph theorem, adjoint kernel eigenrelations
   `RKHS.adjoint_mulOp_scalarKer` and `RKHS.adjoint_mulOp_normKerFun`, pointwise operator-norm
   bounds, and unconditional Berezin symbol/set recovery
   `RKHS.berezinSymbol_mulOp_of_mem_multipliers` and `RKHS.berezinSet_mulOp_of_mem_multipliers`.
2. **Euclidean matrix Berezin sets (`RKHS`)**: identification of `RKHS.berezinSymbol` and
   `RKHS.berezinSet` of `Matrix.toEuclideanCLM A` with diagonal entries `A j j` and
   `Set.range A.diag`, trace recovery `RKHS.trace_eq_sum_berezinSymbol_toEuclideanCLM`, and the
   constant-diagonal convexity criterion `RKHS.convex_berezinSet_toEuclideanCLM_iff`.
3. **Hardy-space monomial multipliers (`TauCeti.HardySpace`)**: membership of every nonnegative
   Fourier basis monomial `TauCeti.hardyBasis n` in `RKHS.multipliers TauCeti.HardySpace`.

## Main declarations

- Multiplier algebra (`RKHS`): `IsScalarMultiplier`, `isScalarMultiplier_def`,
  `isScalarMultiplier_iff`, `multipliers`, `mem_multipliers_iff`, `mulOp`, `mulOp_apply`,
  `mulOp_apply_of_mem_multipliers`, `eq_mulOp_iff`, `mulOp_ext`, `adjoint_mulOp_scalarKer`,
  `adjoint_mulOp_normKerFun`, `norm_le_opNorm_mulOp_of_scalarKer_ne_zero`,
  `berezinSymbol_of_scalarKer_eq_zero`, `berezinSymbol_mulOp_of_scalarKer_ne_zero`,
  `berezinSet_mulOp`, `convex_berezinSet_mulOp_iff`, `berezinSymbol_mulOp_of_mem_multipliers`,
  `berezinSet_mulOp_of_mem_multipliers`, `convex_berezinSet_mulOp_of_mem_multipliers_iff`,
  `mulOp_mem_multipliers`.
- Euclidean matrix Berezin sets (`RKHS`): `berezinSymbol_toEuclideanCLM`,
  `berezinSet_toEuclideanCLM`, `trace_eq_sum_berezinSymbol_toEuclideanCLM`,
  `convex_berezinSet_toEuclideanCLM_iff`.
- Hardy-space monomial multipliers (`TauCeti.HardySpace`): `hardyBasis_zero_mem_multipliers`,
  `hardyBasis_one_mem_multipliers`, `hardyBasis_mem_multipliers`.

## References

* Carl C. Cowen, Christopher Felder, *Convexity of the Berezin range*, arXiv:2109.12095 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace RKHS

/-! ### Scalar Multipliers and Closed-Graph Bounded Multiplication Operators -/

section MultiplierAlgebra

variable {𝕜 X : Type*} [RCLike 𝕜]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X 𝕜]

/-- A function `g : X → 𝕜` is a **scalar multiplier** of the scalar RKHS `H` if for every `f : H`
there exists `h : H` agreeing pointwise with `x ↦ g x * f x`. -/
def IsScalarMultiplier (g : X → 𝕜) : Prop :=
  ∀ f : H, ∃ h : H, ∀ x : X, h x = g x * f x

/-- Definitional equation for `RKHS.IsScalarMultiplier`. -/
theorem isScalarMultiplier_def (g : X → 𝕜) :
    IsScalarMultiplier H g = ∀ f : H, ∃ h : H, ∀ x : X, h x = g x * f x := by rfl

variable {H} in
/-- Pointwise characterization of `RKHS.IsScalarMultiplier`. -/
@[simp, grind =]
theorem isScalarMultiplier_iff {g : X → 𝕜} :
    IsScalarMultiplier H g ↔ ∀ f : H, ∃ h : H, ∀ x : X, h x = g x * f x := by exact Iff.rfl

/-- The zero function is a scalar multiplier of `H`. -/
theorem isScalarMultiplier_zero : IsScalarMultiplier H 0 :=
  fun _ ↦ ⟨0, fun x ↦ by simp⟩

/-- The constant function `1` is a scalar multiplier of `H`. -/
theorem isScalarMultiplier_one : IsScalarMultiplier H 1 :=
  fun f ↦ ⟨f, fun x ↦ by simp⟩

/-- Every constant function `Function.const X c` is a scalar multiplier of `H`. -/
theorem isScalarMultiplier_const (c : 𝕜) : IsScalarMultiplier H (Function.const X c) :=
  fun f ↦ ⟨c • f, fun x ↦ by simp⟩

variable {H} in
/-- Pointwise sums of scalar multipliers are scalar multipliers. -/
theorem IsScalarMultiplier.add {g₁ g₂ : X → 𝕜} (hg₁ : IsScalarMultiplier H g₁)
    (hg₂ : IsScalarMultiplier H g₂) : IsScalarMultiplier H (g₁ + g₂) := fun f ↦ by
  obtain ⟨h₁, hh₁⟩ := hg₁ f
  obtain ⟨h₂, hh₂⟩ := hg₂ f
  exact ⟨h₁ + h₂, fun x ↦ by simp [hh₁ x, hh₂ x, add_mul]⟩

variable {H} in
/-- Pointwise negation preserves scalar multipliers. -/
theorem IsScalarMultiplier.neg {g : X → 𝕜} (hg : IsScalarMultiplier H g) :
    IsScalarMultiplier H (-g) := fun f ↦ by
  obtain ⟨h, hh⟩ := hg f
  exact ⟨-h, fun x ↦ by simp [hh x]⟩

variable {H} in
/-- Pointwise differences of scalar multipliers are scalar multipliers. -/
theorem IsScalarMultiplier.sub {g₁ g₂ : X → 𝕜} (hg₁ : IsScalarMultiplier H g₁)
    (hg₂ : IsScalarMultiplier H g₂) : IsScalarMultiplier H (g₁ - g₂) := fun f ↦ by
  obtain ⟨h₁, hh₁⟩ := hg₁ f
  obtain ⟨h₂, hh₂⟩ := hg₂ f
  exact ⟨h₁ - h₂, fun x ↦ by simp [hh₁ x, hh₂ x, sub_mul]⟩

variable {H} in
/-- Scalar multiples of scalar multipliers are scalar multipliers. -/
theorem IsScalarMultiplier.smul {g : X → 𝕜} (c : 𝕜) (hg : IsScalarMultiplier H g) :
    IsScalarMultiplier H (c • g) := fun f ↦ by
  obtain ⟨h, hh⟩ := hg f
  exact ⟨c • h, fun x ↦ by simp [hh x, mul_assoc]⟩

variable {H} in
/-- Pointwise products of scalar multipliers are scalar multipliers. -/
theorem IsScalarMultiplier.mul {g₁ g₂ : X → 𝕜} (hg₁ : IsScalarMultiplier H g₁)
    (hg₂ : IsScalarMultiplier H g₂) : IsScalarMultiplier H (g₁ * g₂) := fun f ↦ by
  obtain ⟨h₂, hh₂⟩ := hg₂ f
  obtain ⟨h₁, hh₁⟩ := hg₁ h₂
  exact ⟨h₁, fun x ↦ by simp [hh₁ x, hh₂ x, mul_assoc]⟩

/-- The **intrinsic multiplier submodule** `{g ∈ H | IsScalarMultiplier H g}` consisting of
elements of `H` that act on `H` by pointwise multiplication. -/
def multipliers : Submodule 𝕜 H where
  carrier := {g : H | IsScalarMultiplier H g}
  zero_mem' := by simpa only [Set.mem_ofPred, coe_zero] using isScalarMultiplier_zero H
  add_mem' {g₁ g₂} hg₁ hg₂ := by
    simpa only [Set.mem_ofPred, coe_add] using IsScalarMultiplier.add hg₁ hg₂
  smul_mem' c {g} hg := by
    simpa only [Set.mem_ofPred, coe_smul] using IsScalarMultiplier.smul c hg

variable {H} in
/-- Membership characterization for `RKHS.multipliers`. -/
@[simp, grind =]
theorem mem_multipliers_iff {g : H} : g ∈ multipliers H ↔ IsScalarMultiplier H g := by
  exact Iff.rfl

/-- Underlying linear map `f ↦ g · f` of a scalar multiplier `g` on `H`. -/
private def mulLinearMap {g : X → 𝕜} (hg : IsScalarMultiplier H g) : H →ₗ[𝕜] H where
  toFun f := (hg f).choose
  map_add' f₁ f₂ := RKHS.ext fun x ↦ by
    rw [(hg (f₁ + f₂)).choose_spec x, coe_add, Pi.add_apply, coe_add, Pi.add_apply,
      (hg f₁).choose_spec x, (hg f₂).choose_spec x, mul_add]
  map_smul' c f := RKHS.ext fun x ↦ by
    rw [(hg (c • f)).choose_spec x, coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      coe_smul, Pi.smul_apply, smul_eq_mul, (hg f).choose_spec x, mul_left_comm]

private lemma mulLinearMap_apply {g : X → 𝕜} (hg : IsScalarMultiplier H g) (f : H) (x : X) :
    mulLinearMap H hg f x = g x * f x :=
  (hg f).choose_spec x

private lemma isClosed_graph_mulLinearMap {g : X → 𝕜} (hg : IsScalarMultiplier H g) :
    IsClosed ((mulLinearMap H hg).graph : Set (H × H)) := by
  have hgraph : ((mulLinearMap H hg).graph : Set (H × H)) =
      ⋂ x : X, {p : H × H | eval H x p.2 = g x * eval H x p.1} := by
    ext ⟨f, h⟩
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
    simp only [Set.mem_iInter, Set.mem_ofPred, eval_apply]
    exact ⟨fun hh x ↦ by rw [hh, mulLinearMap_apply],
      fun hh ↦ RKHS.ext fun x ↦ (hh x).trans (mulLinearMap_apply H hg f x).symm⟩
  rw [hgraph]
  exact isClosed_iInter fun x ↦ isClosed_eq ((eval H x).continuous.comp continuous_snd)
    (continuous_const.mul ((eval H x).continuous.comp continuous_fst))

end MultiplierAlgebra

section ClosedGraphMulOp

variable {𝕜 X : Type*} [RCLike 𝕜]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜]

/-- **Closed-graph bounded multiplication operator**: every multiplier `g` of a complete scalar
RKHS `H` induces a continuous linear operator `mulOp H hg : H →L[𝕜] H` satisfying
`(mulOp H hg f) x = g x * f x`, with boundedness automatic by the closed graph theorem. -/
def mulOp {g : X → 𝕜} (hg : IsScalarMultiplier H g) : H →L[𝕜] H :=
  ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_mulLinearMap H hg)

variable {H}

/-- Pointwise evaluation formula for `RKHS.mulOp`. -/
@[simp, grind =]
theorem mulOp_apply {g : X → 𝕜} (hg : IsScalarMultiplier H g) (f : H) (x : X) :
    mulOp H hg f x = g x * f x :=
  mulLinearMap_apply H hg f x

/-- Pointwise evaluation formula for `RKHS.mulOp` on an intrinsic multiplier `g ∈ multipliers H`. -/
theorem mulOp_apply_of_mem_multipliers {g : H} (hg : g ∈ multipliers H) (f : H) (x : X) :
    mulOp H (mem_multipliers_iff.mp hg) f x = g x * f x :=
  mulOp_apply (mem_multipliers_iff.mp hg) f x

/-- Uniqueness characterization of `RKHS.mulOp` by pointwise multiplication on `X`. -/
theorem eq_mulOp_iff {g : X → 𝕜} (hg : IsScalarMultiplier H g) {T : H →L[𝕜] H} :
    T = mulOp H hg ↔ ∀ (f : H) (x : X), T f x = g x * f x :=
  ⟨fun h f x ↦ h ▸ mulOp_apply hg f x, fun h ↦
    ContinuousLinearMap.ext fun f ↦ RKHS.ext fun x ↦ (h f x).trans (mulOp_apply hg f x).symm⟩

/-- Pointwise equality of multiplier symbols implies equality of bounded multiplication
operators. -/
theorem mulOp_ext {g₁ g₂ : X → 𝕜} (hg₁ : IsScalarMultiplier H g₁)
    (hg₂ : IsScalarMultiplier H g₂) (h : ∀ x : X, g₁ x = g₂ x) :
    mulOp H hg₁ = mulOp H hg₂ :=
  (eq_mulOp_iff hg₂).mpr fun f x ↦ by rw [mulOp_apply, h x]

/-- The multiplication operator induced by the zero multiplier is `0`. -/
@[simp, grind =]
theorem mulOp_zero (hg : IsScalarMultiplier H 0) : mulOp H hg = 0 :=
  ((eq_mulOp_iff hg).mpr fun _ _ ↦ by simp).symm

/-- The multiplication operator induced by the constant multiplier `1` is the identity operator. -/
@[simp, grind =]
theorem mulOp_one (hg : IsScalarMultiplier H 1) : mulOp H hg = ContinuousLinearMap.id 𝕜 H :=
  ((eq_mulOp_iff hg).mpr fun _ _ ↦ by simp).symm

/-- The multiplication operator induced by a constant function `Function.const X c` is `c • id`. -/
@[simp, grind =]
theorem mulOp_const (c : 𝕜) (hg : IsScalarMultiplier H (Function.const X c)) :
    mulOp H hg = c • ContinuousLinearMap.id 𝕜 H :=
  ((eq_mulOp_iff hg).mpr fun _ _ ↦ by simp).symm

/-- Additivity of `RKHS.mulOp` in the multiplier symbol. -/
theorem mulOp_add {g₁ g₂ : X → 𝕜} (hg₁ : IsScalarMultiplier H g₁)
    (hg₂ : IsScalarMultiplier H g₂) (h : IsScalarMultiplier H (g₁ + g₂)) :
    mulOp H h = mulOp H hg₁ + mulOp H hg₂ :=
  ((eq_mulOp_iff h).mpr fun f x ↦ by simp [add_mul]).symm

/-- Subtractivity of `RKHS.mulOp` in the multiplier symbol. -/
theorem mulOp_sub {g₁ g₂ : X → 𝕜} (hg₁ : IsScalarMultiplier H g₁)
    (hg₂ : IsScalarMultiplier H g₂) (h : IsScalarMultiplier H (g₁ - g₂)) :
    mulOp H h = mulOp H hg₁ - mulOp H hg₂ :=
  ((eq_mulOp_iff h).mpr fun f x ↦ by simp [sub_mul]).symm

/-- Negation covariance of `RKHS.mulOp`. -/
theorem mulOp_neg {g : X → 𝕜} (hg : IsScalarMultiplier H g) (h : IsScalarMultiplier H (-g)) :
    mulOp H h = -mulOp H hg :=
  ((eq_mulOp_iff h).mpr fun f x ↦ by simp).symm

/-- Scalar homogeneity of `RKHS.mulOp` in the multiplier symbol. -/
theorem mulOp_smul (c : 𝕜) {g : X → 𝕜} (hg : IsScalarMultiplier H g)
    (h : IsScalarMultiplier H (c • g)) : mulOp H h = c • mulOp H hg :=
  ((eq_mulOp_iff h).mpr fun f x ↦ by simp [mul_assoc]).symm

/-- Multiplicativity of `RKHS.mulOp`: multiplication by `g₁ * g₂` is
`mulOp H hg₁ ∘L mulOp H hg₂`. -/
theorem mulOp_mul {g₁ g₂ : X → 𝕜} (hg₁ : IsScalarMultiplier H g₁)
    (hg₂ : IsScalarMultiplier H g₂) (h : IsScalarMultiplier H (g₁ * g₂)) :
    mulOp H h = mulOp H hg₁ ∘L mulOp H hg₂ :=
  ((eq_mulOp_iff h).mpr fun f x ↦ by simp [mul_assoc]).symm

/-- Adjoint eigenvector identity:
`(mulOp H hg).adjoint (scalarKer H x) = conj (g x) • scalarKer H x` at every point `x : X`. -/
@[simp, grind =]
theorem adjoint_mulOp_scalarKer {g : X → 𝕜} (hg : IsScalarMultiplier H g) (x : X) :
    (mulOp H hg).adjoint (scalarKer H x) = conj (g x) • scalarKer H x :=
  ext_inner_right 𝕜 fun f ↦ by
    rw [adjoint_inner_left, inner_scalarKer_left, mulOp_apply, inner_smul_left,
      RingHomCompTriple.comp_apply, RingHom.id_apply, inner_scalarKer_left]

/-- Adjoint eigenvector identity on normalized reproducing kernels. -/
@[simp, grind =]
theorem adjoint_mulOp_normKerFun {g : X → 𝕜} (hg : IsScalarMultiplier H g) (x : X) :
    (mulOp H hg).adjoint (normKerFun H x) = conj (g x) • normKerFun H x := by
  rw [normKerFun_eq_smul, map_smul, adjoint_mulOp_scalarKer, smul_comm]

/-- Pointwise supremum bound `‖g x‖ ≤ ‖mulOp H hg‖` whenever `scalarKer H x ≠ 0`. -/
theorem norm_le_opNorm_mulOp_of_scalarKer_ne_zero {g : X → 𝕜} (hg : IsScalarMultiplier H g)
    {x : X} (hx : scalarKer H x ≠ 0) : ‖g x‖ ≤ ‖mulOp H hg‖ := by
  calc ‖g x‖ = ‖conj (g x) • normKerFun H x‖ := by
        rw [norm_smul, RCLike.norm_conj, norm_normKerFun hx, mul_one]
    _ = ‖(mulOp H hg).adjoint (normKerFun H x)‖ := by rw [adjoint_mulOp_normKerFun]
    _ ≤ ‖(mulOp H hg).adjoint‖ * ‖normKerFun H x‖ :=
        (mulOp H hg).adjoint.le_opNorm (normKerFun H x)
    _ = ‖mulOp H hg‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map, norm_normKerFun hx, mul_one]

/-- The Berezin symbol vanishes at any point `x : X` where `scalarKer H x = 0`. -/
private
theorem berezinSymbol_of_scalarKer_eq_zero (T : H →L[𝕜] H) {x : X} (hx : scalarKer H x = 0) :
    berezinSymbol T x = 0 := by
  rw [berezinSymbol_def, normKerFun_of_scalarKer_eq_zero hx, map_zero, inner_zero_left]

/-- At any point `x : X` with `scalarKer H x ≠ 0`, the Berezin symbol of `mulOp H hg` recovers
`g x`. -/
theorem berezinSymbol_mulOp_of_scalarKer_ne_zero {g : X → 𝕜} (hg : IsScalarMultiplier H g)
    {x : X} (hx : scalarKer H x ≠ 0) : berezinSymbol (mulOp H hg) x = g x := by
  rw [berezinSymbol_def, ← adjoint_inner_left, adjoint_mulOp_normKerFun, inner_smul_left,
    RingHomCompTriple.comp_apply, RingHom.id_apply, inner_self_eq_norm_sq_to_K, norm_normKerFun hx,
    RCLike.ofReal_one, one_pow, mul_one]

/-- On a nonvanishing scalar RKHS, `berezinSet (mulOp H hg) = Set.range g`. -/
theorem berezinSet_mulOp [IsNonvanishing H] {g : X → 𝕜} (hg : IsScalarMultiplier H g) :
    berezinSet (mulOp H hg) = Set.range g := by
  ext z
  simp only [mem_berezinSet_iff, Set.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
  · rwa [berezinSymbol_mulOp_of_scalarKer_ne_zero hg (scalarKer_ne_zero H x)] at hx
  · rwa [berezinSymbol_mulOp_of_scalarKer_ne_zero hg (scalarKer_ne_zero H x)]

/-- On a nonvanishing scalar RKHS, `berezinSet (mulOp H hg)` is convex over `ℝ` if and only if
`Set.range g` is convex over `ℝ`. -/
theorem convex_berezinSet_mulOp_iff [IsNonvanishing H] {g : X → 𝕜} (hg : IsScalarMultiplier H g) :
    Convex ℝ (berezinSet (mulOp H hg)) ↔ Convex ℝ (Set.range g) := by
  rw [berezinSet_mulOp hg]

/-- **Unconditional intrinsic-multiplier Berezin recovery**: for every `g ∈ multipliers H` and
every `x : X`, `berezinSymbol (mulOp H (mem_multipliers_iff.mp hg)) x = g x` (with no
kernel-nonvanishing hypothesis, since `scalarKer H x = 0` forces
`g x = ⟪scalarKer H x, g⟫_𝕜 = 0`). -/
@[simp, grind =]
theorem berezinSymbol_mulOp_of_mem_multipliers {g : H} (hg : g ∈ multipliers H) (x : X) :
    berezinSymbol (mulOp H (mem_multipliers_iff.mp hg)) x = g x := by
  by_cases hx : scalarKer H x = 0
  · rw [berezinSymbol_of_scalarKer_eq_zero _ hx, ← inner_scalarKer_left x g, hx, inner_zero_left]
  · exact berezinSymbol_mulOp_of_scalarKer_ne_zero (mem_multipliers_iff.mp hg) hx

/-- **Unconditional intrinsic-multiplier Berezin set**: for every `g ∈ multipliers H`,
`berezinSet (mulOp H (mem_multipliers_iff.mp hg)) = Set.range g`. -/
@[simp, grind =]
theorem berezinSet_mulOp_of_mem_multipliers {g : H} (hg : g ∈ multipliers H) :
    berezinSet (mulOp H (mem_multipliers_iff.mp hg)) = Set.range g := by
  ext z
  simp [berezinSymbol_mulOp_of_mem_multipliers hg]

/-- For every `g ∈ multipliers H`, `berezinSet (mulOp H (mem_multipliers_iff.mp hg))` is convex
over `ℝ` if and only if `Set.range g` is convex over `ℝ`. -/
theorem convex_berezinSet_mulOp_of_mem_multipliers_iff {g : H} (hg : g ∈ multipliers H) :
    Convex ℝ (berezinSet (mulOp H (mem_multipliers_iff.mp hg))) ↔ Convex ℝ (Set.range g) := by
  rw [berezinSet_mulOp_of_mem_multipliers hg]

/-- Multiplicative closure of `multipliers H`: if `g₁, g₂ ∈ multipliers H`, then
`mulOp H (mem_multipliers_iff.mp hg₁) g₂ ∈ multipliers H`. -/
theorem mulOp_mem_multipliers {g₁ g₂ : H} (hg₁ : g₁ ∈ multipliers H) (hg₂ : g₂ ∈ multipliers H) :
    mulOp H (mem_multipliers_iff.mp hg₁) g₂ ∈ multipliers H := by
  rw [mem_multipliers_iff]
  intro f
  refine ⟨mulOp H (mem_multipliers_iff.mp hg₁) (mulOp H (mem_multipliers_iff.mp hg₂) f),
    fun x ↦ ?_⟩
  simp only [mulOp_apply, mul_assoc]

end ClosedGraphMulOp

/-! ### Finite-Dimensional Euclidean Matrix Berezin Sets -/

section EuclideanMatrixBerezin

open scoped RKHS

private lemma finite_convex_iff_subsingleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : s.Finite) : Convex ℝ s ↔ s.Subsingleton := by
  refine ⟨fun hconv x hx y hy ↦ ?_, Set.Subsingleton.convex⟩
  by_contra hxy
  have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  let segMap : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hinj : Function.Injective segMap := fun t₁ t₂ ht ↦ by
    have hdiff : (t₁ - t₂) • (y - x) = 0 := by
      have h0 : segMap t₁ - segMap t₂ = 0 := sub_eq_zero.mpr ht
      simpa only [segMap] using (show (1 - t₁) • x + t₁ • y - ((1 - t₂) • x + t₂ • y) =
        (t₁ - t₂) • (y - x) by module).symm.trans h0
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hsub_ne)
  have hmaps : Set.image segMap (Set.Icc (0 : ℝ) 1) ⊆ s := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact hconv hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  exact (Set.Icc_infinite zero_lt_one).image hinj.injOn (hs.subset hmaps)

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The Berezin symbol of `Matrix.toEuclideanCLM A` on `EuclideanSpace 𝕜 (Fin n)` at `j : Fin n`
is the diagonal entry `A j j`. -/
@[scoped simp, scoped grind =]
theorem berezinSymbol_toEuclideanCLM (A : Matrix (Fin n) (Fin n) 𝕜) (j : Fin n) :
    berezinSymbol (Matrix.toEuclideanCLM (𝕜 := 𝕜) A) j = A j j := by
  rw [berezinSymbol_def, normKerFun_euclideanSpace, EuclideanSpace.inner_single_left, map_one,
    one_mul, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single, Matrix.mulVec_single_one,
    Matrix.col_apply]

/-- The Berezin set of `Matrix.toEuclideanCLM A` on `EuclideanSpace 𝕜 (Fin n)` is the set of
diagonal entries `Set.range A.diag`. -/
@[scoped simp, scoped grind =]
theorem berezinSet_toEuclideanCLM (A : Matrix (Fin n) (Fin n) 𝕜) :
    berezinSet (Matrix.toEuclideanCLM (𝕜 := 𝕜) A) = Set.range A.diag := by
  ext z
  simp [Matrix.diag_apply]

/-- The trace of `A : Matrix (Fin n) (Fin n) 𝕜` equals the sum of its Berezin symbol over
`Fin n`. -/
theorem trace_eq_sum_berezinSymbol_toEuclideanCLM (A : Matrix (Fin n) (Fin n) 𝕜) :
    A.trace = ∑ j : Fin n, berezinSymbol (Matrix.toEuclideanCLM (𝕜 := 𝕜) A) j := by
  simp [Matrix.trace, Matrix.diag_apply, berezinSymbol_toEuclideanCLM]

/-- **Matrix Berezin set convexity criterion**: for `A : Matrix (Fin n) (Fin n) 𝕜`, the Berezin
set of `Matrix.toEuclideanCLM A` is convex over `ℝ` if and only if all diagonal entries of `A`
are equal (`∀ i j : Fin n, A i i = A j j`). -/
theorem convex_berezinSet_toEuclideanCLM_iff (A : Matrix (Fin n) (Fin n) 𝕜) :
    Convex ℝ (berezinSet (Matrix.toEuclideanCLM (𝕜 := 𝕜) A)) ↔
      ∀ i j : Fin n, A i i = A j j := by
  rw [berezinSet_toEuclideanCLM, finite_convex_iff_subsingleton (Set.finite_range A.diag)]
  exact ⟨fun hs i j ↦ hs ⟨i, rfl⟩ ⟨j, rfl⟩,
    by rintro h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j⟩

end EuclideanMatrixBerezin

end RKHS

/-! ### Hardy-Space Monomial Multipliers -/

namespace TauCeti.HardySpace

open scoped TauCeti.HardySpace

/-- The constant Hardy basis vector `hardyBasis 0` (`z ↦ 1`) belongs to
`RKHS.multipliers TauCeti.HardySpace`. -/
theorem hardyBasis_zero_mem_multipliers :
    TauCeti.hardyBasis 0 ∈ RKHS.multipliers HardySpace := by
  rw [RKHS.mem_multipliers_iff, RKHS.isScalarMultiplier_iff]
  exact fun f ↦ ⟨f, fun w ↦ by simp⟩

/-- The coordinate Hardy basis vector `hardyBasis 1` (`z ↦ z`) belongs to
`RKHS.multipliers TauCeti.HardySpace`, witnessed by the unilateral shift
`TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)`. -/
theorem hardyBasis_one_mem_multipliers :
    TauCeti.hardyBasis 1 ∈ RKHS.multipliers HardySpace := by
  rw [RKHS.mem_multipliers_iff, RKHS.isScalarMultiplier_iff]
  intro f
  let S : HardySpace →L[ℂ] HardySpace := TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  refine ⟨S f, fun w ↦ ?_⟩
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  rw [coe_rkhs_apply, coe_rkhs_apply, coe_rkhs_apply, diskFunction_hardyBasis, pow_one]
  have hS_sum := (S f).hasSum_diskFunction hw
  let term : ℕ → ℂ := fun n ↦
    AddCircle.fourierCoeff ((S f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) n *
      (w : ℂ) ^ n
  have hterm0 : term 0 = 0 := by
    simp only [term, S, TauCeti.coe_toeplitz_fourierLp_one_apply,
      TauCeti.fourierCoeff_fourierLp_smul, Nat.cast_zero, zero_sub,
      f.fourierCoeff_eq_zero (by norm_num : (-1 : ℤ) < 0), zero_mul]
  have hterm_succ : ∀ k : ℕ, term (k + 1) =
      (w : ℂ) * (AddCircle.fourierCoeff
        (f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) k * (w : ℂ) ^ k) := by
    intro k
    have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    simp only [term, S, TauCeti.coe_toeplitz_fourierLp_one_apply,
      TauCeti.fourierCoeff_fourierLp_smul, hk, pow_succ']
    ring
  have hshift : HasSum term ((w : ℂ) * f.diskFunction w) := by
    rw [← hasSum_nat_add_iff' 1, Finset.range_one, Finset.sum_singleton, hterm0, sub_zero]
    exact ((f.hasSum_diskFunction hw).mul_left (w : ℂ)).congr_fun hterm_succ
  exact hS_sum.unique hshift

/-- Every nonnegative Fourier basis monomial `hardyBasis n` (`w ↦ w ^ n`) belongs to
`RKHS.multipliers TauCeti.HardySpace`. -/
theorem hardyBasis_mem_multipliers (n : ℕ) :
    TauCeti.hardyBasis n ∈ RKHS.multipliers HardySpace := by
  induction n with
  | zero => exact hardyBasis_zero_mem_multipliers
  | succ n ih =>
    have hprod := RKHS.mulOp_mem_multipliers hardyBasis_one_mem_multipliers ih
    have heq : RKHS.mulOp HardySpace (RKHS.mem_multipliers_iff.mp hardyBasis_one_mem_multipliers)
        (TauCeti.hardyBasis n) = TauCeti.hardyBasis (n + 1) := by
      refine RKHS.ext fun w ↦ ?_
      simp [pow_succ']
    rwa [heq] at hprod

end TauCeti.HardySpace

end
