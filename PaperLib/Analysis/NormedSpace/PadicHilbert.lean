module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
public import TauCeti.Topology.MetricSpace.Ultra.ContinuousMaps

import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Summation

/-!
# Non-Archimedean and $p$-adic Hilbert Spaces

This module develops the theory of non-Archimedean (or $p$-adic) inner products and $p$-adic
Hilbert spaces in the sense of Kalisch (1947), Diagana (2007), and Diagana and Ramaroson (2016),
together with their bilinear calculus, Riesz representation embedding into the strong dual,
unit-diagonal chordal bounds, canonical finite- and infinite-dimensional Kalisch models on
$\mathbb{K}^\iota$ and $C_0(I, \mathbb{K})$, Archimedean sharpness on
$(\mathbb{R}^2, \|\cdot\|_\infty)$, and concrete dyadic and isotropic $p$-adic witnesses.

Over an ultrametric normed field `K` and an ultrametric seminormed `K`-vector space `X`, a pairing
`B : X → X → K` satisfies `NormedSpace.IsPadicInnerProduct K B` if it is left-nondegenerate,
symmetric, left `K`-linear, and norm-contractive (`‖B x y‖ ≤ ‖x‖ * ‖y‖`). Unlike Archimedean inner
products, symmetry involves no field conjugation, so `B` is `K`-bilinear in both arguments and can
admit unit-norm isotropic vectors (`B v v = 0` with `‖v‖ = 1`). When `K` and a normed space `X`
are complete, `NormedSpace.IsPadicHilbertSpace K X` asserts the existence of such a pairing, while
`NormedSpace.PadicInnerProductSpace K X` bundles a distinguished pairing `padicInner`.

## Main declarations

* `NormedSpace.IsPadicInnerProduct`: four-axiom Kalisch--Diagana predicate for a non-Archimedean
  inner product `B : X → X → K` on an ultrametric seminormed space `X` over `K`.
* `NormedSpace.IsPadicInnerProduct.toBilinForm`,
  `NormedSpace.IsPadicInnerProduct.toContinuousLinearMap`,
  `NormedSpace.IsPadicInnerProduct.rieszCLM`: bundled symmetric nondegenerate `LinearMap.BilinForm`
  and contractive Riesz representation maps into `StrongDual K X`.
* `NormedSpace.IsPadicInnerProduct.sub_self_eq_two_sub_two_mul`,
  `NormedSpace.IsPadicInnerProduct.norm_two_sub_two_mul_le_norm_sub_sq`,
  `NormedSpace.IsPadicInnerProduct.sqrt_le_norm_sub_of_le_norm_two_sub_two_mul`,
  `NormedSpace.IsPadicInnerProduct.norm_two_sub_two_mul_le_norm_two`,
  `NormedSpace.IsPadicInnerProduct.norm_two_sub_two_mul_le_one`: characteristic-free unit-diagonal
  difference identity and ultrametric chordal bounds.
* `NormedSpace.IsPadicHilbertSpace`, `NormedSpace.PadicInnerProductSpace`: existential predicate
  for $p$-adic Hilbert spaces and bundled typeclass for non-Archimedean inner product spaces.
* `NormedSpace.piPadicInner`, `NormedSpace.isPadicInnerProduct_piPadicInner`,
  `NormedSpace.instPadicInnerProductSpacePi`, `NormedSpace.isPadicHilbertSpace_pi`,
  `NormedSpace.norm_pi_fin_eq_sup'`, `NormedSpace.isPadicInnerProduct_padicPi`,
  `NormedSpace.isPadicHilbertSpace_padicPi`: finite-dimensional Kalisch models on `ι → K`,
  `Fin d → K`, and `Fin d → ℚ_[p]`.
* `NormedSpace.summable_mul_zeroAtInfty`, `NormedSpace.c0PadicInner`,
  `NormedSpace.isPadicInnerProduct_c0PadicInner`, `NormedSpace.instPadicInnerProductSpaceC0`,
  `NormedSpace.isPadicHilbertSpace_c0`, `NormedSpace.isPadicHilbertSpace_c0_nat_padic`:
  infinite-dimensional Kalisch models on `C₀(I, K)` and `C₀(ℕ, ℚ_[p])`.
* `NormedSpace.norm_mul_norm_lt_norm_sum_mul_fin_two_real`,
  `NormedSpace.not_forall_norm_sum_mul_le_fin_two_real`,
  `NormedSpace.IsPadicInnerProduct.norm_two_sub_two_mul_le_inv_two_padic_two`,
  `NormedSpace.exists_unit_isotropic_padicPi_five_two`: Archimedean sharpness counterexample on
  `Fin 2 → ℝ`, dyadic $2$-adic unit-ball bound, and unit-norm isotropic witness in `Fin 2 → ℚ_[5]`.

## References

* K. Mahesh Krishna, *p-adic Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound*,
  arXiv:2503.05654 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ZeroAtInfty

namespace NormedSpace

/-! ### Non-Archimedean inner products and bilinear calculus -/

section PadicInnerProduct

/-- A pairing `B : X → X → K` on a seminormed vector space `X` over a normed field `K` is a
**non-Archimedean** (or **$p$-adic**) **inner product** in the sense of Kalisch (1947) and
Diagana (2007) if `K` and `X` carry ultrametric norms and `B` is left-nondegenerate, symmetric,
left `K`-linear, and norm-contractive (`‖B x y‖ ≤ ‖x‖ * ‖y‖`). -/
def IsPadicInnerProduct (K : Type*) {X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [NormedSpace K X] (B : X → X → K) : Prop :=
  IsUltrametricDist K ∧
  IsUltrametricDist X ∧
  (∀ x : X, (∀ y : X, B x y = 0) → x = 0) ∧
  (∀ x y : X, B x y = B y x) ∧
  (∀ (α : K) (x y z : X), B (α • x + y) z = α * B x z + B y z) ∧
  (∀ x y : X, ‖B x y‖ ≤ ‖x‖ * ‖y‖)

variable {K X : Type*} [NormedField K] [SeminormedAddCommGroup X] [NormedSpace K X]

/-- Definitional unfolding equality for `NormedSpace.IsPadicInnerProduct`. -/
theorem isPadicInnerProduct_def {B : X → X → K} :
    IsPadicInnerProduct K B =
      (IsUltrametricDist K ∧
      IsUltrametricDist X ∧
      (∀ x : X, (∀ y : X, B x y = 0) → x = 0) ∧
      (∀ x y : X, B x y = B y x) ∧
      (∀ (α : K) (x y z : X), B (α • x + y) z = α * B x z + B y z) ∧
      (∀ x y : X, ‖B x y‖ ≤ ‖x‖ * ‖y‖)) :=
  rfl

/-- Equivalence unfolding `NormedSpace.IsPadicInnerProduct` into ultrametricity and its four
defining clauses. -/
@[simp, grind =]
theorem isPadicInnerProduct_iff {B : X → X → K} :
    IsPadicInnerProduct K B ↔
      IsUltrametricDist K ∧
      IsUltrametricDist X ∧
      (∀ x : X, (∀ y : X, B x y = 0) → x = 0) ∧
      (∀ x y : X, B x y = B y x) ∧
      (∀ (α : K) (x y z : X), B (α • x + y) z = α * B x z + B y z) ∧
      (∀ x y : X, ‖B x y‖ ≤ ‖x‖ * ‖y‖) :=
  Iff.rfl

namespace IsPadicInnerProduct

variable {B : X → X → K}

/-- Ultrametricity of the scalar field `K` extracted from `IsPadicInnerProduct K B`. -/
theorem isUltrametricDist_scalar (hB : IsPadicInnerProduct K B) : IsUltrametricDist K :=
  hB.1

/-- Ultrametricity of the ambient space `X` extracted from `IsPadicInnerProduct K B`. -/
theorem isUltrametricDist_space (hB : IsPadicInnerProduct K B) : IsUltrametricDist X :=
  hB.2.1

/-- Left nondegeneracy: if `B x y = 0` for every right argument `y`, then `x = 0`. -/
theorem eq_zero_of_forall_right (hB : IsPadicInnerProduct K B) {x : X}
    (hx : ∀ y : X, B x y = 0) : x = 0 :=
  hB.2.2.1 x hx

/-- Symmetry of a non-Archimedean inner product: `B x y = B y x`. -/
theorem symm (hB : IsPadicInnerProduct K B) (x y : X) : B x y = B y x :=
  hB.2.2.2.1 x y

/-- Right nondegeneracy: if `B x y = 0` for every left argument `x`, then `y = 0`. -/
theorem eq_zero_of_forall_left (hB : IsPadicInnerProduct K B) {y : X}
    (hy : ∀ x : X, B x y = 0) : y = 0 :=
  hB.eq_zero_of_forall_right fun x ↦ by rw [hB.symm, hy]

/-- Combined left `K`-linearity: `B (α • x + y) z = α * B x z + B y z`. -/
theorem linear_left (hB : IsPadicInnerProduct K B) (α : K) (x y z : X) :
    B (α • x + y) z = α * B x z + B y z :=
  hB.2.2.2.2.1 α x y z

/-- Norm contractivity (Cauchy--Schwarz inequality): `‖B x y‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_le (hB : IsPadicInnerProduct K B) (x y : X) : ‖B x y‖ ≤ ‖x‖ * ‖y‖ :=
  hB.2.2.2.2.2 x y

section Derived

variable (hB : IsPadicInnerProduct K B)
include hB

/-- Separation of the seminorm: any vector of seminorm zero in an ultrametric seminormed space
admitting `IsPadicInnerProduct` is equal to `0`. -/
theorem eq_zero_of_norm_eq_zero {x : X} (hx : ‖x‖ = 0) : x = 0 :=
  hB.eq_zero_of_forall_right fun y ↦ norm_le_zero_iff.mp <| by
    simpa [hx] using hB.norm_le x y

/-- Additivity in the first argument: `B (x + y) z = B x z + B y z`. -/
theorem add_left (x y z : X) : B (x + y) z = B x z + B y z := by
  simpa only [one_smul, one_mul] using hB.linear_left 1 x y z

/-- Additivity in the second argument: `B x (y + z) = B x y + B x z`. -/
theorem add_right (x y z : X) : B x (y + z) = B x y + B x z := by
  rw [hB.symm, hB.add_left, hB.symm y x, hB.symm z x]

/-- Vanishing at zero in the first argument: `B 0 x = 0`. -/
theorem zero_left (x : X) : B 0 x = 0 := by
  have h0 : B 0 x + B 0 x = B 0 x + 0 := by
    rw [← hB.add_left, zero_add, add_zero]
  exact add_left_cancel h0

/-- Vanishing at zero in the second argument: `B x 0 = 0`. -/
theorem zero_right (x : X) : B x 0 = 0 := by
  rw [hB.symm, hB.zero_left]

/-- Scalar homogeneity in the first argument: `B (α • x) y = α * B x y`. -/
theorem smul_left (α : K) (x y : X) : B (α • x) y = α * B x y := by
  simpa only [add_zero, hB.zero_left] using hB.linear_left α x 0 y

/-- Scalar homogeneity in the second argument: `B x (α • y) = α * B x y`. -/
theorem smul_right (α : K) (x y : X) : B x (α • y) = α * B x y := by
  rw [hB.symm, hB.smul_left, hB.symm y x]

/-- Combined right `K`-linearity: `B x (α • y + z) = α * B x y + B x z`. -/
theorem linear_right (α : K) (x y z : X) : B x (α • y + z) = α * B x y + B x z := by
  rw [hB.add_right, hB.smul_right]

/-- Negation in the first argument: `B (-x) y = -B x y`. -/
theorem neg_left (x y : X) : B (-x) y = -B x y := by
  simpa only [neg_one_smul, neg_one_mul] using hB.smul_left (-1) x y

/-- Negation in the second argument: `B x (-y) = -B x y`. -/
theorem neg_right (x y : X) : B x (-y) = -B x y := by
  rw [hB.symm, hB.neg_left, hB.symm y x]

/-- Subtraction in the first argument: `B (x - y) z = B x z - B y z`. -/
theorem sub_left (x y z : X) : B (x - y) z = B x z - B y z := by
  rw [sub_eq_add_neg, hB.add_left, hB.neg_left, ← sub_eq_add_neg]

/-- Subtraction in the second argument: `B x (y - z) = B x y - B x z`. -/
theorem sub_right (x y z : X) : B x (y - z) = B x y - B x z := by
  rw [hB.symm, hB.sub_left, hB.symm y x, hB.symm z x]

/-- Linearity over finite sums in the first argument. -/
theorem sum_left {ι : Type*} (s : Finset ι) (f : ι → X) (y : X) :
    B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hB.zero_left]
  | insert i s hi ih => simp [Finset.sum_insert hi, hB.add_left, ih]

/-- Linearity over finite sums in the second argument. -/
theorem sum_right {ι : Type*} (x : X) (s : Finset ι) (f : ι → X) :
    B x (∑ i ∈ s, f i) = ∑ i ∈ s, B x (f i) := by
  rw [hB.symm, hB.sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ hB.symm (f i) x

/-- Diagonal norm bound: `‖B x x‖ ≤ ‖x‖ ^ 2`. -/
theorem norm_self_le_sq (x : X) : ‖B x x‖ ≤ ‖x‖ ^ 2 := by
  simpa only [sq] using hB.norm_le x x

/-- Characteristic-free unit-diagonal difference identity: whenever `B x x = 1` and `B y y = 1`,
`B (x - y) (x - y) = 2 - 2 * B x y`. -/
theorem sub_self_eq_two_sub_two_mul {x y : X} (hx : B x x = 1) (hy : B y y = 1) :
    B (x - y) (x - y) = (2 : K) - 2 * B x y := by
  rw [hB.sub_left, hB.sub_right, hB.sub_right, hB.symm y x, hx, hy]
  ring

/-- Chordal lower bound on squared norm distance: whenever `B x x = 1` and `B y y = 1`,
`‖2 - 2 * B x y‖ ≤ ‖x - y‖ ^ 2`. -/
theorem norm_two_sub_two_mul_le_norm_sub_sq {x y : X} (hx : B x x = 1) (hy : B y y = 1) :
    ‖(2 : K) - 2 * B x y‖ ≤ ‖x - y‖ ^ 2 := by
  rw [← hB.sub_self_eq_two_sub_two_mul hx hy]
  exact hB.norm_self_le_sq (x - y)

/-- Square-root chordal separation bound: whenever `B x x = 1`, `B y y = 1`, and
`c ≤ ‖2 - 2 * B x y‖`, one has `Real.sqrt c ≤ ‖x - y‖`. -/
theorem sqrt_le_norm_sub_of_le_norm_two_sub_two_mul {x y : X} (hx : B x x = 1) (hy : B y y = 1)
    {c : ℝ} (hc : c ≤ ‖(2 : K) - 2 * B x y‖) : Real.sqrt c ≤ ‖x - y‖ :=
  (Real.sqrt_le_left (norm_nonneg (x - y))).mpr
    (hc.trans (hB.norm_two_sub_two_mul_le_norm_sub_sq hx hy))

/-- Ultrametric upper bound on the closed unit ball with the field's dyadic factor `‖(2 : K)‖`:
whenever `‖x‖ ≤ 1` and `‖y‖ ≤ 1`, `‖2 - 2 * B x y‖ ≤ ‖(2 : K)‖`. -/
theorem norm_two_sub_two_mul_le_norm_two {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(2 : K) - 2 * B x y‖ ≤ ‖(2 : K)‖ := by
  have hUK : IsUltrametricDist K := hB.isUltrametricDist_scalar
  have hBxy : ‖B x y‖ ≤ 1 :=
    (hB.norm_le x y).trans (by nlinarith [norm_nonneg x, norm_nonneg y])
  have hsub : ‖(1 : K) - B x y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max (1 : K) (-B x y)).trans ?_
    rw [norm_one, norm_neg]
    exact max_le le_rfl hBxy
  have hfac : (2 : K) - 2 * B x y = 2 * (1 - B x y) := by ring
  rw [hfac, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg (2 : K)) hsub

/-- Ultrametric upper bound on the closed unit ball: whenever `‖x‖ ≤ 1` and `‖y‖ ≤ 1`,
`‖2 - 2 * B x y‖ ≤ 1`. -/
theorem norm_two_sub_two_mul_le_one {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(2 : K) - 2 * B x y‖ ≤ 1 := by
  have hUK : IsUltrametricDist K := hB.isUltrametricDist_scalar
  exact (hB.norm_two_sub_two_mul_le_norm_two hx hy).trans <| by
    simpa using IsUltrametricDist.norm_natCast_le_one K 2

/-- Pullback of a non-Archimedean inner product along a `K`-linear isometric equivalence. -/
theorem comp_linearIsometryEquiv {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace K Y]
    (e : Y ≃ₗᵢ[K] X) :
    IsPadicInnerProduct K (fun u v : Y ↦ B (e u) (e v)) := by
  have hUX : IsUltrametricDist X := hB.isUltrametricDist_space
  have hUY : IsUltrametricDist Y := ⟨fun u v w ↦ by
    simpa only [← e.isometry.dist_eq] using dist_triangle_max (e u) (e v) (e w)⟩
  refine ⟨hB.isUltrametricDist_scalar, hUY, fun u hu ↦ e.injective ?_,
    fun u v ↦ hB.symm (e u) (e v), fun α u v w ↦ ?_, fun u v ↦ ?_⟩
  · rw [map_zero]
    exact hB.eq_zero_of_forall_right fun x ↦ by
      simpa only [e.apply_symm_apply] using hu (e.symm x)
  · simp only [map_add, map_smul, hB.linear_left]
  · simpa only [e.norm_map] using hB.norm_le (e u) (e v)

/-- A non-Archimedean inner product bundled as a `K`-bilinear form `LinearMap.BilinForm K X`. -/
def toBilinForm : LinearMap.BilinForm K X where
  toFun x :=
    { toFun y := B x y
      map_add' := hB.add_right x
      map_smul' α y := hB.smul_right α x y }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ hB.add_left x₁ x₂ y
  map_smul' α x := LinearMap.ext fun y ↦ hB.smul_left α x y

/-- Definitional characterization of `toBilinForm` by evaluation. -/
theorem toBilinForm_def (x y : X) : hB.toBilinForm x y = B x y :=
  rfl

@[simp, grind =]
theorem toBilinForm_apply (x y : X) : hB.toBilinForm x y = B x y :=
  rfl

/-- The bilinear form associated to a non-Archimedean inner product is symmetric. -/
theorem isSymm_toBilinForm : hB.toBilinForm.IsSymm :=
  ⟨hB.symm⟩

/-- The bilinear form associated to a non-Archimedean inner product is nondegenerate. -/
theorem nondegenerate_toBilinForm : hB.toBilinForm.Nondegenerate :=
  ⟨fun _ ↦ hB.eq_zero_of_forall_right, fun _ ↦ hB.eq_zero_of_forall_left⟩

/-- The continuous `K`-linear functional `x ↦ B x y` in `StrongDual K X` attached to `y : X`. -/
def toContinuousLinearMap (y : X) : StrongDual K X :=
  LinearMap.mkContinuous
    { toFun x := B x y
      map_add' x₁ x₂ := hB.add_left x₁ x₂ y
      map_smul' α x := hB.smul_left α x y }
    ‖y‖ fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using hB.norm_le x y

/-- Definitional formula for `toContinuousLinearMap`. -/
theorem toContinuousLinearMap_def (y x : X) : hB.toContinuousLinearMap y x = B x y :=
  rfl

@[simp, grind =]
theorem toContinuousLinearMap_apply (y x : X) : hB.toContinuousLinearMap y x = B x y :=
  rfl

/-- Additivity of `y ↦ hB.toContinuousLinearMap y`. -/
theorem toContinuousLinearMap_add (y₁ y₂ : X) :
    hB.toContinuousLinearMap (y₁ + y₂) =
      hB.toContinuousLinearMap y₁ + hB.toContinuousLinearMap y₂ :=
  ContinuousLinearMap.ext fun x ↦ hB.add_right x y₁ y₂

/-- `K`-homogeneity of `y ↦ hB.toContinuousLinearMap y`. -/
theorem toContinuousLinearMap_smul (α : K) (y : X) :
    hB.toContinuousLinearMap (α • y) = α • hB.toContinuousLinearMap y :=
  ContinuousLinearMap.ext fun x ↦ hB.smul_right α x y

/-- `hB.toContinuousLinearMap` maps `0` to `0`. -/
@[simp, grind =]
theorem toContinuousLinearMap_zero : hB.toContinuousLinearMap 0 = 0 :=
  ContinuousLinearMap.ext fun x ↦ hB.zero_right x

/-- `hB.toContinuousLinearMap` commutes with negation. -/
theorem toContinuousLinearMap_neg (y : X) :
    hB.toContinuousLinearMap (-y) = -hB.toContinuousLinearMap y :=
  ContinuousLinearMap.ext fun x ↦ hB.neg_right x y

/-- `hB.toContinuousLinearMap` commutes with subtraction. -/
theorem toContinuousLinearMap_sub (y₁ y₂ : X) :
    hB.toContinuousLinearMap (y₁ - y₂) =
      hB.toContinuousLinearMap y₁ - hB.toContinuousLinearMap y₂ :=
  ContinuousLinearMap.ext fun x ↦ hB.sub_right x y₁ y₂

/-- The Riesz assignment `y ↦ hB.toContinuousLinearMap y` into `StrongDual K X` is injective. -/
theorem toContinuousLinearMap_injective : Function.Injective hB.toContinuousLinearMap := by
  intro y₁ y₂ h
  refine sub_eq_zero.mp (hB.eq_zero_of_forall_left fun x ↦ ?_)
  have hx : B x y₁ = B x y₂ := DFunLike.congr_fun h x
  rw [hB.sub_right, hx, sub_self]

/-- `hB.toContinuousLinearMap y = 0` if and only if `y = 0`. -/
@[simp, grind =]
theorem toContinuousLinearMap_eq_zero_iff {y : X} :
    hB.toContinuousLinearMap y = 0 ↔ y = 0 :=
  ⟨fun h ↦ hB.toContinuousLinearMap_injective (h.trans hB.toContinuousLinearMap_zero.symm),
    fun hy ↦ hy ▸ hB.toContinuousLinearMap_zero⟩

end Derived

end IsPadicInnerProduct

/-- Invariance of `NormedSpace.IsPadicInnerProduct` under `K`-linear isometric equivalences. -/
theorem isPadicInnerProduct_comp_linearIsometryEquiv_iff {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace K Y]
    (e : Y ≃ₗᵢ[K] X) {B : X → X → K} :
    IsPadicInnerProduct K (fun u v : Y ↦ B (e u) (e v)) ↔ IsPadicInnerProduct K B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearIsometryEquiv e⟩
  convert h.comp_linearIsometryEquiv e.symm with x y <;> simp

end PadicInnerProduct

/-! ### Operator-norm bounds for the Riesz representation over nontrivially normed fields -/

section RieszOperatorNorm

variable {K X : Type*} [NontriviallyNormedField K] [SeminormedAddCommGroup X] [NormedSpace K X]

namespace IsPadicInnerProduct

variable {B : X → X → K} (hB : IsPadicInnerProduct K B)
include hB

/-- Over a nontrivially normed ultrametric field `K`, the dual functional
`hB.toContinuousLinearMap y` has operator norm at most `‖y‖`. -/
theorem norm_toContinuousLinearMap_le (y : X) :
    ‖hB.toContinuousLinearMap y‖ ≤ ‖y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun x ↦ by
    simpa only [toContinuousLinearMap_apply, mul_comm] using hB.norm_le x y

/-- The contractive Riesz representation map `X →L[K] StrongDual K X` sending `y` to
`x ↦ B x y`. -/
noncomputable def rieszCLM : X →L[K] StrongDual K X :=
  LinearMap.mkContinuous
    { toFun := hB.toContinuousLinearMap
      map_add' := hB.toContinuousLinearMap_add
      map_smul' := hB.toContinuousLinearMap_smul }
    1 fun y ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        hB.norm_toContinuousLinearMap_le y

@[simp, grind =]
theorem rieszCLM_apply (y : X) : hB.rieszCLM y = hB.toContinuousLinearMap y :=
  rfl

/-- Injectivity of the continuous Riesz representation operator `hB.rieszCLM`. -/
theorem rieszCLM_injective : Function.Injective hB.rieszCLM :=
  hB.toContinuousLinearMap_injective

/-- The continuous Riesz representation operator `hB.rieszCLM` has operator norm at most `1`. -/
theorem norm_rieszCLM_le : ‖hB.rieszCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simpa only [rieszCLM_apply, one_mul] using hB.norm_toContinuousLinearMap_le y

end IsPadicInnerProduct

end RieszOperatorNorm

/-! ### $p$-adic Hilbert spaces and bundled non-Archimedean inner product spaces -/

section PadicHilbertSpace

/-- A normed space `X` over a normed field `K` is a **$p$-adic Hilbert space** (Kalisch 1947;
Diagana 2007; Diagana and Ramaroson 2016) if both `K` and `X` are complete and `X` admits a
non-Archimedean inner product `B : X → X → K` (which includes ultrametricity of `K` and `X`). -/
def IsPadicHilbertSpace (K X : Type*) [NormedField K] [NormedAddCommGroup X]
    [NormedSpace K X] : Prop :=
  CompleteSpace K ∧ CompleteSpace X ∧ ∃ B : X → X → K, IsPadicInnerProduct K B

/-- Definitional unfolding equality for `NormedSpace.IsPadicHilbertSpace`. -/
theorem isPadicHilbertSpace_def (K X : Type*) [NormedField K] [NormedAddCommGroup X]
    [NormedSpace K X] :
    IsPadicHilbertSpace K X =
      (CompleteSpace K ∧ CompleteSpace X ∧ ∃ B : X → X → K, IsPadicInnerProduct K B) :=
  rfl

/-- Equivalence unfolding `NormedSpace.IsPadicHilbertSpace`. -/
@[simp, grind =]
theorem isPadicHilbertSpace_iff {K X : Type*} [NormedField K] [NormedAddCommGroup X]
    [NormedSpace K X] :
    IsPadicHilbertSpace K X ↔
      CompleteSpace K ∧ CompleteSpace X ∧ ∃ B : X → X → K, IsPadicInnerProduct K B :=
  Iff.rfl

/-- Any non-Archimedean inner product on a complete Banach space over a complete normed field
witnesses `IsPadicHilbertSpace`. -/
theorem IsPadicInnerProduct.isPadicHilbertSpace {K X : Type*} [NormedField K] [CompleteSpace K]
    [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X] {B : X → X → K}
    (hB : IsPadicInnerProduct K B) :
    IsPadicHilbertSpace K X :=
  ⟨‹CompleteSpace K›, ‹CompleteSpace X›, B, hB⟩

/-- Bundled typeclass equipping an ultrametric normed `K`-vector space `X` with a distinguished
non-Archimedean inner product `padicInner : X → X → K`. -/
class PadicInnerProductSpace (K : Type*) (X : Type*) [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] where
  /-- The distinguished non-Archimedean inner product pairing `X → X → K`. -/
  padicInner : X → X → K
  /-- Proof that `padicInner` satisfies the Kalisch--Diagana inner-product axioms. -/
  isPadicInnerProduct_padicInner : IsPadicInnerProduct K padicInner

/-- Ergonomic projection of `PadicInnerProductSpace.padicInner` with instance-implicit ultrametric
hypotheses, allowing direct evaluation `padicInner K x y` on concrete models such as `ι → K`,
`Fin d → ℚ_[p]`, and `C₀(I, K)`. -/
abbrev padicInner (K : Type*) {X : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [PadicInnerProductSpace K X] (x y : X) : K :=
  PadicInnerProductSpace.padicInner x y

namespace PadicInnerProductSpace

section General

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [PadicInnerProductSpace K X]

/-- Symmetry of the bundled pairing `padicInner`. -/
theorem padicInner_symm (x y : X) : padicInner (K := K) x y = padicInner (K := K) y x :=
  isPadicInnerProduct_padicInner.symm x y

/-- Norm contractivity of the bundled pairing `padicInner`. -/
theorem norm_padicInner_le (x y : X) : ‖padicInner (K := K) x y‖ ≤ ‖x‖ * ‖y‖ :=
  isPadicInnerProduct_padicInner.norm_le x y

/-- Unit-diagonal difference identity for `padicInner`. -/
theorem sub_self_eq_two_sub_two_mul {x y : X}
    (hx : padicInner (K := K) x x = 1) (hy : padicInner (K := K) y y = 1) :
    padicInner (K := K) (x - y) (x - y) = (2 : K) - 2 * padicInner (K := K) x y :=
  isPadicInnerProduct_padicInner.sub_self_eq_two_sub_two_mul hx hy

/-- Chordal squared-norm lower bound for unit-diagonal vectors under `padicInner`. -/
theorem norm_two_sub_two_mul_le_norm_sub_sq {x y : X}
    (hx : padicInner (K := K) x x = 1) (hy : padicInner (K := K) y y = 1) :
    ‖(2 : K) - 2 * padicInner (K := K) x y‖ ≤ ‖x - y‖ ^ 2 :=
  isPadicInnerProduct_padicInner.norm_two_sub_two_mul_le_norm_sub_sq hx hy

/-- Square-root chordal separation bound for unit-diagonal vectors under `padicInner`. -/
theorem sqrt_le_norm_sub_of_le_norm_two_sub_two_mul {x y : X}
    (hx : padicInner (K := K) x x = 1) (hy : padicInner (K := K) y y = 1) {c : ℝ}
    (hc : c ≤ ‖(2 : K) - 2 * padicInner (K := K) x y‖) : Real.sqrt c ≤ ‖x - y‖ :=
  isPadicInnerProduct_padicInner.sqrt_le_norm_sub_of_le_norm_two_sub_two_mul hx hy hc

/-- Closed-unit-ball dyadic upper bound `‖2 - 2 * padicInner x y‖ ≤ ‖(2 : K)‖`. -/
theorem norm_two_sub_two_mul_le_norm_two {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(2 : K) - 2 * padicInner (K := K) x y‖ ≤ ‖(2 : K)‖ :=
  isPadicInnerProduct_padicInner.norm_two_sub_two_mul_le_norm_two hx hy

/-- Closed-unit-ball ultrametric upper bound `‖2 - 2 * padicInner x y‖ ≤ 1`. -/
theorem norm_two_sub_two_mul_le_one {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(2 : K) - 2 * padicInner (K := K) x y‖ ≤ 1 :=
  isPadicInnerProduct_padicInner.norm_two_sub_two_mul_le_one hx hy

end General

/-- Every complete `PadicInnerProductSpace` over a complete ultrametric field `K` satisfies
`IsPadicHilbertSpace K X`. -/
theorem isPadicHilbertSpace (K X : Type*) [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [CompleteSpace X] [PadicInnerProductSpace K X] :
    IsPadicHilbertSpace K X :=
  isPadicInnerProduct_padicInner.isPadicHilbertSpace

end PadicInnerProductSpace

end PadicHilbertSpace

end NormedSpace

/-- Linear isometric equivalences preserve `NormedSpace.IsPadicHilbertSpace`. -/
theorem LinearIsometryEquiv.isPadicHilbertSpace_iff {K X Y : Type*} [NormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
    (e : X ≃ₗᵢ[K] Y) :
    NormedSpace.IsPadicHilbertSpace K X ↔ NormedSpace.IsPadicHilbertSpace K Y := by
  refine ⟨fun ⟨hK, hX, B, hB⟩ ↦ ?_, fun ⟨hK, hY, B, hB⟩ ↦ ?_⟩
  · have hY : CompleteSpace Y := e.toIsometryEquiv.completeSpace_iff.mp hX
    exact ⟨hK, hY, fun u v ↦ B (e.symm u) (e.symm v), hB.comp_linearIsometryEquiv e.symm⟩
  · have hX : CompleteSpace X := e.toIsometryEquiv.completeSpace_iff.mpr hY
    exact ⟨hK, hX, fun u v ↦ B (e u) (e v), hB.comp_linearIsometryEquiv e⟩

namespace NormedSpace

/-! ### Finite-dimensional Kalisch model on `ι → K` and `Fin d → ℚ_[p]` -/

section PiModel

section DotProduct

variable {K ι : Type*} [NormedField K] [Fintype ι]

/-- The coordinate dot-product pairing `∑ j : ι, a j * b j` on the finite product space `ι → K`
equipped with the supremum norm. -/
def piPadicInner (a b : ι → K) : K :=
  ∑ j : ι, a j * b j

/-- Definitional sum formula for `NormedSpace.piPadicInner`. -/
theorem piPadicInner_def (a b : ι → K) : piPadicInner a b = ∑ j : ι, a j * b j :=
  rfl

/-- Agreement of `NormedSpace.piPadicInner` with `dotProduct`. -/
theorem piPadicInner_eq_dotProduct (a b : ι → K) : piPadicInner a b = dotProduct a b :=
  rfl

@[simp, grind =]
theorem piPadicInner_single_left [DecidableEq ι] (i : ι) (c : K) (b : ι → K) :
    piPadicInner (Pi.single i c) b = c * b i := by
  rw [piPadicInner_def, Fintype.sum_eq_single i fun j hj ↦ by simp [hj], Pi.single_eq_same]

@[simp, grind =]
theorem piPadicInner_single_right [DecidableEq ι] (a : ι → K) (i : ι) (c : K) :
    piPadicInner a (Pi.single i c) = a i * c := by
  rw [piPadicInner_def, Fintype.sum_eq_single i fun j hj ↦ by simp [hj], Pi.single_eq_same]

end DotProduct

section UltrametricPi

variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] [Fintype ι]

/-- **Kalisch's finite-dimensional model**: over an ultrametric normed field `K`, the dot-product
pairing `piPadicInner` is a non-Archimedean inner product on `ι → K` with the supremum norm. -/
theorem isPadicInnerProduct_piPadicInner :
    IsPadicInnerProduct K (piPadicInner (K := K) (ι := ι)) := by
  refine ⟨‹IsUltrametricDist K›, inferInstance, fun a ha ↦ ?_, fun a b ↦ ?_,
    fun α a b c ↦ ?_, fun a b ↦ ?_⟩
  · classical
    ext i
    have hi := ha (Pi.single i 1)
    simpa only [piPadicInner_single_right, mul_one, Pi.zero_apply] using hi
  · simp only [piPadicInner_def, mul_comm]
  · simp only [piPadicInner_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  · rw [piPadicInner_def]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (norm_nonneg a) (norm_nonneg b)) fun j _ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm a j) (norm_le_pi_norm b j) (norm_nonneg _) (norm_nonneg _)

/-- Canonical `PadicInnerProductSpace` instance on `ι → K` for a finite index type `ι` over an
ultrametric normed field `K`. -/
instance instPadicInnerProductSpacePi : PadicInnerProductSpace K (ι → K) where
  padicInner := piPadicInner
  isPadicInnerProduct_padicInner := isPadicInnerProduct_piPadicInner

@[simp, grind =]
theorem padicInner_pi_apply (a b : ι → K) :
    @PadicInnerProductSpace.padicInner K (ι → K) _ _ _ _ _ instPadicInnerProductSpacePi a b =
      piPadicInner a b :=
  rfl

end UltrametricPi

/-- Over a complete ultrametric normed field `K`, the finite product `ι → K` with the supremum norm
is a $p$-adic Hilbert space. -/
theorem isPadicHilbertSpace_pi (K ι : Type*) [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [Fintype ι] :
    IsPadicHilbertSpace K (ι → K) :=
  PadicInnerProductSpace.isPadicHilbertSpace K (ι → K)

/-- Explicit maximum-norm formula on `Fin d → K` when `1 ≤ d`: the `Pi` supremum norm equals
`Finset.univ.sup'` of the coordinate norms. -/
theorem norm_pi_fin_eq_sup' {K : Type*} [SeminormedAddCommGroup K] {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → K) :
    ‖x‖ = Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ ‖x j‖) := by
  set h0 : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine le_antisymm ?_ (Finset.sup'_le h0 _ fun j _ ↦ norm_le_pi_norm x j)
  have hnonneg : 0 ≤ Finset.univ.sup' h0 (fun j ↦ ‖x j‖) :=
    (norm_nonneg (x ⟨0, by omega⟩)).trans
      (Finset.le_sup' (fun j ↦ ‖x j‖) (Finset.mem_univ ⟨0, by omega⟩))
  exact (pi_norm_le_iff_of_nonneg hnonneg).mpr fun j ↦
    Finset.le_sup' (fun j ↦ ‖x j‖) (Finset.mem_univ j)

/-- Specialization of `isPadicInnerProduct_piPadicInner` to Kalisch's $p$-adic coordinate space
`Fin d → ℚ_[p]` for a prime `p`. -/
theorem isPadicInnerProduct_padicPi (p d : ℕ) [Fact p.Prime] :
    IsPadicInnerProduct ℚ_[p] (piPadicInner (K := ℚ_[p]) (ι := Fin d)) :=
  isPadicInnerProduct_piPadicInner

/-- For every prime `p` and dimension `d : ℕ`, `Fin d → ℚ_[p]` equipped with the supremum norm is
a $p$-adic Hilbert space. -/
theorem isPadicHilbertSpace_padicPi (p d : ℕ) [Fact p.Prime] :
    IsPadicHilbertSpace ℚ_[p] (Fin d → ℚ_[p]) :=
  isPadicHilbertSpace_pi ℚ_[p] (Fin d)

end PiModel

/-! ### Infinite-dimensional Kalisch model on `C₀(I, K)` and `C₀(ℕ, ℚ_[p])` -/

section C0Model

/-- Kalisch's series pairing `∑' i : I, a i * b i` on `C₀(I, K)` (unconditionally convergent
whenever `I` is discrete and `K` is a complete ultrametric normed field). -/
noncomputable def c0PadicInner {K I : Type*} [NormedField K] [TopologicalSpace I]
    (a b : C₀(I, K)) : K :=
  ∑' i : I, a i * b i

/-- Definitional `tsum` formula for `NormedSpace.c0PadicInner`. -/
theorem c0PadicInner_def {K I : Type*} [NormedField K] [TopologicalSpace I] (a b : C₀(I, K)) :
    c0PadicInner a b = ∑' i : I, a i * b i :=
  rfl

@[simp, grind =]
theorem c0PadicInner_single_left {K I : Type*} [NormedField K] [TopologicalSpace I]
    [DiscreteTopology I] [DecidableEq I] (i : I) (c : K) (b : C₀(I, K)) :
    c0PadicInner (ZeroAtInftyContinuousMap.single i c) b = c * b i := by
  rw [c0PadicInner_def, tsum_eq_single i fun j hj ↦ by
    simp [ZeroAtInftyContinuousMap.single_eq_of_ne hj],
    ZeroAtInftyContinuousMap.single_eq_same]

@[simp, grind =]
theorem c0PadicInner_single_right {K I : Type*} [NormedField K] [TopologicalSpace I]
    [DiscreteTopology I] [DecidableEq I] (a : C₀(I, K)) (i : I) (c : K) :
    c0PadicInner a (ZeroAtInftyContinuousMap.single i c) = a i * c := by
  rw [c0PadicInner_def, tsum_eq_single i fun j hj ↦ by
    simp [ZeroAtInftyContinuousMap.single_eq_of_ne hj],
    ZeroAtInftyContinuousMap.single_eq_same]

variable {K I : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [TopologicalSpace I] [DiscreteTopology I]

/-- For any two families `a, b ∈ C₀(I, K)` vanishing at infinity on a discrete index type `I` over
a complete ultrametric normed field `K`, the coordinatewise product `i ↦ a i * b i` is
unconditionally summable. -/
theorem summable_mul_zeroAtInfty (a b : C₀(I, K)) :
    Summable (fun i : I ↦ a i * b i) :=
  (a * b).summable

/-- Unconditional convergence of `(a i * b i)` to `c0PadicInner a b`. -/
theorem hasSum_mul_c0PadicInner (a b : C₀(I, K)) :
    HasSum (fun i : I ↦ a i * b i) (c0PadicInner a b) :=
  (summable_mul_zeroAtInfty a b).hasSum

/-- **Kalisch's infinite-dimensional model**: over a complete ultrametric normed field `K` and a
discrete index type `I`, `c0PadicInner` is a non-Archimedean inner product on `C₀(I, K)`. -/
theorem isPadicInnerProduct_c0PadicInner :
    IsPadicInnerProduct K (c0PadicInner (K := K) (I := I)) := by
  refine ⟨‹IsUltrametricDist K›, inferInstance, fun a ha ↦ ?_, fun a b ↦ ?_,
    fun α a b c ↦ ?_, fun a b ↦ ?_⟩
  · classical
    ext i
    have hi := ha (ZeroAtInftyContinuousMap.single i 1)
    simpa only [c0PadicInner_single_right, mul_one, zero_apply] using hi
  · simp only [c0PadicInner_def, mul_comm]
  · simp only [c0PadicInner_def, add_apply, smul_apply, smul_eq_mul, add_mul, mul_assoc]
    rw [((summable_mul_zeroAtInfty a c).mul_left α).tsum_add (summable_mul_zeroAtInfty b c),
      tsum_mul_left]
  · rw [c0PadicInner_def]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (mul_nonneg (norm_nonneg a) (norm_nonneg b)) fun i ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (ZeroAtInftyContinuousMap.norm_coe_le_norm a i)
      (ZeroAtInftyContinuousMap.norm_coe_le_norm b i) (norm_nonneg _) (norm_nonneg _)

/-- Canonical `PadicInnerProductSpace` instance on `C₀(I, K)` for a discrete index type `I` and a
complete ultrametric normed field `K`. -/
noncomputable instance instPadicInnerProductSpaceC0 : PadicInnerProductSpace K C₀(I, K) where
  padicInner := c0PadicInner
  isPadicInnerProduct_padicInner := isPadicInnerProduct_c0PadicInner

@[simp, grind =]
theorem padicInner_c0_apply (a b : C₀(I, K)) :
    @PadicInnerProductSpace.padicInner K C₀(I, K) _ _ _ _ _ instPadicInnerProductSpaceC0 a b =
      c0PadicInner a b :=
  rfl

end C0Model

/-- Over a complete ultrametric normed field `K`, the space `C₀(I, K)` of families vanishing at
infinity on a discrete index type `I` is a $p$-adic Hilbert space. -/
theorem isPadicHilbertSpace_c0 (K I : Type*) [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [TopologicalSpace I] [DiscreteTopology I] :
    IsPadicHilbertSpace K C₀(I, K) :=
  PadicInnerProductSpace.isPadicHilbertSpace K C₀(I, K)

/-- For every prime `p`, Kalisch's sequence space `C₀(ℕ, ℚ_[p])` is a $p$-adic Hilbert space. -/
theorem isPadicHilbertSpace_c0_nat_padic (p : ℕ) [Fact p.Prime] :
    IsPadicHilbertSpace ℚ_[p] C₀(ℕ, ℚ_[p]) :=
  isPadicHilbertSpace_c0 ℚ_[p] ℕ

/-! ### Archimedean sharpness, dyadic tightening, and $p$-adic isotropic witnesses -/

section SharpnessAndWitnesses

/-- **Archimedean sharpness at `(1, 1)`**: on `Fin 2 → ℝ` equipped with the supremum norm, the
vector `fun _ ↦ (1 : ℝ)` satisfies `‖x‖ * ‖x‖ < ‖∑ j : Fin 2, x j * x j‖` (`1 < 2`). -/
theorem norm_mul_norm_lt_norm_sum_mul_fin_two_real :
    ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ * ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ <
      ‖∑ j : Fin 2, (fun _ : Fin 2 ↦ (1 : ℝ)) j * (fun _ : Fin 2 ↦ (1 : ℝ)) j‖ := by
  have hv : ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ = 1 := by simp
  rw [hv]
  norm_num

/-- **Archimedean sharpness counterexample**: on `Fin 2 → ℝ` with the supremum norm, the standard
dot-product pairing `fun a b ↦ ∑ j : Fin 2, a j * b j` fails norm contractivity
`∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖`, showing that `[IsUltrametricDist K]` cannot be dropped in
`isPadicInnerProduct_piPadicInner`. -/
theorem not_forall_norm_sum_mul_le_fin_two_real :
    ¬ ∀ x y : Fin 2 → ℝ, ‖∑ j : Fin 2, x j * y j‖ ≤ ‖x‖ * ‖y‖ := by
  intro h
  exact not_lt_of_ge (h (fun _ ↦ 1) (fun _ ↦ 1)) norm_mul_norm_lt_norm_sum_mul_fin_two_real

/-- **Dyadic unit-ball tightening**: in any $2$-adic inner product space over `ℚ_[2]`, vectors
`x, y` in the closed unit ball satisfy the strict sub-unit bound
`‖(2 : ℚ_[2]) - 2 * B x y‖ ≤ 2⁻¹`. -/
theorem IsPadicInnerProduct.norm_two_sub_two_mul_le_inv_two_padic_two {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℚ_[2] X]
    {B : X → X → ℚ_[2]} (hB : IsPadicInnerProduct ℚ_[2] B) {x y : X} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) :
    ‖(2 : ℚ_[2]) - 2 * B x y‖ ≤ 2⁻¹ := by
  have h2 := hB.norm_two_sub_two_mul_le_norm_two hx hy
  have hp : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
    simpa using Padic.norm_p (p := 2)
  exact h2.trans_eq hp

/-- Local primality witness `Fact (Nat.Prime 5)` providing `NormedField ℚ_[5]` for the $5$-adic
isotropic vector benchmark. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- **Unit-norm isotropic witness in `Fin 2 → ℚ_[5]`**: unlike Archimedean inner product spaces,
the $5$-adic Kalisch plane `Fin 2 → ℚ_[5]` contains a vector `v` of supremum norm `‖v‖ = 1` with
`piPadicInner v v = 0`. -/
theorem exists_unit_isotropic_padicPi_five_two :
    ∃ v : Fin 2 → ℚ_[5], ‖v‖ = 1 ∧ piPadicInner v v = 0 := by
  let F : Polynomial ℤ_[5] := Polynomial.X ^ 2 + 1
  have haeval : F.aeval (2 : ℤ_[5]) = (5 : ℤ_[5]) := by
    simp only [F, map_add, map_pow, map_one, Polynomial.aeval_X]
    norm_num
  have hderiv : F.derivative.aeval (2 : ℤ_[5]) = (4 : ℤ_[5]) := by
    simp only [F, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      add_zero, Nat.cast_ofNat, map_mul, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    norm_num
  have hnorm5 : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by
    change ‖((5 : ℤ_[5]) : ℚ_[5])‖ = (5 : ℝ)⁻¹
    exact_mod_cast Padic.norm_p (p := 5)
  have hnorm4 : ‖(4 : ℤ_[5])‖ = 1 := by
    change ‖((4 : ℕ) : ℚ_[5])‖ = 1
    rw [Padic.norm_natCast_eq_one_iff]
    decide
  have hhensel : ‖F.aeval (2 : ℤ_[5])‖ < ‖F.derivative.aeval (2 : ℤ_[5])‖ ^ 2 := by
    rw [haeval, hderiv, hnorm5, hnorm4]
    norm_num
  obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hhensel
  have hz_sq : ((z : ℚ_[5]) ^ 2) + 1 = 0 := by
    have hz' : z ^ 2 + 1 = 0 := by
      simpa only [F, map_add, map_pow, map_one, Polynomial.aeval_X] using hz
    have hcast := congrArg ((↑) : ℤ_[5] → ℚ_[5]) hz'
    simpa only [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_one, PadicInt.coe_zero] using hcast
  refine ⟨![1, (z : ℚ_[5])], ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
      fin_cases j
      · simp
      · simpa using z.norm_le_one
    · simpa using norm_le_pi_norm (![1, (z : ℚ_[5])] : Fin 2 → ℚ_[5]) 0
  · rw [piPadicInner_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← sq]
    linear_combination hz_sq

end SharpnessAndWitnesses

end NormedSpace
