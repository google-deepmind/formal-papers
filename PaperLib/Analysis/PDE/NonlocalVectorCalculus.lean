module

public import PaperLib.Analysis.PDE.Nonlocal
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Vector Calculus, Divergence Theorems, Green Identities, and Balance Laws

This module develops measure-theoretic nonlocal vector calculus on a measure space $(X, \mu)$
with values in a real inner product space $H$, driven by an antisymmetric two-point interaction
kernel $\alpha : X \times X \to H$ satisfying $\alpha(x, y) = -\alpha(y, x)$. It introduces the
nonlocal divergence $\mathcal{D}_\mu$, the confined nonlocal divergence $\mathcal{D}_{\mu, S}$ on
a subset $S \subseteq X$, and the nonlocal gradient (adjoint operator) $\mathcal{D}^\ast_\alpha$,
proves the global and confined nonlocal divergence theorems, establishes the nonlocal adjoint and
Green identities, connects $\mathcal{D}_{\mu, S}(-\Theta \mathcal{D}^\ast_\alpha u)$ and
$\langle \mathcal{D}^\ast_\alpha v, \Theta \mathcal{D}^\ast_\alpha u \rangle_H$ to the scalar
nonlocal operators and Dirichlet forms of `PaperLib.Analysis.PDE.Nonlocal`, proves the
four-way equivalence of nonlocal balance laws, and supplies concrete positive and negative
witnesses on $\mathbb{R}$.

## Main declarations

* `PDE.IsAntisymKernel`: antisymmetric two-point vector kernels
  $\alpha(x, y) = -\alpha(y, x)$, with closure properties and a non-antisymmetry witness.
* `PDE.nonlocalDiv`, `PDE.nonlocalDivOn`: global and $S$-confined nonlocal
  divergence operators $\mathcal{D}_\mu(f)$ and $\mathcal{D}_{\mu, S}(f)$, annihilating the
  antisymmetric part of $f$ and agreeing when $\alpha$ is supported on $S \times S$.
* `PDE.nonlocalGrad`: nonlocal gradient $(\mathcal{D}^\ast_\alpha u)(x, y) =
  -(u(y) - u(x)) \alpha(x, y)$, symmetric in $(x, y)$ whenever $\alpha$ is antisymmetric.
* `PDE.IsAntisymKernel.integral_nonlocalDiv_eq_zero`,
  `PDE.IsAntisymKernel.setIntegral_nonlocalDiv_eq_neg_compl`,
  `PDE.IsAntisymKernel.setIntegral_compl_nonlocalDiv_eq_diff`,
  `PDE.IsAntisymKernel.setIntegral_nonlocalDivOn_eq_zero`,
  `PDE.IsAntisymKernel.setIntegral_nonlocalDivOn_eq_neg_diff`: global and confined
  nonlocal divergence theorems.
* `PDE.IsAntisymKernel.integral_mul_nonlocalDiv_eq`,
  `PDE.IsAntisymKernel.setIntegral_mul_nonlocalDivOn_eq`,
  `PDE.IsAntisymKernel.setIntegral_mul_nonlocalDiv_eq_of_support`,
  `PDE.IsAntisymKernel.setIntegral_mul_nonlocalDivOn_nonlocalGrad_eq`: nonlocal adjoint
  and Green integration-by-parts identities.
* `PDE.IsAntisymKernel.inner_nonlocalGrad_clm_eq`,
  `PDE.IsAntisymKernel.nonlocalDivOn_neg_clm_nonlocalGrad_eq`,
  `PDE.IsAntisymKernel.setIntegral_inner_nonlocalGrad_clm_eq_nonlocalDirichletForm`:
  bridge identities relating $(\mathcal{D}_{\mu, S}, \mathcal{D}^\ast_\alpha)$ with tensor
  conductivities $\Theta$ to `TauCeti.PDE.nonlocalOperator` and
  `TauCeti.PDE.nonlocalDirichletForm`.
* `PDE.IsAntisymBalanceIntegrand`, `PDE.HasNoSelfInteraction`,
  `PDE.SatisfiesActionReaction`, `PDE.IsAdditiveInteraction`,
  `PDE.balanceLaw_tfae`: four-way equivalence of antisymmetry, no self-interaction,
  action--reaction, and additivity for integrable two-point balance densities on second-countable
  Hausdorff spaces with $\sigma$-finite atomless measures.
* `PDE.exists_witness_nonlocalVectorCalculus_real`,
  `PDE.not_isAntisymBalanceIntegrand_indicator_square`: active concrete witness and
  sharpness counterexample on $(\mathbb{R}, \mathrm{volume})$.

## References

* Nathanial Burch, Marta D'Elia, R. B. Lehoucq, *The exit-time problem for a Markov jump
  process*, arXiv:1411.1817 (2014) (source licensed under CC-PDDC).
-/

@[expose] public section

noncomputable section

namespace PDE

open _root_.MeasureTheory Set TauCeti.PDE
open scoped ENNReal InnerProductSpace

/-! ### Antisymmetric two-point vector kernels -/

section AntisymKernel

/-- Antisymmetry predicate $\alpha(x, y) = -\alpha(y, x)$ for a two-point kernel
$\alpha : X \to X \to H$. -/
def IsAntisymKernel {X H : Type*} [Neg H] (α : X → X → H) : Prop :=
  ∀ x y, α x y = -α y x

/-- Definitional expansion of `PDE.IsAntisymKernel`. -/
theorem isAntisymKernel_def {X H : Type*} [Neg H] (α : X → X → H) :
    IsAntisymKernel α = (∀ x y, α x y = -α y x) := rfl

/-- Characterization of `PDE.IsAntisymKernel` as pointwise antisymmetry
$\alpha(x, y) = -\alpha(y, x)$. -/
@[simp, grind =]
theorem isAntisymKernel_iff {X H : Type*} [Neg H] {α : X → X → H} :
    IsAntisymKernel α ↔ ∀ x y, α x y = -α y x := Iff.rfl

/-- Negated-swap form $-\alpha(y, x) = \alpha(x, y)$ of an antisymmetric kernel. -/
theorem IsAntisymKernel.neg_symm {X H : Type*} [Neg H] {α : X → X → H}
    (hα : IsAntisymKernel α) (x y : X) :
    -α y x = α x y := (hα x y).symm

/-- Swapped-argument form $\alpha(y, x) = -\alpha(x, y)$ of an antisymmetric kernel. -/
theorem IsAntisymKernel.symm_neg {X H : Type*} [Neg H] {α : X → X → H}
    (hα : IsAntisymKernel α) (x y : X) :
    α y x = -α x y := hα y x

/-- The zero kernel is antisymmetric. -/
theorem isAntisymKernel_zero (X H : Type*) [NegZeroClass H] :
    IsAntisymKernel (0 : X → X → H) :=
  fun _ _ ↦ neg_zero.symm

/-- A difference kernel $(x, y) \mapsto g(x) - g(y)$ is antisymmetric. -/
theorem isAntisymKernel_sub {X H : Type*} [AddGroup H] (g : X → H) :
    IsAntisymKernel (fun x y ↦ g x - g y) :=
  fun x y ↦ (neg_sub (g y) (g x)).symm

/-- Negating an antisymmetric kernel preserves antisymmetry. -/
theorem IsAntisymKernel.neg {X H : Type*} [Neg H] {α : X → X → H}
    (hα : IsAntisymKernel α) : IsAntisymKernel (fun x y ↦ -α x y) :=
  fun x y ↦ congrArg Neg.neg (hα x y)

/-- Pointwise sum of two antisymmetric kernels is antisymmetric. -/
theorem IsAntisymKernel.add {X H : Type*} [AddCommGroup H] {α β : X → X → H}
    (hα : IsAntisymKernel α) (hβ : IsAntisymKernel β) :
    IsAntisymKernel (fun x y ↦ α x y + β x y) :=
  fun x y ↦ by dsimp only; rw [hα x y, hβ x y, neg_add]

/-- Pointwise subtraction of two antisymmetric kernels is antisymmetric. -/
theorem IsAntisymKernel.sub {X H : Type*} [AddCommGroup H] {α β : X → X → H}
    (hα : IsAntisymKernel α) (hβ : IsAntisymKernel β) :
    IsAntisymKernel (fun x y ↦ α x y - β x y) :=
  fun x y ↦ by dsimp only; rw [hα x y, hβ x y, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]

/-- Real scalar scaling of an antisymmetric kernel preserves antisymmetry. -/
theorem IsAntisymKernel.smul {X H : Type*} [AddCommGroup H] [Module ℝ H] {α : X → X → H}
    (hα : IsAntisymKernel α) (c : ℝ) :
    IsAntisymKernel (fun x y ↦ c • α x y) :=
  fun x y ↦ by dsimp only; rw [hα x y, smul_neg]

/-- An antisymmetric real-module kernel vanishes on the diagonal $(x, x)$. -/
theorem IsAntisymKernel.diag_eq_zero {X H : Type*} [AddCommGroup H] [Module ℝ H]
    {α : X → X → H} (hα : IsAntisymKernel α) (x : X) : α x x = 0 := by
  have h0 : α x x = -α x x := hα x x
  have h2 : (2 : ℝ) • α x x = 0 := by
    calc
      (2 : ℝ) • α x x = α x x + α x x := two_smul ℝ (α x x)
      _ = -α x x + α x x := by nth_rw 1 [h0]
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Non-antisymmetry witness on $\mathbb{R}$: the constant kernel $(x, y) \mapsto 1$ is not
antisymmetric. -/
theorem not_isAntisymKernel_const_one :
    ¬ IsAntisymKernel (fun _ _ : ℝ ↦ (1 : ℝ)) := by
  intro h
  have h0 := h 0 0
  norm_num at h0

end AntisymKernel

/-! ### Nonlocal divergence, confined divergence, and nonlocal gradient operators -/

section NonlocalOperators

/-- Nonlocal divergence $\mathcal{D}_\mu(f)(x) =
\int_X \langle f(x, y) + f(y, x),\, \alpha(x, y) \rangle_H \, \mathrm{d}\mu(y)$
with respect to kernel $\alpha$ and measure $\mu$. -/
def nonlocalDiv {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (α f : X → X → H) (x : X) : ℝ :=
  ∫ y, ⟪f x y + f y x, α x y⟫_ℝ ∂μ

/-- Definitional expansion of `PDE.nonlocalDiv`. -/
theorem nonlocalDiv_def {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (α f : X → X → H) :
    nonlocalDiv μ α f = fun x ↦ ∫ y, ⟪f x y + f y x, α x y⟫_ℝ ∂μ := rfl

/-- Pointwise evaluation formula for `PDE.nonlocalDiv`. -/
@[simp, grind =]
theorem nonlocalDiv_apply {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (α f : X → X → H) (x : X) :
    nonlocalDiv μ α f x = ∫ y, ⟪f x y + f y x, α x y⟫_ℝ ∂μ := rfl

/-- Confined nonlocal divergence on a subset $S \subseteq X$, defined by restricting $\mu$ to $S$:
$\mathcal{D}_{\mu, S}(f)(x) = \int_S \langle f(x, y) + f(y, x),\, \alpha(x, y) \rangle_H \,
\mathrm{d}\mu(y)$. -/
def nonlocalDivOn {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (S : Set X) (α f : X → X → H) (x : X) : ℝ :=
  nonlocalDiv (μ.restrict S) α f x

/-- Definitional expansion of `PDE.nonlocalDivOn`. -/
theorem nonlocalDivOn_def {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (S : Set X) (α f : X → X → H) :
    nonlocalDivOn μ S α f = nonlocalDiv (μ.restrict S) α f := rfl

/-- Pointwise evaluation formula for `PDE.nonlocalDivOn`. -/
@[simp, grind =]
theorem nonlocalDivOn_apply {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (S : Set X) (α f : X → X → H) (x : X) :
    nonlocalDivOn μ S α f x = ∫ y in S, ⟪f x y + f y x, α x y⟫_ℝ ∂μ := rfl

/-- Confining the nonlocal divergence to `Set.univ` recovers the global nonlocal divergence. -/
theorem nonlocalDivOn_univ {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (α f : X → X → H) (x : X) :
    nonlocalDivOn μ univ α f x = nonlocalDiv μ α f x := by
  rw [nonlocalDivOn_def, Measure.restrict_univ]

/-- The nonlocal divergence of the zero two-point vector field vanishes identically. -/
theorem nonlocalDiv_zero {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (α : X → X → H) (x : X) :
    nonlocalDiv μ α 0 x = 0 := by
  simp

/-- The nonlocal divergence with respect to the zero kernel vanishes identically. -/
theorem nonlocalDiv_zero_kernel {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (f : X → X → H) (x : X) :
    nonlocalDiv μ 0 f x = 0 := by
  simp

/-- Pointwise additivity of `PDE.nonlocalDiv` under integrability of both fields. -/
theorem nonlocalDiv_add {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure X} {α f g : X → X → H} {x : X}
    (hf : Integrable (fun y ↦ ⟪f x y + f y x, α x y⟫_ℝ) μ)
    (hg : Integrable (fun y ↦ ⟪g x y + g y x, α x y⟫_ℝ) μ) :
    nonlocalDiv μ α (f + g) x = nonlocalDiv μ α f x + nonlocalDiv μ α g x := by
  simp only [nonlocalDiv_apply, Pi.add_apply]
  have hcongr : (fun y ↦ ⟪(f x y + g x y) + (f y x + g y x), α x y⟫_ℝ) =
      fun y ↦ ⟪f x y + f y x, α x y⟫_ℝ + ⟪g x y + g y x, α x y⟫_ℝ := by
    ext y
    rw [add_add_add_comm, inner_add_left]
  rw [hcongr, integral_add hf hg]

/-- Scalar homogeneity $\mathcal{D}_\mu(c f)(x) = c\, \mathcal{D}_\mu(f)(x)$ of the nonlocal
divergence. -/
theorem nonlocalDiv_smul {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (c : ℝ) (α f : X → X → H) (x : X) :
    nonlocalDiv μ α (c • f) x = c * nonlocalDiv μ α f x := by
  simp only [nonlocalDiv_apply, Pi.smul_apply]
  have hcongr : (fun y ↦ ⟪c • f x y + c • f y x, α x y⟫_ℝ) =
      fun y ↦ c * ⟪f x y + f y x, α x y⟫_ℝ := by
    ext y
    rw [← smul_add, inner_smul_left]
    rfl
  rw [hcongr, integral_const_mul]

/-- Sign homogeneity $\mathcal{D}_\mu(-f)(x) = -\mathcal{D}_\mu(f)(x)$ of the nonlocal
divergence. -/
theorem nonlocalDiv_neg {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (α f : X → X → H) (x : X) :
    nonlocalDiv μ α (-f) x = -nonlocalDiv μ α f x := by
  have h := nonlocalDiv_smul μ (-1 : ℝ) α f x
  simp only [neg_one_smul, neg_one_mul] at h
  exact h

/-- Pointwise subtraction linearity of `PDE.nonlocalDiv` under integrability. -/
theorem nonlocalDiv_sub {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure X} {α f g : X → X → H} {x : X}
    (hf : Integrable (fun y ↦ ⟪f x y + f y x, α x y⟫_ℝ) μ)
    (hg : Integrable (fun y ↦ ⟪g x y + g y x, α x y⟫_ℝ) μ) :
    nonlocalDiv μ α (f - g) x = nonlocalDiv μ α f x - nonlocalDiv μ α g x := by
  have hg_neg : Integrable (fun y ↦ ⟪(-g) x y + (-g) y x, α x y⟫_ℝ) μ := by
    refine hg.neg.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.neg_apply, ← neg_add, inner_neg_left]
  rw [sub_eq_add_neg, nonlocalDiv_add hf hg_neg, nonlocalDiv_neg, sub_eq_add_neg]

/-- The nonlocal divergence vanishes identically on any antisymmetric two-point field
$f(x, y) = -f(y, x)$. -/
theorem nonlocalDiv_eq_zero_of_antisym {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (α : X → X → H) {f : X → X → H}
    (hf : ∀ x y, f x y = -f y x) (x : X) :
    nonlocalDiv μ α f x = 0 := by
  simp only [nonlocalDiv_apply]
  have h0 : ∀ y, f x y + f y x = 0 := fun y ↦ by rw [hf x y, neg_add_cancel]
  simp [h0]

/-- The nonlocal divergence depends only on the symmetric part
$\frac{1}{2}(f(x, y) + f(y, x))$ of $f$. -/
theorem nonlocalDiv_symmPart {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (α f : X → X → H) (x : X) :
    nonlocalDiv μ α f x =
      nonlocalDiv μ α (fun a b ↦ (1 / 2 : ℝ) • (f a b + f b a)) x := by
  simp only [nonlocalDiv_apply]
  congr 1 with y
  have hsum : (1 / 2 : ℝ) • (f x y + f y x) + (1 / 2 : ℝ) • (f y x + f x y) = f x y + f y x := by
    rw [add_comm (f y x) (f x y), ← add_smul]
    norm_num
  rw [hsum]

/-- The confined nonlocal divergence of the zero field vanishes identically. -/
theorem nonlocalDivOn_zero {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (S : Set X) (α : X → X → H) (x : X) :
    nonlocalDivOn μ S α 0 x = 0 :=
  nonlocalDiv_zero (μ.restrict S) α x

/-- The confined nonlocal divergence with respect to the zero kernel vanishes identically. -/
theorem nonlocalDivOn_zero_kernel {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (S : Set X) (f : X → X → H) (x : X) :
    nonlocalDivOn μ S 0 f x = 0 := by
  simp

/-- Pointwise additivity of `PDE.nonlocalDivOn` under $\mu|_S$-integrability. -/
theorem nonlocalDivOn_add {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure X} {S : Set X} {α f g : X → X → H} {x : X}
    (hf : Integrable (fun y ↦ ⟪f x y + f y x, α x y⟫_ℝ) (μ.restrict S))
    (hg : Integrable (fun y ↦ ⟪g x y + g y x, α x y⟫_ℝ) (μ.restrict S)) :
    nonlocalDivOn μ S α (f + g) x = nonlocalDivOn μ S α f x + nonlocalDivOn μ S α g x :=
  nonlocalDiv_add hf hg

/-- Scalar homogeneity of `PDE.nonlocalDivOn`. -/
theorem nonlocalDivOn_smul {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (S : Set X) (c : ℝ) (α f : X → X → H) (x : X) :
    nonlocalDivOn μ S α (c • f) x = c * nonlocalDivOn μ S α f x :=
  nonlocalDiv_smul (μ.restrict S) c α f x

/-- The confined nonlocal divergence vanishes on any antisymmetric two-point field. -/
theorem nonlocalDivOn_eq_zero_of_antisym {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (S : Set X) (α : X → X → H) {f : X → X → H}
    (hf : ∀ x y, f x y = -f y x) (x : X) :
    nonlocalDivOn μ S α f x = 0 :=
  nonlocalDiv_eq_zero_of_antisym (μ.restrict S) α hf x

/-- The confined nonlocal divergence depends only on the symmetric part of $f$. -/
theorem nonlocalDivOn_symmPart {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (S : Set X) (α f : X → X → H) (x : X) :
    nonlocalDivOn μ S α f x =
      nonlocalDivOn μ S α (fun a b ↦ (1 / 2 : ℝ) • (f a b + f b a)) x :=
  nonlocalDiv_symmPart (μ.restrict S) α f x

/-- If $\alpha(x, y) = 0$ whenever $x \notin S$ or $y \notin S$, then $\mathcal{D}_\mu(f)(x) = 0$
for every $x \notin S$. -/
theorem nonlocalDiv_eq_zero_of_notMem_support {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} {S : Set X}
    {α f : X → X → H} (hsupp : ∀ x y, (x ∉ S ∨ y ∉ S) → α x y = 0) {x : X} (hx : x ∉ S) :
    nonlocalDiv μ α f x = 0 := by
  simp only [nonlocalDiv_apply]
  have h0 : ∀ y, α x y = 0 := fun y ↦ hsupp x y (Or.inl hx)
  simp [h0]

/-- If $\alpha(x, y) = 0$ whenever $x \notin S$ or $y \notin S$, then the global and $S$-confined
nonlocal divergences agree everywhere on $X$. -/
theorem nonlocalDiv_eq_nonlocalDivOn_of_support {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (μ : Measure X) {S : Set X}
    {α : X → X → H} (f : X → X → H) (hsupp : ∀ x y, (x ∉ S ∨ y ∉ S) → α x y = 0) (x : X) :
    nonlocalDiv μ α f x = nonlocalDivOn μ S α f x := by
  rw [nonlocalDivOn_apply, nonlocalDiv_apply]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
  rw [hsupp x y (Or.inr hy), inner_zero_right]

/-- Nonlocal gradient (adjoint operator)
$(\mathcal{D}^\ast_\alpha u)(x, y) = -(u(y) - u(x)) \alpha(x, y)$ of a scalar field $u : X \to
\mathbb{R}$. -/
def nonlocalGrad {X H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : X → X → H) (u : X → ℝ) (x y : X) : H :=
  -((u y - u x) • α x y)

/-- Definitional expansion of `PDE.nonlocalGrad`. -/
theorem nonlocalGrad_def {X H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : X → X → H) (u : X → ℝ) :
    nonlocalGrad α u = fun x y ↦ -((u y - u x) • α x y) := rfl

/-- Pointwise evaluation formula for `PDE.nonlocalGrad`. -/
@[simp, grind =]
theorem nonlocalGrad_apply {X H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : X → X → H) (u : X → ℝ) (x y : X) :
    nonlocalGrad α u x y = -((u y - u x) • α x y) := rfl

/-- The nonlocal gradient of the zero scalar field vanishes identically. -/
theorem nonlocalGrad_zero {X H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : X → X → H) (x y : X) :
    nonlocalGrad α 0 x y = 0 := by
  simp

/-- The nonlocal gradient of every constant scalar field vanishes identically. -/
theorem nonlocalGrad_const {X H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : X → X → H) (c : ℝ) (x y : X) :
    nonlocalGrad α (fun _ ↦ c) x y = 0 := by
  simp

/-- Pointwise additivity of `PDE.nonlocalGrad`. -/
theorem nonlocalGrad_add {X H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : X → X → H) (u v : X → ℝ) (x y : X) :
    nonlocalGrad α (u + v) x y = nonlocalGrad α u x y + nonlocalGrad α v x y := by
  simp only [nonlocalGrad_apply, Pi.add_apply]
  have hsub : (u y + v y) - (u x + v x) = (u y - u x) + (v y - v x) := by ring
  rw [hsub, add_smul, neg_add]

/-- Real scalar homogeneity of `PDE.nonlocalGrad`. -/
theorem nonlocalGrad_smul {X H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : X → X → H) (c : ℝ) (u : X → ℝ) (x y : X) :
    nonlocalGrad α (c • u) x y = c • nonlocalGrad α u x y := by
  simp only [nonlocalGrad_apply, Pi.smul_apply, smul_eq_mul]
  rw [← mul_sub, mul_smul, smul_neg]

/-- Sign negation of `PDE.nonlocalGrad`. -/
theorem nonlocalGrad_neg {X H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : X → X → H) (u : X → ℝ) (x y : X) :
    nonlocalGrad α (-u) x y = -nonlocalGrad α u x y := by
  simp only [nonlocalGrad_apply, Pi.neg_apply]
  have hsub : -u y - -u x = -(u y - u x) := by ring
  rw [hsub, neg_smul]

/-- Pointwise subtraction linearity of `PDE.nonlocalGrad`. -/
theorem nonlocalGrad_sub {X H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : X → X → H) (u v : X → ℝ) (x y : X) :
    nonlocalGrad α (u - v) x y = nonlocalGrad α u x y - nonlocalGrad α v x y := by
  rw [sub_eq_add_neg, nonlocalGrad_add, nonlocalGrad_neg, sub_eq_add_neg]

/-- When $\alpha$ is antisymmetric, the nonlocal gradient $(\mathcal{D}^\ast_\alpha u)(x, y)$ is
symmetric in $(x, y)$. -/
theorem IsAntisymKernel.nonlocalGrad_symm {X H : Type*} [AddCommGroup H] [Module ℝ H]
    {α : X → X → H} (hα : IsAntisymKernel α) (u : X → ℝ) (x y : X) :
    nonlocalGrad α u y x = nonlocalGrad α u x y := by
  simp only [nonlocalGrad_apply]
  rw [hα.symm_neg x y, smul_neg, neg_neg, show u x - u y = -(u y - u x) by ring, neg_smul]

end NonlocalOperators

/-! ### Nonlocal divergence theorems -/

section DivergenceTheorems

/-- **Global nonlocal divergence theorem.** For an $s$-finite measure $\mu$ and an antisymmetric
kernel $\alpha$, if $(x, y) \mapsto \langle f(x, y) + f(y, x),\, \alpha(x, y) \rangle_H$ is
$(\mu \otimes \mu)$-integrable, then $\int_X \mathcal{D}_\mu(f)(x)\, \mathrm{d}\mu(x) = 0$. -/
theorem IsAntisymKernel.integral_nonlocalDiv_eq_zero {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} [SFinite μ]
    {α f : X → X → H} (hα : IsAntisymKernel α)
    (hint : Integrable (fun z : X × X ↦ ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ) (μ.prod μ)) :
    ∫ x, nonlocalDiv μ α f x ∂μ = 0 := by
  let ψ : X × X → ℝ := fun z ↦ ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ
  have hswap : ∀ z : X × X, ψ z.swap = -ψ z := fun z ↦ by
    simp only [ψ, Prod.fst_swap, Prod.snd_swap, add_comm (f z.2 z.1) (f z.1 z.2),
      hα.symm_neg z.1 z.2, inner_neg_right]
  have hI : ∫ z, ψ z ∂(μ.prod μ) = -∫ z, ψ z ∂(μ.prod μ) := by
    calc
      ∫ z, ψ z ∂(μ.prod μ) = ∫ z, ψ z.swap ∂(μ.prod μ) := (integral_prod_swap ψ).symm
      _ = ∫ z, -ψ z ∂(μ.prod μ) := by simp_rw [hswap]
      _ = -∫ z, ψ z ∂(μ.prod μ) := integral_neg ψ
  have hzero : ∫ z, ψ z ∂(μ.prod μ) = 0 := by linarith
  simpa [ψ, nonlocalDiv_apply] using (integral_prod ψ hint).symm.trans hzero

/-- **Complementary nonlocal divergence identity.** Under the hypotheses of the global nonlocal
divergence theorem, for any measurable set $\Omega \subseteq X$,
$\int_\Omega \mathcal{D}_\mu(f)(x)\, \mathrm{d}\mu(x) =
-\int_{X \setminus \Omega} \mathcal{D}_\mu(f)(x)\, \mathrm{d}\mu(x)$. -/
theorem IsAntisymKernel.setIntegral_nonlocalDiv_eq_neg_compl {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} [SFinite μ]
    {α f : X → X → H} (hα : IsAntisymKernel α) {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hint : Integrable (fun z : X × X ↦ ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ) (μ.prod μ)) :
    ∫ x in Ω, nonlocalDiv μ α f x ∂μ = -∫ x in Ωᶜ, nonlocalDiv μ α f x ∂μ := by
  have hint_div : Integrable (nonlocalDiv μ α f) μ := hint.integral_prod_left
  have hsplit := integral_add_compl hΩ hint_div
  have h0 : ∫ x, nonlocalDiv μ α f x ∂μ = 0 := hα.integral_nonlocalDiv_eq_zero hint
  linarith

/-- **Subdomain reduction on complements.** If $S \subseteq X$ is measurable and $\alpha(x, y) = 0$
whenever $x \notin S$ or $y \notin S$, then for every set $\Omega \subseteq X$,
$\int_{X \setminus \Omega} \mathcal{D}_\mu(f)(x)\, \mathrm{d}\mu(x) =
\int_{S \setminus \Omega} \mathcal{D}_\mu(f)(x)\, \mathrm{d}\mu(x)$. -/
theorem IsAntisymKernel.setIntegral_compl_nonlocalDiv_eq_diff {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} {α f : X → X → H}
    (Ω : Set X) {S : Set X} (hS : MeasurableSet S)
    (hsupp : ∀ x y, (x ∉ S ∨ y ∉ S) → α x y = 0) :
    ∫ x in Ωᶜ, nonlocalDiv μ α f x ∂μ = ∫ x in S \ Ω, nonlocalDiv μ α f x ∂μ := by
  have h0 : ∀ x, x ∉ S → nonlocalDiv μ α f x = 0 := fun x hx ↦
    nonlocalDiv_eq_zero_of_notMem_support hsupp hx
  calc
    ∫ x in Ωᶜ, nonlocalDiv μ α f x ∂μ
        = ∫ x in S, nonlocalDiv μ α f x ∂(μ.restrict Ωᶜ) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
    _ = ∫ x in S \ Ω, nonlocalDiv μ α f x ∂μ := by
          rw [Measure.restrict_restrict hS, sdiff_eq]

/-- **Subdomain nonlocal divergence identity.** Combining the complementary divergence identity with
subdomain support reduction gives
$\int_\Omega \mathcal{D}_\mu(f)(x)\, \mathrm{d}\mu(x) =
-\int_{S \setminus \Omega} \mathcal{D}_\mu(f)(x)\, \mathrm{d}\mu(x)$. -/
theorem IsAntisymKernel.setIntegral_nonlocalDiv_eq_neg_diff {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} [SFinite μ]
    {α f : X → X → H} (hα : IsAntisymKernel α) {Ω S : Set X}
    (hΩ : MeasurableSet Ω) (hS : MeasurableSet S)
    (hsupp : ∀ x y, (x ∉ S ∨ y ∉ S) → α x y = 0)
    (hint : Integrable (fun z : X × X ↦ ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ) (μ.prod μ)) :
    ∫ x in Ω, nonlocalDiv μ α f x ∂μ = -∫ x in S \ Ω, nonlocalDiv μ α f x ∂μ := by
  rw [hα.setIntegral_nonlocalDiv_eq_neg_compl hΩ hint,
    IsAntisymKernel.setIntegral_compl_nonlocalDiv_eq_diff Ω hS hsupp]

/-- **Confined nonlocal divergence theorem (total integral).** Without global support assumptions on
$\alpha$, if $(x, y) \mapsto \langle f(x, y) + f(y, x),\, \alpha(x, y) \rangle_H$ is
$(\mu|_S \otimes \mu|_S)$-integrable, then
$\int_S \mathcal{D}_{\mu, S}(f)(x)\, \mathrm{d}\mu(x) = 0$. -/
theorem IsAntisymKernel.setIntegral_nonlocalDivOn_eq_zero {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} [SFinite μ]
    (S : Set X) {α f : X → X → H} (hα : IsAntisymKernel α)
    (hint : Integrable (fun z : X × X ↦ ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S))) :
    ∫ x in S, nonlocalDivOn μ S α f x ∂μ = 0 :=
  hα.integral_nonlocalDiv_eq_zero (μ := μ.restrict S) hint

/-- **Confined nonlocal divergence theorem (subdomain splitting).** For any measurable subset
$\Omega \subseteq S$,
$\int_\Omega \mathcal{D}_{\mu, S}(f)(x)\, \mathrm{d}\mu(x) =
-\int_{S \setminus \Omega} \mathcal{D}_{\mu, S}(f)(x)\, \mathrm{d}\mu(x)$. -/
theorem IsAntisymKernel.setIntegral_nonlocalDivOn_eq_neg_diff {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} [SFinite μ]
    {Ω S : Set X} (hΩ : MeasurableSet Ω) (hΩS : Ω ⊆ S) {α f : X → X → H}
    (hα : IsAntisymKernel α)
    (hint : Integrable (fun z : X × X ↦ ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S))) :
    ∫ x in Ω, nonlocalDivOn μ S α f x ∂μ = -∫ x in S \ Ω, nonlocalDivOn μ S α f x ∂μ := by
  have h := hα.setIntegral_nonlocalDiv_eq_neg_compl (μ := μ.restrict S) hΩ hint
  rwa [Measure.restrict_restrict hΩ, inter_eq_self_of_subset_left hΩS,
    Measure.restrict_restrict hΩ.compl, inter_comm, ← sdiff_eq] at h

end DivergenceTheorems

/-! ### Nonlocal adjoint, Green identities, and bridge to nonlocal Dirichlet forms -/

section AdjointAndGreen

/-- **Global nonlocal adjoint identity.** For an $s$-finite measure $\mu$ and an antisymmetric
kernel $\alpha$, under $(\mu \otimes \mu)$-integrability of both pairings,
$\int_X v(x)\, \mathcal{D}_\mu(f)(x)\, \mathrm{d}\mu(x) =
\int_X \int_X \langle (\mathcal{D}^\ast_\alpha v)(x, y),\, f(x, y) \rangle_H \,
\mathrm{d}\mu(y)\, \mathrm{d}\mu(x)$. -/
theorem IsAntisymKernel.integral_mul_nonlocalDiv_eq {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} [SFinite μ]
    {α f : X → X → H} {v : X → ℝ} (hα : IsAntisymKernel α)
    (hF : Integrable (fun z : X × X ↦ v z.1 * ⟪f z.1 z.2, α z.1 z.2⟫_ℝ) (μ.prod μ))
    (hG : Integrable (fun z : X × X ↦ v z.1 * ⟪f z.2 z.1, α z.1 z.2⟫_ℝ) (μ.prod μ)) :
    ∫ x, v x * nonlocalDiv μ α f x ∂μ =
      ∫ x, ∫ y, ⟪nonlocalGrad α v x y, f x y⟫_ℝ ∂μ ∂μ := by
  let F : X × X → ℝ := fun z ↦ v z.1 * ⟪f z.1 z.2, α z.1 z.2⟫_ℝ
  let G : X × X → ℝ := fun z ↦ v z.1 * ⟪f z.2 z.1, α z.1 z.2⟫_ℝ
  have hGswap_pt : ∀ x y : X, G (x, y).swap = -(v y * ⟪f x y, α x y⟫_ℝ) := fun x y ↦ by
    simp only [G, Prod.fst_swap, Prod.snd_swap, hα.symm_neg x y, inner_neg_right, mul_neg]
  have hgrad_eq : (fun z : X × X ↦ ⟪nonlocalGrad α v z.1 z.2, f z.1 z.2⟫_ℝ) =
      fun z ↦ F z + G z.swap := by
    ext ⟨x, y⟩
    dsimp only
    rw [hGswap_pt x y]
    simp only [F, nonlocalGrad_apply, inner_neg_left, inner_smul_left, conj_trivial,
      real_inner_comm (α x y)]
    ring
  have hgrad_int : Integrable (fun z : X × X ↦ ⟪nonlocalGrad α v z.1 z.2, f z.1 z.2⟫_ℝ)
      (μ.prod μ) :=
    hgrad_eq ▸ hF.add hG.swap
  have hlhs_slice : (fun x ↦ v x * nonlocalDiv μ α f x) =
      fun x ↦ ∫ y, (F + G) (x, y) ∂μ := by
    ext x
    rw [nonlocalDiv_apply, ← integral_const_mul]
    congr 1 with y
    dsimp [F, G]
    rw [inner_add_left, mul_add]
  have hGswap : Integrable (fun z : X × X ↦ G z.swap) (μ.prod μ) := hG.swap
  have hlhs_eq : (fun z : X × X ↦ (F + G) z) = fun z ↦ F z + G z := rfl
  rw [hlhs_slice, ← integral_prod _ (hF.add hG), hlhs_eq, integral_add hF hG,
    ← integral_prod _ hgrad_int, hgrad_eq, integral_add hF hGswap, integral_prod_swap G]

/-- **Confined nonlocal adjoint identity.** On any subset $S \subseteq X$, under
$(\mu|_S \otimes \mu|_S)$-integrability,
$\int_S v(x)\, \mathcal{D}_{\mu, S}(f)(x)\, \mathrm{d}\mu(x) =
\int_S \int_S \langle (\mathcal{D}^\ast_\alpha v)(x, y),\, f(x, y) \rangle_H \,
\mathrm{d}\mu(y)\, \mathrm{d}\mu(x)$. -/
theorem IsAntisymKernel.setIntegral_mul_nonlocalDivOn_eq {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} [SFinite μ]
    {S : Set X} {α f : X → X → H} {v : X → ℝ} (hα : IsAntisymKernel α)
    (hF : Integrable (fun z : X × X ↦ v z.1 * ⟪f z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S)))
    (hG : Integrable (fun z : X × X ↦ v z.1 * ⟪f z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S))) :
    ∫ x in S, v x * nonlocalDivOn μ S α f x ∂μ =
      ∫ x in S, ∫ y in S, ⟪nonlocalGrad α v x y, f x y⟫_ℝ ∂μ ∂μ :=
  hα.integral_mul_nonlocalDiv_eq (μ := μ.restrict S) hF hG

/-- **Supported nonlocal adjoint identity.** When $\alpha$ vanishes whenever $x \notin S$ or
$y \notin S$, the global nonlocal divergence $\mathcal{D}_\mu$ satisfies the adjoint identity over
$S$. -/
theorem IsAntisymKernel.setIntegral_mul_nonlocalDiv_eq_of_support {X H : Type*}
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} [SFinite μ] {S : Set X} {α f : X → X → H} {v : X → ℝ}
    (hα : IsAntisymKernel α) (hsupp : ∀ x y, (x ∉ S ∨ y ∉ S) → α x y = 0)
    (hF : Integrable (fun z : X × X ↦ v z.1 * ⟪f z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S)))
    (hG : Integrable (fun z : X × X ↦ v z.1 * ⟪f z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S))) :
    ∫ x in S, v x * nonlocalDiv μ α f x ∂μ =
      ∫ x in S, ∫ y in S, ⟪nonlocalGrad α v x y, f x y⟫_ℝ ∂μ ∂μ := by
  have hcongr : (fun x ↦ v x * nonlocalDiv μ α f x) =
      fun x ↦ v x * nonlocalDivOn μ S α f x := by
    ext x
    rw [nonlocalDiv_eq_nonlocalDivOn_of_support μ f hsupp x]
  rw [hcongr]
  exact hα.setIntegral_mul_nonlocalDivOn_eq hF hG

/-- **Nonlocal Green identity.** For measurable $\Omega \subseteq S \subseteq X$, setting
$f = \mathcal{D}^\ast_\alpha u$ in the confined adjoint identity and splitting $S = \Omega \sqcup
(S \setminus \Omega)$ gives
$\int_\Omega v(x)\, \mathcal{D}_{\mu, S}(\mathcal{D}^\ast_\alpha u)(x)\, \mathrm{d}\mu(x) =
\int_S \int_S \langle (\mathcal{D}^\ast_\alpha v)(x, y),\,
(\mathcal{D}^\ast_\alpha u)(x, y) \rangle_H\, \mathrm{d}\mu(y)\, \mathrm{d}\mu(x) -
\int_{S \setminus \Omega} v(x)\, \mathcal{D}_{\mu, S}(\mathcal{D}^\ast_\alpha u)(x)\,
\mathrm{d}\mu(x)$. -/
theorem IsAntisymKernel.setIntegral_mul_nonlocalDivOn_nonlocalGrad_eq {X H : Type*}
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} [SFinite μ] {Ω S : Set X} (hΩ : MeasurableSet Ω)
    (hΩS : Ω ⊆ S) {α : X → X → H} {u v : X → ℝ} (hα : IsAntisymKernel α)
    (hu : Integrable (fun z : X × X ↦ v z.1 * ⟪nonlocalGrad α u z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S))) :
    ∫ x in Ω, v x * nonlocalDivOn μ S α (nonlocalGrad α u) x ∂μ =
      (∫ x in S, ∫ y in S, ⟪nonlocalGrad α v x y, nonlocalGrad α u x y⟫_ℝ ∂μ ∂μ) -
        ∫ x in S \ Ω, v x * nonlocalDivOn μ S α (nonlocalGrad α u) x ∂μ := by
  have hu_symm : Integrable
      (fun z : X × X ↦ v z.1 * ⟪nonlocalGrad α u z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S)) := by
    refine hu.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [hα.nonlocalGrad_symm u z.1 z.2]
  have hadj := hα.setIntegral_mul_nonlocalDivOn_eq hu hu_symm
  have hslice_eq : (fun x ↦ v x * nonlocalDivOn μ S α (nonlocalGrad α u) x) =
      fun x ↦ ∫ y in S, (v x * ⟪nonlocalGrad α u x y, α x y⟫_ℝ +
        v x * ⟪nonlocalGrad α u y x, α x y⟫_ℝ) ∂μ := by
    ext x
    rw [nonlocalDivOn_apply, ← integral_const_mul]
    congr 1 with y
    rw [inner_add_left, mul_add]
  have hint_S : IntegrableOn (fun x ↦ v x * nonlocalDivOn μ S α (nonlocalGrad α u) x) S μ := by
    rw [IntegrableOn, hslice_eq]
    exact (hu.add hu_symm).integral_prod_left
  have hsdiff := setIntegral_sdiff hΩ hint_S hΩS
  linarith

/-- Pointwise quadratic pairing identity
$\langle (\mathcal{D}^\ast_\alpha v)(x, y),\,
\Theta(x, y)(\mathcal{D}^\ast_\alpha u)(x, y) \rangle_H =
(u(x) - u(y))(v(x) - v(y)) \langle \alpha(x, y),\, \Theta(x, y) \alpha(x, y) \rangle_H$. -/
theorem IsAntisymKernel.inner_nonlocalGrad_clm_eq {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (α : X → X → H)
    (θ : X → X → H →L[ℝ] H) (u v : X → ℝ) (x y : X) :
    ⟪nonlocalGrad α v x y, θ x y (nonlocalGrad α u x y)⟫_ℝ =
      (u x - u y) * (v x - v y) * ⟪α x y, θ x y (α x y)⟫_ℝ := by
  simp only [nonlocalGrad_apply, map_neg, map_smul, inner_neg_left, inner_neg_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  ring

/-- Operator bridge identity: for a symmetric bounded operator field $\Theta(x, y) = \Theta(y, x)$,
the confined divergence of $-\Theta \mathcal{D}^\ast_\alpha u$ equals $-2$ times the scalar
nonlocal operator `TauCeti.PDE.nonlocalOperator` with effective kernel
$K(x, y) = \langle \alpha(x, y),\, \Theta(x, y) \alpha(x, y) \rangle_H$. -/
theorem IsAntisymKernel.nonlocalDivOn_neg_clm_nonlocalGrad_eq {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (μ : Measure X) (S : Set X)
    {α : X → X → H} (hα : IsAntisymKernel α) (θ : X → X → H →L[ℝ] H)
    (hθ : ∀ a b, θ a b = θ b a) (u : X → ℝ) (x : X)
    (hint : Integrable (fun y ↦ (u x - u y) * ⟪α x y, θ x y (α x y)⟫_ℝ) (μ.restrict S)) :
    nonlocalDivOn μ S α (fun a b ↦ -(θ a b (nonlocalGrad α u a b))) x =
      -2 * nonlocalOperator (μ.restrict S) (fun a b ↦ ⟪α a b, θ a b (α a b)⟫_ℝ) u x := by
  let g : X → ℝ := fun y ↦ (u x - u y) * ⟪α x y, θ x y (α x y)⟫_ℝ
  have hcongr :
      (fun y ↦ ⟪-(θ x y (nonlocalGrad α u x y)) + -(θ y x (nonlocalGrad α u y x)), α x y⟫_ℝ) =
      fun y ↦ -g y + -g y := by
    ext y
    rw [hθ y x, hα.nonlocalGrad_symm u x y]
    simp only [g, nonlocalGrad_apply, map_neg, map_smul, neg_neg, inner_add_left,
      inner_smul_left, conj_trivial, real_inner_comm (θ x y (α x y)) (α x y)]
    ring
  have hneg : Integrable (fun y ↦ -g y) (μ.restrict S) := hint.neg
  rw [nonlocalDivOn_apply, nonlocalOperator_apply, hcongr, integral_add hneg hneg, integral_neg]
  change (-∫ y in S, g y ∂μ) + -∫ y in S, g y ∂μ = -2 * ∫ y in S, g y ∂μ
  ring

/-- Dirichlet-form bridge identity: integrating
$\langle (\mathcal{D}^\ast_\alpha v)(x, y),\,
\Theta(x, y)(\mathcal{D}^\ast_\alpha u)(x, y) \rangle_H$
over $S \times S$ yields $2\, \mathcal{E}_{\mu|_S, K}(u, v)$ where
$K(x, y) = \langle \alpha(x, y),\, \Theta(x, y) \alpha(x, y) \rangle_H$. -/
theorem IsAntisymKernel.setIntegral_inner_nonlocalGrad_clm_eq_nonlocalDirichletForm
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} [SFinite μ] (S : Set X) (α : X → X → H)
    (θ : X → X → H →L[ℝ] H) (u v : X → ℝ)
    (hint : Integrable (fun z : X × X ↦
        ⟪nonlocalGrad α v z.1 z.2, θ z.1 z.2 (nonlocalGrad α u z.1 z.2)⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S))) :
    ∫ x in S, ∫ y in S, ⟪nonlocalGrad α v x y, θ x y (nonlocalGrad α u x y)⟫_ℝ ∂μ ∂μ =
      2 * nonlocalDirichletForm (μ.restrict S) (fun a b ↦ ⟪α a b, θ a b (α a b)⟫_ℝ) u v := by
  have hprod := (integral_prod
    (fun z : X × X ↦ ⟪nonlocalGrad α v z.1 z.2, θ z.1 z.2 (nonlocalGrad α u z.1 z.2)⟫_ℝ)
    hint).symm
  rw [hprod, nonlocalDirichletForm_apply]
  have hcongr :
      (fun z : X × X ↦ ⟪nonlocalGrad α v z.1 z.2, θ z.1 z.2 (nonlocalGrad α u z.1 z.2)⟫_ℝ) =
      fun z : X × X ↦ (u z.1 - u z.2) * (v z.1 - v z.2) * ⟪α z.1 z.2, θ z.1 z.2 (α z.1 z.2)⟫_ℝ :=
    funext fun z ↦ IsAntisymKernel.inner_nonlocalGrad_clm_eq α θ u v z.1 z.2
  rw [hcongr]
  ring

end AdjointAndGreen

/-! ### Four-way equivalence of nonlocal balance laws -/

section BalanceLaw

/-- Almost-everywhere antisymmetry predicate $\psi(x, y) = -\psi(y, x)$ for $(\mu \otimes \mu)$-a.e.
$(x, y) \in X \times X$. -/
def IsAntisymBalanceIntegrand {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → X → ℝ) : Prop :=
  ∀ᵐ z ∂(μ.prod μ), ψ z.1 z.2 = -ψ z.2 z.1

/-- Definitional expansion of `PDE.IsAntisymBalanceIntegrand`. -/
theorem isAntisymBalanceIntegrand_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → X → ℝ) :
    IsAntisymBalanceIntegrand μ ψ = (∀ᵐ z ∂(μ.prod μ), ψ z.1 z.2 = -ψ z.2 z.1) := rfl

/-- Characterization of `PDE.IsAntisymBalanceIntegrand` as $(\mu \otimes \mu)$-almost
everywhere antisymmetry. -/
@[simp, grind =]
theorem isAntisymBalanceIntegrand_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ψ : X → X → ℝ} :
    IsAntisymBalanceIntegrand μ ψ ↔ ∀ᵐ z ∂(μ.prod μ), ψ z.1 z.2 = -ψ z.2 z.1 := Iff.rfl

/-- No-self-interaction predicate: $\int_\Omega \int_\Omega \psi(x, y)\, \mathrm{d}\mu(y)\,
\mathrm{d}\mu(x) = 0$ for every measurable set $\Omega \subseteq X$. -/
def HasNoSelfInteraction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → X → ℝ) : Prop :=
  ∀ Ω : Set X, MeasurableSet Ω → ∫ x in Ω, ∫ y in Ω, ψ x y ∂μ ∂μ = 0

/-- Definitional expansion of `PDE.HasNoSelfInteraction`. -/
theorem hasNoSelfInteraction_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → X → ℝ) :
    HasNoSelfInteraction μ ψ =
      (∀ Ω : Set X, MeasurableSet Ω → ∫ x in Ω, ∫ y in Ω, ψ x y ∂μ ∂μ = 0) := rfl

/-- Characterization of `PDE.HasNoSelfInteraction`. -/
@[simp, grind =]
theorem hasNoSelfInteraction_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ψ : X → X → ℝ} :
    HasNoSelfInteraction μ ψ ↔
      ∀ Ω : Set X, MeasurableSet Ω → ∫ x in Ω, ∫ y in Ω, ψ x y ∂μ ∂μ = 0 := Iff.rfl

/-- Action--reaction predicate: for all disjoint measurable sets $\Omega_1, \Omega_2 \subseteq X$,
$\int_{\Omega_1} \int_{\Omega_2} \psi(x, y)\, \mathrm{d}\mu(y)\, \mathrm{d}\mu(x) +
\int_{\Omega_2} \int_{\Omega_1} \psi(x, y)\, \mathrm{d}\mu(y)\, \mathrm{d}\mu(x) = 0$. -/
def SatisfiesActionReaction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → X → ℝ) : Prop :=
  ∀ Ω₁ Ω₂ : Set X, MeasurableSet Ω₁ → MeasurableSet Ω₂ → Disjoint Ω₁ Ω₂ →
    (∫ x in Ω₁, ∫ y in Ω₂, ψ x y ∂μ ∂μ) + ∫ x in Ω₂, ∫ y in Ω₁, ψ x y ∂μ ∂μ = 0

/-- Definitional expansion of `PDE.SatisfiesActionReaction`. -/
theorem satisfiesActionReaction_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → X → ℝ) :
    SatisfiesActionReaction μ ψ =
      (∀ Ω₁ Ω₂ : Set X, MeasurableSet Ω₁ → MeasurableSet Ω₂ → Disjoint Ω₁ Ω₂ →
        (∫ x in Ω₁, ∫ y in Ω₂, ψ x y ∂μ ∂μ) +
          ∫ x in Ω₂, ∫ y in Ω₁, ψ x y ∂μ ∂μ = 0) := rfl

/-- Characterization of `PDE.SatisfiesActionReaction`. -/
@[simp, grind =]
theorem satisfiesActionReaction_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ψ : X → X → ℝ} :
    SatisfiesActionReaction μ ψ ↔
      ∀ Ω₁ Ω₂ : Set X, MeasurableSet Ω₁ → MeasurableSet Ω₂ → Disjoint Ω₁ Ω₂ →
        (∫ x in Ω₁, ∫ y in Ω₂, ψ x y ∂μ ∂μ) +
          ∫ x in Ω₂, ∫ y in Ω₁, ψ x y ∂μ ∂μ = 0 := Iff.rfl

/-- Additivity predicate: for all disjoint measurable sets $\Omega_1, \Omega_2 \subseteq X$,
$\int_{\Omega_1 \cup \Omega_2} \int_{\Omega_1 \cup \Omega_2} \psi(x, y)\, \mathrm{d}\mu(y)\,
\mathrm{d}\mu(x) =
\int_{\Omega_1} \int_{\Omega_1} \psi(x, y)\, \mathrm{d}\mu(y)\, \mathrm{d}\mu(x) +
\int_{\Omega_2} \int_{\Omega_2} \psi(x, y)\, \mathrm{d}\mu(y)\, \mathrm{d}\mu(x)$. -/
def IsAdditiveInteraction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → X → ℝ) : Prop :=
  ∀ Ω₁ Ω₂ : Set X, MeasurableSet Ω₁ → MeasurableSet Ω₂ → Disjoint Ω₁ Ω₂ →
    ∫ x in Ω₁ ∪ Ω₂, ∫ y in Ω₁ ∪ Ω₂, ψ x y ∂μ ∂μ =
      (∫ x in Ω₁, ∫ y in Ω₁, ψ x y ∂μ ∂μ) + ∫ x in Ω₂, ∫ y in Ω₂, ψ x y ∂μ ∂μ

/-- Definitional expansion of `PDE.IsAdditiveInteraction`. -/
theorem isAdditiveInteraction_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → X → ℝ) :
    IsAdditiveInteraction μ ψ =
      (∀ Ω₁ Ω₂ : Set X, MeasurableSet Ω₁ → MeasurableSet Ω₂ → Disjoint Ω₁ Ω₂ →
        ∫ x in Ω₁ ∪ Ω₂, ∫ y in Ω₁ ∪ Ω₂, ψ x y ∂μ ∂μ =
          (∫ x in Ω₁, ∫ y in Ω₁, ψ x y ∂μ ∂μ) +
            ∫ x in Ω₂, ∫ y in Ω₂, ψ x y ∂μ ∂μ) := rfl

/-- Characterization of `PDE.IsAdditiveInteraction`. -/
@[simp, grind =]
theorem isAdditiveInteraction_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ψ : X → X → ℝ} :
    IsAdditiveInteraction μ ψ ↔
      ∀ Ω₁ Ω₂ : Set X, MeasurableSet Ω₁ → MeasurableSet Ω₂ → Disjoint Ω₁ Ω₂ →
        ∫ x in Ω₁ ∪ Ω₂, ∫ y in Ω₁ ∪ Ω₂, ψ x y ∂μ ∂μ =
          (∫ x in Ω₁, ∫ y in Ω₁, ψ x y ∂μ ∂μ) +
            ∫ x in Ω₂, ∫ y in Ω₂, ψ x y ∂μ ∂μ := Iff.rfl

private theorem setIntegral_prod_eq_setIntegral_setIntegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {ψ : X → X → ℝ}
    (hψ : Integrable (Function.uncurry ψ) (μ.prod μ)) (A B : Set X) :
    ∫ z in A ×ˢ B, ψ z.1 z.2 ∂(μ.prod μ) = ∫ x in A, ∫ y in B, ψ x y ∂μ ∂μ := by
  have hint : Integrable (Function.uncurry ψ) ((μ.restrict A).prod (μ.restrict B)) := by
    rw [Measure.prod_restrict]
    exact hψ.restrict
  rw [← Measure.prod_restrict A B]
  exact integral_prod (Function.uncurry ψ) hint

private theorem setIntegral_union_four_blocks {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {ψ : X → X → ℝ}
    (hψ : Integrable (Function.uncurry ψ) (μ.prod μ)) {Ω₁ Ω₂ : Set X}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    ∫ x in Ω₁ ∪ Ω₂, ∫ y in Ω₁ ∪ Ω₂, ψ x y ∂μ ∂μ =
      (∫ x in Ω₁, ∫ y in Ω₁, ψ x y ∂μ ∂μ) + (∫ x in Ω₂, ∫ y in Ω₂, ψ x y ∂μ ∂μ) +
        ((∫ x in Ω₁, ∫ y in Ω₂, ψ x y ∂μ ∂μ) + ∫ x in Ω₂, ∫ y in Ω₁, ψ x y ∂μ ∂μ) := by
  rw [← setIntegral_prod_eq_setIntegral_setIntegral hψ (Ω₁ ∪ Ω₂) (Ω₁ ∪ Ω₂),
    ← setIntegral_prod_eq_setIntegral_setIntegral hψ Ω₁ Ω₁,
    ← setIntegral_prod_eq_setIntegral_setIntegral hψ Ω₂ Ω₂,
    ← setIntegral_prod_eq_setIntegral_setIntegral hψ Ω₁ Ω₂,
    ← setIntegral_prod_eq_setIntegral_setIntegral hψ Ω₂ Ω₁]
  have h12 : Disjoint (Ω₁ ×ˢ (Ω₁ ∪ Ω₂)) (Ω₂ ×ˢ (Ω₁ ∪ Ω₂)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hdisj.notMem_of_mem_left h1.1 h2.1
  have h1 : Disjoint (Ω₁ ×ˢ Ω₁) (Ω₁ ×ˢ Ω₂) :=
    Set.disjoint_left.mpr fun _ ha hb ↦ hdisj.notMem_of_mem_left ha.2 hb.2
  have h2 : Disjoint (Ω₂ ×ˢ Ω₁) (Ω₂ ×ˢ Ω₂) :=
    Set.disjoint_left.mpr fun _ ha hb ↦ hdisj.notMem_of_mem_left ha.2 hb.2
  have hunion_eq : (fun z : X × X ↦ ψ z.1 z.2) = Function.uncurry ψ := rfl
  rw [hunion_eq, union_prod,
    setIntegral_union h12 (hΩ₂.prod (hΩ₁.union hΩ₂)) hψ.integrableOn hψ.integrableOn,
    prod_union, setIntegral_union h1 (hΩ₁.prod hΩ₂) hψ.integrableOn hψ.integrableOn,
    prod_union, setIntegral_union h2 (hΩ₂.prod hΩ₂) hψ.integrableOn hψ.integrableOn]
  ring

private theorem ae_eq_zero_restrict_prod_of_disjoint_open {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [SFinite μ]
    {ψ : X → X → ℝ} (hψ : Integrable (Function.uncurry ψ) (μ.prod μ))
    (hact : SatisfiesActionReaction μ ψ) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) :
    (fun z : X × X ↦ ψ z.1 z.2 + ψ z.2 z.1) =ᵐ[(μ.prod μ).restrict (U ×ˢ V)] 0 := by
  let F : X × X → ℝ := fun z ↦ ψ z.1 z.2 + ψ z.2 z.1
  have hF : Integrable F (μ.prod μ) := hψ.add hψ.swap
  let ν : Measure (X × X) := (μ.restrict U).prod (μ.restrict V)
  have hν_eq : ν = (μ.prod μ).restrict (U ×ˢ V) := Measure.prod_restrict U V
  have hFν : Integrable F ν := hν_eq ▸ hF.restrict
  have hFpos_int : Integrable (fun z ↦ max (F z) 0) ν := by
    refine Integrable.mono' hFν.norm
      (hFν.aestronglyMeasurable.aemeasurable.sup aemeasurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (F z) (0 : ℝ))]
    exact max_le (le_abs_self (F z)) (abs_nonneg (F z))
  have hFneg_int : Integrable (fun z ↦ max (-F z) 0) ν := by
    refine Integrable.mono' hFν.norm
      (hFν.aestronglyMeasurable.neg.aemeasurable.sup aemeasurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (-F z) (0 : ℝ))]
    exact max_le (neg_le_abs (F z)) (abs_nonneg (F z))
  let Fpos : X × X → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (max (F z) 0)
  let Fneg : X × X → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (max (-F z) 0)
  have hFpos_meas : AEMeasurable Fpos ν := hFpos_int.aemeasurable.ennreal_ofReal
  have hFneg_meas : AEMeasurable Fneg ν := hFneg_int.aemeasurable.ennreal_ofReal
  have hFpos_lt : ∫⁻ z, Fpos z ∂ν ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hFpos_int
      (Filter.Eventually.of_forall fun z ↦ le_max_right _ _)]
    exact ENNReal.ofReal_ne_top
  have hrect : ∀ ⦃A : Set X⦄, MeasurableSet A → ∀ ⦃B : Set X⦄, MeasurableSet B →
      ∫⁻ z in A ×ˢ B, Fpos z ∂ν = ∫⁻ z in A ×ˢ B, Fneg z ∂ν := by
    intro A hA B hB
    have hA' : MeasurableSet (A ∩ U) := hA.inter hU.measurableSet
    have hB' : MeasurableSet (B ∩ V) := hB.inter hV.measurableSet
    have hAB_disj : Disjoint (A ∩ U) (B ∩ V) := hUV.mono inter_subset_right inter_subset_right
    have hres_eq : ν.restrict (A ×ˢ B) = (μ.prod μ).restrict ((A ∩ U) ×ˢ (B ∩ V)) := by
      rw [hν_eq, Measure.restrict_restrict (hA.prod hB), prod_inter_prod]
    have hF_zero : ∫ z in A ×ˢ B, F z ∂ν = 0 := by
      rw [hres_eq]
      have h1 : IntegrableOn (Function.uncurry ψ) ((A ∩ U) ×ˢ (B ∩ V)) (μ.prod μ) :=
        hψ.integrableOn
      have h2 : IntegrableOn (fun z : X × X ↦ ψ z.2 z.1) ((A ∩ U) ×ˢ (B ∩ V)) (μ.prod μ) :=
        hψ.swap.integrableOn
      have hFeq : (fun z : X × X ↦ F z) =
          fun z : X × X ↦ Function.uncurry ψ z + ψ z.2 z.1 := rfl
      rw [hFeq, integral_add h1 h2]
      change (∫ z in (A ∩ U) ×ˢ (B ∩ V), ψ z.1 z.2 ∂(μ.prod μ)) +
        ∫ z in (A ∩ U) ×ˢ (B ∩ V), (fun w : X × X ↦ ψ w.1 w.2) z.swap ∂(μ.prod μ) = 0
      rw [setIntegral_prod_eq_setIntegral_setIntegral hψ (A ∩ U) (B ∩ V),
        setIntegral_prod_swap (B ∩ V) (A ∩ U) (fun w : X × X ↦ ψ w.1 w.2),
        setIntegral_prod_eq_setIntegral_setIntegral hψ (B ∩ V) (A ∩ U)]
      exact hact (A ∩ U) (B ∩ V) hA' hB' hAB_disj
    have hsplit : ∫ z in A ×ˢ B, F z ∂ν =
        (∫ z in A ×ˢ B, max (F z) 0 ∂ν) - ∫ z in A ×ˢ B, max (-F z) 0 ∂ν := by
      rw [← integral_sub hFpos_int.integrableOn hFneg_int.integrableOn]
      congr 1 with z
      exact (max_zero_sub_max_neg_zero_eq_self (F z)).symm
    have hpos_eq_neg : ∫ z in A ×ˢ B, max (F z) 0 ∂ν = ∫ z in A ×ˢ B, max (-F z) 0 ∂ν := by
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hFpos_int.integrableOn
        (Filter.Eventually.of_forall fun z ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hFneg_int.integrableOn
        (Filter.Eventually.of_forall fun z ↦ le_max_right _ _),
      hpos_eq_neg]
  have hae : Fpos =ᵐ[ν] Fneg :=
    ae_eq_of_setLIntegral_prod_eq hFpos_meas hFneg_meas hFpos_lt hrect
  rw [← hν_eq]
  filter_upwards [hae] with z hz
  have hmax : max (F z) 0 = max (-F z) 0 :=
    (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp hz
  change F z = 0
  linarith [max_zero_sub_max_neg_zero_eq_self (F z)]

/-- **Four-way characterization of nonlocal balance laws.** On a second-countable Hausdorff space
$X$ with Borel $\sigma$-algebra and $\sigma$-finite atomless measure $\mu$, for any
$(\mu \otimes \mu)$-integrable two-point density $\psi : X \times X \to \mathbb{R}$, the four
conditions `IsAntisymBalanceIntegrand μ ψ`, `HasNoSelfInteraction μ ψ`,
`SatisfiesActionReaction μ ψ`, and `IsAdditiveInteraction μ ψ` are equivalent. -/
theorem balanceLaw_tfae {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [SigmaFinite μ]
    [NullSingletonClass μ] {ψ : X → X → ℝ}
    (hψ : Integrable (Function.uncurry ψ) (μ.prod μ)) :
    List.TFAE
      [IsAntisymBalanceIntegrand μ ψ,
       HasNoSelfInteraction μ ψ,
       SatisfiesActionReaction μ ψ,
       IsAdditiveInteraction μ ψ] := by
  tfae_have 1 → 2 := by
    intro h1 Ω hΩ
    have h1_res : (fun z : X × X ↦ ψ z.2 z.1) =ᵐ[(μ.restrict Ω).prod (μ.restrict Ω)]
        fun z : X × X ↦ -ψ z.1 z.2 := by
      have hae : ∀ᵐ z ∂((μ.prod μ).restrict (Ω ×ˢ Ω)), ψ z.1 z.2 = -ψ z.2 z.1 :=
        ae_mono Measure.restrict_le_self h1
      rw [← Measure.prod_restrict] at hae
      filter_upwards [hae] with z hz
      exact neg_eq_iff_eq_neg.mp hz.symm
    have hint : Integrable (Function.uncurry ψ) ((μ.restrict Ω).prod (μ.restrict Ω)) := by
      rw [Measure.prod_restrict]
      exact hψ.restrict
    have hI : ∫ x in Ω, ∫ y in Ω, ψ x y ∂μ ∂μ =
        -∫ x in Ω, ∫ y in Ω, ψ x y ∂μ ∂μ := by
      calc
        ∫ x in Ω, ∫ y in Ω, ψ x y ∂μ ∂μ
            = ∫ z, ψ z.1 z.2 ∂((μ.restrict Ω).prod (μ.restrict Ω)) :=
              (integral_prod (Function.uncurry ψ) hint).symm
        _ = ∫ z, ψ z.2 z.1 ∂((μ.restrict Ω).prod (μ.restrict Ω)) :=
              (integral_prod_swap (Function.uncurry ψ)).symm
        _ = ∫ z, -ψ z.1 z.2 ∂((μ.restrict Ω).prod (μ.restrict Ω)) :=
              integral_congr_ae h1_res
        _ = -∫ z, ψ z.1 z.2 ∂((μ.restrict Ω).prod (μ.restrict Ω)) := integral_neg _
        _ = -∫ x in Ω, ∫ y in Ω, ψ x y ∂μ ∂μ := by
              congr 1
              exact integral_prod (Function.uncurry ψ) hint
    linarith
  tfae_have 2 → 3 := by
    intro h2 Ω₁ Ω₂ hΩ₁ hΩ₂ hdisj
    have h12 := h2 (Ω₁ ∪ Ω₂) (hΩ₁.union hΩ₂)
    have h1 := h2 Ω₁ hΩ₁
    have h2' := h2 Ω₂ hΩ₂
    have hsplit := setIntegral_union_four_blocks hψ hΩ₁ hΩ₂ hdisj
    linarith
  tfae_have 3 → 4 := by
    intro h3 Ω₁ Ω₂ hΩ₁ hΩ₂ hdisj
    have hact := h3 Ω₁ Ω₂ hΩ₁ hΩ₂ hdisj
    have hsplit := setIntegral_union_four_blocks hψ hΩ₁ hΩ₂ hdisj
    linarith
  tfae_have 4 → 3 := by
    intro h4 Ω₁ Ω₂ hΩ₁ hΩ₂ hdisj
    have hadd := h4 Ω₁ Ω₂ hΩ₁ hΩ₂ hdisj
    have hsplit := setIntegral_union_four_blocks hψ hΩ₁ hΩ₂ hdisj
    linarith
  tfae_have 3 → 1 := by
    intro h3
    let F : X × X → ℝ := fun z ↦ ψ z.1 z.2 + ψ z.2 z.1
    let B := TopologicalSpace.countableBasis X
    let P := { p : Set X × Set X // p.1 ∈ B ∧ p.2 ∈ B ∧ Disjoint p.1 p.2 }
    have : Countable B := (TopologicalSpace.countable_countableBasis X).to_subtype
    have : Countable P := Countable.of_equiv { p : B × B // Disjoint p.1.val p.2.val }
      { toFun := fun q ↦ ⟨(q.val.1.val, q.val.2.val), q.val.1.property, q.val.2.property,
        q.property⟩
        invFun := fun q ↦ ⟨(⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2.1⟩), q.property.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hdiag : (μ.prod μ) (diagonal X) = 0 := by
      rw [Measure.prod_apply isClosed_diagonal.measurableSet]
      have hsec : ∀ x : X, μ (Prod.mk x ⁻¹' diagonal X) = 0 := fun x ↦ by
        have hpre : Prod.mk x ⁻¹' diagonal X = ({x} : Set X) := by
          ext y
          simp [eq_comm]
        rw [hpre, measure_singleton]
      simp [hsec]
    have hpair : ∀ p : P, (μ.prod μ) ({z : X × X | F z ≠ 0} ∩ (p.val.1 ×ˢ p.val.2)) = 0 := by
      intro p
      have hU : IsOpen p.val.1 := TopologicalSpace.isOpen_of_mem_countableBasis p.property.1
      have hV : IsOpen p.val.2 := TopologicalSpace.isOpen_of_mem_countableBasis p.property.2.1
      have hae := ae_eq_zero_restrict_prod_of_disjoint_open hψ h3 hU hV p.property.2.2
      have hzero : ((μ.prod μ).restrict (p.val.1 ×ˢ p.val.2)) {z : X × X | F z ≠ 0} = 0 :=
        ae_iff.mp hae
      rwa [Measure.restrict_apply' (hU.measurableSet.prod hV.measurableSet)] at hzero
    have hsub : {z : X × X | F z ≠ 0} ⊆
        diagonal X ∪ ⋃ p : P, ({z : X × X | F z ≠ 0} ∩ (p.val.1 ×ˢ p.val.2)) := by
      rintro ⟨x, y⟩ hne
      by_cases hxy : x = y
      · exact Or.inl (by simp [hxy])
      · right
        obtain ⟨U', V', hU'o, hV'o, hxU', hyV', hU'V'⟩ := t2_separation hxy
        obtain ⟨U, hUB, hxU, hUU'⟩ :=
          (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hxU' hU'o
        obtain ⟨V, hVB, hyV, hVV'⟩ :=
          (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hyV' hV'o
        have hUV : Disjoint U V := hU'V'.mono hUU' hVV'
        refine mem_iUnion.mpr ⟨⟨(U, V), hUB, hVB, hUV⟩, hne, hxU, hyV⟩
    have hnull : (μ.prod μ) {z : X × X | F z ≠ 0} = 0 :=
      measure_mono_null hsub (measure_union_null hdiag (measure_iUnion_null hpair))
    have hae_zero : ∀ᵐ z ∂(μ.prod μ), F z = 0 := ae_iff.mpr hnull
    rw [isAntisymBalanceIntegrand_iff]
    filter_upwards [hae_zero] with z hz
    dsimp [F] at hz
    linarith
  tfae_finish

end BalanceLaw

/-! ### Concrete positive and negative witnesses on the real line -/

section Witnesses

private theorem integrable_of_bound_Icc_prod {g : ℝ × ℝ → ℝ} (C : ℝ)
    (hmeas : AEStronglyMeasurable g (volume.prod volume))
    (hsupp : ∀ z : ℝ × ℝ, z ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → g z = 0)
    (hbdd : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖g z‖ ≤ C) :
    Integrable g (volume.prod volume) := by
  let S : Set ℝ := Icc (-1 : ℝ) 1
  have hfin : (volume.prod volume) (S ×ˢ S) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hon : IntegrableOn g (S ×ˢ S) (volume.prod volume) :=
    IntegrableOn.of_bound hfin hmeas.restrict C
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) hbdd)
  refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ ?_).mp hon
  by_contra hnot
  exact hz (hsupp z hnot)

/-- Concrete active witness on $(\mathbb{R}, \mathrm{volume})$ satisfying all divergence, adjoint,
Green, Dirichlet-form bridge, and balance-law identities simultaneously with non-vanishing profile
and interaction. -/
theorem exists_witness_nonlocalVectorCalculus_real :
    ∃ (α f : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) (Ω S : Set ℝ),
      IsAntisymKernel α ∧
      (∀ x y, (x ∉ S ∨ y ∉ S) → α x y = 0) ∧
      MeasurableSet Ω ∧
      MeasurableSet S ∧
      Ω ⊆ S ∧
      α 0 1 ≠ 0 ∧
      nonlocalDiv volume α f (-1 : ℝ) ≠ 0 ∧
      ∫ x, nonlocalDiv volume α f x ∂volume = 0 ∧
      ∫ x in Ω, nonlocalDiv volume α f x ∂volume =
        -∫ x in Ωᶜ, nonlocalDiv volume α f x ∂volume ∧
      ∫ x in Ωᶜ, nonlocalDiv volume α f x ∂volume =
        ∫ x in S \ Ω, nonlocalDiv volume α f x ∂volume ∧
      ∫ x in S, nonlocalDivOn volume S α f x ∂volume = 0 ∧
      ∫ x in Ω, nonlocalDivOn volume S α f x ∂volume =
        -∫ x in S \ Ω, nonlocalDivOn volume S α f x ∂volume ∧
      ∫ x, v x * nonlocalDiv volume α f x ∂volume =
        ∫ x, ∫ y, ⟪nonlocalGrad α v x y, f x y⟫_ℝ ∂volume ∂volume ∧
      ∫ x in S, v x * nonlocalDivOn volume S α f x ∂volume =
        ∫ x in S, ∫ y in S, ⟪nonlocalGrad α v x y, f x y⟫_ℝ ∂volume ∂volume ∧
      ∫ x in Ω, v x * nonlocalDivOn volume S α (nonlocalGrad α u) x ∂volume =
        (∫ x in S, ∫ y in S,
          ⟪nonlocalGrad α v x y, nonlocalGrad α u x y⟫_ℝ ∂volume ∂volume) -
        ∫ x in S \ Ω, v x * nonlocalDivOn volume S α (nonlocalGrad α u) x ∂volume ∧
      (∀ x, nonlocalDivOn volume S α (fun a b ↦ -(nonlocalGrad α u a b)) x =
        -2 * nonlocalOperator (volume.restrict S) (fun a b ↦ ⟪α a b, α a b⟫_ℝ) u x) ∧
      ∫ x in S, ∫ y in S, ⟪nonlocalGrad α v x y, nonlocalGrad α u x y⟫_ℝ ∂volume ∂volume =
        2 * nonlocalDirichletForm (volume.restrict S) (fun a b ↦ ⟪α a b, α a b⟫_ℝ) u v ∧
      IsAntisymBalanceIntegrand volume (fun x y ↦ ⟪f x y + f y x, α x y⟫_ℝ) ∧
      HasNoSelfInteraction volume (fun x y ↦ ⟪f x y + f y x, α x y⟫_ℝ) ∧
      SatisfiesActionReaction volume (fun x y ↦ ⟪f x y + f y x, α x y⟫_ℝ) ∧
      IsAdditiveInteraction volume (fun x y ↦ ⟪f x y + f y x, α x y⟫_ℝ) := by
  let S : Set ℝ := Icc (-1 : ℝ) 1
  let Ω : Set ℝ := Ioo (0 : ℝ) 1
  let ind : ℝ → ℝ := S.indicator 1
  let α : ℝ → ℝ → ℝ := fun x y ↦ ind x * ind y * (y - x)
  let f : ℝ → ℝ → ℝ := fun x y ↦ ind x * ind y * 1
  let u : ℝ → ℝ := fun x ↦ x
  let v : ℝ → ℝ := fun x ↦ x ^ 2
  have hS : MeasurableSet S := measurableSet_Icc
  have hΩ : MeasurableSet Ω := measurableSet_Ioo
  have hΩS : Ω ⊆ S := fun x hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
  have hα : IsAntisymKernel α := fun x y ↦ by dsimp [α]; ring
  have hsupp : ∀ x y, (x ∉ S ∨ y ∉ S) → α x y = 0 := by
    intro x y hxy
    rcases hxy with hx | hy
    · simp [α, ind, indicator_of_notMem hx]
    · simp [α, ind, indicator_of_notMem hy]
  have hα_ne : α 0 1 ≠ 0 := by
    have h0 : (0 : ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
    have h1 : (1 : ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
    simp [α, ind, indicator_of_mem h0, indicator_of_mem h1]
  have hind_meas : Measurable ind := measurable_const.indicator hS
  have hα_meas : Measurable (Function.uncurry α) :=
    ((hind_meas.comp measurable_fst).mul (hind_meas.comp measurable_snd)).mul
      (measurable_snd.sub measurable_fst)
  have hf_meas : Measurable (Function.uncurry f) :=
    ((hind_meas.comp measurable_fst).mul (hind_meas.comp measurable_snd)).mul measurable_const
  have hu_meas : Measurable u := measurable_id
  have hv_meas : Measurable v := measurable_id.pow_const 2
  have hα_bdd : ∀ z ∈ S ×ˢ S, |α z.1 z.2| ≤ 2 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hxy : |y - x| ≤ 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    simpa [α, ind, indicator_of_mem hx, indicator_of_mem hy] using hxy
  have hf_bdd : ∀ z ∈ S ×ˢ S, |f z.1 z.2| ≤ 1 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp [f, ind, indicator_of_mem hx, indicator_of_mem hy]
  have hv_bdd : ∀ x ∈ S, |v x| ≤ 1 := fun x hx ↦ by
    have h1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    simpa [v, abs_of_nonneg (sq_nonneg x)] using h1
  have hdiff_bdd : ∀ z ∈ S ×ˢ S, |u z.2 - u z.1| ≤ 2 := fun z hz ↦
    abs_sub_le_iff.mpr ⟨by linarith [hz.1.1, hz.2.2], by linarith [hz.1.2, hz.2.1]⟩
  have hf_supp : ∀ z : ℝ × ℝ, z ∉ S ×ˢ S → α z.1 z.2 = 0 := fun z hz ↦ by
    by_cases hx : z.1 ∈ S
    · exact hsupp z.1 z.2 (Or.inr fun hy ↦ hz ⟨hx, hy⟩)
    · exact hsupp z.1 z.2 (Or.inl hx)
  have hinner_eq : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by
    simp [RCLike.inner_apply, mul_comm]
  let ψ : ℝ → ℝ → ℝ := fun x y ↦ ⟪f x y + f y x, α x y⟫_ℝ
  have hψ_eq : Function.uncurry ψ = fun z : ℝ × ℝ ↦ (f z.1 z.2 + f z.2 z.1) * α z.1 z.2 :=
    funext fun z ↦ hinner_eq _ _
  have hψ_meas : AEStronglyMeasurable (Function.uncurry ψ) (volume.prod volume) :=
    hψ_eq ▸ ((hf_meas.add (hf_meas.comp measurable_swap)).mul hα_meas).aestronglyMeasurable
  have hψ_int : Integrable (Function.uncurry ψ) (volume.prod volume) := by
    refine integrable_of_bound_Icc_prod 4 hψ_meas (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · dsimp only [Function.uncurry_def, ψ]
      rw [hf_supp z hz, inner_zero_right]
    · rw [hψ_eq, Real.norm_eq_abs, abs_mul]
      have hzS : z ∈ S ×ˢ S := hz
      have h1 : |f z.1 z.2 + f z.2 z.1| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith [hf_bdd z hzS, hf_bdd (z.2, z.1) ⟨hzS.2, hzS.1⟩])
      have h2 := hα_bdd z hzS
      nlinarith [abs_nonneg (f z.1 z.2 + f z.2 z.1), abs_nonneg (α z.1 z.2)]
  have hF_eq : (fun z : ℝ × ℝ ↦ v z.1 * ⟪f z.1 z.2, α z.1 z.2⟫_ℝ) =
      fun z ↦ v z.1 * (f z.1 z.2 * α z.1 z.2) := funext fun z ↦ by rw [hinner_eq]
  have hF_int : Integrable (fun z : ℝ × ℝ ↦ v z.1 * ⟪f z.1 z.2, α z.1 z.2⟫_ℝ)
      (volume.prod volume) := by
    refine integrable_of_bound_Icc_prod 2
      (hF_eq ▸ ((hv_meas.comp measurable_fst).mul (hf_meas.mul hα_meas)).aestronglyMeasurable)
      (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · simp [hf_supp z hz]
    · rw [Real.norm_eq_abs, congr_fun hF_eq z, abs_mul, abs_mul]
      have hzS : z ∈ S ×ˢ S := hz
      have hv1 := hv_bdd z.1 hzS.1
      have h1 := hf_bdd z hzS
      have h2 := hα_bdd z hzS
      have h12 : |f z.1 z.2| * |α z.1 z.2| ≤ 2 :=
        (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      nlinarith [abs_nonneg (v z.1), mul_nonneg (abs_nonneg (f z.1 z.2)) (abs_nonneg (α z.1 z.2))]
  have hG_eq : (fun z : ℝ × ℝ ↦ v z.1 * ⟪f z.2 z.1, α z.1 z.2⟫_ℝ) =
      fun z ↦ v z.1 * (f z.2 z.1 * α z.1 z.2) := funext fun z ↦ by rw [hinner_eq]
  have hG_int : Integrable (fun z : ℝ × ℝ ↦ v z.1 * ⟪f z.2 z.1, α z.1 z.2⟫_ℝ)
      (volume.prod volume) := by
    refine integrable_of_bound_Icc_prod 2
      (hG_eq ▸ ((hv_meas.comp measurable_fst).mul
        ((hf_meas.comp measurable_swap).mul hα_meas)).aestronglyMeasurable)
      (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · simp [hf_supp z hz]
    · rw [Real.norm_eq_abs, congr_fun hG_eq z, abs_mul, abs_mul]
      have hzS : z ∈ S ×ˢ S := hz
      have hv1 := hv_bdd z.1 hzS.1
      have h1 := hf_bdd (z.2, z.1) ⟨hzS.2, hzS.1⟩
      have h2 := hα_bdd z hzS
      have h12 : |f z.2 z.1| * |α z.1 z.2| ≤ 2 :=
        (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      nlinarith [abs_nonneg (v z.1), mul_nonneg (abs_nonneg (f z.2 z.1)) (abs_nonneg (α z.1 z.2))]
  have hu_eq : (fun z : ℝ × ℝ ↦ v z.1 * ⟪nonlocalGrad α u z.1 z.2, α z.1 z.2⟫_ℝ) =
      fun z ↦ v z.1 * (-((u z.2 - u z.1) * α z.1 z.2) * α z.1 z.2) :=
    funext fun z ↦ by rw [nonlocalGrad_apply, hinner_eq, smul_eq_mul]
  have hu_int : Integrable
      (fun z : ℝ × ℝ ↦ v z.1 * ⟪nonlocalGrad α u z.1 z.2, α z.1 z.2⟫_ℝ)
      ((volume.restrict S).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    refine Integrable.restrict <| integrable_of_bound_Icc_prod 8 ?_ (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · have hg_meas : Measurable (fun z : ℝ × ℝ ↦ -((u z.2 - u z.1) * α z.1 z.2)) :=
        ((hu_meas.comp measurable_snd).sub (hu_meas.comp measurable_fst)).mul hα_meas |>.neg
      exact hu_eq ▸ ((hv_meas.comp measurable_fst).mul (hg_meas.mul hα_meas)).aestronglyMeasurable
    · simp [hf_supp z hz]
    · rw [Real.norm_eq_abs, congr_fun hu_eq z, abs_mul, abs_mul, abs_neg, abs_mul]
      have hzS : z ∈ S ×ˢ S := hz
      have hv1 := hv_bdd z.1 hzS.1
      have hu2 := hdiff_bdd z hzS
      have h2 := hα_bdd z hzS
      have h2a : |u z.2 - u z.1| * |α z.1 z.2| ≤ 4 :=
        (mul_le_mul hu2 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      have h2b : |u z.2 - u z.1| * |α z.1 z.2| * |α z.1 z.2| ≤ 8 :=
        (mul_le_mul h2a h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      exact (mul_le_mul hv1 h2b (by positivity) (by norm_num)).trans_eq (by norm_num)
  have hclm_eq : (fun z : ℝ × ℝ ↦
      ⟪nonlocalGrad α v z.1 z.2,
        (ContinuousLinearMap.id ℝ ℝ) (nonlocalGrad α u z.1 z.2)⟫_ℝ) =
      fun z ↦ -((v z.2 - v z.1) * α z.1 z.2) * -((u z.2 - u z.1) * α z.1 z.2) :=
    funext fun z ↦ by
      rw [ContinuousLinearMap.id_apply, nonlocalGrad_apply, nonlocalGrad_apply,
        hinner_eq, smul_eq_mul, smul_eq_mul]
  have hclm_int : Integrable (fun z : ℝ × ℝ ↦
      ⟪nonlocalGrad α v z.1 z.2,
        (ContinuousLinearMap.id ℝ ℝ) (nonlocalGrad α u z.1 z.2)⟫_ℝ)
      ((volume.restrict S).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    refine Integrable.restrict <| integrable_of_bound_Icc_prod 16 ?_ (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · have hg1 : Measurable (fun z : ℝ × ℝ ↦ -((v z.2 - v z.1) * α z.1 z.2)) :=
        ((hv_meas.comp measurable_snd).sub (hv_meas.comp measurable_fst)).mul hα_meas |>.neg
      have hg2 : Measurable (fun z : ℝ × ℝ ↦ -((u z.2 - u z.1) * α z.1 z.2)) :=
        ((hu_meas.comp measurable_snd).sub (hu_meas.comp measurable_fst)).mul hα_meas |>.neg
      exact hclm_eq ▸ (hg1.mul hg2).aestronglyMeasurable
    · simp [hf_supp z hz]
    · rw [Real.norm_eq_abs, congr_fun hclm_eq z, abs_mul, abs_neg, abs_neg,
        abs_mul (v z.2 - v z.1) (α z.1 z.2), abs_mul (u z.2 - u z.1) (α z.1 z.2)]
      have hzS : z ∈ S ×ˢ S := hz
      have hv2 : |v z.2 - v z.1| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hv_bdd z.2 hzS.2, hv_bdd z.1 hzS.1])
      have hu2 := hdiff_bdd z hzS
      have h2 := hα_bdd z hzS
      have hv_α : |v z.2 - v z.1| * |α z.1 z.2| ≤ 4 :=
        (mul_le_mul hv2 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      have hu_α : |u z.2 - u z.1| * |α z.1 z.2| ≤ 4 :=
        (mul_le_mul hu2 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      exact (mul_le_mul hv_α hu_α (by positivity) (by norm_num)).trans_eq
        (show (4 : ℝ) * 4 = 16 by norm_num)
  have hop_int : ∀ x, Integrable (fun y ↦ (u x - u y) * ⟪α x y, α x y⟫_ℝ)
      (volume.restrict S) := by
    intro x
    have hfin : volume S < ∞ := measure_Icc_lt_top
    have hop_eq : (fun y ↦ (u x - u y) * ⟪α x y, α x y⟫_ℝ) =
        fun y ↦ (u x - u y) * (α x y * α x y) := funext fun y ↦ by rw [hinner_eq]
    have hm : AEStronglyMeasurable (fun y ↦ (u x - u y) * ⟪α x y, α x y⟫_ℝ)
        (volume.restrict S) := by
      have ha : Measurable (fun y ↦ α x y) :=
        ((measurable_const.mul hind_meas).mul (measurable_id.sub measurable_const))
      exact hop_eq ▸ ((measurable_const.sub hu_meas).mul (ha.mul ha)).aestronglyMeasurable
    refine IntegrableOn.of_bound hfin hm ((|x| + 1) * 4)
      (ae_restrict_of_forall_mem hS fun y hy ↦ ?_)
    have hux : |u x - u y| ≤ |x| + 1 := (abs_sub _ _).trans (by linarith [abs_le.mpr hy])
    have hα2 : |α x y| ≤ 2 := by
      by_cases hx : x ∈ S
      · exact hα_bdd (x, y) ⟨hx, hy⟩
      · simp [hsupp x y (Or.inl hx)]
    rw [Real.norm_eq_abs, congr_fun hop_eq y, abs_mul, abs_mul]
    have hsq4 : |α x y| * |α x y| ≤ 4 :=
      (mul_le_mul hα2 hα2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact mul_le_mul hux hsq4 (by positivity) (by positivity)
  have hdiv_ne : nonlocalDiv volume α f (-1 : ℝ) ≠ 0 := by
    have hm1 : (-1 : ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
    have hcongr : (fun y ↦ ⟪f (-1) y + f y (-1), α (-1) y⟫_ℝ) =
        S.indicator (fun y ↦ 2 * (y + 1)) := by
      ext y
      by_cases hy : y ∈ S
      · simp only [f, α, ind, indicator_of_mem hm1, indicator_of_mem hy, Pi.one_apply,
          hinner_eq]
        ring
      · simp [f, α, ind, indicator_of_notMem hy]
    have hI_pos : 0 < nonlocalDiv volume α f (-1 : ℝ) := by
      rw [nonlocalDiv_apply, hcongr, integral_indicator hS]
      have hint_S : IntegrableOn (fun y : ℝ ↦ 2 * (y + 1)) S volume := by
        refine IntegrableOn.of_bound measure_Icc_lt_top
          ((measurable_const.mul (measurable_id.add measurable_const)).aestronglyMeasurable) 4
          (ae_restrict_of_forall_mem hS fun y hy ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num),
          abs_of_nonneg (by linarith [hy.1])]
        linarith [hy.2]
      have hsub01 : Icc (0 : ℝ) 1 ⊆ S := fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
      have hge2 : ∀ y ∈ Icc (0 : ℝ) 1, (2 : ℝ) ≤ 2 * (y + 1) := fun y hy ↦ by linarith [hy.1]
      have hnn : ∀ y ∈ S, (0 : ℝ) ≤ 2 * (y + 1) := fun y hy ↦ by linarith [hy.1]
      have hmono1 : ∫ y in Icc (0 : ℝ) 1, (2 : ℝ) ∂volume ≤
          ∫ y in Icc (0 : ℝ) 1, 2 * (y + 1) ∂volume :=
        setIntegral_mono_on (integrableOn_const (C := (2 : ℝ)) measure_Icc_lt_top.ne)
          (hint_S.mono_set hsub01) measurableSet_Icc hge2
      have hmono2 : ∫ y in Icc (0 : ℝ) 1, 2 * (y + 1) ∂volume ≤
          ∫ y in S, 2 * (y + 1) ∂volume :=
        setIntegral_mono_set hint_S (ae_restrict_of_forall_mem hS hnn)
          (Filter.Eventually.of_forall hsub01)
      have hval : ∫ y in Icc (0 : ℝ) 1, (2 : ℝ) ∂volume = 2 := by
        simp [Real.volume_real_Icc]
      linarith
    exact hI_pos.ne'
  have hψ_res : Integrable (Function.uncurry ψ) ((volume.restrict S).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    exact hψ_int.restrict
  have hF_res : Integrable (fun z : ℝ × ℝ ↦ v z.1 * ⟪f z.1 z.2, α z.1 z.2⟫_ℝ)
      ((volume.restrict S).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    exact hF_int.restrict
  have hG_res : Integrable (fun z : ℝ × ℝ ↦ v z.1 * ⟪f z.2 z.1, α z.1 z.2⟫_ℝ)
      ((volume.restrict S).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    exact hG_int.restrict
  have hbal1 : IsAntisymBalanceIntegrand volume ψ :=
    Filter.Eventually.of_forall fun z ↦ by
      simp only [ψ, add_comm (f z.2 z.1) (f z.1 z.2), hα z.1 z.2, inner_neg_right]
  have htfae := balanceLaw_tfae hψ_int
  have hbal2 : HasNoSelfInteraction volume ψ := (htfae.out 1 2).mp hbal1
  have hbal3 : SatisfiesActionReaction volume ψ := (htfae.out 1 3).mp hbal1
  have hbal4 : IsAdditiveInteraction volume ψ := (htfae.out 1 4).mp hbal1
  have hbridge_op : ∀ x,
      nonlocalDivOn volume S α (fun a b ↦ -(nonlocalGrad α u a b)) x =
        -2 * nonlocalOperator (volume.restrict S) (fun a b ↦ ⟪α a b, α a b⟫_ℝ) u x := by
    intro x
    simpa using hα.nonlocalDivOn_neg_clm_nonlocalGrad_eq volume S
      (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) (fun _ _ ↦ rfl) u x (hop_int x)
  have hbridge_form :
      ∫ x in S, ∫ y in S, ⟪nonlocalGrad α v x y, nonlocalGrad α u x y⟫_ℝ ∂volume ∂volume =
        2 * nonlocalDirichletForm (volume.restrict S) (fun a b ↦ ⟪α a b, α a b⟫_ℝ) u v := by
    simpa using IsAntisymKernel.setIntegral_inner_nonlocalGrad_clm_eq_nonlocalDirichletForm S α
      (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) u v hclm_int
  refine ⟨α, f, u, v, Ω, S, hα, hsupp, hΩ, hS, hΩS, hα_ne, hdiv_ne,
    hα.integral_nonlocalDiv_eq_zero hψ_int,
    hα.setIntegral_nonlocalDiv_eq_neg_compl hΩ hψ_int,
    IsAntisymKernel.setIntegral_compl_nonlocalDiv_eq_diff Ω hS hsupp,
    hα.setIntegral_nonlocalDivOn_eq_zero S hψ_res,
    hα.setIntegral_nonlocalDivOn_eq_neg_diff hΩ hΩS hψ_res,
    hα.integral_mul_nonlocalDiv_eq hF_int hG_int,
    hα.setIntegral_mul_nonlocalDivOn_eq hF_res hG_res,
    hα.setIntegral_mul_nonlocalDivOn_nonlocalGrad_eq hΩ hΩS hu_int,
    hbridge_op, hbridge_form, hbal1, hbal2, hbal3, hbal4⟩

/-- Negative self-interaction witness on $(\mathbb{R}, \mathrm{volume})$: the unit-square
indicator $\psi(x, y) = \mathbf{1}_{[0, 1]}(x) \mathbf{1}_{[0, 1]}(y)$ violates
`PDE.HasNoSelfInteraction`. -/
theorem not_hasNoSelfInteraction_indicator_square :
    ¬ HasNoSelfInteraction volume (fun x y : ℝ ↦
      (Icc (0 : ℝ) 1).indicator 1 x * (Icc (0 : ℝ) 1).indicator 1 y) := by
  intro h
  have h01 := h (Icc (0 : ℝ) 1) measurableSet_Icc
  have heq : ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1,
      (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x *
        (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y ∂volume ∂volume = 1 := by
    have hin : ∀ x ∈ Icc (0 : ℝ) 1,
        (∫ y in Icc (0 : ℝ) 1,
          (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x *
            (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y ∂volume) = 1 := by
      intro x hx
      have hcongr : EqOn
          (fun y ↦ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x *
            (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y)
          (fun _ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1) := by
        intro y hy
        simp [indicator_of_mem hx, indicator_of_mem hy]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, smul_eq_mul,
        mul_one, Real.volume_real_Icc]
      norm_num
    rw [setIntegral_congr_fun measurableSet_Icc hin, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc]
    norm_num
  linarith

/-- Negative balance-law witness on $(\mathbb{R}, \mathrm{volume})$: the unit-square indicator
$\psi(x, y) = \mathbf{1}_{[0, 1]}(x) \mathbf{1}_{[0, 1]}(y)$ fails
`PDE.IsAntisymBalanceIntegrand`. -/
theorem not_isAntisymBalanceIntegrand_indicator_square :
    ¬ IsAntisymBalanceIntegrand volume (fun x y : ℝ ↦
      (Icc (0 : ℝ) 1).indicator 1 x * (Icc (0 : ℝ) 1).indicator 1 y) := by
  let ψ : ℝ → ℝ → ℝ := fun x y ↦
    (Icc (0 : ℝ) 1).indicator 1 x * (Icc (0 : ℝ) 1).indicator 1 y
  have hfin : (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hind : Measurable ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Icc
  have hψ_meas : AEStronglyMeasurable (Function.uncurry ψ) (volume.prod volume) :=
    ((hind.comp measurable_fst).mul (hind.comp measurable_snd)).aestronglyMeasurable
  have hon : IntegrableOn (Function.uncurry ψ) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (volume.prod volume) :=
    IntegrableOn.of_bound hfin hψ_meas.restrict 1 (ae_restrict_of_forall_mem
      (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ by
      dsimp only [Function.uncurry_def, ψ]
      rw [indicator_of_mem hz.1, indicator_of_mem hz.2]
      norm_num)
  have hψ_int : Integrable (Function.uncurry ψ) (volume.prod volume) := by
    refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ ?_).mp hon
    by_contra hnot
    apply hz
    dsimp only [Function.uncurry_def, ψ]
    by_cases hx : z.1 ∈ Icc (0 : ℝ) 1
    · have hy : z.2 ∉ Icc (0 : ℝ) 1 := fun hy ↦ hnot ⟨hx, hy⟩
      rw [indicator_of_notMem hy, mul_zero]
    · rw [indicator_of_notMem hx, zero_mul]
  intro h1
  exact not_hasNoSelfInteraction_indicator_square ((balanceLaw_tfae hψ_int).out 1 2 |>.mp h1)

end Witnesses

end PDE

end
