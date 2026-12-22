module

public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Singular Perturbation Vector Fields, Fast Normal Hyperbolicity, and Persistence Predicates

Foundational definitions and spectral characterizations for finite-dimensional slow-fast systems
$\epsilon \dot x = f(x, y, \epsilon)$, $\dot y = g(x, y, \epsilon)$ on $E_f \times E_s$:

1. **Vector fields, partial graphs, and invariance residual (`Dynamics.slowFastRescale`,
   `Dynamics.slowFastField`, `Dynamics.partialGraphSet`, `Dynamics.invarianceResidualPDE`)**:
   time-rescaled fast vector field $(f(x, y, \epsilon), \epsilon g(x, y, \epsilon))$, slow-time
   vector field $(\epsilon^{-1} f(x, y, \epsilon), g(x, y, \epsilon))$, open-domain graphs
   $\Gamma_V(h)$, and the tangency PDE residual
   $\epsilon\,\mathrm{d}_y h(y, \epsilon)[g(h(y, \epsilon), y, \epsilon)] -
   f(h(y, \epsilon), y, \epsilon)$.
2. **Critical manifolds and fast hyperbolicity types (`Dynamics.IsSlowFastCriticalManifold`,
   `Dynamics.IsNormallyHyperbolicFast`, `Dynamics.IsAttractingSlowFastCritical`,
   `Dynamics.IsRepellingSlowFastCritical`, `Dynamics.IsSaddleSlowFastCritical`)**: spectral
   classification via `Dynamics.complexifiedSpectrum` of the fast linearization
   $\mathrm{d}_x f(h_0(y), y, 0)$, together with complexified spectrum lemmas for eigenvectors,
   diagonal bases, and rank-one operators $\varphi \otimes v$, plus complementary continuous
   linear projections `Dynamics.projOfIsCompl`.
3. **Persistence, contraction, and foliation predicates (`Dynamics.IsPersistingSlowManifold`,
   `Dynamics.HasFastAttractingDecay`, `Dynamics.HasFastRepellingDecay`,
   `Dynamics.HasLocalInvariantFoliations`)**: reusable predicates formalizing $C^{r+1}$ persisting
   slow manifolds, uniform fast-time forward/backward exponential contraction, and local $C^{r+1}$
   center-stable and center-unstable invariant foliations around compact base sets.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Dynamics.slowFastRescale`, `Dynamics.slowFastField`, `Dynamics.partialGraphSet`,
  `Dynamics.invarianceResidualPDE`: fast/slow vector fields, partial graphs, and invariance PDE
  residual.
* `Dynamics.IsSlowFastCriticalManifold`, `Dynamics.IsNormallyHyperbolicFast`,
  `Dynamics.IsAttractingSlowFastCritical`, `Dynamics.IsRepellingSlowFastCritical`,
  `Dynamics.IsSaddleSlowFastCritical`,
  `Dynamics.IsAttractingSlowFastCritical.isNormallyHyperbolicFast`,
  `Dynamics.IsRepellingSlowFastCritical.isNormallyHyperbolicFast`: fast-critical hyperbolicity
  predicates.
* `Dynamics.eq_coe_of_mem_complexifiedSpectrum_smul_id`,
  `Dynamics.mem_complexifiedSpectrum_of_smul`,
  `Dynamics.mem_complexifiedSpectrum_iff_of_basis_diagonal`,
  `Dynamics.apply_coe_mem_complexifiedSpectrum_smulRight`,
  `Dynamics.eq_zero_or_eq_coe_of_mem_complexifiedSpectrum_smulRight`,
  `Dynamics.mem_complexifiedSpectrum_smulRight_iff`, `Dynamics.projOfIsCompl`: scalar, diagonal,
  and rank-one complexified operator spectra and complementary projections.
* `Dynamics.IsPersistingSlowManifold`, `Dynamics.HasFastAttractingDecay`,
  `Dynamics.HasFastRepellingDecay`, `Dynamics.HasLocalInvariantFoliations`: Fenichel persistence,
  contraction, and local invariant foliation predicates.

## References

* Ludovic Righetti, Jonas Buchli, Auke J. Ijspeert, *Slow-fast dynamics of strongly coupled
  adaptive frequency oscillators*, arXiv:2108.07423 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Set Filter Topology Metric

/-! ### Vector fields, partial graphs, and fast hyperbolicity predicates -/

section Definitions

section BasicFields

variable {Ef Es : Type*}

/-- The fast-timescale rescaled vector field
$p = (x, y) \mapsto (f(x, y, \epsilon), \epsilon g(x, y, \epsilon))$ on $E_f \times E_s$. -/
@[expose]
def slowFastRescale [SMul ℝ Es] (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es) (ε : ℝ) :
    Ef × Es → Ef × Es :=
  fun p ↦ (f p.1 p.2 ε, ε • g p.1 p.2 ε)

/-- Definitional equality for `Dynamics.slowFastRescale`. -/
lemma slowFastRescale_def [SMul ℝ Es] (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es) (ε : ℝ) :
    slowFastRescale f g ε = fun p ↦ (f p.1 p.2 ε, ε • g p.1 p.2 ε) :=
  rfl

/-- Pointwise evaluation of `Dynamics.slowFastRescale`. -/
@[simp, grind =]
lemma slowFastRescale_apply [SMul ℝ Es] (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (ε : ℝ) (x : Ef) (y : Es) :
    slowFastRescale f g ε (x, y) = (f x y ε, ε • g x y ε) :=
  rfl

/-- The slow-timescale singular-perturbation vector field
$p = (x, y) \mapsto (\epsilon^{-1} f(x, y, \epsilon), g(x, y, \epsilon))$ on $E_f \times E_s$. -/
@[expose]
noncomputable def slowFastField [SMul ℝ Ef] (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (ε : ℝ) : Ef × Es → Ef × Es :=
  fun p ↦ (ε⁻¹ • f p.1 p.2 ε, g p.1 p.2 ε)

/-- Definitional equality for `Dynamics.slowFastField`. -/
lemma slowFastField_def [SMul ℝ Ef] (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es) (ε : ℝ) :
    slowFastField f g ε = fun p ↦ (ε⁻¹ • f p.1 p.2 ε, g p.1 p.2 ε) :=
  rfl

/-- Pointwise evaluation of `Dynamics.slowFastField`. -/
@[simp, grind =]
lemma slowFastField_apply [SMul ℝ Ef] (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (ε : ℝ) (x : Ef) (y : Es) :
    slowFastField f g ε (x, y) = (ε⁻¹ • f x y ε, g x y ε) :=
  rfl

/-- The partial graph $\{(h(y), y) \mid y \in V_s\} \subseteq E_f \times E_s$ of a map
$h \colon E_s \to E_f$ restricted to $V_s \subseteq E_s$. -/
@[expose]
def partialGraphSet (Vs : Set Es) (h : Es → Ef) : Set (Ef × Es) :=
  {p : Ef × Es | p.2 ∈ Vs ∧ p.1 = h p.2}

/-- Definitional equality for `Dynamics.partialGraphSet`. -/
lemma partialGraphSet_def (Vs : Set Es) (h : Es → Ef) :
    partialGraphSet Vs h = {p : Ef × Es | p.2 ∈ Vs ∧ p.1 = h p.2} :=
  rfl

/-- Membership characterization for `Dynamics.partialGraphSet`. -/
@[simp, grind =]
lemma mem_partialGraphSet_iff {Vs : Set Es} {h : Es → Ef} {p : Ef × Es} :
    p ∈ partialGraphSet Vs h ↔ p.2 ∈ Vs ∧ p.1 = h p.2 :=
  Iff.rfl

end BasicFields

section CriticalManifold

variable {Ef Es : Type*} [TopologicalSpace Ef] [TopologicalSpace Es] [Zero Ef]

/-- Predicate that $h_0 \colon E_s \to E_f$ defines a critical manifold over $U_s \subseteq E_s$
inside open $U_f \subseteq E_f$ for the fast equation $f(x, y, 0) = 0$. -/
@[expose]
def IsSlowFastCriticalManifold (f : Ef → Es → ℝ → Ef) (Uf : Set Ef) (Us : Set Es)
    (h0 : Es → Ef) : Prop :=
  IsOpen Uf ∧ IsOpen Us ∧ (∀ y ∈ Us, h0 y ∈ Uf) ∧ ∀ y ∈ Us, f (h0 y) y 0 = 0

/-- Definitional equality for `Dynamics.IsSlowFastCriticalManifold`. -/
lemma isSlowFastCriticalManifold_def (f : Ef → Es → ℝ → Ef) (Uf : Set Ef) (Us : Set Es)
    (h0 : Es → Ef) :
    IsSlowFastCriticalManifold f Uf Us h0 =
      (IsOpen Uf ∧ IsOpen Us ∧ (∀ y ∈ Us, h0 y ∈ Uf) ∧ ∀ y ∈ Us, f (h0 y) y 0 = 0) :=
  rfl

/-- Characterization of `Dynamics.IsSlowFastCriticalManifold`. -/
@[simp, grind =]
lemma isSlowFastCriticalManifold_iff {f : Ef → Es → ℝ → Ef} {Uf : Set Ef} {Us : Set Es}
    {h0 : Es → Ef} :
    IsSlowFastCriticalManifold f Uf Us h0 ↔
      IsOpen Uf ∧ IsOpen Us ∧ (∀ y ∈ Us, h0 y ∈ Uf) ∧ ∀ y ∈ Us, f (h0 y) y 0 = 0 :=
  Iff.rfl

end CriticalManifold

section FastSpectrumPredicates

variable {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [TopologicalSpace Es]

/-- Predicate that the critical manifold $h_0$ over $U_s$ is normally hyperbolic: at every
$y \in U_s$, $x \mapsto f(x, y, 0)$ is Fréchet differentiable at $h_0(y)$ and every
$z \in \sigma_{\mathbb{C}}((\mathrm{d}_x f(h_0(y), y, 0))_{\mathbb{C}})$ satisfies
$\mathrm{Re}(z) \neq 0$. -/
@[expose]
def IsNormallyHyperbolicFast (f : Ef → Es → ℝ → Ef) (Uf : Set Ef) (Us : Set Es)
    (h0 : Es → Ef) : Prop :=
  IsSlowFastCriticalManifold f Uf Us h0 ∧
    ∀ y ∈ Us, DifferentiableAt ℝ (fun x ↦ f x y 0) (h0 y) ∧
      ∀ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, z.re ≠ 0

/-- Definitional equality for `Dynamics.IsNormallyHyperbolicFast`. -/
lemma isNormallyHyperbolicFast_def (f : Ef → Es → ℝ → Ef) (Uf : Set Ef) (Us : Set Es)
    (h0 : Es → Ef) :
    IsNormallyHyperbolicFast f Uf Us h0 =
      (IsSlowFastCriticalManifold f Uf Us h0 ∧
        ∀ y ∈ Us, DifferentiableAt ℝ (fun x ↦ f x y 0) (h0 y) ∧
          ∀ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, z.re ≠ 0) :=
  rfl

/-- Characterization of `Dynamics.IsNormallyHyperbolicFast`. -/
@[simp, grind =]
lemma isNormallyHyperbolicFast_iff {f : Ef → Es → ℝ → Ef} {Uf : Set Ef} {Us : Set Es}
    {h0 : Es → Ef} :
    IsNormallyHyperbolicFast f Uf Us h0 ↔
      IsSlowFastCriticalManifold f Uf Us h0 ∧
        ∀ y ∈ Us, DifferentiableAt ℝ (fun x ↦ f x y 0) (h0 y) ∧
          ∀ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, z.re ≠ 0 :=
  Iff.rfl

/-- Predicate that the critical manifold $h_0$ over $U_s$ is fast-attracting: at every $y \in U_s$,
all complexified eigenvalues of $\mathrm{d}_x f(h_0(y), y, 0)$ satisfy $\mathrm{Re}(z) < 0$. -/
@[expose]
def IsAttractingSlowFastCritical (f : Ef → Es → ℝ → Ef) (Uf : Set Ef) (Us : Set Es)
    (h0 : Es → Ef) : Prop :=
  IsSlowFastCriticalManifold f Uf Us h0 ∧
    ∀ y ∈ Us, DifferentiableAt ℝ (fun x ↦ f x y 0) (h0 y) ∧
      ∀ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, z.re < 0

/-- Definitional equality for `Dynamics.IsAttractingSlowFastCritical`. -/
lemma isAttractingSlowFastCritical_def (f : Ef → Es → ℝ → Ef) (Uf : Set Ef) (Us : Set Es)
    (h0 : Es → Ef) :
    IsAttractingSlowFastCritical f Uf Us h0 =
      (IsSlowFastCriticalManifold f Uf Us h0 ∧
        ∀ y ∈ Us, DifferentiableAt ℝ (fun x ↦ f x y 0) (h0 y) ∧
          ∀ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, z.re < 0) :=
  rfl

/-- Characterization of `Dynamics.IsAttractingSlowFastCritical`. -/
@[simp, grind =]
lemma isAttractingSlowFastCritical_iff {f : Ef → Es → ℝ → Ef} {Uf : Set Ef} {Us : Set Es}
    {h0 : Es → Ef} :
    IsAttractingSlowFastCritical f Uf Us h0 ↔
      IsSlowFastCriticalManifold f Uf Us h0 ∧
        ∀ y ∈ Us, DifferentiableAt ℝ (fun x ↦ f x y 0) (h0 y) ∧
          ∀ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, z.re < 0 :=
  Iff.rfl

/-- Every fast-attracting critical manifold is normally hyperbolic. -/
theorem IsAttractingSlowFastCritical.isNormallyHyperbolicFast {f : Ef → Es → ℝ → Ef}
    {Uf : Set Ef} {Us : Set Es} {h0 : Es → Ef}
    (h : IsAttractingSlowFastCritical f Uf Us h0) :
    IsNormallyHyperbolicFast f Uf Us h0 :=
  ⟨h.1, fun y hy ↦ ⟨(h.2 y hy).1, fun z hz ↦ ((h.2 y hy).2 z hz).ne⟩⟩

/-- Predicate that the critical manifold $h_0$ over $U_s$ is fast-repelling: at every $y \in U_s$,
all complexified eigenvalues of $\mathrm{d}_x f(h_0(y), y, 0)$ satisfy $\mathrm{Re}(z) > 0$. -/
@[expose]
def IsRepellingSlowFastCritical (f : Ef → Es → ℝ → Ef) (Uf : Set Ef) (Us : Set Es)
    (h0 : Es → Ef) : Prop :=
  IsSlowFastCriticalManifold f Uf Us h0 ∧
    ∀ y ∈ Us, DifferentiableAt ℝ (fun x ↦ f x y 0) (h0 y) ∧
      ∀ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, 0 < z.re

/-- Definitional equality for `Dynamics.IsRepellingSlowFastCritical`. -/
lemma isRepellingSlowFastCritical_def (f : Ef → Es → ℝ → Ef) (Uf : Set Ef) (Us : Set Es)
    (h0 : Es → Ef) :
    IsRepellingSlowFastCritical f Uf Us h0 =
      (IsSlowFastCriticalManifold f Uf Us h0 ∧
        ∀ y ∈ Us, DifferentiableAt ℝ (fun x ↦ f x y 0) (h0 y) ∧
          ∀ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, 0 < z.re) :=
  rfl

/-- Characterization of `Dynamics.IsRepellingSlowFastCritical`. -/
@[simp, grind =]
lemma isRepellingSlowFastCritical_iff {f : Ef → Es → ℝ → Ef} {Uf : Set Ef} {Us : Set Es}
    {h0 : Es → Ef} :
    IsRepellingSlowFastCritical f Uf Us h0 ↔
      IsSlowFastCriticalManifold f Uf Us h0 ∧
        ∀ y ∈ Us, DifferentiableAt ℝ (fun x ↦ f x y 0) (h0 y) ∧
          ∀ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, 0 < z.re :=
  Iff.rfl

/-- Every fast-repelling critical manifold is normally hyperbolic. -/
theorem IsRepellingSlowFastCritical.isNormallyHyperbolicFast {f : Ef → Es → ℝ → Ef}
    {Uf : Set Ef} {Us : Set Es} {h0 : Es → Ef}
    (h : IsRepellingSlowFastCritical f Uf Us h0) :
    IsNormallyHyperbolicFast f Uf Us h0 :=
  ⟨h.1, fun y hy ↦ ⟨(h.2 y hy).1, fun z hz ↦ ((h.2 y hy).2 z hz).ne'⟩⟩

/-- Predicate that the normally hyperbolic critical manifold $h_0$ over $U_s$ is of saddle type:
at every $y \in U_s$, $\mathrm{d}_x f(h_0(y), y, 0)$ possesses both eigenvalues with
$\mathrm{Re}(z) < 0$ and eigenvalues with $\mathrm{Re}(z) > 0$. -/
@[expose]
def IsSaddleSlowFastCritical (f : Ef → Es → ℝ → Ef) (Uf : Set Ef) (Us : Set Es)
    (h0 : Es → Ef) : Prop :=
  IsNormallyHyperbolicFast f Uf Us h0 ∧
    ∀ y ∈ Us,
      (∃ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, z.re < 0) ∧
      (∃ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, 0 < z.re)

/-- Definitional equality for `Dynamics.IsSaddleSlowFastCritical`. -/
lemma isSaddleSlowFastCritical_def (f : Ef → Es → ℝ → Ef) (Uf : Set Ef) (Us : Set Es)
    (h0 : Es → Ef) :
    IsSaddleSlowFastCritical f Uf Us h0 =
      (IsNormallyHyperbolicFast f Uf Us h0 ∧
        ∀ y ∈ Us,
          (∃ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, z.re < 0) ∧
          (∃ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap,
            0 < z.re)) :=
  rfl

/-- Characterization of `Dynamics.IsSaddleSlowFastCritical`. -/
@[simp, grind =]
lemma isSaddleSlowFastCritical_iff {f : Ef → Es → ℝ → Ef} {Uf : Set Ef} {Us : Set Es}
    {h0 : Es → Ef} :
    IsSaddleSlowFastCritical f Uf Us h0 ↔
      IsNormallyHyperbolicFast f Uf Us h0 ∧
        ∀ y ∈ Us,
          (∃ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap, z.re < 0) ∧
          (∃ z ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap,
            0 < z.re) :=
  Iff.rfl

/-- Every element of the complexified spectrum of a real scalar operator
$c \cdot \mathrm{id}_V$ equals $(c : \mathbb{C})$. -/
theorem eq_coe_of_mem_complexifiedSpectrum_smul_id {V : Type*} [AddCommGroup V] [Module ℝ V]
    {c : ℝ} {z : ℂ} (hz : z ∈ complexifiedSpectrum (c • (LinearMap.id : V →ₗ[ℝ] V))) :
    z = (c : ℂ) := by
  rw [mem_complexifiedSpectrum_iff, spectrum.mem_iff] at hz
  by_contra hne
  have hsub_ne : z - (c : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  have hu : IsUnit (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) (z - (c : ℂ))) :=
    (Ne.isUnit hsub_ne).map _
  have heq :
      algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) (z - (c : ℂ)) =
        algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) z -
          (c • (LinearMap.id : V →ₗ[ℝ] V)).baseChange ℂ := by
    rw [map_sub]
    congr 1
    apply LinearMap.ext
    intro x
    change ((c : ℂ) • x) = (c • (LinearMap.id : V →ₗ[ℝ] V)).baseChange ℂ x
    induction x using TensorProduct.inductionOn with
    | tmul r v =>
      rw [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_apply,
        TensorProduct.tmul_smul, ← algebraMap_smul ℂ c (r ⊗ₜ[ℝ] v)]
      rfl
    | add x y hx hy => simp [hx, hy]
  rw [heq] at hu
  exact hz hu

/-- If $v \ne 0$ satisfies $L v = c \cdot v$ over $\mathbb{R}$, then $(c : \mathbb{C})$ belongs
to the complexified spectrum $\sigma_{\mathbb{C}}(L_{\mathbb{C}})$. -/
theorem mem_complexifiedSpectrum_of_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V →ₗ[ℝ] V} {c : ℝ} {v : V} (hv : v ≠ 0) (hLv : L v = c • v) :
    (c : ℂ) ∈ complexifiedSpectrum L := by
  rw [mem_complexifiedSpectrum_iff, spectrum.mem_iff]
  intro hu
  let b := Module.Basis.ofVectorSpace ℝ V
  have hrepr : b.repr v ≠ 0 := fun h0 ↦ hv (b.repr.injective (by simpa using h0))
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hrepr
  have hne_coeff : b.coord i v ≠ 0 := Finsupp.mem_support_iff.mp hi
  let evalC : TensorProduct ℝ ℂ V →ₗ[ℝ] ℂ :=
    TensorProduct.lift (LinearMap.mk₂ ℝ (fun (z : ℂ) (w : V) ↦ (b.coord i w : ℂ) * z)
      (fun z₁ z₂ w ↦ by simp [mul_add])
      (fun r z w ↦ by simp only [Complex.real_smul]; ring)
      (fun z w₁ w₂ ↦ by simp [add_mul])
      (fun r z w ↦ by
        simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]; ring))
  have htmul_ne : (1 : ℂ) ⊗ₜ[ℝ] v ≠ 0 := by
    intro h0
    have hev := congrArg evalC h0
    simp only [evalC, TensorProduct.lift.tmul, LinearMap.mk₂_apply, mul_one, map_zero,
      Complex.ofReal_eq_zero] at hev
    exact hne_coeff hev
  have hkill : (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) (c : ℂ) -
      L.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℝ] v) = 0 := by
    rw [LinearMap.sub_apply, Module.algebraMap_end_apply, LinearMap.baseChange_tmul, hLv,
      TensorProduct.tmul_smul, ← algebraMap_smul ℂ c ((1 : ℂ) ⊗ₜ[ℝ] v)]
    exact sub_self _
  have hinj : Function.Injective
      (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) (c : ℂ) - L.baseChange ℂ) :=
    ((Module.End.isUnit_iff _).mp hu).1
  exact htmul_ne (hinj (hkill.trans (map_zero _).symm))

/-- If $L \colon V \to V$ acts diagonally on a basis $\{b_i\}_{i \in \iota}$ with real eigenvalues
$L(b_i) = d_i \cdot b_i$, then $\sigma_{\mathbb{C}}(L_{\mathbb{C}}) =
\{(d_i : \mathbb{C}) \mid i \in \iota\}$. -/
theorem mem_complexifiedSpectrum_iff_of_basis_diagonal {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] (b : Module.Basis ι ℝ V) {L : V →ₗ[ℝ] V} {d : ι → ℝ}
    (hL : ∀ i, L (b i) = d i • b i) {z : ℂ} :
    z ∈ complexifiedSpectrum L ↔ ∃ i, z = (d i : ℂ) := by
  constructor
  · intro hz
    by_contra hnone
    have hne : ∀ i, z - (d i : ℂ) ≠ 0 := fun i h0 ↦ hnone ⟨i, sub_eq_zero.mp h0⟩
    let bC := b.baseChange ℂ
    let T : Module.End ℂ (TensorProduct ℝ ℂ V) :=
      algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) z - L.baseChange ℂ
    let S : Module.End ℂ (TensorProduct ℝ ℂ V) :=
      bC.constr ℂ fun i ↦ (z - (d i : ℂ))⁻¹ • bC i
    have hTb : ∀ i, T (bC i) = (z - (d i : ℂ)) • bC i := by
      intro i
      have hbi : bC i = (1 : ℂ) ⊗ₜ[ℝ] b i := b.baseChange_apply ℂ i
      rw [hbi]
      dsimp only [T]
      rw [LinearMap.sub_apply, Module.algebraMap_end_apply, LinearMap.baseChange_tmul, hL i,
        TensorProduct.tmul_smul, ← algebraMap_smul ℂ (d i) ((1 : ℂ) ⊗ₜ[ℝ] b i)]
      exact (sub_smul z (d i : ℂ) ((1 : ℂ) ⊗ₜ[ℝ] b i)).symm
    have hTS : T ∘ₗ S = LinearMap.id := by
      apply bC.ext
      intro i
      rw [LinearMap.comp_apply, LinearMap.id_apply, bC.constr_basis, map_smul, hTb i,
        smul_smul, inv_mul_cancel₀ (hne i), one_smul]
    have hST : S ∘ₗ T = LinearMap.id := by
      apply bC.ext
      intro i
      rw [LinearMap.comp_apply, LinearMap.id_apply, hTb i, map_smul, bC.constr_basis,
        smul_smul, mul_inv_cancel₀ (hne i), one_smul]
    have hu : IsUnit T :=
      ⟨⟨T, S, LinearMap.ext fun x ↦ congrArg (· x) hTS,
        LinearMap.ext fun x ↦ congrArg (· x) hST⟩, rfl⟩
    rw [mem_complexifiedSpectrum_iff, spectrum.mem_iff] at hz
    exact hz hu
  · rintro ⟨i, rfl⟩
    exact mem_complexifiedSpectrum_of_smul (b.ne_zero i) (hL i)

/-- If $v \ne 0$, then $(\varphi(v) : \mathbb{C})$ belongs to the complexified spectrum of the
rank-one operator $\varphi \otimes v$. -/
theorem apply_coe_mem_complexifiedSpectrum_smulRight {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V →ₗ[ℝ] ℝ) {v : V} (hv : v ≠ 0) :
    (φ v : ℂ) ∈ complexifiedSpectrum (φ.smulRight v) :=
  mem_complexifiedSpectrum_of_smul hv rfl

private lemma baseChange_smulRight_sq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V →ₗ[ℝ] ℝ) (v : V) :
    (φ.smulRight v).baseChange ℂ ∘ₗ (φ.smulRight v).baseChange ℂ =
      (φ v : ℂ) • (φ.smulRight v).baseChange ℂ := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r w =>
    rw [LinearMap.comp_apply, LinearMap.smul_apply]
    have h1 : (φ.smulRight v).baseChange ℂ (r ⊗ₜ[ℝ] w) = (φ w : ℂ) • (r ⊗ₜ[ℝ] v) := by
      rw [LinearMap.baseChange_tmul, LinearMap.smulRight_apply, TensorProduct.tmul_smul,
        ← algebraMap_smul ℂ (φ w) (r ⊗ₜ[ℝ] v)]
      rfl
    have h2 : (φ.smulRight v).baseChange ℂ (r ⊗ₜ[ℝ] v) = (φ v : ℂ) • (r ⊗ₜ[ℝ] v) := by
      rw [LinearMap.baseChange_tmul, LinearMap.smulRight_apply, TensorProduct.tmul_smul,
        ← algebraMap_smul ℂ (φ v) (r ⊗ₜ[ℝ] v)]
      rfl
    rw [h1, map_smul, h2, smul_comm]
  | add x y hx hy =>
    dsimp only [LinearMap.comp_apply, LinearMap.smul_apply] at hx hy ⊢
    rw [map_add, map_add, hx, hy, smul_add]

/-- Every element of the complexified spectrum of the rank-one operator $\varphi \otimes v$
equals either $0$ or $(\varphi(v) : \mathbb{C})$. -/
theorem eq_zero_or_eq_coe_of_mem_complexifiedSpectrum_smulRight {V : Type*} [AddCommGroup V]
    [Module ℝ V] (φ : V →ₗ[ℝ] ℝ) (v : V) {z : ℂ}
    (hz : z ∈ complexifiedSpectrum (φ.smulRight v)) :
    z = 0 ∨ z = (φ v : ℂ) := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hz0, hzφ⟩
  have hsub_ne : z - (φ v : ℂ) ≠ 0 := sub_ne_zero.mpr hzφ
  let Lc : Module.End ℂ (TensorProduct ℝ ℂ V) := (φ.smulRight v).baseChange ℂ
  let T : Module.End ℂ (TensorProduct ℝ ℂ V) :=
    algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) z - Lc
  let c : ℂ := (z * (z - (φ v : ℂ)))⁻¹
  let S : Module.End ℂ (TensorProduct ℝ ℂ V) := z⁻¹ • (1 : Module.End ℂ _) + c • Lc
  have hLL : Lc * Lc = (φ v : ℂ) • Lc := baseChange_smulRight_sq φ v
  have hcoeff : -z⁻¹ + z * c - c * (φ v : ℂ) = 0 := by
    dsimp [c]
    field_simp [hz0, hsub_ne]
    ring
  have hTS : T * S = 1 := by
    dsimp [T, S]
    rw [Module.algebraMap_end_eq_smul_id, ← Module.End.one_eq_id, sub_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hLL, smul_smul,
      inv_mul_cancel₀ hz0, one_smul]
    calc (1 : Module.End ℂ _) + (c * z) • Lc - (z⁻¹ • Lc + (c * (φ v : ℂ)) • Lc)
      _ = 1 + (c * z - z⁻¹ - c * (φ v : ℂ)) • Lc := by
        rw [sub_smul, sub_smul]; abel
      _ = 1 := by
        have h' : c * z - z⁻¹ - c * (φ v : ℂ) = 0 := by linear_combination hcoeff
        rw [h', zero_smul, add_zero]
  have hST : S * T = 1 := by
    dsimp [T, S]
    rw [Module.algebraMap_end_eq_smul_id, ← Module.End.one_eq_id, add_mul, mul_sub, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hLL, smul_smul,
      mul_inv_cancel₀ hz0, one_smul]
    calc (1 : Module.End ℂ _) - z⁻¹ • Lc + ((z * c) • Lc - (c * (φ v : ℂ)) • Lc)
      _ = 1 + (z * c - z⁻¹ - c * (φ v : ℂ)) • Lc := by
        rw [sub_smul, sub_smul]; abel
      _ = 1 := by
        have h' : z * c - z⁻¹ - c * (φ v : ℂ) = 0 := by linear_combination hcoeff
        rw [h', zero_smul, add_zero]
  rw [mem_complexifiedSpectrum_iff, spectrum.mem_iff] at hz
  exact hz ⟨⟨T, S, hTS, hST⟩, rfl⟩

/-- When $\dim_{\mathbb{R}} V \ge 2$ and $v \ne 0$, the complexified spectrum of the rank-one
operator $\varphi \otimes v$ equals $\{0, (\varphi(v) : \mathbb{C})\}$. -/
theorem mem_complexifiedSpectrum_smulRight_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hd : 2 ≤ Module.finrank ℝ V) (φ : V →ₗ[ℝ] ℝ) {v : V} (hv : v ≠ 0)
    {z : ℂ} :
    z ∈ complexifiedSpectrum (φ.smulRight v) ↔ z = 0 ∨ z = (φ v : ℂ) := by
  refine ⟨eq_zero_or_eq_coe_of_mem_complexifiedSpectrum_smulRight φ v, ?_⟩
  rintro (rfl | rfl)
  · have hker_ne : ∃ w : V, φ w = 0 ∧ w ≠ 0 := by
      by_contra hnone
      have hinj : Function.Injective φ := fun a b hab ↦ by
        by_contra hne
        exact hnone ⟨a - b, by simp [hab], sub_ne_zero.mpr hne⟩
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_self] at hle
      omega
    obtain ⟨w, hw_φ, hw_ne⟩ := hker_ne
    exact zero_mem_complexifiedSpectrum_of_ker_ne_bot hw_ne
      (by rw [LinearMap.smulRight_apply, hw_φ, zero_smul])
  · exact apply_coe_mem_complexifiedSpectrum_smulRight φ hv

end FastSpectrumPredicates

section InvariancePDEAndProjections

variable {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es]

/-- The invariance PDE residual
$\epsilon\,\mathrm{d}_y h(y, \epsilon)[g(h(y, \epsilon), y, \epsilon)] -
f(h(y, \epsilon), y, \epsilon)$
for a candidate slow-manifold graph $h \colon E_s \times \mathbb{R} \to E_f$. -/
@[expose]
noncomputable def invarianceResidualPDE (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (h : Es → ℝ → Ef) (y : Es) (ε : ℝ) : Ef :=
  ε • fderiv ℝ (fun y' ↦ h y' ε) y (g (h y ε) y ε) - f (h y ε) y ε

/-- Definitional equality for `Dynamics.invarianceResidualPDE`. -/
lemma invarianceResidualPDE_def (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (h : Es → ℝ → Ef) :
    invarianceResidualPDE f g h =
      fun y ε ↦ ε • fderiv ℝ (fun y' ↦ h y' ε) y (g (h y ε) y ε) - f (h y ε) y ε :=
  rfl

/-- Pointwise evaluation of `Dynamics.invarianceResidualPDE`. -/
@[simp, grind =]
lemma invarianceResidualPDE_apply (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (h : Es → ℝ → Ef) (y : Es) (ε : ℝ) :
    invarianceResidualPDE f g h y ε =
      ε • fderiv ℝ (fun y' ↦ h y' ε) y (g (h y ε) y ε) - f (h y ε) y ε :=
  rfl

/-- Equivalence between vanishing invariance residual and equality in the invariance PDE. -/
@[grind =]
lemma invarianceResidualPDE_eq_zero_iff {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {h : Es → ℝ → Ef} {y : Es} {ε : ℝ} :
    invarianceResidualPDE f g h y ε = 0 ↔
      ε • fderiv ℝ (fun y' ↦ h y' ε) y (g (h y ε) y ε) = f (h y ε) y ε :=
  sub_eq_zero

end InvariancePDEAndProjections

section Projections

variable {Ef : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]

/-- The continuous linear projection onto $S \le E$ along a complementary subspace $T \le E$
with $E = S \oplus T$ in a finite-dimensional real normed space $E$. -/
@[expose]
noncomputable def projOfIsCompl {S T : Submodule ℝ Ef} (hc : IsCompl S T) : Ef →L[ℝ] Ef :=
  (S.subtype.comp (S.projectionOnto T hc)).toContinuousLinearMap

/-- Definitional equality for `Dynamics.projOfIsCompl`. -/
lemma projOfIsCompl_def {S T : Submodule ℝ Ef} (hc : IsCompl S T) :
    projOfIsCompl hc = (S.subtype.comp (S.projectionOnto T hc)).toContinuousLinearMap :=
  rfl

/-- Any element $v \in S$ is fixed by `Dynamics.projOfIsCompl`. -/
@[simp]
lemma projOfIsCompl_apply_of_mem_left {S T : Submodule ℝ Ef} (hc : IsCompl S T)
    {v : Ef} (hv : v ∈ S) :
    projOfIsCompl hc v = v := by
  change (S.projectionOnto T hc v : Ef) = v
  exact congrArg Subtype.val (S.projectionOnto_apply_left hc ⟨v, hv⟩)

/-- Any element $w \in T$ is annihilated by `Dynamics.projOfIsCompl`. -/
@[simp]
lemma projOfIsCompl_apply_of_mem_right {S T : Submodule ℝ Ef} (hc : IsCompl S T)
    {w : Ef} (hw : w ∈ T) :
    projOfIsCompl hc w = 0 := by
  change (S.projectionOnto T hc w : Ef) = 0
  have hker : w ∈ LinearMap.ker (S.projectionOnto T hc) := by
    rwa [S.ker_projectionOnto hc]
  rw [LinearMap.mem_ker.mp hker, Submodule.coe_zero]

/-- Range membership of `Dynamics.projOfIsCompl` in $S$. -/
@[simp]
lemma projOfIsCompl_mem {S T : Submodule ℝ Ef} (hc : IsCompl S T) (v : Ef) :
    projOfIsCompl hc v ∈ S :=
  (S.projectionOnto T hc v).property

end Projections

/-! ### Persistence, fast-contraction, and local invariant foliation predicates -/

section PersistencePredicates

variable {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es]

/-- Predicate asserting that $h \colon V_s \times B(0, \epsilon_0) \to U_f$ is a $C^{r+1}$
persisting slow manifold graph around $h_0$ over an open neighborhood $K_s \subseteq V_s
\subseteq U_s$ solving `Dynamics.invarianceResidualPDE` with uniform $O(|\epsilon|)$ proximity
constant $C_0 \ge 0$. -/
@[expose]
def IsPersistingSlowManifold (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (Uf : Set Ef) (Us Ks : Set Es) (I : Set ℝ) (h0 : Es → Ef) (r : ℕ)
    (Vs : Set Es) (ε₀ C₀ : ℝ) (h : Es → ℝ → Ef) : Prop :=
  IsOpen Vs ∧ Ks ⊆ Vs ∧ Vs ⊆ Us ∧ 0 < ε₀ ∧ Metric.ball (0 : ℝ) ε₀ ⊆ I ∧ 0 ≤ C₀ ∧
    ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
      (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₀) ∧
    (∀ y ∈ Vs, h y 0 = h0 y) ∧
    (∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, h y ε ∈ Uf) ∧
    (∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, invarianceResidualPDE f g h y ε = 0) ∧
    (∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ‖h y ε - h0 y‖ ≤ C₀ * |ε|)

/-- Definitional equality for `Dynamics.IsPersistingSlowManifold`. -/
lemma isPersistingSlowManifold_def (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (Uf : Set Ef) (Us Ks : Set Es) (I : Set ℝ) (h0 : Es → Ef) (r : ℕ)
    (Vs : Set Es) (ε₀ C₀ : ℝ) (h : Es → ℝ → Ef) :
    IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h =
      (IsOpen Vs ∧ Ks ⊆ Vs ∧ Vs ⊆ Us ∧ 0 < ε₀ ∧ Metric.ball (0 : ℝ) ε₀ ⊆ I ∧ 0 ≤ C₀ ∧
        ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
          (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₀) ∧
        (∀ y ∈ Vs, h y 0 = h0 y) ∧
        (∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, h y ε ∈ Uf) ∧
        (∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, invarianceResidualPDE f g h y ε = 0) ∧
        (∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ‖h y ε - h0 y‖ ≤ C₀ * |ε|)) :=
  rfl

/-- Characterization of `Dynamics.IsPersistingSlowManifold`. -/
@[simp, grind =]
lemma isPersistingSlowManifold_iff {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    {Vs : Set Es} {ε₀ C₀ : ℝ} {h : Es → ℝ → Ef} :
    IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h ↔
      IsOpen Vs ∧ Ks ⊆ Vs ∧ Vs ⊆ Us ∧ 0 < ε₀ ∧ Metric.ball (0 : ℝ) ε₀ ⊆ I ∧ 0 ≤ C₀ ∧
        ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
          (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₀) ∧
        (∀ y ∈ Vs, h y 0 = h0 y) ∧
        (∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, h y ε ∈ Uf) ∧
        (∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, invarianceResidualPDE f g h y ε = 0) ∧
        (∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ‖h y ε - h0 y‖ ≤ C₀ * |ε|) :=
  Iff.rfl

/-- Predicate asserting uniform fast-time forward exponential contraction toward the graph
$x = h(y, \epsilon)$ with rate $\mu > 0$, prefactor $C_{\mathrm{attr}} \ge 1$, and tubular
radius $\delta > 0$. -/
@[expose]
def HasFastAttractingDecay (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (Uf : Set Ef) (Vs : Set Es) (h : Es → ℝ → Ef) (ε₀ μ Cattr δ : ℝ) : Prop :=
  0 < μ ∧ 1 ≤ Cattr ∧ 0 < δ ∧
    ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
      (∀ τ ∈ Set.Icc 0 T,
        HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
          x τ ∈ Uf ∧ y τ ∈ Vs ∧ ‖x τ - h (y τ) ε‖ ≤ δ) →
      ∀ τ ∈ Set.Icc 0 T,
        ‖x τ - h (y τ) ε‖ ≤ Cattr * Real.exp (-μ * τ) * ‖x 0 - h (y 0) ε‖

/-- Definitional equality for `Dynamics.HasFastAttractingDecay`. -/
lemma hasFastAttractingDecay_def (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (Uf : Set Ef) (Vs : Set Es) (h : Es → ℝ → Ef) (ε₀ μ Cattr δ : ℝ) :
    HasFastAttractingDecay f g Uf Vs h ε₀ μ Cattr δ =
      (0 < μ ∧ 1 ≤ Cattr ∧ 0 < δ ∧
        ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
          (∀ τ ∈ Set.Icc 0 T,
            HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
              x τ ∈ Uf ∧ y τ ∈ Vs ∧ ‖x τ - h (y τ) ε‖ ≤ δ) →
          ∀ τ ∈ Set.Icc 0 T,
            ‖x τ - h (y τ) ε‖ ≤ Cattr * Real.exp (-μ * τ) * ‖x 0 - h (y 0) ε‖) :=
  rfl

/-- Characterization of `Dynamics.HasFastAttractingDecay`. -/
@[simp, grind =]
lemma hasFastAttractingDecay_iff {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Vs : Set Es} {h : Es → ℝ → Ef} {ε₀ μ Cattr δ : ℝ} :
    HasFastAttractingDecay f g Uf Vs h ε₀ μ Cattr δ ↔
      0 < μ ∧ 1 ≤ Cattr ∧ 0 < δ ∧
        ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
          (∀ τ ∈ Set.Icc 0 T,
            HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
              x τ ∈ Uf ∧ y τ ∈ Vs ∧ ‖x τ - h (y τ) ε‖ ≤ δ) →
          ∀ τ ∈ Set.Icc 0 T,
            ‖x τ - h (y τ) ε‖ ≤ Cattr * Real.exp (-μ * τ) * ‖x 0 - h (y 0) ε‖ :=
  Iff.rfl

/-- Predicate asserting uniform fast-time backward exponential contraction toward the graph
$x = h(y, \epsilon)$ with rate $\mu > 0$, prefactor $C_{\mathrm{attr}} \ge 1$, and tubular
radius $\delta > 0$. -/
@[expose]
def HasFastRepellingDecay (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (Uf : Set Ef) (Vs : Set Es) (h : Es → ℝ → Ef) (ε₀ μ Cattr δ : ℝ) : Prop :=
  0 < μ ∧ 1 ≤ Cattr ∧ 0 < δ ∧
    ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
      (∀ τ ∈ Set.Icc 0 T,
        HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
          x τ ∈ Uf ∧ y τ ∈ Vs ∧ ‖x τ - h (y τ) ε‖ ≤ δ) →
      ∀ τ ∈ Set.Icc 0 T,
        ‖x τ - h (y τ) ε‖ ≤ Cattr * Real.exp (-μ * (T - τ)) * ‖x T - h (y T) ε‖

/-- Definitional equality for `Dynamics.HasFastRepellingDecay`. -/
lemma hasFastRepellingDecay_def (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (Uf : Set Ef) (Vs : Set Es) (h : Es → ℝ → Ef) (ε₀ μ Cattr δ : ℝ) :
    HasFastRepellingDecay f g Uf Vs h ε₀ μ Cattr δ =
      (0 < μ ∧ 1 ≤ Cattr ∧ 0 < δ ∧
        ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
          (∀ τ ∈ Set.Icc 0 T,
            HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
              x τ ∈ Uf ∧ y τ ∈ Vs ∧ ‖x τ - h (y τ) ε‖ ≤ δ) →
          ∀ τ ∈ Set.Icc 0 T,
            ‖x τ - h (y τ) ε‖ ≤ Cattr * Real.exp (-μ * (T - τ)) * ‖x T - h (y T) ε‖) :=
  rfl

/-- Characterization of `Dynamics.HasFastRepellingDecay`. -/
@[simp, grind =]
lemma hasFastRepellingDecay_iff {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Vs : Set Es} {h : Es → ℝ → Ef} {ε₀ μ Cattr δ : ℝ} :
    HasFastRepellingDecay f g Uf Vs h ε₀ μ Cattr δ ↔
      0 < μ ∧ 1 ≤ Cattr ∧ 0 < δ ∧
        ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
          (∀ τ ∈ Set.Icc 0 T,
            HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
              x τ ∈ Uf ∧ y τ ∈ Vs ∧ ‖x τ - h (y τ) ε‖ ≤ δ) →
          ∀ τ ∈ Set.Icc 0 T,
            ‖x τ - h (y τ) ε‖ ≤ Cattr * Real.exp (-μ * (T - τ)) * ‖x T - h (y T) ε‖ :=
  Iff.rfl

/-- Predicate asserting existence of local $C^{r+1}$ center-stable and center-unstable invariant
manifold graphs $\sigma_s, \sigma_u$ around every basepoint $y_0 \in K_s$ and every
$L_{y_0}$-invariant spectral splitting $E_f = E_s^s \oplus E_s^u$, with invariance PDEs,
$O(|\epsilon|)$ tangent alignment, and uniform exponential decay rate $\mu > 0$ and prefactor
$C_{\mathrm{attr}} \ge 1$. -/
@[expose]
def HasLocalInvariantFoliations [FiniteDimensional ℝ Ef] (f : Ef → Es → ℝ → Ef)
    (g : Ef → Es → ℝ → Es) (Uf : Set Ef) (Vs Ks : Set Es) (h0 : Es → Ef)
    (h : Es → ℝ → Ef) (r : ℕ) (ε₀ μ Cattr : ℝ) : Prop :=
  0 < μ ∧ 1 ≤ Cattr ∧
    ∀ y₀ ∈ Ks, ∀ {Es_s Es_u : Submodule ℝ Ef} (hc : IsCompl Es_s Es_u),
      IsInvariantSpectralSubspace
        (fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)).toLinearMap Es_s {z : ℂ | z.re < 0} →
      IsInvariantSpectralSubspace
        (fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)).toLinearMap Es_u {z : ℂ | 0 < z.re} →
      ∃ ρ > 0, ∃ ε₁ ∈ Set.Ioo 0 ε₀, ∃ Ctan ≥ 0, ∃ σs σu : Ef → Es → ℝ → Ef,
        Metric.ball y₀ ρ ⊆ Vs ∧
        ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
          (fun q : Ef × Es × ℝ ↦ σs q.1 q.2.1 q.2.2)
          (Metric.ball 0 ρ ×ˢ Metric.ball y₀ ρ ×ˢ Metric.ball 0 ε₁) ∧
        ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
          (fun q : Ef × Es × ℝ ↦ σu q.1 q.2.1 q.2.2)
          (Metric.ball 0 ρ ×ˢ Metric.ball y₀ ρ ×ˢ Metric.ball 0 ε₁) ∧
        (∀ s y ε, σs s y ε ∈ Es_u) ∧ (∀ u y ε, σu u y ε ∈ Es_s) ∧
        (∀ y ∈ Metric.ball y₀ ρ, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
          σs 0 y ε = 0 ∧ σu 0 y ε = 0) ∧
        (∀ s ∈ Metric.ball (0 : Ef) ρ, ∀ y ∈ Metric.ball y₀ ρ,
          ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, s ∈ Es_s → h y ε + s + σs s y ε ∈ Uf) ∧
        (∀ u ∈ Metric.ball (0 : Ef) ρ, ∀ y ∈ Metric.ball y₀ ρ,
          ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, u ∈ Es_u → h y ε + u + σu u y ε ∈ Uf) ∧
        (∀ s ∈ Metric.ball (0 : Ef) ρ, ∀ y ∈ Metric.ball y₀ ρ,
          ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, s ∈ Es_s →
            let x := h y ε + s + σs s y ε
            let R := f x y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y (g x y ε)
            projOfIsCompl hc.symm R =
              fderiv ℝ (fun s' ↦ σs s' y ε) s (projOfIsCompl hc R) +
                ε • fderiv ℝ (fun y' ↦ σs s y' ε) y (g x y ε)) ∧
        (∀ u ∈ Metric.ball (0 : Ef) ρ, ∀ y ∈ Metric.ball y₀ ρ,
          ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, u ∈ Es_u →
            let x := h y ε + u + σu u y ε
            let R := f x y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y (g x y ε)
            projOfIsCompl hc R =
              fderiv ℝ (fun u' ↦ σu u' y ε) u (projOfIsCompl hc.symm R) +
                ε • fderiv ℝ (fun y' ↦ σu u y' ε) y (g x y ε)) ∧
        (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
          (∀ v ∈ Es_s, ‖fderiv ℝ (fun s' ↦ σs s' y₀ ε) 0 v‖ ≤ Ctan * |ε| * ‖v‖) ∧
          (∀ w ∈ Es_u, ‖fderiv ℝ (fun u' ↦ σu u' y₀ ε) 0 w‖ ≤ Ctan * |ε| * ‖w‖)) ∧
        (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
          (∀ τ ∈ Set.Icc 0 T,
            HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
              x τ ∈ Uf ∧ y τ ∈ Metric.ball y₀ ρ ∧
              projOfIsCompl hc (x τ - h (y τ) ε) ∈ Metric.ball 0 ρ ∧
              projOfIsCompl hc.symm (x τ - h (y τ) ε) =
                σs (projOfIsCompl hc (x τ - h (y τ) ε)) (y τ) ε) →
          ∀ τ ∈ Set.Icc 0 T,
            ‖x τ - h (y τ) ε‖ ≤ Cattr * Real.exp (-μ * τ) * ‖x 0 - h (y 0) ε‖) ∧
        (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
          (∀ τ ∈ Set.Icc 0 T,
            HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
              x τ ∈ Uf ∧ y τ ∈ Metric.ball y₀ ρ ∧
              projOfIsCompl hc.symm (x τ - h (y τ) ε) ∈ Metric.ball 0 ρ ∧
              projOfIsCompl hc (x τ - h (y τ) ε) =
                σu (projOfIsCompl hc.symm (x τ - h (y τ) ε)) (y τ) ε) →
          ∀ τ ∈ Set.Icc 0 T,
            ‖x τ - h (y τ) ε‖ ≤ Cattr * Real.exp (-μ * (T - τ)) * ‖x T - h (y T) ε‖)

/-- Definitional equality for `Dynamics.HasLocalInvariantFoliations`. -/
lemma hasLocalInvariantFoliations_def [FiniteDimensional ℝ Ef] (f : Ef → Es → ℝ → Ef)
    (g : Ef → Es → ℝ → Es) (Uf : Set Ef) (Vs Ks : Set Es) (h0 : Es → Ef)
    (h : Es → ℝ → Ef) (r : ℕ) (ε₀ μ Cattr : ℝ) :
    HasLocalInvariantFoliations f g Uf Vs Ks h0 h r ε₀ μ Cattr =
      (0 < μ ∧ 1 ≤ Cattr ∧
        ∀ y₀ ∈ Ks, ∀ {Es_s Es_u : Submodule ℝ Ef} (hc : IsCompl Es_s Es_u),
          IsInvariantSpectralSubspace
            (fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)).toLinearMap Es_s {z : ℂ | z.re < 0} →
          IsInvariantSpectralSubspace
            (fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)).toLinearMap Es_u {z : ℂ | 0 < z.re} →
          ∃ ρ > 0, ∃ ε₁ ∈ Set.Ioo 0 ε₀, ∃ Ctan ≥ 0, ∃ σs σu : Ef → Es → ℝ → Ef,
            Metric.ball y₀ ρ ⊆ Vs ∧
            ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
              (fun q : Ef × Es × ℝ ↦ σs q.1 q.2.1 q.2.2)
              (Metric.ball 0 ρ ×ˢ Metric.ball y₀ ρ ×ˢ Metric.ball 0 ε₁) ∧
            ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
              (fun q : Ef × Es × ℝ ↦ σu q.1 q.2.1 q.2.2)
              (Metric.ball 0 ρ ×ˢ Metric.ball y₀ ρ ×ˢ Metric.ball 0 ε₁) ∧
            (∀ s y ε, σs s y ε ∈ Es_u) ∧ (∀ u y ε, σu u y ε ∈ Es_s) ∧
            (∀ y ∈ Metric.ball y₀ ρ, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
              σs 0 y ε = 0 ∧ σu 0 y ε = 0) ∧
            (∀ s ∈ Metric.ball (0 : Ef) ρ, ∀ y ∈ Metric.ball y₀ ρ,
              ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, s ∈ Es_s → h y ε + s + σs s y ε ∈ Uf) ∧
            (∀ u ∈ Metric.ball (0 : Ef) ρ, ∀ y ∈ Metric.ball y₀ ρ,
              ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, u ∈ Es_u → h y ε + u + σu u y ε ∈ Uf) ∧
            (∀ s ∈ Metric.ball (0 : Ef) ρ, ∀ y ∈ Metric.ball y₀ ρ,
              ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, s ∈ Es_s →
                let x := h y ε + s + σs s y ε
                let R := f x y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y (g x y ε)
                projOfIsCompl hc.symm R =
                  fderiv ℝ (fun s' ↦ σs s' y ε) s (projOfIsCompl hc R) +
                    ε • fderiv ℝ (fun y' ↦ σs s y' ε) y (g x y ε)) ∧
            (∀ u ∈ Metric.ball (0 : Ef) ρ, ∀ y ∈ Metric.ball y₀ ρ,
              ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, u ∈ Es_u →
                let x := h y ε + u + σu u y ε
                let R := f x y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y (g x y ε)
                projOfIsCompl hc R =
                  fderiv ℝ (fun u' ↦ σu u' y ε) u (projOfIsCompl hc.symm R) +
                    ε • fderiv ℝ (fun y' ↦ σu u y' ε) y (g x y ε)) ∧
            (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
              (∀ v ∈ Es_s, ‖fderiv ℝ (fun s' ↦ σs s' y₀ ε) 0 v‖ ≤ Ctan * |ε| * ‖v‖) ∧
              (∀ w ∈ Es_u, ‖fderiv ℝ (fun u' ↦ σu u' y₀ ε) 0 w‖ ≤ Ctan * |ε| * ‖w‖)) ∧
            (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
              (∀ τ ∈ Set.Icc 0 T,
                HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
                  x τ ∈ Uf ∧ y τ ∈ Metric.ball y₀ ρ ∧
                  projOfIsCompl hc (x τ - h (y τ) ε) ∈ Metric.ball 0 ρ ∧
                  projOfIsCompl hc.symm (x τ - h (y τ) ε) =
                    σs (projOfIsCompl hc (x τ - h (y τ) ε)) (y τ) ε) →
              ∀ τ ∈ Set.Icc 0 T,
                ‖x τ - h (y τ) ε‖ ≤ Cattr * Real.exp (-μ * τ) * ‖x 0 - h (y 0) ε‖) ∧
            (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
              (∀ τ ∈ Set.Icc 0 T,
                HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
                  x τ ∈ Uf ∧ y τ ∈ Metric.ball y₀ ρ ∧
                  projOfIsCompl hc.symm (x τ - h (y τ) ε) ∈ Metric.ball 0 ρ ∧
                  projOfIsCompl hc (x τ - h (y τ) ε) =
                    σu (projOfIsCompl hc.symm (x τ - h (y τ) ε)) (y τ) ε) →
              ∀ τ ∈ Set.Icc 0 T,
                ‖x τ - h (y τ) ε‖ ≤ Cattr * Real.exp (-μ * (T - τ)) * ‖x T - h (y T) ε‖)) :=
  rfl

/-- Characterization of `Dynamics.HasLocalInvariantFoliations`. -/
@[simp, grind =]
lemma hasLocalInvariantFoliations_iff [FiniteDimensional ℝ Ef] {f : Ef → Es → ℝ → Ef}
    {g : Ef → Es → ℝ → Es} {Uf : Set Ef} {Vs Ks : Set Es} {h0 : Es → Ef}
    {h : Es → ℝ → Ef} {r : ℕ} {ε₀ μ Cattr : ℝ} :
    HasLocalInvariantFoliations f g Uf Vs Ks h0 h r ε₀ μ Cattr ↔
      0 < μ ∧ 1 ≤ Cattr ∧
        ∀ y₀ ∈ Ks, ∀ {Es_s Es_u : Submodule ℝ Ef} (hc : IsCompl Es_s Es_u),
          IsInvariantSpectralSubspace
            (fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)).toLinearMap Es_s {z : ℂ | z.re < 0} →
          IsInvariantSpectralSubspace
            (fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)).toLinearMap Es_u {z : ℂ | 0 < z.re} →
          ∃ ρ > 0, ∃ ε₁ ∈ Set.Ioo 0 ε₀, ∃ Ctan ≥ 0, ∃ σs σu : Ef → Es → ℝ → Ef,
            Metric.ball y₀ ρ ⊆ Vs ∧
            ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
              (fun q : Ef × Es × ℝ ↦ σs q.1 q.2.1 q.2.2)
              (Metric.ball 0 ρ ×ˢ Metric.ball y₀ ρ ×ˢ Metric.ball 0 ε₁) ∧
            ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
              (fun q : Ef × Es × ℝ ↦ σu q.1 q.2.1 q.2.2)
              (Metric.ball 0 ρ ×ˢ Metric.ball y₀ ρ ×ˢ Metric.ball 0 ε₁) ∧
            (∀ s y ε, σs s y ε ∈ Es_u) ∧ (∀ u y ε, σu u y ε ∈ Es_s) ∧
            (∀ y ∈ Metric.ball y₀ ρ, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
              σs 0 y ε = 0 ∧ σu 0 y ε = 0) ∧
            (∀ s ∈ Metric.ball (0 : Ef) ρ, ∀ y ∈ Metric.ball y₀ ρ,
              ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, s ∈ Es_s → h y ε + s + σs s y ε ∈ Uf) ∧
            (∀ u ∈ Metric.ball (0 : Ef) ρ, ∀ y ∈ Metric.ball y₀ ρ,
              ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, u ∈ Es_u → h y ε + u + σu u y ε ∈ Uf) ∧
            (∀ s ∈ Metric.ball (0 : Ef) ρ, ∀ y ∈ Metric.ball y₀ ρ,
              ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, s ∈ Es_s →
                let x := h y ε + s + σs s y ε
                let R := f x y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y (g x y ε)
                projOfIsCompl hc.symm R =
                  fderiv ℝ (fun s' ↦ σs s' y ε) s (projOfIsCompl hc R) +
                    ε • fderiv ℝ (fun y' ↦ σs s y' ε) y (g x y ε)) ∧
            (∀ u ∈ Metric.ball (0 : Ef) ρ, ∀ y ∈ Metric.ball y₀ ρ,
              ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, u ∈ Es_u →
                let x := h y ε + u + σu u y ε
                let R := f x y ε - ε • fderiv ℝ (fun y' ↦ h y' ε) y (g x y ε)
                projOfIsCompl hc R =
                  fderiv ℝ (fun u' ↦ σu u' y ε) u (projOfIsCompl hc.symm R) +
                    ε • fderiv ℝ (fun y' ↦ σu u y' ε) y (g x y ε)) ∧
            (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
              (∀ v ∈ Es_s, ‖fderiv ℝ (fun s' ↦ σs s' y₀ ε) 0 v‖ ≤ Ctan * |ε| * ‖v‖) ∧
              (∀ w ∈ Es_u, ‖fderiv ℝ (fun u' ↦ σu u' y₀ ε) 0 w‖ ≤ Ctan * |ε| * ‖w‖)) ∧
            (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
              (∀ τ ∈ Set.Icc 0 T,
                HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
                  x τ ∈ Uf ∧ y τ ∈ Metric.ball y₀ ρ ∧
                  projOfIsCompl hc (x τ - h (y τ) ε) ∈ Metric.ball 0 ρ ∧
                  projOfIsCompl hc.symm (x τ - h (y τ) ε) =
                    σs (projOfIsCompl hc (x τ - h (y τ) ε)) (y τ) ε) →
              ∀ τ ∈ Set.Icc 0 T,
                ‖x τ - h (y τ) ε‖ ≤ Cattr * Real.exp (-μ * τ) * ‖x 0 - h (y 0) ε‖) ∧
            (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ∀ {x : ℝ → Ef} {y : ℝ → Es} {T : ℝ},
              (∀ τ ∈ Set.Icc 0 T,
                HasDerivAt (fun s ↦ (x s, y s)) (slowFastRescale f g ε (x τ, y τ)) τ ∧
                  x τ ∈ Uf ∧ y τ ∈ Metric.ball y₀ ρ ∧
                  projOfIsCompl hc.symm (x τ - h (y τ) ε) ∈ Metric.ball 0 ρ ∧
                  projOfIsCompl hc (x τ - h (y τ) ε) =
                    σu (projOfIsCompl hc.symm (x τ - h (y τ) ε)) (y τ) ε) →
              ∀ τ ∈ Set.Icc 0 T,
                ‖x τ - h (y τ) ε‖ ≤ Cattr * Real.exp (-μ * (T - τ)) * ‖x T - h (y T) ε‖) :=
  Iff.rfl

end PersistencePredicates

end Definitions

end Dynamics
