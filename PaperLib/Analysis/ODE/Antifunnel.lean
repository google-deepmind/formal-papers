module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Topology.Order.ProjIcc

/-!
# Fences, Anti-funnels, and the Scalar Anti-funnel Theorem

This module develops the qualitative theory of fences, strong fences, anti-funnels, and narrowing
anti-funnels for scalar non-autonomous ordinary differential equations $y' = f(x, y)$ following
J. H. Hubbard and B. H. West, *Differential Equations: A Dynamical Systems Approach*, Vol. 5 of
*Texts in Applied Mathematics*, Springer-Verlag, New York, 1995 (Ch. 1, §1.5 and Ch. 4, §4.6),
proved under standard Lean axioms:

1. **Half-open anti-funnel intervals and right-endpoint filters**: unified representation of
   $[a, b)$ for $b \in \mathbb{R} \cup \{\infty\}$ (`ODE.antifunnelInterval`) and the right
   approach filter as $x \to b^-$ or $x \to +\infty$ (`ODE.antifunnelFilter`).
2. **Fences, strong fences, anti-funnels, and scalar ODE solutions**: $C^1$ lower and upper fences
   (`ODE.IsLowerFenceOn`, `ODE.IsUpperFenceOn`), strict fences (`ODE.IsStrongLowerFenceOn`,
   `ODE.IsStrongUpperFenceOn`), closed-slice anti-funnel regions (`ODE.antifunnelRegion`),
   anti-funnels and narrowing anti-funnels (`ODE.IsAntifunnelOn`, `ODE.IsNarrowingAntifunnel`), and
   within-interval scalar ODE solutions (`ODE.IsScalarODESolOn`).
3. **Anti-funnel existence, uniqueness, and open-left-endpoint gluing**: existence of a solution
   strictly trapped between strong fences via backward midpoint shooting, clamping, backward ODE
   comparison, compactness, and right-derivative touch exclusion (`ODE.exists_antifunnel_solution`,
   `ODE.exists_antifunnel_solution_of_contDiffOn`); uniqueness in narrowing anti-funnels when
   $y \mapsto f(x, y)$ is nondecreasing (`ODE.eqOn_of_narrowing_antifunnel`,
   `ODE.eqOn_of_narrowing_antifunnel_of_deriv_nonneg`,
   `ODE.existsUnique_narrowing_antifunnel_solution`); and exhaustion gluing on $(a, \infty)$
   (`ODE.existsUnique_Ioi_antifunnel_solution`).
4. **Positive and sharpness witnesses**: concrete affine narrowing anti-funnel witness on
   $[0, \infty)$ (`ODE.existsUnique_antifunnel_affine_witness`) and smooth narrowing anti-funnel
   counterexample showing non-uniqueness when $\partial_y f \ge 0$ is omitted
   (`ODE.exists_narrowing_antifunnel_nonunique_counterexample`).

## Main declarations

- `ODE.antifunnelInterval`, `ODE.antifunnelFilter`
- `ODE.IsLowerFenceOn`, `ODE.IsUpperFenceOn`, `ODE.IsStrongLowerFenceOn`,
  `ODE.IsStrongUpperFenceOn`
- `ODE.antifunnelRegion`, `ODE.IsAntifunnelOn`, `ODE.IsNarrowingAntifunnel`,
  `ODE.IsScalarODESolOn`
- `ODE.exists_antifunnel_solution`, `ODE.exists_antifunnel_solution_of_contDiffOn`
- `ODE.eqOn_of_narrowing_antifunnel`, `ODE.eqOn_of_narrowing_antifunnel_of_deriv_nonneg`,
  `ODE.existsUnique_narrowing_antifunnel_solution`, `ODE.existsUnique_Ioi_antifunnel_solution`
- `ODE.existsUnique_antifunnel_affine_witness`,
  `ODE.exists_narrowing_antifunnel_nonunique_counterexample`

- J. H. Hubbard and
  B. H. West, *Differential Equations: A Dynamical Systems Approach*, Vol. 5 of *Texts in Applied
  Mathematics*, Springer-Verlag, New York, 1995, Ch. 1, §1.5 and Ch. 4, §4.6.
- module overview.
- `ODE.antifunnelInterval`, `ODE.antifunnelInterval_def`,
  `ODE.mem_antifunnelInterval_iff`, `ODE.antifunnelInterval_top`, `ODE.antifunnelInterval_coe`,
  `ODE.left_mem_antifunnelInterval`, `ODE.convex_antifunnelInterval`, `ODE.antifunnelFilter`,
  `ODE.antifunnelFilter_def`, `ODE.antifunnelFilter_top`, `ODE.antifunnelFilter_coe`,
  `ODE.neBot_antifunnelFilter`, `ODE.antifunnelInterval_mem_antifunnelFilter`,
  `ODE.IsLowerFenceOn`, `ODE.isLowerFenceOn_def`, `ODE.isLowerFenceOn_iff`,
  `ODE.IsUpperFenceOn`, `ODE.isUpperFenceOn_def`, `ODE.isUpperFenceOn_iff`,
  `ODE.IsStrongLowerFenceOn`, `ODE.isStrongLowerFenceOn_def`, `ODE.isStrongLowerFenceOn_iff`,
  `ODE.IsStrongLowerFenceOn.isLowerFenceOn`, `ODE.IsStrongLowerFenceOn.of_hasDerivAt`,
  `ODE.IsStrongUpperFenceOn`, `ODE.isStrongUpperFenceOn_def`, `ODE.isStrongUpperFenceOn_iff`,
  `ODE.IsStrongUpperFenceOn.isUpperFenceOn`, `ODE.IsStrongUpperFenceOn.of_hasDerivAt`,
  `ODE.antifunnelRegion`, `ODE.antifunnelRegion_def`, `ODE.mem_antifunnelRegion_iff`,
  `ODE.IsAntifunnelOn`, `ODE.isAntifunnelOn_def`, `ODE.isAntifunnelOn_iff`,
  `ODE.IsNarrowingAntifunnel`, `ODE.isNarrowingAntifunnel_def`, `ODE.isNarrowingAntifunnel_iff`,
  `ODE.IsScalarODESolOn`, `ODE.isScalarODESolOn_def`, `ODE.isScalarODESolOn_iff`,
  `ODE.IsScalarODESolOn.mono`, `ODE.IsScalarODESolOn.continuousOn`,
  `ODE.IsScalarODESolOn.hasDerivAt`.
- `ODE.exists_antifunnel_solution`,
  `ODE.exists_antifunnel_solution_of_contDiffOn`.
- `ODE.eqOn_of_narrowing_antifunnel`,
  `ODE.eqOn_of_narrowing_antifunnel_of_deriv_nonneg`,
  `ODE.existsUnique_narrowing_antifunnel_solution`.
- `ODE.existsUnique_Ioi_antifunnel_solution`.
- `ODE.existsUnique_antifunnel_affine_witness`,
  `ODE.exists_narrowing_antifunnel_nonunique_counterexample`.

## References

* Kashvi Srivastava, Justin Eilertsen, Victoria Booth, Santiago Schnell, *Accuracy versus
  Predominance: Reassessing the validity of the quasi-steady-state approximation*,
  arXiv:2501.06406 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Real Set
open scoped Topology

namespace ODE

/-! ## Half-Open Intervals `[a, b)` and Right-Endpoint Approach Filters -/

/-- The half-open interval $[a, b) = \{x \in \mathbb{R} \mid a \le x \text{ and } x < b\}$ for
$a \in \mathbb{R}$ and $b \in \mathbb{R} \cup \{\infty\}$ (`WithTop ℝ`), unifying $[a, \infty)$ at
$b = \top$ and $[a, b_0)$ at $b = \uparrow b_0$. -/
@[expose] def antifunnelInterval (a : ℝ) (b : WithTop ℝ) : Set ℝ :=
  {x : ℝ | a ≤ x ∧ (x : WithTop ℝ) < b}

/-- Defining equality for `ODE.antifunnelInterval`. -/
theorem antifunnelInterval_def (a : ℝ) (b : WithTop ℝ) :
    antifunnelInterval a b = {x : ℝ | a ≤ x ∧ (x : WithTop ℝ) < b} :=
  rfl

@[simp, grind =]
theorem mem_antifunnelInterval_iff {a : ℝ} {b : WithTop ℝ} {x : ℝ} :
    x ∈ antifunnelInterval a b ↔ a ≤ x ∧ (x : WithTop ℝ) < b :=
  Iff.rfl

@[simp]
theorem antifunnelInterval_top (a : ℝ) : antifunnelInterval a ⊤ = Ici a := by
  ext x
  simp [WithTop.coe_lt_top]

@[simp]
theorem antifunnelInterval_coe (a b : ℝ) : antifunnelInterval a (b : WithTop ℝ) = Ico a b := by
  ext x
  simp [WithTop.coe_lt_coe]

/-- The left endpoint `a` belongs to `ODE.antifunnelInterval a b` whenever `a < b`. -/
theorem left_mem_antifunnelInterval {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b) :
    a ∈ antifunnelInterval a b :=
  ⟨le_rfl, hab⟩

/-- Every half-open interval `ODE.antifunnelInterval a b` is convex in `ℝ`. -/
theorem convex_antifunnelInterval (a : ℝ) (b : WithTop ℝ) :
    Convex ℝ (antifunnelInterval a b) := by
  cases b with
  | top => simpa using convex_Ici a
  | coe b₀ => simpa using convex_Ico a b₀

/-- The right-endpoint approach filter for `b : WithTop ℝ`, equal to `Filter.atTop` when `b = ⊤`
and to the left-neighborhood filter `𝓝[<] b₀` when `b = ↑b₀`. -/
@[expose] def antifunnelFilter (b : WithTop ℝ) : Filter ℝ :=
  b.recTopCoe atTop (fun b₀ ↦ 𝓝[<] b₀)

/-- Defining equality for `ODE.antifunnelFilter`. -/
theorem antifunnelFilter_def (b : WithTop ℝ) :
    antifunnelFilter b = b.recTopCoe atTop (fun b₀ ↦ 𝓝[<] b₀) :=
  rfl

@[simp]
theorem antifunnelFilter_top : antifunnelFilter ⊤ = atTop :=
  rfl

@[simp]
theorem antifunnelFilter_coe (b : ℝ) : antifunnelFilter (b : WithTop ℝ) = 𝓝[<] b :=
  rfl

/-- `ODE.antifunnelFilter b` is always a nontrivial (`NeBot`) filter. -/
theorem neBot_antifunnelFilter (b : WithTop ℝ) : (antifunnelFilter b).NeBot := by
  cases b with
  | top =>
    rw [antifunnelFilter_top]
    infer_instance
  | coe b₀ =>
    rw [antifunnelFilter_coe]
    infer_instance

/-- Whenever `a < b`, the half-open interval `ODE.antifunnelInterval a b` belongs to
`ODE.antifunnelFilter b`. -/
theorem antifunnelInterval_mem_antifunnelFilter {a : ℝ} {b : WithTop ℝ}
    (hab : (a : WithTop ℝ) < b) :
    antifunnelInterval a b ∈ antifunnelFilter b := by
  cases b with
  | top =>
    rw [antifunnelInterval_top, antifunnelFilter_top]
    exact Ici_mem_atTop a
  | coe b₀ =>
    rw [antifunnelInterval_coe, antifunnelFilter_coe]
    exact Ico_mem_nhdsLT (WithTop.coe_lt_coe.mp hab)

/-! ## Fences, Strong Fences, Anti-funnels, and Scalar ODE Solutions -/

/-- A function `α : ℝ → ℝ` is a **$C^1$ lower fence** for $y' = f(x, y)$ on `I` if `α` is $C^1$ on
`I` and $\alpha'(x) \le f(x, \alpha(x))$ (with derivative taken within `I`) for all `x ∈ I`. -/
@[expose] def IsLowerFenceOn (f : ℝ → ℝ → ℝ) (I : Set ℝ) (α : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 α I ∧ ∀ x ∈ I, derivWithin α I x ≤ f x (α x)

/-- Defining equality for `ODE.IsLowerFenceOn`. -/
theorem isLowerFenceOn_def (f : ℝ → ℝ → ℝ) (I : Set ℝ) (α : ℝ → ℝ) :
    IsLowerFenceOn f I α = (ContDiffOn ℝ 1 α I ∧ ∀ x ∈ I, derivWithin α I x ≤ f x (α x)) :=
  rfl

@[simp, grind =]
theorem isLowerFenceOn_iff {f : ℝ → ℝ → ℝ} {I : Set ℝ} {α : ℝ → ℝ} :
    IsLowerFenceOn f I α ↔ ContDiffOn ℝ 1 α I ∧ ∀ x ∈ I, derivWithin α I x ≤ f x (α x) :=
  Iff.rfl

/-- A function `β : ℝ → ℝ` is a **$C^1$ upper fence** for $y' = f(x, y)$ on `I` if `β` is $C^1$ on
`I` and $f(x, \beta(x)) \le \beta'(x)$ (with derivative taken within `I`) for all `x ∈ I`. -/
@[expose] def IsUpperFenceOn (f : ℝ → ℝ → ℝ) (I : Set ℝ) (β : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 β I ∧ ∀ x ∈ I, f x (β x) ≤ derivWithin β I x

/-- Defining equality for `ODE.IsUpperFenceOn`. -/
theorem isUpperFenceOn_def (f : ℝ → ℝ → ℝ) (I : Set ℝ) (β : ℝ → ℝ) :
    IsUpperFenceOn f I β = (ContDiffOn ℝ 1 β I ∧ ∀ x ∈ I, f x (β x) ≤ derivWithin β I x) :=
  rfl

@[simp, grind =]
theorem isUpperFenceOn_iff {f : ℝ → ℝ → ℝ} {I : Set ℝ} {β : ℝ → ℝ} :
    IsUpperFenceOn f I β ↔ ContDiffOn ℝ 1 β I ∧ ∀ x ∈ I, f x (β x) ≤ derivWithin β I x :=
  Iff.rfl

/-- A function `α : ℝ → ℝ` is a **$C^1$ strong lower fence** for $y' = f(x, y)$ on `I` if `α` is
$C^1$ on `I` and $\alpha'(x) < f(x, \alpha(x))$ (with derivative taken within `I`) on `I`. -/
@[expose] def IsStrongLowerFenceOn (f : ℝ → ℝ → ℝ) (I : Set ℝ) (α : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 α I ∧ ∀ x ∈ I, derivWithin α I x < f x (α x)

/-- Defining equality for `ODE.IsStrongLowerFenceOn`. -/
theorem isStrongLowerFenceOn_def (f : ℝ → ℝ → ℝ) (I : Set ℝ) (α : ℝ → ℝ) :
    IsStrongLowerFenceOn f I α =
      (ContDiffOn ℝ 1 α I ∧ ∀ x ∈ I, derivWithin α I x < f x (α x)) :=
  rfl

@[simp, grind =]
theorem isStrongLowerFenceOn_iff {f : ℝ → ℝ → ℝ} {I : Set ℝ} {α : ℝ → ℝ} :
    IsStrongLowerFenceOn f I α ↔
      ContDiffOn ℝ 1 α I ∧ ∀ x ∈ I, derivWithin α I x < f x (α x) :=
  Iff.rfl

/-- Every strong lower fence is a lower fence. -/
theorem IsStrongLowerFenceOn.isLowerFenceOn {f : ℝ → ℝ → ℝ} {I : Set ℝ} {α : ℝ → ℝ}
    (h : IsStrongLowerFenceOn f I α) : IsLowerFenceOn f I α :=
  ⟨h.1, fun x hx ↦ (h.2 x hx).le⟩

/-- Constructor for `ODE.IsStrongLowerFenceOn` from two-sided `HasDerivAt` witnesses on a set of
unique differentiability. -/
theorem IsStrongLowerFenceOn.of_hasDerivAt {f : ℝ → ℝ → ℝ} {I : Set ℝ} {α α' : ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α I) (hI : UniqueDiffOn ℝ I)
    (hderiv : ∀ x ∈ I, HasDerivAt α (α' x) x) (hlt : ∀ x ∈ I, α' x < f x (α x)) :
    IsStrongLowerFenceOn f I α :=
  ⟨hα, fun x hx ↦ by
    rw [(hderiv x hx).hasDerivWithinAt.derivWithin (hI x hx)]
    exact hlt x hx⟩

/-- A function `β : ℝ → ℝ` is a **$C^1$ strong upper fence** for $y' = f(x, y)$ on `I` if `β` is
$C^1$ on `I` and $f(x, \beta(x)) < \beta'(x)$ (with derivative taken within `I`) on `I`. -/
@[expose] def IsStrongUpperFenceOn (f : ℝ → ℝ → ℝ) (I : Set ℝ) (β : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 β I ∧ ∀ x ∈ I, f x (β x) < derivWithin β I x

/-- Defining equality for `ODE.IsStrongUpperFenceOn`. -/
theorem isStrongUpperFenceOn_def (f : ℝ → ℝ → ℝ) (I : Set ℝ) (β : ℝ → ℝ) :
    IsStrongUpperFenceOn f I β =
      (ContDiffOn ℝ 1 β I ∧ ∀ x ∈ I, f x (β x) < derivWithin β I x) :=
  rfl

@[simp, grind =]
theorem isStrongUpperFenceOn_iff {f : ℝ → ℝ → ℝ} {I : Set ℝ} {β : ℝ → ℝ} :
    IsStrongUpperFenceOn f I β ↔
      ContDiffOn ℝ 1 β I ∧ ∀ x ∈ I, f x (β x) < derivWithin β I x :=
  Iff.rfl

/-- Every strong upper fence is an upper fence. -/
theorem IsStrongUpperFenceOn.isUpperFenceOn {f : ℝ → ℝ → ℝ} {I : Set ℝ} {β : ℝ → ℝ}
    (h : IsStrongUpperFenceOn f I β) : IsUpperFenceOn f I β :=
  ⟨h.1, fun x hx ↦ (h.2 x hx).le⟩

/-- Constructor for `ODE.IsStrongUpperFenceOn` from two-sided `HasDerivAt` witnesses on a set of
unique differentiability. -/
theorem IsStrongUpperFenceOn.of_hasDerivAt {f : ℝ → ℝ → ℝ} {I : Set ℝ} {β β' : ℝ → ℝ}
    (hβ : ContDiffOn ℝ 1 β I) (hI : UniqueDiffOn ℝ I)
    (hderiv : ∀ x ∈ I, HasDerivAt β (β' x) x) (hlt : ∀ x ∈ I, f x (β x) < β' x) :
    IsStrongUpperFenceOn f I β :=
  ⟨hβ, fun x hx ↦ by
    rw [(hderiv x hx).hasDerivWithinAt.derivWithin (hI x hx)]
    exact hlt x hx⟩

/-- The closed-slice strip $\{(x, y) \in \mathbb{R}^2 \mid x \in I \text{ and } \beta(x) \le y \le
\alpha(x)\}$ bounded below by `β` and above by `α` over `I`. -/
@[expose] def antifunnelRegion (I : Set ℝ) (β α : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ I ∧ β p.1 ≤ p.2 ∧ p.2 ≤ α p.1}

/-- Defining equality for `ODE.antifunnelRegion`. -/
theorem antifunnelRegion_def (I : Set ℝ) (β α : ℝ → ℝ) :
    antifunnelRegion I β α = {p : ℝ × ℝ | p.1 ∈ I ∧ β p.1 ≤ p.2 ∧ p.2 ≤ α p.1} :=
  rfl

@[simp, grind =]
theorem mem_antifunnelRegion_iff {I : Set ℝ} {β α : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ antifunnelRegion I β α ↔ p.1 ∈ I ∧ β p.1 ≤ p.2 ∧ p.2 ≤ α p.1 :=
  Iff.rfl

/-- A pair `(β, α)` forms an **anti-funnel** for $y' = f(x, y)$ on `I` if `α` is a lower fence,
`β` is an upper fence, and $\beta(x) < \alpha(x)$ for every `x ∈ I` (so forward trajectories exit
outward across both boundaries). -/
@[expose] def IsAntifunnelOn (f : ℝ → ℝ → ℝ) (I : Set ℝ) (β α : ℝ → ℝ) : Prop :=
  IsLowerFenceOn f I α ∧ IsUpperFenceOn f I β ∧ ∀ x ∈ I, β x < α x

/-- Defining equality for `ODE.IsAntifunnelOn`. -/
theorem isAntifunnelOn_def (f : ℝ → ℝ → ℝ) (I : Set ℝ) (β α : ℝ → ℝ) :
    IsAntifunnelOn f I β α =
      (IsLowerFenceOn f I α ∧ IsUpperFenceOn f I β ∧ ∀ x ∈ I, β x < α x) :=
  rfl

@[simp, grind =]
theorem isAntifunnelOn_iff {f : ℝ → ℝ → ℝ} {I : Set ℝ} {β α : ℝ → ℝ} :
    IsAntifunnelOn f I β α ↔
      IsLowerFenceOn f I α ∧ IsUpperFenceOn f I β ∧ ∀ x ∈ I, β x < α x :=
  Iff.rfl

/-- A pair `(β, α)` forms a **narrowing anti-funnel** for $y' = f(x, y)$ on
`ODE.antifunnelInterval a b` ($a < b \le \infty$) if `(β, α)` is an anti-funnel on $[a, b)$ whose
vertical width $|\alpha(x) - \beta(x)|$ tends to $0$ along `ODE.antifunnelFilter b`. -/
@[expose] def IsNarrowingAntifunnel (f : ℝ → ℝ → ℝ) (a : ℝ) (b : WithTop ℝ) (β α : ℝ → ℝ) : Prop :=
  (a : WithTop ℝ) < b ∧ IsAntifunnelOn f (antifunnelInterval a b) β α ∧
    Tendsto (fun x ↦ |α x - β x|) (antifunnelFilter b) (𝓝 0)

/-- Defining equality for `ODE.IsNarrowingAntifunnel`. -/
theorem isNarrowingAntifunnel_def (f : ℝ → ℝ → ℝ) (a : ℝ) (b : WithTop ℝ) (β α : ℝ → ℝ) :
    IsNarrowingAntifunnel f a b β α =
      ((a : WithTop ℝ) < b ∧ IsAntifunnelOn f (antifunnelInterval a b) β α ∧
        Tendsto (fun x ↦ |α x - β x|) (antifunnelFilter b) (𝓝 0)) :=
  rfl

@[simp, grind =]
theorem isNarrowingAntifunnel_iff {f : ℝ → ℝ → ℝ} {a : ℝ} {b : WithTop ℝ} {β α : ℝ → ℝ} :
    IsNarrowingAntifunnel f a b β α ↔
      (a : WithTop ℝ) < b ∧ IsAntifunnelOn f (antifunnelInterval a b) β α ∧
        Tendsto (fun x ↦ |α x - β x|) (antifunnelFilter b) (𝓝 0) :=
  Iff.rfl

/-- A function `y : ℝ → ℝ` solves the scalar ODE $y'(x) = f(x, y(x))$ within `I` if `y` has
derivative `f x (y x)` within `I` at every `x ∈ I`. -/
@[expose] def IsScalarODESolOn (f : ℝ → ℝ → ℝ) (I : Set ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, HasDerivWithinAt y (f x (y x)) I x

/-- Defining equality for `ODE.IsScalarODESolOn`. -/
theorem isScalarODESolOn_def (f : ℝ → ℝ → ℝ) (I : Set ℝ) (y : ℝ → ℝ) :
    IsScalarODESolOn f I y = ∀ x ∈ I, HasDerivWithinAt y (f x (y x)) I x :=
  rfl

@[simp, grind =]
theorem isScalarODESolOn_iff {f : ℝ → ℝ → ℝ} {I : Set ℝ} {y : ℝ → ℝ} :
    IsScalarODESolOn f I y ↔ ∀ x ∈ I, HasDerivWithinAt y (f x (y x)) I x :=
  Iff.rfl

/-- Restriction of `ODE.IsScalarODESolOn` to a subset `J ⊆ I`. -/
theorem IsScalarODESolOn.mono {f : ℝ → ℝ → ℝ} {I J : Set ℝ} {y : ℝ → ℝ}
    (hy : IsScalarODESolOn f I y) (hJI : J ⊆ I) : IsScalarODESolOn f J y :=
  fun x hx ↦ (hy x (hJI hx)).mono hJI

/-- Every scalar ODE solution within `I` is continuous on `I`. -/
theorem IsScalarODESolOn.continuousOn {f : ℝ → ℝ → ℝ} {I : Set ℝ} {y : ℝ → ℝ}
    (hy : IsScalarODESolOn f I y) : ContinuousOn y I :=
  fun x hx ↦ (hy x hx).continuousWithinAt

/-- At every point `x ∈ interior I`, a scalar ODE solution within `I` has two-sided derivative
`f x (y x)`. -/
theorem IsScalarODESolOn.hasDerivAt {f : ℝ → ℝ → ℝ} {I : Set ℝ} {y : ℝ → ℝ}
    (hy : IsScalarODESolOn f I y) {x : ℝ} (hx : x ∈ interior I) :
    HasDerivAt y (f x (y x)) x :=
  (hy x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)

/-! ## Internal Helpers for Clamping, Exhaustion, and Touch Exclusion -/

private lemma Icc_subset_antifunnelInterval {a c : ℝ} {b : WithTop ℝ}
    (hc : c ∈ antifunnelInterval a b) :
    Icc a c ⊆ antifunnelInterval a b := fun _ hx ↦
  ⟨hx.1, (WithTop.coe_le_coe.mpr hx.2).trans_lt hc.2⟩

private lemma exists_gt_mem_antifunnelInterval {a x : ℝ} {b : WithTop ℝ}
    (hx : x ∈ antifunnelInterval a b) :
    ∃ c ∈ antifunnelInterval a b, x < c := by
  cases b with
  | top => exact ⟨x + 1, ⟨by linarith [hx.1], WithTop.coe_lt_top _⟩, by linarith⟩
  | coe b₀ =>
    have hxb : x < b₀ := WithTop.coe_lt_coe.mp hx.2
    refine ⟨(x + b₀) / 2, ⟨by linarith [hx.1], WithTop.coe_lt_coe.mpr (by linarith)⟩, by linarith⟩

private lemma exists_exhaustion_antifunnelInterval {a : ℝ} {b : WithTop ℝ}
    (hab : (a : WithTop ℝ) < b) :
    ∃ c : ℕ → ℝ, Monotone c ∧ (∀ n, a < c n ∧ c n ∈ antifunnelInterval a b) ∧
      ∀ x ∈ antifunnelInterval a b, ∃ n, x < c n := by
  cases b with
  | top =>
    refine ⟨fun n ↦ a + ((n : ℝ) + 1), fun m n hmn ↦ ?_, fun n ↦ ?_, fun x _ ↦ ?_⟩
    · have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      linarith
    · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact ⟨by linarith, ⟨by linarith, WithTop.coe_lt_top _⟩⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (x - a)
      exact ⟨n, by linarith⟩
  | coe b₀ =>
    have hab₀ : a < b₀ := WithTop.coe_lt_coe.mp hab
    refine ⟨fun n ↦ b₀ - (b₀ - a) / ((n : ℝ) + 2), fun m n hmn ↦ ?_, fun n ↦ ?_, fun x hx ↦ ?_⟩
    · have hmpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by
        have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
        linarith
      have hdiv := div_le_div_of_nonneg_left (sub_pos.mpr hab₀).le hmpos hmn'
      linarith
    · have hnpos : (1 : ℝ) < (n : ℝ) + 2 := by
        have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hdiv_lt : (b₀ - a) / ((n : ℝ) + 2) < b₀ - a := div_lt_self (sub_pos.mpr hab₀) hnpos
      have hdiv_pos : 0 < (b₀ - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hab₀) (by linarith)
      exact ⟨by linarith, ⟨by linarith, WithTop.coe_lt_coe.mpr (by linarith)⟩⟩
    · have hxb : 0 < b₀ - x := sub_pos.mpr (WithTop.coe_lt_coe.mp hx.2)
      obtain ⟨n, hn⟩ := exists_nat_gt ((b₀ - a) / (b₀ - x))
      refine ⟨n, ?_⟩
      have hlt : (b₀ - a) / (b₀ - x) < (n : ℝ) + 2 := by linarith
      have hmul : b₀ - a < ((n : ℝ) + 2) * (b₀ - x) := (div_lt_iff₀ hxb).mp hlt
      have hdiv : (b₀ - a) / ((n : ℝ) + 2) < b₀ - x :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by linarith)
      linarith

private def clampAntifunnel (β α : ℝ → ℝ) (x y : ℝ) : ℝ :=
  max (β x) (min (α x) y)

private lemma clampAntifunnel_mem_Icc {β α : ℝ → ℝ} {x : ℝ} (hβα : β x ≤ α x) (y : ℝ) :
    clampAntifunnel β α x y ∈ Icc (β x) (α x) :=
  ⟨le_max_left _ _, max_le hβα (min_le_left _ _)⟩

private lemma clampAntifunnel_eq_of_mem {β α : ℝ → ℝ} {x y : ℝ} (hy : y ∈ Icc (β x) (α x)) :
    clampAntifunnel β α x y = y := by
  simp only [clampAntifunnel, min_eq_right hy.2, max_eq_right hy.1]

private lemma abs_clampAntifunnel_sub_le (β α : ℝ → ℝ) (x y₁ y₂ : ℝ) :
    |clampAntifunnel β α x y₁ - clampAntifunnel β α x y₂| ≤ |y₁ - y₂| := by
  have hmin : |min (α x) y₁ - min (α x) y₂| ≤ |y₁ - y₂| := by
    rcases min_cases (α x) y₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases min_cases (α x) y₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h1, h3, abs_le] <;>
      constructor <;>
      linarith [le_abs_self (y₁ - y₂), neg_abs_le (y₁ - y₂)]
  refine (?_ : |max (β x) (min (α x) y₁) - max (β x) (min (α x) y₂)| ≤
    |min (α x) y₁ - min (α x) y₂|).trans hmin
  set z₁ := min (α x) y₁
  set z₂ := min (α x) y₂
  rcases max_cases (β x) z₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases max_cases (β x) z₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h3, abs_le] <;>
    constructor <;>
    linarith [le_abs_self (z₁ - z₂), neg_abs_le (z₁ - z₂)]

private lemma not_eq_of_nonneg_on_right {I : Set ℝ} {g : ℝ → ℝ} {g' x c : ℝ}
    (hxc : x < c) (hsub : Ioc x c ⊆ I) (hg_deriv : HasDerivWithinAt g g' I x)
    (hg_nonneg : ∀ z ∈ I, 0 ≤ g z) (hgx : g x = 0) (hg'_neg : g' < 0) : False := by
  have hI_mem : I ∈ 𝓝[>] x := mem_of_superset (Ioc_mem_nhdsGT hxc) hsub
  have hg_right : HasDerivWithinAt g g' (Ioi x) x := hg_deriv.mono_of_mem_nhdsWithin hI_mem
  have hslope : Tendsto (slope g x) (𝓝[>] x) (𝓝 g') := by
    simpa using hasDerivWithinAt_iff_tendsto_slope.mp hg_right
  have hge : 0 ≤ g' := ge_of_tendsto hslope <| by
    filter_upwards [Ioc_mem_nhdsGT hxc] with z hz
    rw [slope_def_field, hgx, sub_zero]
    exact div_nonneg (hg_nonneg z (hsub hz)) (sub_pos.mpr hz.1).le
  linarith

/-! ## Anti-funnel Existence, Uniqueness, and Open-Left-Endpoint Gluing -/

/-- **Hubbard–West Anti-funnel Existence Theorem**: if `(β, α)` is a strong anti-funnel on
`ODE.antifunnelInterval a b` ($a < b \le \infty$) for a continuous vector field $f$ that is
spatially Lipschitz on vertical slices over every compact subinterval $[a, c] \subseteq [a, b)$,
then there exists a scalar ODE solution $y$ on $[a, b)$ satisfying $\beta(x) < y(x) < \alpha(x)$
for all $x \in [a, b)$. -/
theorem exists_antifunnel_solution {f : ℝ → ℝ → ℝ} {a : ℝ} {b : WithTop ℝ} {β α : ℝ → ℝ}
    (hab : (a : WithTop ℝ) < b)
    (hα : IsStrongLowerFenceOn f (antifunnelInterval a b) α)
    (hβ : IsStrongUpperFenceOn f (antifunnelInterval a b) β)
    (hβα : ∀ x ∈ antifunnelInterval a b, β x < α x)
    (hf_cont : ContinuousOn (Function.uncurry f)
      (antifunnelRegion (antifunnelInterval a b) β α))
    (hf_lip : ∀ c ∈ antifunnelInterval a b, ∃ L ≥ (0 : ℝ),
      ∀ x ∈ Icc a c, ∀ y₁ ∈ Icc (β x) (α x), ∀ y₂ ∈ Icc (β x) (α x),
        |f x y₁ - f x y₂| ≤ L * |y₁ - y₂|) :
    ∃ y : ℝ → ℝ, IsScalarODESolOn f (antifunnelInterval a b) y ∧
      ∀ x ∈ antifunnelInterval a b, β x < y x ∧ y x < α x := by
  classical
  set I := antifunnelInterval a b
  have hα_diff : DifferentiableOn ℝ α I := hα.1.differentiableOn one_ne_zero
  have hβ_diff : DifferentiableOn ℝ β I := hβ.1.differentiableOn one_ne_zero
  let F : ℝ → ℝ → ℝ := fun x y ↦ f x (clampAntifunnel β α x y)
  have hF_cont : ∀ {c : ℝ}, c ∈ I → ContinuousOn (uncurry F) (Icc a c ×ˢ univ) := fun {c} hc ↦ by
    have hsub := Icc_subset_antifunnelInterval hc
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, clampAntifunnel β α p.1 p.2))
        (Icc a c ×ˢ univ) := by
      refine continuousOn_fst.prodMk ?_
      have hαc : ContinuousOn (fun p : ℝ × ℝ ↦ α p.1) (Icc a c ×ˢ univ) :=
        (hα.1.continuousOn.mono hsub).comp continuousOn_fst fun p hp ↦ hp.1
      have hβc : ContinuousOn (fun p : ℝ × ℝ ↦ β p.1) (Icc a c ×ˢ univ) :=
        (hβ.1.continuousOn.mono hsub).comp continuousOn_fst fun p hp ↦ hp.1
      exact continuous_max.comp_continuousOn (hβc.prodMk
        (continuous_min.comp_continuousOn (hαc.prodMk continuousOn_snd)))
    exact hf_cont.comp hmap fun p hp ↦
      ⟨hsub hp.1, clampAntifunnel_mem_Icc (hβα p.1 (hsub hp.1)).le p.2⟩
  have hF_lip_ex : ∀ c ∈ I, ∃ L ≥ (0 : ℝ), ∀ x ∈ Icc a c, ∀ y₁ y₂ : ℝ,
      ‖F x y₁ - F x y₂‖ ≤ L * ‖y₁ - y₂‖ := fun c hc ↦ by
    obtain ⟨L, hL, hLip⟩ := hf_lip c hc
    have hsub := Icc_subset_antifunnelInterval hc
    refine ⟨L, hL, fun x hx y₁ y₂ ↦ ?_⟩
    simp only [Real.norm_eq_abs, F]
    exact (hLip x hx _ (clampAntifunnel_mem_Icc (hβα x (hsub hx)).le y₁) _
      (clampAntifunnel_mem_Icc (hβα x (hsub hx)).le y₂)).trans
      (mul_le_mul_of_nonneg_left (abs_clampAntifunnel_sub_le β α x y₁ y₂) hL)
  obtain ⟨c, hc_mono, hc_mem, hc_exh⟩ := exists_exhaustion_antifunnelInterval hab
  let m : ℕ → ℝ := fun n ↦ (α (c n) + β (c n)) / 2
  let u : ℕ → ℝ → ℝ := fun n ↦ nonautFlow F a (c n) (c n) (m n)
  have hu_trap : ∀ n : ℕ, ∀ t ∈ Icc a (c n), β t < u n t ∧ u n t < α t := fun n ↦ by
    have hac : a < c n := (hc_mem n).1
    have hcnI : c n ∈ I := (hc_mem n).2
    have hsub : Icc a (c n) ⊆ I := Icc_subset_antifunnelInterval hcnI
    obtain ⟨L, hL, hLip⟩ := hF_lip_ex (c n) hcnI
    have hcn_Icc : c n ∈ Icc a (c n) := ⟨hac.le, le_rfl⟩
    have hu_cont : ContinuousOn (u n) (Icc a (c n)) :=
      continuousOn_nonautFlow hcn_Icc (hF_cont hcnI) hLip (m n)
    have hu_deriv : ∀ t ∈ Ioo a (c n), HasDerivAt (u n) (F t (u n t)) t :=
      fun t ht ↦ hasDerivAt_nonautFlow hcn_Icc (hF_cont hcnI) hLip (m n) ht
    have hα_int : ∀ t ∈ Ioo a (c n), HasDerivAt α (derivWithin α I t) t := fun t ht ↦
      ((hα_diff t (hsub (Ioo_subset_Icc_self ht))).hasDerivWithinAt).hasDerivAt
        (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)
    have hβ_int : ∀ t ∈ Ioo a (c n), HasDerivAt β (derivWithin β I t) t := fun t ht ↦
      ((hβ_diff t (hsub (Ioo_subset_Icc_self ht))).hasDerivWithinAt).hasDerivAt
        (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)
    have hF_abs : ∀ t ∈ Ioo a (c n), ∀ y₁ y₂, |F t y₁ - F t y₂| ≤ L * |y₁ - y₂| := fun t ht y₁ y₂ ↦
      by simpa only [Real.norm_eq_abs] using hLip t (Ioo_subset_Icc_self ht) y₁ y₂
    have hmn_lt : β (c n) < m n ∧ m n < α (c n) := by
      have hlt := hβα (c n) hcnI
      exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have h_upper : ∀ t ∈ Icc a (c n), u n t < α t :=
      ode_comparison_gt_of_backward hL (hα.1.continuousOn.mono hsub) hu_cont hα_int hu_deriv
        hF_abs (fun t ht ↦ by
          have htI := hsub (Ioo_subset_Icc_self ht)
          simpa only [F, clampAntifunnel_eq_of_mem ⟨(hβα t htI).le, le_rfl⟩] using (hα.2 t htI).le)
        (fun _ _ ↦ le_rfl) (by dsimp only [u]; rw [nonautFlow_init F hcn_Icc]; exact hmn_lt.2)
    have h_lower : ∀ t ∈ Icc a (c n), β t < u n t :=
      ode_comparison_gt_of_backward hL hu_cont (hβ.1.continuousOn.mono hsub) hu_deriv hβ_int
        hF_abs (fun _ _ ↦ le_rfl) (fun t ht ↦ by
          have htI := hsub (Ioo_subset_Icc_self ht)
          simpa only [F, clampAntifunnel_eq_of_mem ⟨le_rfl, (hβα t htI).le⟩] using (hβ.2 t htI).le)
        (by dsimp only [u]; rw [nonautFlow_init F hcn_Icc]; exact hmn_lt.1)
    exact fun t ht ↦ ⟨h_lower t ht, h_upper t ht⟩
  have hua_mem : ∀ n : ℕ, u n a ∈ Icc (β a) (α a) := fun n ↦ by
    have h := hu_trap n a ⟨le_rfl, (hc_mem n).1.le⟩
    exact ⟨h.1.le, h.2.le⟩
  obtain ⟨y₀, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hua_mem
  let y : ℝ → ℝ := fun t ↦ nonautFlow F a t a y₀ t
  have hy_eq_flow : ∀ {d : ℝ}, d ∈ I → EqOn y (nonautFlow F a d a y₀) (Icc a d) :=
    fun {d} hd t ht ↦ by
      obtain ⟨L, _, hLip⟩ := hF_lip_ex d hd
      have ha_d : a ∈ Icc a d := ⟨le_rfl, ht.1.trans ht.2⟩
      have ha_t : a ∈ Icc a t := ⟨le_rfl, ht.1⟩
      have ht_t : t ∈ Icc a t := ⟨ht.1, le_rfl⟩
      have hsub : Icc a t ⊆ Icc a d := Icc_subset_Icc_right ht.2
      exact (eq_nonautFlow_of_hasDerivAt ha_t
        ((hF_cont hd).mono ( prod_mono_left hsub ))
        (fun s hs y₁ y₂ ↦ hLip s (hsub hs) y₁ y₂)
        ((continuousOn_nonautFlow ha_d (hF_cont hd) hLip y₀).mono hsub)
        (nonautFlow_init F ha_d y₀)
        (fun s hs ↦ hasDerivAt_nonautFlow ha_d (hF_cont hd) hLip y₀
          ⟨hs.1, hs.2.trans_le ht.2⟩) ht_t).symm
  have hy_derivF : ∀ x ∈ I, HasDerivWithinAt y (F x (y x)) I x := fun x hx ↦ by
    obtain ⟨d, hdI, hxd⟩ := exists_gt_mem_antifunnelInterval hx
    obtain ⟨L, _, hLip⟩ := hF_lip_ex d hdI
    have hx_d : x ∈ Icc a d := ⟨hx.1, hxd.le⟩
    have ha_d : a ∈ Icc a d := ⟨le_rfl, hx.1.trans hxd.le⟩
    have hd_within : HasDerivWithinAt (nonautFlow F a d a y₀)
        (F x (nonautFlow F a d a y₀ x)) (Icc a d) x :=
      hasDerivWithinAt_nonautFlow ha_d (hF_cont hdI) hLip y₀ hx_d
    have hy_x : y x = nonautFlow F a d a y₀ x := hy_eq_flow hdI hx_d
    have hIcc_mem : Icc a d ∈ 𝓝[I] x :=
      mem_of_superset (inter_mem_nhdsWithin I (Iio_mem_nhds hxd)) fun z hz ↦ ⟨hz.1.1, hz.2.le⟩
    rw [hy_x]
    exact (hd_within.congr (hy_eq_flow hdI) hy_x).mono_of_mem_nhdsWithin hIcc_mem
  have hy_nonstrict : ∀ x ∈ I, β x ≤ y x ∧ y x ≤ α x := fun x hx ↦ by
    obtain ⟨N, hxN⟩ := hc_exh x hx
    have hcN_I : c N ∈ I := (hc_mem N).2
    have hx_IccN : x ∈ Icc a (c N) := ⟨hx.1, hxN.le⟩
    have ha_IccN : a ∈ Icc a (c N) := ⟨le_rfl, (hc_mem N).1.le⟩
    obtain ⟨L, _, hLipN⟩ := hF_lip_ex (c N) hcN_I
    have hu_eq_on_N : ∀ k ≥ N, u (φ k) x = nonautFlow F a (c N) a (u (φ k) a) x := fun k hk ↦ by
      have hNφ : N ≤ φ k := hk.trans (hφ_mono.id_le k)
      have hc_le : c N ≤ c (φ k) := hc_mono hNφ
      have hcφ_I : c (φ k) ∈ I := (hc_mem (φ k)).2
      obtain ⟨Lφ, _, hLipφ⟩ := hF_lip_ex (c (φ k)) hcφ_I
      have hcn_mem : c (φ k) ∈ Icc a (c (φ k)) := ⟨(hc_mem (φ k)).1.le, le_rfl⟩
      have ha_mem : a ∈ Icc a (c (φ k)) := ⟨le_rfl, (hc_mem (φ k)).1.le⟩
      have hx_mem : x ∈ Icc a (c (φ k)) := ⟨hx.1, hxN.le.trans hc_le⟩
      have hcomp := (nonautFlow_comp hcn_mem ha_mem hx_mem (hF_cont hcφ_I) hLipφ (m (φ k))).symm
      have hsub : Icc a (c N) ⊆ Icc a (c (φ k)) := Icc_subset_Icc_right hc_le
      have hrestr := eq_nonautFlow_of_hasDerivAt ha_IccN
        ((hF_cont hcφ_I).mono (prod_mono_left hsub))
        (fun s hs y₁ y₂ ↦ hLipφ s (hsub hs) y₁ y₂)
        ((continuousOn_nonautFlow ha_mem (hF_cont hcφ_I) hLipφ (u (φ k) a)).mono hsub)
        (nonautFlow_init F ha_mem (u (φ k) a))
        (fun s hs ↦ hasDerivAt_nonautFlow ha_mem (hF_cont hcφ_I) hLipφ (u (φ k) a)
          ⟨hs.1, hs.2.trans_le hc_le⟩) hx_IccN
      exact hcomp.trans hrestr
    have hy_lim : Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (y x)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hdist_zero : Tendsto (fun k ↦ dist (u (φ k) a) y₀ * Real.exp (L * |x - a|))
          atTop (𝓝 0) := by
        simpa only [zero_mul, Function.comp_apply] using
          (tendsto_iff_dist_tendsto_zero.mp hφ_lim).mul_const (Real.exp (L * |x - a|))
      filter_upwards [eventually_ge_atTop N, hdist_zero.eventually (gt_mem_nhds hε)] with k hk hlt
      rw [hu_eq_on_N k hk, hy_eq_flow hcN_I hx_IccN]
      exact (dist_nonautFlow_self_le ha_IccN hx_IccN (hF_cont hcN_I) hLipN
        (u (φ k) a) y₀).trans_lt hlt
    have hev : ∀ᶠ k in atTop, β x < u (φ k) x ∧ u (φ k) x < α x := by
      filter_upwards [eventually_ge_atTop N] with k hk
      exact hu_trap (φ k) x ⟨hx.1, hxN.le.trans (hc_mono (hk.trans (hφ_mono.id_le k)))⟩
    exact ⟨ge_of_tendsto hy_lim (hev.mono fun _ h ↦ h.1.le),
      le_of_tendsto hy_lim (hev.mono fun _ h ↦ h.2.le)⟩
  have hy_sol : IsScalarODESolOn f I y := fun x hx ↦ by
    simpa only [F, clampAntifunnel_eq_of_mem (hy_nonstrict x hx)] using hy_derivF x hx
  refine ⟨y, hy_sol, fun x hx ↦ ?_⟩
  obtain ⟨d, hdI, hxd⟩ := exists_gt_mem_antifunnelInterval hx
  have hsub_oc : Ioc x d ⊆ I := fun z hz ↦
    ⟨hx.1.trans hz.1.le, (WithTop.coe_le_coe.mpr hz.2).trans_lt hdI.2⟩
  obtain ⟨hβy, hyα⟩ := hy_nonstrict x hx
  refine ⟨lt_of_le_of_ne hβy fun heq ↦ ?_, lt_of_le_of_ne hyα fun heq ↦ ?_⟩
  · exact not_eq_of_nonneg_on_right hxd hsub_oc
      ((hy_sol x hx).sub (hβ_diff x hx).hasDerivWithinAt)
      (fun z hz ↦ sub_nonneg.mpr (hy_nonstrict z hz).1)
      (by change y x - β x = 0; linarith) (by rw [← heq]; linarith [hβ.2 x hx])
  · exact not_eq_of_nonneg_on_right hxd hsub_oc
      ((hα_diff x hx).hasDerivWithinAt.sub (hy_sol x hx))
      (fun z hz ↦ sub_nonneg.mpr (hy_nonstrict z hz).2)
      (by change α x - y x = 0; linarith) (by rw [heq]; linarith [hα.2 x hx])

private lemma isCompact_antifunnelRegion_Icc {a c : ℝ} {β α : ℝ → ℝ}
    (hβ : ContinuousOn β (Icc a c)) (hα : ContinuousOn α (Icc a c)) :
    IsCompact (antifunnelRegion (Icc a c) β α) := by
  rcases lt_or_ge c a with hca | hac
  · convert isCompact_empty
    ext p
    simp only [mem_antifunnelRegion_iff, mem_Icc, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hap, hpc⟩, _, _⟩
    linarith
  · obtain ⟨Bβ, hBβ⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ
    obtain ⟨Bα, hBα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
    let B : ℝ := max (|Bβ|) (|Bα|)
    have hbox : IsCompact (Icc a c ×ˢ Icc (-B) B) := isCompact_Icc.prod isCompact_Icc
    let βext : ℝ → ℝ := fun x ↦ β (projIcc a c hac x)
    let αext : ℝ → ℝ := fun x ↦ α (projIcc a c hac x)
    have hβ_ext : Continuous βext :=
      hβ.comp_continuous (continuous_subtypeVal.comp (continuous_projIcc (h := hac)))
        fun x ↦ (projIcc a c hac x).property
    have hα_ext : Continuous αext :=
      hα.comp_continuous (continuous_subtypeVal.comp (continuous_projIcc (h := hac)))
        fun x ↦ (projIcc a c hac x).property
    have hcl₁ : IsClosed {p : ℝ × ℝ | βext p.1 ≤ p.2} :=
      isClosed_le (hβ_ext.comp continuous_fst) continuous_snd
    have hcl₂ : IsClosed {p : ℝ × ℝ | p.2 ≤ αext p.1} :=
      isClosed_le continuous_snd (hα_ext.comp continuous_fst)
    have heq : antifunnelRegion (Icc a c) β α =
        (Icc a c ×ˢ Icc (-B) B) ∩ {p | βext p.1 ≤ p.2} ∩ {p | p.2 ≤ αext p.1} := by
      ext ⟨x, y⟩
      simp only [mem_antifunnelRegion_iff, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq]
      constructor
      · rintro ⟨hx, hβy, hyα⟩
        have hb1 : -B ≤ β x := by
          have h1 : |β x| ≤ Bβ := by simpa [Real.norm_eq_abs] using hBβ x hx
          have h2 : Bβ ≤ B := (le_abs_self Bβ).trans (le_max_left _ _)
          linarith [neg_abs_le (β x)]
        have hb2 : α x ≤ B := by
          have h1 : |α x| ≤ Bα := by simpa [Real.norm_eq_abs] using hBα x hx
          have h2 : Bα ≤ B := (le_abs_self Bα).trans (le_max_right _ _)
          linarith [le_abs_self (α x)]
        refine ⟨⟨⟨hx, hb1.trans hβy, hyα.trans hb2⟩, ?_⟩, ?_⟩ <;>
          simpa [βext, αext, projIcc_of_mem hac hx]
      · rintro ⟨⟨⟨hx, _⟩, h1⟩, h2⟩
        refine ⟨hx, ?_, ?_⟩
        · simpa [βext, projIcc_of_mem hac hx] using h1
        · simpa [αext, projIcc_of_mem hac hx] using h2
    rw [heq]
    exact (hbox.inter_right hcl₁).inter_right hcl₂

/-- **$C^1$ Anti-funnel Existence Theorem**: specialization of `ODE.exists_antifunnel_solution`
when $(x, y) \mapsto f(x, y)$ is $C^1$ on an open neighborhood `U` of the anti-funnel region. -/
theorem exists_antifunnel_solution_of_contDiffOn {f : ℝ → ℝ → ℝ} {a : ℝ} {b : WithTop ℝ}
    {β α : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hab : (a : WithTop ℝ) < b)
    (hα : IsStrongLowerFenceOn f (antifunnelInterval a b) α)
    (hβ : IsStrongUpperFenceOn f (antifunnelInterval a b) β)
    (hβα : ∀ x ∈ antifunnelInterval a b, β x < α x)
    (hU_open : IsOpen U)
    (hU_sub : antifunnelRegion (antifunnelInterval a b) β α ⊆ U)
    (hf_smooth : ContDiffOn ℝ 1 (Function.uncurry f) U) :
    ∃ y : ℝ → ℝ, IsScalarODESolOn f (antifunnelInterval a b) y ∧
      ∀ x ∈ antifunnelInterval a b, β x < y x ∧ y x < α x := by
  refine exists_antifunnel_solution hab hα hβ hβα (hf_smooth.continuousOn.mono hU_sub)
    fun c hc ↦ ?_
  have hsub := Icc_subset_antifunnelInterval hc
  let K := antifunnelRegion (Icc a c) β α
  have hK_sub_U : K ⊆ U := fun p hp ↦ hU_sub ⟨hsub hp.1, hp.2⟩
  have hK_comp : IsCompact K :=
    isCompact_antifunnelRegion_Icc (hβ.1.continuousOn.mono hsub) (hα.1.continuousOn.mono hsub)
  have hdf_cont : ContinuousOn (fderiv ℝ (uncurry f)) K :=
    (hf_smooth.continuousOn_fderiv_of_isOpen hU_open le_rfl).mono hK_sub_U
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hdf_cont
  refine ⟨max M 0, le_max_right _ _, fun x hx y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hdiff_slice : ∀ y ∈ Icc (β x) (α x),
      HasDerivWithinAt (f x) (fderiv ℝ (uncurry f) (x, y) (0, 1)) (Icc (β x) (α x)) y :=
    fun y hy ↦ by
      have hxyU : (x, y) ∈ U := hK_sub_U ⟨hx, hy⟩
      have hfd : HasFDerivAt (uncurry f) (fderiv ℝ (uncurry f) (x, y)) (x, y) :=
        ((hf_smooth.differentiableOn one_ne_zero).differentiableAt
          (hU_open.mem_nhds hxyU)).hasFDerivAt
      have hemb : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      exact (hfd.comp_hasDerivAt y hemb).hasDerivWithinAt
  have hnorm_le : ∀ y ∈ Icc (β x) (α x),
      ‖fderiv ℝ (uncurry f) (x, y) (0, 1)‖ ≤ max M 0 := fun y hy ↦ by
    have hop : ‖fderiv ℝ (uncurry f) (x, y)‖ ≤ max M 0 :=
      (hM (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)
    calc ‖fderiv ℝ (uncurry f) (x, y) (0, 1)‖
      _ ≤ ‖fderiv ℝ (uncurry f) (x, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (uncurry f) (x, y)‖ := by simp [Prod.norm_def]
      _ ≤ max M 0 := hop
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (β x) (α x)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff_slice hnorm_le hy₂ hy₁

/-- **Narrowing Anti-funnel Uniqueness Theorem** (monotone-slice form): if the vertical width
$|\alpha(x) - \beta(x)|$ tends to $0$ along `ODE.antifunnelFilter b` and $y \mapsto f(x, y)$ is
monotone nondecreasing on $[\beta(x), \alpha(x)]$ for every $x \in [a, b)$, then any two scalar ODE
solutions trapped in `ODE.antifunnelRegion (antifunnelInterval a b) β α` coincide on $[a, b)$. -/
theorem eqOn_of_narrowing_antifunnel {f : ℝ → ℝ → ℝ} {a : ℝ} {b : WithTop ℝ}
    {β α y₁ y₂ : ℝ → ℝ}
    (hab : (a : WithTop ℝ) < b)
    (hnarrow : Tendsto (fun x ↦ |α x - β x|) (antifunnelFilter b) (𝓝 0))
    (hmono : ∀ x ∈ antifunnelInterval a b, MonotoneOn (f x) (Icc (β x) (α x)))
    (hy₁ : IsScalarODESolOn f (antifunnelInterval a b) y₁)
    (hy₂ : IsScalarODESolOn f (antifunnelInterval a b) y₂)
    (hmem₁ : ∀ x ∈ antifunnelInterval a b,
      (x, y₁ x) ∈ antifunnelRegion (antifunnelInterval a b) β α)
    (hmem₂ : ∀ x ∈ antifunnelInterval a b,
      (x, y₂ x) ∈ antifunnelRegion (antifunnelInterval a b) β α) :
    EqOn y₁ y₂ (antifunnelInterval a b) := by
  set I := antifunnelInterval a b
  let φ : ℝ → ℝ := fun x ↦ (y₁ x - y₂ x) ^ 2
  have hφ_cont : ContinuousOn φ I := (hy₁.continuousOn.sub hy₂.continuousOn).pow 2
  have hφ_deriv : ∀ x ∈ interior I,
      HasDerivAt φ (2 * (y₁ x - y₂ x) * (f x (y₁ x) - f x (y₂ x))) x := fun x hx ↦ by
    have hd := ((hy₁.hasDerivAt hx).sub (hy₂.hasDerivAt hx)).pow 2
    simp only [Nat.cast_ofNat, Pi.sub_apply] at hd
    exact hd.congr_deriv (by ring)
  have hφ_mono : MonotoneOn φ I := by
    refine monotoneOn_of_deriv_nonneg (convex_antifunnelInterval a b) hφ_cont
      (fun x hx ↦ (hφ_deriv x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hφ_deriv x hx).deriv]
    have hxI : x ∈ I := interior_subset hx
    have h₁ : y₁ x ∈ Icc (β x) (α x) := (hmem₁ x hxI).2
    have h₂ : y₂ x ∈ Icc (β x) (α x) := (hmem₂ x hxI).2
    rcases le_total (y₁ x) (y₂ x) with hle | hge
    · have hf_le : f x (y₁ x) ≤ f x (y₂ x) := hmono x hxI h₁ h₂ hle
      nlinarith
    · have hf_ge : f x (y₂ x) ≤ f x (y₁ x) := hmono x hxI h₂ h₁ hge
      nlinarith
  have : (antifunnelFilter b).NeBot := neBot_antifunnelFilter b
  have hsq_zero : Tendsto (fun x ↦ |α x - β x| ^ 2) (antifunnelFilter b) (𝓝 0) := by
    simpa using hnarrow.pow 2
  intro x₀ hx₀
  have hle_zero : φ x₀ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hsq_zero <| by
    filter_upwards [antifunnelInterval_mem_antifunnelFilter hab,
      antifunnelInterval_mem_antifunnelFilter hx₀.2] with x hxI hx₀x
    have hmon : φ x₀ ≤ φ x := hφ_mono hx₀ hxI hx₀x.1
    have h₁ := (hmem₁ x hxI).2
    have h₂ := (hmem₂ x hxI).2
    have habs : |y₁ x - y₂ x| ≤ |α x - β x| := by
      rw [abs_le]
      exact ⟨by linarith [le_abs_self (α x - β x), h₁.1, h₂.2],
        by linarith [le_abs_self (α x - β x), h₁.2, h₂.1]⟩
    calc φ x₀ ≤ (y₁ x - y₂ x) ^ 2 := hmon
      _ = |y₁ x - y₂ x| ^ 2 := (sq_abs _).symm
      _ ≤ |α x - β x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsq_eq : (y₁ x₀ - y₂ x₀) ^ 2 = 0 := le_antisymm hle_zero (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)

/-- **Narrowing Anti-funnel Uniqueness Theorem** ($\partial_y f \ge 0$ form): uniqueness on
`ODE.antifunnelInterval a b` when $y \mapsto f(x, y)$ is continuous on $[\beta(x), \alpha(x)]$,
differentiable on $(\beta(x), \alpha(x))$, and satisfies $\partial_y f(x, y) \ge 0$ on
$(\beta(x), \alpha(x))$. -/
theorem eqOn_of_narrowing_antifunnel_of_deriv_nonneg {f : ℝ → ℝ → ℝ} {a : ℝ} {b : WithTop ℝ}
    {β α y₁ y₂ : ℝ → ℝ}
    (hab : (a : WithTop ℝ) < b)
    (hnarrow : Tendsto (fun x ↦ |α x - β x|) (antifunnelFilter b) (𝓝 0))
    (hf_reg : ∀ x ∈ antifunnelInterval a b,
      ContinuousOn (f x) (Icc (β x) (α x)) ∧ DifferentiableOn ℝ (f x) (Ioo (β x) (α x)))
    (hf_deriv : ∀ x ∈ antifunnelInterval a b, ∀ y ∈ Ioo (β x) (α x), 0 ≤ deriv (f x) y)
    (hy₁ : IsScalarODESolOn f (antifunnelInterval a b) y₁)
    (hy₂ : IsScalarODESolOn f (antifunnelInterval a b) y₂)
    (hmem₁ : ∀ x ∈ antifunnelInterval a b,
      (x, y₁ x) ∈ antifunnelRegion (antifunnelInterval a b) β α)
    (hmem₂ : ∀ x ∈ antifunnelInterval a b,
      (x, y₂ x) ∈ antifunnelRegion (antifunnelInterval a b) β α) :
    EqOn y₁ y₂ (antifunnelInterval a b) := by
  refine eqOn_of_narrowing_antifunnel hab hnarrow (fun x hx ↦ ?_) hy₁ hy₂ hmem₁ hmem₂
  refine monotoneOn_of_deriv_nonneg (convex_Icc (β x) (α x)) (hf_reg x hx).1 ?_ ?_
  · rw [interior_Icc]
    exact (hf_reg x hx).2
  · rw [interior_Icc]
    exact hf_deriv x hx

/-- **Hubbard–West Narrowing Anti-funnel Existence and Uniqueness Theorem**: in a strong narrowing
anti-funnel on $[a, b)$ ($a < b \le \infty$) for a $C^1$ vector field satisfying
$\partial_y f(x, y) \ge 0$, there exists a unique scalar ODE solution trapped in the anti-funnel,
and it lies strictly between $\beta$ and $\alpha$ on $[a, b)$. -/
theorem existsUnique_narrowing_antifunnel_solution {f : ℝ → ℝ → ℝ} {a : ℝ} {b : WithTop ℝ}
    {β α : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hab : (a : WithTop ℝ) < b)
    (hα : IsStrongLowerFenceOn f (antifunnelInterval a b) α)
    (hβ : IsStrongUpperFenceOn f (antifunnelInterval a b) β)
    (hβα : ∀ x ∈ antifunnelInterval a b, β x < α x)
    (hnarrow : Tendsto (fun x ↦ |α x - β x|) (antifunnelFilter b) (𝓝 0))
    (hU_open : IsOpen U)
    (hU_sub : antifunnelRegion (antifunnelInterval a b) β α ⊆ U)
    (hf_smooth : ContDiffOn ℝ 1 (Function.uncurry f) U)
    (hf_deriv : ∀ x ∈ antifunnelInterval a b, ∀ y ∈ Ioo (β x) (α x), 0 ≤ deriv (f x) y) :
    ∃ y : ℝ → ℝ, IsScalarODESolOn f (antifunnelInterval a b) y ∧
      (∀ x ∈ antifunnelInterval a b, β x < y x ∧ y x < α x) ∧
      ∀ z : ℝ → ℝ, IsScalarODESolOn f (antifunnelInterval a b) z →
        (∀ x ∈ antifunnelInterval a b, β x ≤ z x ∧ z x ≤ α x) →
        EqOn z y (antifunnelInterval a b) := by
  obtain ⟨y, hy_sol, hy_strict⟩ :=
    exists_antifunnel_solution_of_contDiffOn hab hα hβ hβα hU_open hU_sub hf_smooth
  refine ⟨y, hy_sol, hy_strict, fun z hz_sol hz_mem ↦ ?_⟩
  refine eqOn_of_narrowing_antifunnel_of_deriv_nonneg hab hnarrow (fun x hx ↦ ?_) hf_deriv hz_sol
    hy_sol (fun x hx ↦ ⟨hx, hz_mem x hx⟩)
    (fun x hx ↦ ⟨hx, (hy_strict x hx).1.le, (hy_strict x hx).2.le⟩)
  have hslice_sub : (fun y ↦ (x, y)) ⁻¹' U ⊇ Icc (β x) (α x) :=
    fun s hs ↦ hU_sub ⟨hx, hs⟩
  have hslice_c1 : ContDiffOn ℝ 1 (f x) (Icc (β x) (α x)) :=
    (hf_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun s hs ↦ hslice_sub hs)
  exact ⟨hslice_c1.continuousOn, (hslice_c1.differentiableOn one_ne_zero).mono Ioo_subset_Icc_self⟩

/-- **Open-Left-Endpoint Narrowing Anti-funnel Theorem on $(a, \infty)$**: when the strong fences
$\beta < \alpha$ are defined only on $(a, \infty)$ (possibly blowing up as $x \to a^+$), exhausting
$(a, \infty) = \bigcup_{c > a} [c, \infty)$ and gluing by uniqueness yields a globally defined
unique solution in the anti-funnel over $(a, \infty)$. -/
theorem existsUnique_Ioi_antifunnel_solution {f : ℝ → ℝ → ℝ} {a : ℝ} {β α : ℝ → ℝ}
    {U : Set (ℝ × ℝ)}
    (hα_smooth : ContDiffOn ℝ 1 α (Ioi a))
    (hβ_smooth : ContDiffOn ℝ 1 β (Ioi a))
    (hα_fence : ∀ x ∈ Ioi a, deriv α x < f x (α x))
    (hβ_fence : ∀ x ∈ Ioi a, f x (β x) < deriv β x)
    (hβα : ∀ x ∈ Ioi a, β x < α x)
    (hnarrow : Tendsto (fun x ↦ |α x - β x|) atTop (𝓝 0))
    (hU_open : IsOpen U)
    (hU_sub : antifunnelRegion (Ioi a) β α ⊆ U)
    (hf_smooth : ContDiffOn ℝ 1 (Function.uncurry f) U)
    (hf_deriv : ∀ x ∈ Ioi a, ∀ y ∈ Icc (β x) (α x), 0 ≤ deriv (f x) y) :
    ∃ y : ℝ → ℝ, (∀ x ∈ Ioi a, HasDerivAt y (f x (y x)) x) ∧
      (∀ x ∈ Ioi a, β x < y x ∧ y x < α x) ∧
      ∀ z : ℝ → ℝ, (∀ x ∈ Ioi a, HasDerivAt z (f x (z x)) x) →
        (∀ x ∈ Ioi a, β x ≤ z x ∧ z x ≤ α x) → EqOn z y (Ioi a) := by
  classical
  have hex_ray : ∀ c : Ioi a, ∃ yc : ℝ → ℝ, IsScalarODESolOn f (Ici c.val) yc ∧
      (∀ x ∈ Ici c.val, β x < yc x ∧ yc x < α x) ∧
      ∀ z : ℝ → ℝ, IsScalarODESolOn f (Ici c.val) z →
        (∀ x ∈ Ici c.val, β x ≤ z x ∧ z x ≤ α x) → EqOn z yc (Ici c.val) := fun c ↦ by
    have hsub : Ici c.val ⊆ Ioi a := fun x hx ↦ c.property.trans_le hx
    have hα_ray : IsStrongLowerFenceOn f (antifunnelInterval c.val ⊤) α := by
      rw [antifunnelInterval_top]
      refine IsStrongLowerFenceOn.of_hasDerivAt (hα_smooth.mono hsub) (uniqueDiffOn_Ici c.val)
        (fun x hx ↦ ((hα_smooth.differentiableOn one_ne_zero).differentiableAt
          (Ioi_mem_nhds (hsub hx))).hasDerivAt)
        (fun x hx ↦ hα_fence x (hsub hx))
    have hβ_ray : IsStrongUpperFenceOn f (antifunnelInterval c.val ⊤) β := by
      rw [antifunnelInterval_top]
      refine IsStrongUpperFenceOn.of_hasDerivAt (hβ_smooth.mono hsub) (uniqueDiffOn_Ici c.val)
        (fun x hx ↦ ((hβ_smooth.differentiableOn one_ne_zero).differentiableAt
          (Ioi_mem_nhds (hsub hx))).hasDerivAt)
        (fun x hx ↦ hβ_fence x (hsub hx))
    simpa only [antifunnelInterval_top] using
      existsUnique_narrowing_antifunnel_solution (WithTop.coe_lt_top c.val) hα_ray hβ_ray
        (fun x hx ↦ hβα x (hsub (by simpa using hx)))
        (by simpa using hnarrow) hU_open
        (fun p hp ↦ hU_sub ⟨hsub (by simpa using hp.1), hp.2⟩) hf_smooth
        (fun x hx y hy ↦ hf_deriv x (hsub (by simpa using hx)) y (Ioo_subset_Icc_self hy))
  choose yc hyc_sol hyc_strict hyc_uniq using hex_ray
  have hagree : ∀ (c₁ c₂ : Ioi a) {x : ℝ}, c₁.val ≤ x → c₂.val ≤ x → yc c₁ x = yc c₂ x :=
    fun c₁ c₂ {x} hx₁ hx₂ ↦ by
      let cm : Ioi a := ⟨max c₁.val c₂.val, lt_max_of_lt_left c₁.property⟩
      have hsub₁ : Ici cm.val ⊆ Ici c₁.val := Ici_subset_Ici.mpr (le_max_left _ _)
      have hsub₂ : Ici cm.val ⊆ Ici c₂.val := Ici_subset_Ici.mpr (le_max_right _ _)
      have heq₁ := hyc_uniq cm (yc c₁) ((hyc_sol c₁).mono hsub₁)
        (fun s hs ↦ ⟨(hyc_strict c₁ s (hsub₁ hs)).1.le, (hyc_strict c₁ s (hsub₁ hs)).2.le⟩)
      have heq₂ := hyc_uniq cm (yc c₂) ((hyc_sol c₂).mono hsub₂)
        (fun s hs ↦ ⟨(hyc_strict c₂ s (hsub₂ hs)).1.le, (hyc_strict c₂ s (hsub₂ hs)).2.le⟩)
      have hxm : x ∈ Ici cm.val := max_le hx₁ hx₂
      exact (heq₁ hxm).trans (heq₂ hxm).symm
  let y : ℝ → ℝ := fun x ↦ if hx : a < x then yc ⟨(a + x) / 2, mem_Ioi.mpr (by linarith)⟩ x else 0
  have hy_eq : ∀ (c : Ioi a), EqOn y (yc c) (Ici c.val) := fun c x hx ↦ by
    have hax : a < x := c.property.trans_le hx
    dsimp only [y]
    split_ifs
    exact hagree ⟨(a + x) / 2, mem_Ioi.mpr (by linarith)⟩ c (by linarith) hx
  refine ⟨y, fun x hx ↦ ?_, fun x hx ↦ ?_, fun z hz_deriv hz_mem x hx ↦ ?_⟩
  · have hax : a < x := mem_Ioi.mp hx
    let c : Ioi a := ⟨(a + x) / 2, mem_Ioi.mpr (by linarith)⟩
    have hcx : c.val < x := by dsimp [c]; linarith
    have hx_int : x ∈ interior (Ici c.val) := by rwa [interior_Ici]
    have hd : HasDerivAt (yc c) (f x (yc c x)) x := (hyc_sol c).hasDerivAt hx_int
    have hev : y =ᶠ[𝓝 x] yc c :=
      Filter.eventuallyEq_of_mem (Ici_mem_nhds hcx) (hy_eq c)
    rw [hy_eq c hcx.le]
    exact hd.congr_of_eventuallyEq hev
  · have hax : a < x := mem_Ioi.mp hx
    let c : Ioi a := ⟨(a + x) / 2, mem_Ioi.mpr (by linarith)⟩
    have hcx : x ∈ Ici c.val := mem_Ici.mpr (by dsimp [c]; linarith)
    rw [hy_eq c hcx]
    exact hyc_strict c x hcx
  · have hax : a < x := mem_Ioi.mp hx
    let c : Ioi a := ⟨(a + x) / 2, mem_Ioi.mpr (by linarith)⟩
    have hcx : x ∈ Ici c.val := mem_Ici.mpr (by dsimp [c]; linarith)
    have hz_sol : IsScalarODESolOn f (Ici c.val) z :=
      fun s hs ↦ (hz_deriv s (c.property.trans_le hs)).hasDerivWithinAt
    have hz_eq := hyc_uniq c z hz_sol (fun s hs ↦ hz_mem s (c.property.trans_le hs)) hcx
    exact hz_eq.trans (hy_eq c hcx).symm

/-! ## Concrete Positive and Sharpness Witnesses -/

/-- **Positive Witness for Narrowing Anti-funnels**: for $f(x, y) = y - x$ on $[0, \infty)$, the
curves $\alpha(x) = x + 1 + (x + 1)^{-1}$ and $\beta(x) = x + 1 - (x + 1)^{-1}$ form a narrowing
anti-funnel with strong fences, and $y(x) = x + 1$ is the unique solution of $y' = y - x$ in
`ODE.antifunnelRegion (Ici 0) β α`. -/
theorem existsUnique_antifunnel_affine_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ y - x
    let α : ℝ → ℝ := fun x ↦ x + 1 + (x + 1)⁻¹
    let β : ℝ → ℝ := fun x ↦ x + 1 - (x + 1)⁻¹
    IsNarrowingAntifunnel f 0 ⊤ β α ∧
      IsStrongLowerFenceOn f (antifunnelInterval 0 ⊤) α ∧
      IsStrongUpperFenceOn f (antifunnelInterval 0 ⊤) β ∧
      IsScalarODESolOn f (antifunnelInterval 0 ⊤) (fun x ↦ x + 1) ∧
      (∀ x ∈ antifunnelInterval 0 ⊤, β x < x + 1 ∧ x + 1 < α x) ∧
      ∀ z : ℝ → ℝ, IsScalarODESolOn f (antifunnelInterval 0 ⊤) z →
        (∀ x ∈ antifunnelInterval 0 ⊤, β x ≤ z x ∧ z x ≤ α x) →
        EqOn z (fun x ↦ x + 1) (antifunnelInterval 0 ⊤) := by
  intro f α β
  have hpos : ∀ x ∈ Ici (0 : ℝ), 0 < x + 1 := fun x hx ↦ by linarith [mem_Ici.mp hx]
  have hinv_smooth : ContDiffOn ℝ 1 (fun x : ℝ ↦ (x + 1)⁻¹) (Ici 0) :=
    (contDiff_id.add contDiff_const).contDiffOn.inv fun x hx ↦ (hpos x hx).ne'
  have hα_smooth : ContDiffOn ℝ 1 α (Ici 0) :=
    ((contDiff_id.add contDiff_const).contDiffOn).add hinv_smooth
  have hβ_smooth : ContDiffOn ℝ 1 β (Ici 0) :=
    ((contDiff_id.add contDiff_const).contDiffOn).sub hinv_smooth
  have hinv_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ (s + 1)⁻¹) (-(((x + 1) ^ 2)⁻¹)) x :=
    fun x hx ↦
      (((hasDerivAt_id x).add_const (1 : ℝ)).inv (hpos x hx).ne').congr_deriv
        (by simp only [id_eq]; ring)
  have hα_strong : IsStrongLowerFenceOn f (antifunnelInterval 0 ⊤) α := by
    rw [antifunnelInterval_top]
    refine IsStrongLowerFenceOn.of_hasDerivAt hα_smooth (uniqueDiffOn_Ici 0)
      (fun x hx ↦ (((hasDerivAt_id x).add_const (1 : ℝ)).add (hinv_deriv x hx))) fun x hx ↦ ?_
    have hp := hpos x hx
    have h1 : 0 < (x + 1)⁻¹ := inv_pos.mpr hp
    have h2 : 0 < ((x + 1) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hp)
    dsimp only [f, α]
    linarith
  have hβ_strong : IsStrongUpperFenceOn f (antifunnelInterval 0 ⊤) β := by
    rw [antifunnelInterval_top]
    refine IsStrongUpperFenceOn.of_hasDerivAt hβ_smooth (uniqueDiffOn_Ici 0)
      (fun x hx ↦ (((hasDerivAt_id x).add_const (1 : ℝ)).sub (hinv_deriv x hx))) fun x hx ↦ ?_
    have hp := hpos x hx
    have h1 : 0 < (x + 1)⁻¹ := inv_pos.mpr hp
    have h2 : 0 < ((x + 1) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hp)
    dsimp only [f, β]
    linarith
  have hβα_strict : ∀ x ∈ antifunnelInterval 0 ⊤, β x < x + 1 ∧ x + 1 < α x := fun x hx ↦ by
    rw [antifunnelInterval_top] at hx
    have h1 : 0 < (x + 1)⁻¹ := inv_pos.mpr (hpos x hx)
    exact ⟨by dsimp [β]; linarith, by dsimp [α]; linarith⟩
  have hnarrow : Tendsto (fun x ↦ |α x - β x|) (antifunnelFilter ⊤) (𝓝 0) := by
    rw [antifunnelFilter_top]
    have hlim : Tendsto (fun x : ℝ ↦ 2 * (x + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right (atTop : Filter ℝ) (1 : ℝ) tendsto_id)).const_mul (2 : ℝ)
    refine hlim.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    have h1 : 0 < (x + 1)⁻¹ := inv_pos.mpr (hpos x hx)
    have hsub : α x - β x = 2 * (x + 1)⁻¹ := by dsimp [α, β]; ring
    rw [hsub, abs_of_pos (by linarith)]
  have hy_sol : IsScalarODESolOn f (antifunnelInterval 0 ⊤) (fun x ↦ x + 1) := fun x _ ↦ by
    simpa [f] using ((hasDerivAt_id x).add_const (1 : ℝ)).hasDerivWithinAt
  refine ⟨⟨WithTop.coe_lt_top 0, ⟨hα_strong.isLowerFenceOn, hβ_strong.isUpperFenceOn,
    fun x hx ↦ (hβα_strict x hx).1.trans (hβα_strict x hx).2⟩, hnarrow⟩,
    hα_strong, hβ_strong, hy_sol, hβα_strict, fun z hz_sol hz_mem ↦ ?_⟩
  exact eqOn_of_narrowing_antifunnel (WithTop.coe_lt_top 0) hnarrow
    (fun x _ y₁ _ y₂ _ h12 ↦ by dsimp [f]; linarith) hz_sol hy_sol
    (fun x hx ↦ ⟨hx, hz_mem x hx⟩)
    (fun x hx ↦ ⟨hx, (hβα_strict x hx).1.le, (hβα_strict x hx).2.le⟩)

/-- **Sharpness Counterexample**: omitting the monotonicity condition $\partial_y f \ge 0$ breaks
uniqueness even in a smooth narrowing anti-funnel with strong fences. For
$f(x, y) = -2y + 4 e^{2x} y^3$ on $[0, \infty)$ with $\alpha(x) = e^{-x}$ and
$\beta(x) = -e^{-x}$, both $y_0(x) = 0$ and $y_1(x) = \frac{1}{2} e^{-x}$ solve $y' = f(x, y)$
strictly inside $(\beta(x), \alpha(x))$ on $[0, \infty)$ with $y_0(0) \ne y_1(0)$. -/
theorem exists_narrowing_antifunnel_nonunique_counterexample :
    let f : ℝ → ℝ → ℝ := fun x y ↦ -2 * y + 4 * Real.exp (2 * x) * y ^ 3
    let α : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let β : ℝ → ℝ := fun x ↦ -Real.exp (-x)
    let y₀ : ℝ → ℝ := fun _ ↦ 0
    let y₁ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (-x)
    IsNarrowingAntifunnel f 0 ⊤ β α ∧
      IsStrongLowerFenceOn f (antifunnelInterval 0 ⊤) α ∧
      IsStrongUpperFenceOn f (antifunnelInterval 0 ⊤) β ∧
      IsScalarODESolOn f (antifunnelInterval 0 ⊤) y₀ ∧
      IsScalarODESolOn f (antifunnelInterval 0 ⊤) y₁ ∧
      (∀ x ∈ antifunnelInterval 0 ⊤, β x < y₀ x ∧ y₀ x < α x) ∧
      (∀ x ∈ antifunnelInterval 0 ⊤, β x < y₁ x ∧ y₁ x < α x) ∧
      y₀ 0 ≠ y₁ 0 := by
  intro f α β y₀ y₁
  have hexp_cube : ∀ x : ℝ, Real.exp (2 * x) * Real.exp (-x) ^ 3 = Real.exp (-x) := fun x ↦ by
    rw [← exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hα_deriv : ∀ x : ℝ, HasDerivAt α (-Real.exp (-x)) x := fun x ↦ by
    simpa [α] using (hasDerivAt_id x).neg.exp
  have hβ_deriv : ∀ x : ℝ, HasDerivAt β (Real.exp (-x)) x := fun x ↦ by
    simpa [β] using (hα_deriv x).fun_neg
  have hα_strong : IsStrongLowerFenceOn f (antifunnelInterval 0 ⊤) α := by
    rw [antifunnelInterval_top]
    refine IsStrongLowerFenceOn.of_hasDerivAt (contDiff_id.neg.exp).contDiffOn
      (uniqueDiffOn_Ici 0) (fun x _ ↦ hα_deriv x) fun x _ ↦ ?_
    have hval : f x (α x) = 2 * Real.exp (-x) := by
      dsimp only [f, α]
      linear_combination 4 * hexp_cube x
    rw [hval]
    linarith [Real.exp_pos (-x)]
  have hβ_strong : IsStrongUpperFenceOn f (antifunnelInterval 0 ⊤) β := by
    rw [antifunnelInterval_top]
    refine IsStrongUpperFenceOn.of_hasDerivAt (contDiff_id.neg.exp.neg).contDiffOn
      (uniqueDiffOn_Ici 0) (fun x _ ↦ hβ_deriv x) fun x _ ↦ ?_
    have hval : f x (β x) = -2 * Real.exp (-x) := by
      dsimp only [f, β]
      linear_combination -4 * hexp_cube x
    rw [hval]
    linarith [Real.exp_pos (-x)]
  have hnarrow : Tendsto (fun x ↦ |α x - β x|) (antifunnelFilter ⊤) (𝓝 0) := by
    rw [antifunnelFilter_top]
    have hlim : Tendsto (fun x : ℝ ↦ 2 * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2
    refine hlim.congr fun x ↦ ?_
    have hsub : α x - β x = 2 * Real.exp (-x) := by dsimp [α, β]; ring
    rw [hsub, abs_of_pos (by positivity)]
  have hy₀_sol : IsScalarODESolOn f (antifunnelInterval 0 ⊤) y₀ := fun x _ ↦ by
    simpa [f, y₀] using (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt
  have hy₁_sol : IsScalarODESolOn f (antifunnelInterval 0 ⊤) y₁ := fun x _ ↦ by
    have hd : HasDerivAt y₁ (-(1 / 2 : ℝ) * Real.exp (-x)) x := by
      simpa [y₁, neg_mul] using (hα_deriv x).const_mul (1 / 2 : ℝ)
    have hval : f x (y₁ x) = -(1 / 2 : ℝ) * Real.exp (-x) := by
      dsimp only [f, y₁]
      linear_combination (1 / 2 : ℝ) * hexp_cube x
    rw [hval]
    exact hd.hasDerivWithinAt
  have hy₀_in : ∀ x ∈ antifunnelInterval 0 ⊤, β x < y₀ x ∧ y₀ x < α x := fun x _ ↦
    ⟨by dsimp [β, y₀]; linarith [Real.exp_pos (-x)],
      by dsimp [α, y₀]; exact Real.exp_pos (-x)⟩
  have hy₁_in : ∀ x ∈ antifunnelInterval 0 ⊤, β x < y₁ x ∧ y₁ x < α x := fun x _ ↦
    ⟨by dsimp [β, y₁]; linarith [Real.exp_pos (-x)],
      by dsimp [α, y₁]; linarith [Real.exp_pos (-x)]⟩
  refine ⟨⟨WithTop.coe_lt_top 0, ⟨hα_strong.isLowerFenceOn, hβ_strong.isUpperFenceOn,
    fun x hx ↦ (hy₀_in x hx).1.trans (hy₀_in x hx).2⟩, hnarrow⟩,
    hα_strong, hβ_strong, hy₀_sol, hy₁_sol, hy₀_in, hy₁_in, ?_⟩
  norm_num [y₀, y₁]

end ODE

end
