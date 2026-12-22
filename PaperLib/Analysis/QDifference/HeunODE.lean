module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Second-Order Linear ODEs and the Heun Differential Equation Hierarchy

Reusable theory of second-order linear ordinary differential equations on domains in
$\mathbb{C}$ (or any normed field), coordinate scaling and power gauge invariance, the canonical
Heun (HE), confluent Heun (CHE, including reduced CHE), biconfluent Heun (BHE), doubly confluent
Heun (DHE, including reduced and doubly-reduced DHE), and triconfluent Heun (THE) differential
equations, and exact reductions of the $q \to 1$ limit equation to this hierarchy.

## Main declarations

* `ODE.IsSecondOrderLinearODESolOn`, `ODE.isSecondOrderLinearODESolOn_def`,
  `ODE.isSecondOrderLinearODESolOn_iff`, `ODE.IsSecondOrderLinearODESolOn.mono`,
  `ODE.IsSecondOrderLinearODESolOn.congr`, `ODE.IsSecondOrderLinearODESolOn.zero`,
  `ODE.IsSecondOrderLinearODESolOn.add`, `ODE.IsSecondOrderLinearODESolOn.neg`,
  `ODE.IsSecondOrderLinearODESolOn.sub`, `ODE.IsSecondOrderLinearODESolOn.smul`,
  `ODE.IsSecondOrderLinearODESolOn.mul_left`, `ODE.isSecondOrderLinearODESolOn_mul_left_iff`,
  `ODE.isSecondOrderLinearODESolOn_comp_const_mul`.
* `ODE.IsHeunODESolOn`, `ODE.IsConfluentHeunODESolOn`, `ODE.IsReducedConfluentHeunODESolOn`,
  `ODE.IsBiconfluentHeunODESolOn`, `ODE.IsDoublyConfluentHeunODESolOn`,
  `ODE.IsReducedDoublyConfluentHeunODESolOn`, `ODE.IsDoublyReducedDoublyConfluentHeunODESolOn`,
  `ODE.IsTriconfluentHeunODESolOn`, `ODE.IsLimitHeunODESolOn`.
* `ODE.isLimitHeunODESolOn_cpow_gauge_iff`, `ODE.exists_cpow_elim_limitHeun_zero`,
  `ODE.not_exists_cpow_elim_limitHeun_of_b0_zero_of_b01_zero`.
* `ODE.isHeunODESolOn_of_isLimitHeunODESolOn_zero`,
  `ODE.exists_isHeunODESolOn_of_isLimitHeunODESolOn`,
  `ODE.isConfluentHeunODESolOn_of_isLimitHeunODESolOn_zero`,
  `ODE.exists_isConfluentHeunODESolOn_of_isLimitHeunODESolOn`,
  `ODE.isReducedConfluentHeunODESolOn_of_isLimitHeunODESolOn`,
  `ODE.isBiconfluentHeunODESolOn_of_isLimitHeunODESolOn_zero`,
  `ODE.exists_isBiconfluentHeunODESolOn_of_isLimitHeunODESolOn`,
  `ODE.isDoublyConfluentHeunODESolOn_of_isLimitHeunODESolOn_zero`,
  `ODE.exists_isDoublyConfluentHeunODESolOn_of_isLimitHeunODESolOn`,
  `ODE.isReducedDoublyConfluentHeunODESolOn_of_isLimitHeunODESolOn_zero`,
  `ODE.isDoublyReducedDoublyConfluentHeunODESolOn_of_isLimitHeunODESolOn_zero`.
* `ODE.exists_isHeunODESolOn_witness`, `ODE.not_isConfluentHeunODESolOn_witness`.

## References

* Chihiro Sato, Kouichi Takemura, *Degenerations of $q$-Heun equation*, arXiv:2505.06857 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ODE

/-! ### General Second-Order Linear ODEs and Rescaling -/

section SecondOrderLinearODE

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Solution predicate for the second-order linear ODE
$p_2(x) y''(x) + p_1(x) y'(x) + p_0(x) y(x) = 0$ on $S \subseteq \mathbb{K}$, requiring genuine
twice-differentiability (`DifferentiableAt 𝕜 y x` and `DifferentiableAt 𝕜 (deriv y) x`) at
every point of `S`. -/
def IsSecondOrderLinearODESolOn (p₂ p₁ p₀ : 𝕜 → 𝕜) (y : 𝕜 → 𝕜) (S : Set 𝕜) : Prop :=
  ∀ x ∈ S, DifferentiableAt 𝕜 y x ∧ DifferentiableAt 𝕜 (deriv y) x ∧
    p₂ x * deriv (deriv y) x + p₁ x * deriv y x + p₀ x * y x = 0

/-- Definitional unfolding of `ODE.IsSecondOrderLinearODESolOn`. -/
theorem isSecondOrderLinearODESolOn_def (p₂ p₁ p₀ : 𝕜 → 𝕜) (y : 𝕜 → 𝕜) (S : Set 𝕜) :
    IsSecondOrderLinearODESolOn p₂ p₁ p₀ y S =
      (∀ x ∈ S, DifferentiableAt 𝕜 y x ∧ DifferentiableAt 𝕜 (deriv y) x ∧
        p₂ x * deriv (deriv y) x + p₁ x * deriv y x + p₀ x * y x = 0) :=
  rfl

/-- Pointwise characterization of `ODE.IsSecondOrderLinearODESolOn`. -/
@[simp, grind =]
theorem isSecondOrderLinearODESolOn_iff (p₂ p₁ p₀ : 𝕜 → 𝕜) (y : 𝕜 → 𝕜) (S : Set 𝕜) :
    IsSecondOrderLinearODESolOn p₂ p₁ p₀ y S ↔
      ∀ x ∈ S, DifferentiableAt 𝕜 y x ∧ DifferentiableAt 𝕜 (deriv y) x ∧
        p₂ x * deriv (deriv y) x + p₁ x * deriv y x + p₀ x * y x = 0 :=
  Iff.rfl

/-- Domain monotonicity for `ODE.IsSecondOrderLinearODESolOn`. -/
theorem IsSecondOrderLinearODESolOn.mono {p₂ p₁ p₀ : 𝕜 → 𝕜} {y : 𝕜 → 𝕜} {S T : Set 𝕜}
    (hy : IsSecondOrderLinearODESolOn p₂ p₁ p₀ y T) (hST : S ⊆ T) :
    IsSecondOrderLinearODESolOn p₂ p₁ p₀ y S :=
  fun x hx ↦ hy x (hST hx)

/-- Congruence on open sets under local equality of `y`. -/
theorem IsSecondOrderLinearODESolOn.congr {p₂ p₁ p₀ : 𝕜 → 𝕜} {y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hS : IsOpen S) (hy : IsSecondOrderLinearODESolOn p₂ p₁ p₀ y₁ S)
    (heq : Set.EqOn y₁ y₂ S) :
    IsSecondOrderLinearODESolOn p₂ p₁ p₀ y₂ S := fun x hx ↦ by
  obtain ⟨hd1, hd2, heqn⟩ := hy x hx
  have hev : y₁ =ᶠ[𝓝 x] y₂ := Filter.eventually_of_mem (hS.mem_nhds hx) heq
  have hd_ev : deriv y₁ =ᶠ[𝓝 x] deriv y₂ := hev.deriv
  refine ⟨hd1.congr_of_eventuallyEq hev.symm, hd2.congr_of_eventuallyEq hd_ev.symm, ?_⟩
  rw [← hd_ev.deriv_eq, ← hev.deriv_eq, ← heq hx]
  exact heqn

/-- The zero function solves any homogeneous second-order linear ODE. -/
theorem IsSecondOrderLinearODESolOn.zero (p₂ p₁ p₀ : 𝕜 → 𝕜) (S : Set 𝕜) :
    IsSecondOrderLinearODESolOn p₂ p₁ p₀ 0 S := fun x _ ↦ by
  refine ⟨differentiableAt_const 0, ?_, ?_⟩
  · have hdz : deriv (0 : 𝕜 → 𝕜) = fun _ ↦ 0 := by ext t; exact deriv_const t (0 : 𝕜)
    rw [hdz]
    exact differentiableAt_const 0
  · simp

/-- Sum of two solutions to a homogeneous second-order linear ODE on an open set `S`. -/
theorem IsSecondOrderLinearODESolOn.add {p₂ p₁ p₀ : 𝕜 → 𝕜} {y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hS : IsOpen S)
    (h₁ : IsSecondOrderLinearODESolOn p₂ p₁ p₀ y₁ S)
    (h₂ : IsSecondOrderLinearODESolOn p₂ p₁ p₀ y₂ S) :
    IsSecondOrderLinearODESolOn p₂ p₁ p₀ (y₁ + y₂) S := fun x hx ↦ by
  obtain ⟨d11, d12, e1⟩ := h₁ x hx
  obtain ⟨d21, d22, e2⟩ := h₂ x hx
  have hev : deriv (y₁ + y₂) =ᶠ[𝓝 x] fun t ↦ deriv y₁ t + deriv y₂ t := by
    filter_upwards [hS.mem_nhds hx] with t ht
    exact deriv_add (h₁ t ht).1 (h₂ t ht).1
  have hd12 : DifferentiableAt 𝕜 (deriv (y₁ + y₂)) x :=
    (d12.add d22).congr_of_eventuallyEq hev
  refine ⟨d11.add d21, hd12, ?_⟩
  rw [hev.deriv_eq,
    show deriv (fun t ↦ deriv y₁ t + deriv y₂ t) x = deriv (deriv y₁) x + deriv (deriv y₂) x from
      (d12.hasDerivAt.add d22.hasDerivAt).deriv,
    hev.eq_of_nhds, Pi.add_apply]
  linear_combination e1 + e2

/-- Negation of a solution to a homogeneous second-order linear ODE. -/
theorem IsSecondOrderLinearODESolOn.neg {p₂ p₁ p₀ : 𝕜 → 𝕜} {y : 𝕜 → 𝕜} {S : Set 𝕜}
    (h : IsSecondOrderLinearODESolOn p₂ p₁ p₀ y S) :
    IsSecondOrderLinearODESolOn p₂ p₁ p₀ (-y) S := fun x hx ↦ by
  obtain ⟨d1, d2, e⟩ := h x hx
  have hneg : deriv (-y) = fun t ↦ -deriv y t := by ext t; exact deriv.neg
  have hd2 : deriv (fun t ↦ -deriv y t) x = -deriv (deriv y) x := deriv.neg
  refine ⟨d1.neg, ?_, ?_⟩
  · rw [hneg]; exact d2.neg
  · rw [hneg, hd2, Pi.neg_apply]
    linear_combination -e

/-- Difference of two solutions to a homogeneous second-order linear ODE on an open set `S`. -/
theorem IsSecondOrderLinearODESolOn.sub {p₂ p₁ p₀ : 𝕜 → 𝕜} {y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hS : IsOpen S)
    (h₁ : IsSecondOrderLinearODESolOn p₂ p₁ p₀ y₁ S)
    (h₂ : IsSecondOrderLinearODESolOn p₂ p₁ p₀ y₂ S) :
    IsSecondOrderLinearODESolOn p₂ p₁ p₀ (y₁ - y₂) S := by
  simpa only [sub_eq_add_neg] using h₁.add hS h₂.neg

/-- Scalar multiple of a solution to a homogeneous second-order linear ODE. -/
theorem IsSecondOrderLinearODESolOn.smul {p₂ p₁ p₀ : 𝕜 → 𝕜} {y : 𝕜 → 𝕜} {S : Set 𝕜}
    (h : IsSecondOrderLinearODESolOn p₂ p₁ p₀ y S) (c : 𝕜) :
    IsSecondOrderLinearODESolOn p₂ p₁ p₀ (c • y) S := fun x hx ↦ by
  obtain ⟨d1, d2, e⟩ := h x hx
  have hsmul : deriv (c • y) = fun t ↦ c * deriv y t := by
    ext t; exact deriv_const_mul_field c
  have hd2 : deriv (fun t ↦ c * deriv y t) x = c * deriv (deriv y) x := deriv_const_mul_field c
  refine ⟨d1.const_smul c, ?_, ?_⟩
  · rw [hsmul]; exact d2.const_mul c
  · rw [hsmul, hd2, Pi.smul_apply, smul_eq_mul]
    linear_combination c * e

/-- Multiplying the ODE coefficients by an arbitrary function preserves solutions. -/
theorem IsSecondOrderLinearODESolOn.mul_left {p₂ p₁ p₀ : 𝕜 → 𝕜} (m : 𝕜 → 𝕜)
    {y : 𝕜 → 𝕜} {S : Set 𝕜} (h : IsSecondOrderLinearODESolOn p₂ p₁ p₀ y S) :
    IsSecondOrderLinearODESolOn (fun x ↦ m x * p₂ x) (fun x ↦ m x * p₁ x)
      (fun x ↦ m x * p₀ x) y S := fun x hx ↦ by
  obtain ⟨d1, d2, e⟩ := h x hx
  exact ⟨d1, d2, by linear_combination m x * e⟩

/-- Multiplying the ODE coefficients by a nonvanishing multiplier is an equivalence. -/
theorem isSecondOrderLinearODESolOn_mul_left_iff {p₂ p₁ p₀ m : 𝕜 → 𝕜}
    {y : 𝕜 → 𝕜} {S : Set 𝕜} (hm : ∀ x ∈ S, m x ≠ 0) :
    IsSecondOrderLinearODESolOn (fun x ↦ m x * p₂ x) (fun x ↦ m x * p₁ x)
        (fun x ↦ m x * p₀ x) y S ↔
      IsSecondOrderLinearODESolOn p₂ p₁ p₀ y S := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ h.mul_left m⟩
  obtain ⟨d1, d2, e⟩ := h x hx
  refine ⟨d1, d2, (mul_eq_zero.mp ?_).resolve_left (hm x hx)⟩
  linear_combination e

/-- Linear coordinate scaling $y(z) = g(c z)$ ($c \neq 0$) on open domains: if $g$ solves
$p_2(x) g''(x) + p_1(x) g'(x) + p_0(x) g(x) = 0$ on an open set $S'$, then $y(z) = g(c z)$ solves
$c^{-2} p_2(c z) y''(z) + c^{-1} p_1(c z) y'(z) + p_0(c z) y(z) = 0$ on $S$ whenever
$c \cdot S \subseteq S'$. -/
theorem isSecondOrderLinearODESolOn_comp_const_mul {p₂ p₁ p₀ : 𝕜 → 𝕜} {g : 𝕜 → 𝕜}
    {S S' : Set 𝕜} (hS' : IsOpen S') {c : 𝕜} (hc0 : c ≠ 0)
    (hmap : ∀ z ∈ S, c * z ∈ S')
    (hg : IsSecondOrderLinearODESolOn p₂ p₁ p₀ g S') :
    IsSecondOrderLinearODESolOn (fun z ↦ p₂ (c * z) / c ^ 2) (fun z ↦ p₁ (c * z) / c)
      (fun z ↦ p₀ (c * z)) (fun z ↦ g (c * z)) S := fun z hz ↦ by
  have hz' : c * z ∈ S' := hmap z hz
  obtain ⟨hg1, hg2, hgeq⟩ := hg (c * z) hz'
  have hmul : HasDerivAt (fun t : 𝕜 ↦ c * t) c z :=
    ((hasDerivAt_id z).const_mul c).congr_deriv (mul_one c)
  have hdy : HasDerivAt (fun t : 𝕜 ↦ g (c * t)) (c * deriv g (c * z)) z :=
    (hg1.hasDerivAt.comp z hmul).congr_deriv (mul_comm _ _)
  have hcont : Continuous (fun t : 𝕜 ↦ c * t) := continuous_const.mul continuous_id
  have hev : (fun t : 𝕜 ↦ c * deriv g (c * t)) =ᶠ[𝓝 z] deriv (fun t : 𝕜 ↦ g (c * t)) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hS'.mem_nhds hz')] with t ht
    have hgt1 := (hg (c * t) ht).1
    have hmt : HasDerivAt (fun s : 𝕜 ↦ c * s) c t :=
      ((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c)
    exact ((hgt1.hasDerivAt.comp t hmt).congr_deriv (mul_comm _ _)).deriv.symm
  have hdy2 : HasDerivAt (fun t : 𝕜 ↦ c * deriv g (c * t))
      (c ^ 2 * deriv (deriv g) (c * z)) z := by
    have hcomp := (hg2.hasDerivAt.comp z hmul).const_mul c
    exact hcomp.congr_deriv (by ring)
  have hdy2' : HasDerivAt (deriv (fun t : 𝕜 ↦ g (c * t)))
      (c ^ 2 * deriv (deriv g) (c * z)) z :=
    hdy2.congr_of_eventuallyEq hev.symm
  refine ⟨hdy.differentiableAt, hdy2'.differentiableAt, ?_⟩
  rw [hdy.deriv, hdy2'.deriv]
  dsimp only
  field_simp [hc0]
  linear_combination hgeq

end SecondOrderLinearODE

/-! ### Canonical Differential Heun Equations -/

section CanonicalHeunODEs

/-- Heun's differential equation (HE):
$y'' + \left(\frac{\gamma}{z} + \frac{\delta}{z - 1} + \frac{\epsilon}{z - t}\right) y' +
\frac{\alpha \beta z - B}{z(z - 1)(z - t)} y = 0$ on $S \setminus \{0, 1, t\}$, together with the
Fuchsian exponent relation $\gamma + \delta + \epsilon = \alpha + \beta + 1$. -/
def IsHeunODESolOn (α β γ δ ε t B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) : Prop :=
  γ + δ + ε = α + β + 1 ∧
  IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun z ↦ γ / z + δ / (z - 1) + ε / (z - t))
    (fun z ↦ (α * β * z - B) / (z * (z - 1) * (z - t)))
    y (S \ {0, 1, t})

/-- Confluent Heun differential equation (CHE):
$y'' + \left(\frac{\gamma}{z} + \frac{\delta}{z - 1} - \beta\right) y' +
\frac{-\alpha \beta z + B}{z(z - 1)} y = 0$ on $S \setminus \{0, 1\}$. -/
def IsConfluentHeunODESolOn (α β γ δ B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) : Prop :=
  IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun z ↦ γ / z + δ / (z - 1) - β)
    (fun z ↦ (-α * β * z + B) / (z * (z - 1)))
    y (S \ {0, 1})

/-- Reduced confluent Heun differential equation ($\beta = 0$ in the $y'$ coefficient, with
ramified irregular singularity at $\infty$):
$y'' + \left(\frac{\gamma}{z} + \frac{\delta}{z - 1}\right) y' +
\frac{c z + B}{z(z - 1)} y = 0$ on $S \setminus \{0, 1\}$. -/
def IsReducedConfluentHeunODESolOn (γ δ c B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) : Prop :=
  IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun z ↦ γ / z + δ / (z - 1))
    (fun z ↦ (c * z + B) / (z * (z - 1)))
    y (S \ {0, 1})

/-- Biconfluent Heun differential equation (BHE):
$y'' + \left(-z - \delta + \frac{\gamma}{z}\right) y' +
\left(-\alpha + \frac{B}{z}\right) y = 0$ on $S \setminus \{0\}$. -/
def IsBiconfluentHeunODESolOn (α γ δ B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) : Prop :=
  IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun z ↦ -z - δ + γ / z)
    (fun z ↦ -α + B / z)
    y (S \ {0})

/-- Doubly confluent Heun differential equation (DHE):
$y'' + \left(-1 - \frac{\gamma}{z} - \frac{\delta}{z^2}\right) y' +
\left(-\frac{\alpha}{z} + \frac{B}{z^2}\right) y = 0$ on $S \setminus \{0\}$. -/
def IsDoublyConfluentHeunODESolOn (α γ δ B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) : Prop :=
  IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun z ↦ -1 - γ / z - δ / z ^ 2)
    (fun z ↦ -α / z + B / z ^ 2)
    y (S \ {0})

/-- Reduced doubly confluent Heun differential equation:
$y'' + \left(c_0 - \frac{\gamma}{z} - \frac{\delta}{z^2}\right) y' +
\left(\frac{c_1}{z} + \frac{B}{z^2}\right) y = 0$ on $S \setminus \{0\}$ with $c_0 = 0$ or
$\delta = 0$. -/
def IsReducedDoublyConfluentHeunODESolOn (c₀ γ δ c₁ B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) : Prop :=
  (c₀ = 0 ∨ δ = 0) ∧
  IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun z ↦ c₀ - γ / z - δ / z ^ 2)
    (fun z ↦ c₁ / z + B / z ^ 2)
    y (S \ {0})

/-- Doubly-reduced doubly confluent Heun differential equation ($c_0 = \delta = 0$):
$y'' - \frac{\gamma}{z} y' + \left(\frac{c_1}{z} + \frac{B}{z^2}\right) y = 0$ on
$S \setminus \{0\}$. -/
def IsDoublyReducedDoublyConfluentHeunODESolOn (γ c₁ B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) : Prop :=
  IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun z ↦ -(γ / z))
    (fun z ↦ c₁ / z + B / z ^ 2)
    y (S \ {0})

/-- Triconfluent Heun differential equation (THE):
$y'' + (-z^2 - \gamma) y' + (\alpha z + B) y = 0$ on $S$. -/
def IsTriconfluentHeunODESolOn (α γ B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) : Prop :=
  IsSecondOrderLinearODESolOn (fun _ ↦ 1)
    (fun z ↦ -z ^ 2 - γ)
    (fun z ↦ α * z + B)
    y S

/-- The second-order differential equation obtained in the $q \to 1$ limit:
$x^2 (b_2 x^2 + b_1 x + b_0) g''(x) +
x\bigl((b_{2,1} + b_2) x^2 + (b_{1,1} + b_1) x + (b_{0,1} + b_0)\bigr) g'(x) +
(b_{2,0} x^2 + b_{1,0} x + b_{0,0}) g(x) = 0$ on $S \subseteq \mathbb{C}$. -/
def IsLimitHeunODESolOn (b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ) (g : ℂ → ℂ) (S : Set ℂ) :
    Prop :=
  IsSecondOrderLinearODESolOn
    (fun x ↦ x ^ 2 * (b₂ * x ^ 2 + b₁ * x + b₀))
    (fun x ↦ x * ((b₂₁ + b₂) * x ^ 2 + (b₁₁ + b₁) * x + (b₀₁ + b₀)))
    (fun x ↦ b₂₀ * x ^ 2 + b₁₀ * x + b₀₀)
    g S

theorem isHeunODESolOn_def (α β γ δ ε t B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) :
    IsHeunODESolOn α β γ δ ε t B y S =
      (γ + δ + ε = α + β + 1 ∧
        IsSecondOrderLinearODESolOn (fun _ ↦ 1)
          (fun z ↦ γ / z + δ / (z - 1) + ε / (z - t))
          (fun z ↦ (α * β * z - B) / (z * (z - 1) * (z - t)))
          y (S \ {0, 1, t})) := rfl

theorem isConfluentHeunODESolOn_def (α β γ δ B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) :
    IsConfluentHeunODESolOn α β γ δ B y S =
      IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun z ↦ γ / z + δ / (z - 1) - β)
        (fun z ↦ (-α * β * z + B) / (z * (z - 1)))
        y (S \ {0, 1}) := rfl

theorem isReducedConfluentHeunODESolOn_def (γ δ c B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) :
    IsReducedConfluentHeunODESolOn γ δ c B y S =
      IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun z ↦ γ / z + δ / (z - 1))
        (fun z ↦ (c * z + B) / (z * (z - 1)))
        y (S \ {0, 1}) := rfl

theorem isBiconfluentHeunODESolOn_def (α γ δ B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) :
    IsBiconfluentHeunODESolOn α γ δ B y S =
      IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun z ↦ -z - δ + γ / z)
        (fun z ↦ -α + B / z)
        y (S \ {0}) := rfl

theorem isDoublyConfluentHeunODESolOn_def (α γ δ B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) :
    IsDoublyConfluentHeunODESolOn α γ δ B y S =
      IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun z ↦ -1 - γ / z - δ / z ^ 2)
        (fun z ↦ -α / z + B / z ^ 2)
        y (S \ {0}) := rfl

theorem isReducedDoublyConfluentHeunODESolOn_def (c₀ γ δ c₁ B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) :
    IsReducedDoublyConfluentHeunODESolOn c₀ γ δ c₁ B y S =
      ((c₀ = 0 ∨ δ = 0) ∧
        IsSecondOrderLinearODESolOn (fun _ ↦ 1)
          (fun z ↦ c₀ - γ / z - δ / z ^ 2)
          (fun z ↦ c₁ / z + B / z ^ 2)
          y (S \ {0})) := rfl

theorem isDoublyReducedDoublyConfluentHeunODESolOn_def (γ c₁ B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) :
    IsDoublyReducedDoublyConfluentHeunODESolOn γ c₁ B y S =
      IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun z ↦ -(γ / z))
        (fun z ↦ c₁ / z + B / z ^ 2)
        y (S \ {0}) := rfl

theorem isTriconfluentHeunODESolOn_def (α γ B : ℂ) (y : ℂ → ℂ) (S : Set ℂ) :
    IsTriconfluentHeunODESolOn α γ B y S =
      IsSecondOrderLinearODESolOn (fun _ ↦ 1)
        (fun z ↦ -z ^ 2 - γ)
        (fun z ↦ α * z + B)
        y S := rfl

theorem isLimitHeunODESolOn_def (b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ)
    (g : ℂ → ℂ) (S : Set ℂ) :
    IsLimitHeunODESolOn b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ g S =
      IsSecondOrderLinearODESolOn
        (fun x ↦ x ^ 2 * (b₂ * x ^ 2 + b₁ * x + b₀))
        (fun x ↦ x * ((b₂₁ + b₂) * x ^ 2 + (b₁₁ + b₁) * x + (b₀₁ + b₀)))
        (fun x ↦ b₂₀ * x ^ 2 + b₁₀ * x + b₀₀)
        g S := rfl

end CanonicalHeunODEs

/-! ### Power Gauge Transformation $g(x) = x^\rho h(x)$ on `IsLimitHeunODESolOn` -/

section PowerGaugeODE

private lemma hasDerivAt_cpow_mul_left (ρ : ℂ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℂ ↦ t ^ ρ) (ρ * x ^ (ρ - 1)) x :=
  (Complex.hasStrictDerivAt_cpow_const hx).hasDerivAt

private lemma cpow_sub_one_mul (x ρ : ℂ) (hx : x ≠ 0) :
    x * x ^ (ρ - 1) = x ^ ρ := by
  rw [Complex.cpow_sub _ _ hx, Complex.cpow_one]
  field_simp [hx]

private lemma cpow_sub_two_mul (x ρ : ℂ) (hx : x ≠ 0) :
    x ^ 2 * x ^ (ρ - 2) = x ^ ρ := by
  rw [Complex.cpow_sub _ _ hx, Complex.cpow_two]
  field_simp [hx]

/-- Power gauge transformation $h(x) = x^{-\rho} g(x)$ (equivalently $g(x) = x^\rho h(x)$) on
an open set $S \subseteq \mathbb{C} \setminus (-\infty, 0]$: transforms `IsLimitHeunODESolOn`
into an equation of the same form with leading coefficients $(b_2, b_1, b_0)$ unchanged and
updated coefficients $b'_{k,1} = b_{k,1} + 2\rho b_k$ and
$b'_{k,0} = \rho^2 b_k + \rho b_{k,1} + b_{k,0}$. -/
theorem isLimitHeunODESolOn_cpow_gauge_iff
    {b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ} (ρ : ℂ) {g : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hSlit : S ⊆ Complex.slitPlane) :
    IsLimitHeunODESolOn b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ g S ↔
      IsLimitHeunODESolOn b₂ b₁ b₀
        (b₂₁ + 2 * ρ * b₂) (b₁₁ + 2 * ρ * b₁) (b₀₁ + 2 * ρ * b₀)
        (ρ ^ 2 * b₂ + ρ * b₂₁ + b₂₀) (ρ ^ 2 * b₁ + ρ * b₁₁ + b₁₀)
        (ρ ^ 2 * b₀ + ρ * b₀₁ + b₀₀) (fun x ↦ x ^ (-ρ) * g x) S := by
  have helper : ∀ (α : ℂ) (f : ℂ → ℂ) (c₂ c₁ c₀ c₂₁ c₁₁ c₀₁ c₂₀ c₁₀ c₀₀ : ℂ),
      IsLimitHeunODESolOn c₂ c₁ c₀ c₂₁ c₁₁ c₀₁ c₂₀ c₁₀ c₀₀ f S →
      IsLimitHeunODESolOn c₂ c₁ c₀
        (c₂₁ - 2 * α * c₂) (c₁₁ - 2 * α * c₁) (c₀₁ - 2 * α * c₀)
        (α ^ 2 * c₂ - α * c₂₁ + c₂₀) (α ^ 2 * c₁ - α * c₁₁ + c₁₀)
        (α ^ 2 * c₀ - α * c₀₁ + c₀₀) (fun x ↦ x ^ α * f x) S := by
    intro α f c₂ c₁ c₀ c₂₁ c₁₁ c₀₁ c₂₀ c₁₀ c₀₀ hf x hx
    obtain ⟨hf1, hf2, hfeq⟩ := hf x hx
    have hxSl : x ∈ Complex.slitPlane := hSlit hx
    have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hxSl
    have hp1 : HasDerivAt (fun t : ℂ ↦ t ^ α) (α * x ^ (α - 1)) x :=
      hasDerivAt_cpow_mul_left α hxSl
    have hmul : HasDerivAt (fun t ↦ t ^ α * f t)
        (α * x ^ (α - 1) * f x + x ^ α * deriv f x) x := hp1.mul hf1.hasDerivAt
    have hev : (fun t ↦ α * t ^ (α - 1) * f t + t ^ α * deriv f t) =ᶠ[𝓝 x]
        deriv (fun t ↦ t ^ α * f t) := by
      filter_upwards [hS.mem_nhds hx, Complex.isOpen_slitPlane.mem_nhds hxSl] with t ht htSl
      exact ((hasDerivAt_cpow_mul_left α htSl).mul (hf t ht).1.hasDerivAt).deriv.symm
    have hp2 : HasDerivAt (fun t ↦ t ^ (α - 1)) ((α - 1) * x ^ (α - 2)) x := by
      simpa only [show α - 1 - 1 = α - 2 by ring] using hasDerivAt_cpow_mul_left (α - 1) hxSl
    have hd2 : HasDerivAt (fun t ↦ α * t ^ (α - 1) * f t + t ^ α * deriv f t)
        (α * ((α - 1) * x ^ (α - 2)) * f x + α * x ^ (α - 1) * deriv f x +
          (α * x ^ (α - 1) * deriv f x + x ^ α * deriv (deriv f) x)) x :=
      ((hp2.const_mul α).mul hf1.hasDerivAt).add (hp1.mul hf2.hasDerivAt)
    have hd2' : HasDerivAt (deriv (fun t ↦ t ^ α * f t))
        (α * (α - 1) * x ^ (α - 2) * f x + 2 * α * x ^ (α - 1) * deriv f x +
          x ^ α * deriv (deriv f) x) x := by
      refine (hd2.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      ring
    refine ⟨hmul.differentiableAt, hd2'.differentiableAt, ?_⟩
    rw [hmul.deriv, hd2'.deriv]
    dsimp only
    dsimp only at hfeq
    have h1 : x * x ^ (α - 1) = x ^ α := cpow_sub_one_mul x α hx0
    have h2 : x ^ 2 * x ^ (α - 2) = x ^ α := cpow_sub_two_mul x α hx0
    have h3 : x ^ 4 * x ^ (α - 1) = x ^ 3 * x ^ α := by
      calc x ^ 4 * x ^ (α - 1) = x ^ 3 * (x * x ^ (α - 1)) := by ring
        _ = x ^ 3 * x ^ α := by rw [h1]
    have h4 : x ^ 4 * x ^ (α - 2) = x ^ 2 * x ^ α := by
      calc x ^ 4 * x ^ (α - 2) = x ^ 2 * (x ^ 2 * x ^ (α - 2)) := by ring
        _ = x ^ 2 * x ^ α := by rw [h2]
    have h5 : x ^ 3 * x ^ (α - 2) = x * x ^ α := by
      calc x ^ 3 * x ^ (α - 2) = x * (x ^ 2 * x ^ (α - 2)) := by ring
        _ = x * x ^ α := by rw [h2]
    have h6 : x ^ 3 * x ^ (α - 1) = x ^ 2 * x ^ α := by
      calc x ^ 3 * x ^ (α - 1) = x ^ 2 * (x * x ^ (α - 1)) := by ring
        _ = x ^ 2 * x ^ α := by rw [h1]
    have h7 : x ^ 2 * x ^ (α - 1) = x * x ^ α := by
      calc x ^ 2 * x ^ (α - 1) = x * (x * x ^ (α - 1)) := by ring
        _ = x * x ^ α := by rw [h1]
    calc
      x ^ 2 * (c₂ * x ^ 2 + c₁ * x + c₀) *
          (α * (α - 1) * x ^ (α - 2) * f x + 2 * α * x ^ (α - 1) * deriv f x +
            x ^ α * deriv (deriv f) x) +
        x * ((c₂₁ - 2 * α * c₂ + c₂) * x ^ 2 + (c₁₁ - 2 * α * c₁ + c₁) * x +
            (c₀₁ - 2 * α * c₀ + c₀)) *
          (α * x ^ (α - 1) * f x + x ^ α * deriv f x) +
        ((α ^ 2 * c₂ - α * c₂₁ + c₂₀) * x ^ 2 + (α ^ 2 * c₁ - α * c₁₁ + c₁₀) * x +
            (α ^ 2 * c₀ - α * c₀₁ + c₀₀)) *
          (x ^ α * f x)
        = (c₂ * (α * (α - 1)) * f x * (x ^ 4 * x ^ (α - 2)) +
            c₁ * (α * (α - 1)) * f x * (x ^ 3 * x ^ (α - 2)) +
            c₀ * (α * (α - 1)) * f x * (x ^ 2 * x ^ (α - 2)) +
            2 * α * c₂ * deriv f x * (x ^ 4 * x ^ (α - 1)) +
            2 * α * c₁ * deriv f x * (x ^ 3 * x ^ (α - 1)) +
            2 * α * c₀ * deriv f x * (x ^ 2 * x ^ (α - 1)) +
            α * (c₂₁ - 2 * α * c₂ + c₂) * f x * (x ^ 3 * x ^ (α - 1)) +
            α * (c₁₁ - 2 * α * c₁ + c₁) * f x * (x ^ 2 * x ^ (α - 1)) +
            α * (c₀₁ - 2 * α * c₀ + c₀) * f x * (x * x ^ (α - 1))) +
          x ^ 2 * (c₂ * x ^ 2 + c₁ * x + c₀) * deriv (deriv f) x * x ^ α +
          x * ((c₂₁ - 2 * α * c₂ + c₂) * x ^ 2 + (c₁₁ - 2 * α * c₁ + c₁) * x +
            (c₀₁ - 2 * α * c₀ + c₀)) * deriv f x * x ^ α +
          ((α ^ 2 * c₂ - α * c₂₁ + c₂₀) * x ^ 2 + (α ^ 2 * c₁ - α * c₁₁ + c₁₀) * x +
            (α ^ 2 * c₀ - α * c₀₁ + c₀₀)) * (x ^ α * f x) := by ring
      _ = x ^ α * (x ^ 2 * (c₂ * x ^ 2 + c₁ * x + c₀) * deriv (deriv f) x +
            x * ((c₂₁ + c₂) * x ^ 2 + (c₁₁ + c₁) * x + (c₀₁ + c₀)) * deriv f x +
            (c₂₀ * x ^ 2 + c₁₀ * x + c₀₀) * f x) := by
          rw [h1, h2, h3, h4, h5, h6, h7]; ring
      _ = 0 := by rw [hfeq, mul_zero]
  constructor
  · intro hg
    have hneg := helper (-ρ) g b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ hg
    convert hneg using 2 <;> ring
  · intro h
    have hback := helper ρ (fun x ↦ x ^ (-ρ) * g x) b₂ b₁ b₀
      (b₂₁ + 2 * ρ * b₂) (b₁₁ + 2 * ρ * b₁) (b₀₁ + 2 * ρ * b₀)
      (ρ ^ 2 * b₂ + ρ * b₂₁ + b₂₀) (ρ ^ 2 * b₁ + ρ * b₁₁ + b₁₀)
      (ρ ^ 2 * b₀ + ρ * b₀₁ + b₀₀) h
    have heq_coef : IsLimitHeunODESolOn b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀
        (fun x ↦ x ^ ρ * (x ^ (-ρ) * g x)) S := by
      convert hback using 2 <;> ring
    refine heq_coef.congr hS fun x hx ↦ ?_
    have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero (hSlit hx)
    rw [← mul_assoc, ← Complex.cpow_add _ _ hx0, add_neg_cancel, Complex.cpow_zero, one_mul]

/-- Existence of a power gauge exponent $\rho \in \mathbb{C}$ eliminating $b_{0,0}$ whenever
$b_0 \neq 0$ or $b_{0,1} \neq 0$. -/
theorem exists_cpow_elim_limitHeun_zero {b₀ b₀₁ b₀₀ : ℂ} (h : b₀ ≠ 0 ∨ b₀₁ ≠ 0) :
    ∃ ρ : ℂ, ρ ^ 2 * b₀ + ρ * b₀₁ + b₀₀ = 0 := by
  by_cases hb₀ : b₀ = 0
  · subst hb₀
    have hb₀₁ : b₀₁ ≠ 0 := h.resolve_left (not_not.mpr rfl)
    refine ⟨-b₀₀ / b₀₁, ?_⟩
    field_simp [hb₀₁]
    ring
  · obtain ⟨s, hs⟩ := Complex.isSquare (b₀₁ ^ 2 - 4 * b₀ * b₀₀)
    refine ⟨(-b₀₁ + s) / (2 * b₀), ?_⟩
    field_simp [hb₀]
    linear_combination -hs

/-- Sharpness obstruction: when $b_0 = 0$, $b_{0,1} = 0$, and $b_{0,0} \neq 0$, no power gauge
exponent $\rho \in \mathbb{C}$ eliminates $b_{0,0}$. -/
theorem not_exists_cpow_elim_limitHeun_of_b0_zero_of_b01_zero {b₀₀ : ℂ} (hb₀₀ : b₀₀ ≠ 0) :
    ¬ ∃ ρ : ℂ, ρ ^ 2 * (0 : ℂ) + ρ * (0 : ℂ) + b₀₀ = 0 := by
  rintro ⟨ρ, hρ⟩
  simp [hb₀₀] at hρ

end PowerGaugeODE

/-! ### Reductions to HE, CHE, BHE, and DHE -/

section HeunODEReductions

private lemma lagrange_partial_fraction_three {t z q₂ q₁ q₀ : ℂ}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzt : z ≠ t) :
    let Q := fun w : ℂ ↦ q₂ * w ^ 2 + q₁ * w + q₀
    (Q 0 / t) / z + (Q 1 / (1 - t)) / (z - 1) + (Q t / (t * (t - 1))) / (z - t) =
      Q z / (z * (z - 1) * (z - t)) := by
  intro Q
  dsimp only [Q]
  field_simp [ht0, ht1, hz0, hz1, hzt]
  ring

private lemma lagrange_sum_residues_three {t q₂ q₁ q₀ : ℂ}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    let Q := fun w : ℂ ↦ q₂ * w ^ 2 + q₁ * w + q₀
    Q 0 / t + Q 1 / (1 - t) + Q t / (t * (t - 1)) = q₂ := by
  intro Q
  dsimp only [Q]
  field_simp [ht0, ht1]
  ring

/-- Reduction of the limit ODE (`b_{0,0} = 0`) to Heun's differential equation (HE) when
$b_2 \neq 0$, $b_0 \neq 0$, and $b_1^2 \neq 4 b_0 b_2$. -/
theorem isHeunODESolOn_of_isLimitHeunODESolOn_zero
    {b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ : ℂ}
    (hb₂ : b₂ ≠ 0) (hb₀ : b₀ ≠ 0) (hdisc : b₁ ^ 2 ≠ 4 * b₀ * b₂)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') :
    IsLimitHeunODESolOn b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ 0 g S' →
      ∃ α β γ δ ε t B α₁ : ℂ, α₁ ≠ 0 ∧ t ≠ 0 ∧ t ≠ 1 ∧
        IsHeunODESolOn α β γ δ ε t B (fun z ↦ g (α₁ * z)) {z | α₁ * z ∈ S'} := by
  intro hg
  obtain ⟨d, hd⟩ := Complex.isSquare (b₁ ^ 2 - 4 * b₀ * b₂)
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hd
    exact hdisc (sub_eq_zero.mp hd)
  let α₁ : ℂ := (-b₁ + d) / (2 * b₂)
  let α₂ : ℂ := (-b₁ - d) / (2 * b₂)
  have hα₁₂ : α₁ * α₂ = b₀ / b₂ := by
    dsimp [α₁, α₂]
    field_simp [hb₂]
    linear_combination hd
  have hα₁0 : α₁ ≠ 0 := fun h ↦ hb₀ (by
    have hzero : b₀ / b₂ = 0 := by rw [← hα₁₂, h, zero_mul]
    exact (div_eq_zero_iff.mp hzero).resolve_right hb₂)
  have hα₂0 : α₂ ≠ 0 := fun h ↦ hb₀ (by
    have hzero : b₀ / b₂ = 0 := by rw [← hα₁₂, h, mul_zero]
    exact (div_eq_zero_iff.mp hzero).resolve_right hb₂)
  let t : ℂ := α₂ / α₁
  have ht0 : t ≠ 0 := div_ne_zero hα₂0 hα₁0
  have ht1 : t ≠ 1 := by
    intro ht
    have hαeq : α₂ = α₁ := (div_eq_one_iff_eq hα₁0).mp ht
    have hdiff : α₁ - α₂ = d / b₂ := by dsimp [α₁, α₂]; field_simp [hb₂]; ring
    rw [hαeq, sub_self] at hdiff
    exact hd0 (by
      have h0 : d / b₂ = 0 := hdiff.symm
      exact (div_eq_zero_iff.mp h0).resolve_right hb₂)
  have hquad : ∀ x : ℂ, b₂ * x ^ 2 + b₁ * x + b₀ = b₂ * (x - α₁) * (x - α₂) := fun x ↦ by
    have hsum : α₁ + α₂ = -b₁ / b₂ := by dsimp [α₁, α₂]; field_simp [hb₂]; ring
    calc
      b₂ * x ^ 2 + b₁ * x + b₀ = b₂ * (x ^ 2 - (α₁ + α₂) * x + α₁ * α₂) := by
        rw [hsum, hα₁₂]; field_simp [hb₂]; ring
      _ = b₂ * (x - α₁) * (x - α₂) := by ring
  let q₂ : ℂ := (b₂₁ + b₂) / b₂
  let q₁ : ℂ := (b₁₁ + b₁) / (b₂ * α₁)
  let q₀ : ℂ := (b₀₁ + b₀) / (b₂ * α₁ ^ 2)
  let Q : ℂ → ℂ := fun w ↦ q₂ * w ^ 2 + q₁ * w + q₀
  let γ : ℂ := Q 0 / t
  let δ : ℂ := Q 1 / (1 - t)
  let ε : ℂ := Q t / (t * (t - 1))
  have hsum_res : γ + δ + ε = q₂ := lagrange_sum_residues_three ht0 ht1
  let S_param : ℂ := γ + δ + ε - 1
  let P_param : ℂ := b₂₀ / b₂
  let B : ℂ := -(b₁₀ / (b₂ * α₁))
  obtain ⟨s, hs⟩ := Complex.isSquare (S_param ^ 2 - 4 * P_param)
  let α : ℂ := (S_param + s) / 2
  let β : ℂ := (S_param - s) / 2
  refine ⟨α, β, γ, δ, ε, t, B, α₁, hα₁0, ht0, ht1, ?_, ?_⟩
  · dsimp [α, β, S_param]
    ring
  · have hscale := isSecondOrderLinearODESolOn_comp_const_mul hS' hα₁0
      (S := {z | α₁ * z ∈ S'} \ {0, 1, t}) (fun z hz ↦ hz.1) hg
    have hmul_nz : ∀ z ∈ {z : ℂ | α₁ * z ∈ S'} \ {0, 1, t},
        b₂ * α₁ ^ 2 * z ^ 2 * (z - 1) * (z - t) ≠ 0 := by
      intro z hz
      have hz0 : z ≠ 0 := fun h ↦ hz.2 (by simp [h])
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hz.2 (by simp [h])
      have hzt : z - t ≠ 0 := sub_ne_zero.mpr fun h ↦ hz.2 (by simp [h])
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb₂ (pow_ne_zero 2 hα₁0))
        (pow_ne_zero 2 hz0)) hz1) hzt
    intro z hz
    obtain ⟨hd1, hd2, heq⟩ := hscale z hz
    refine ⟨hd1, hd2, ?_⟩
    have hz0 : z ≠ 0 := fun h ↦ hz.2 (by simp [h])
    have hz1 : z ≠ 1 := fun h ↦ hz.2 (by simp [h])
    have hzt : z ≠ t := fun h ↦ hz.2 (by simp [h])
    have hpf := lagrange_partial_fraction_three (q₂ := q₂) (q₁ := q₁) (q₀ := q₀)
      ht0 ht1 hz0 hz1 hzt
    dsimp only [γ, δ, ε, Q] at hpf ⊢
    rw [hpf]
    have hαβ : α * β = b₂₀ / b₂ := by
      dsimp [α, β, P_param]
      linear_combination (norm := ring) (1 / 4 : ℂ) * hs
    rw [hαβ]
    have hnz : b₂ * α₁ ^ 2 * z ^ 2 * (z - 1) * (z - t) ≠ 0 := hmul_nz z hz
    have hlead : (α₁ * z) ^ 2 * (b₂ * (α₁ * z) ^ 2 + b₁ * (α₁ * z) + b₀) / α₁ ^ 2 =
        b₂ * α₁ ^ 2 * z ^ 2 * (z - 1) * (z - t) := by
      rw [hquad (α₁ * z)]
      have hα₂_eq : α₂ = α₁ * t := by dsimp [t]; field_simp [hα₁0]
      rw [hα₂_eq]
      field_simp [hα₁0]
    have hmid : (α₁ * z) *
          ((b₂₁ + b₂) * (α₁ * z) ^ 2 + (b₁₁ + b₁) * (α₁ * z) + (b₀₁ + b₀)) / α₁ =
        b₂ * α₁ ^ 2 * z ^ 2 * (z - 1) * (z - t) *
          ((q₂ * z ^ 2 + q₁ * z + q₀) / (z * (z - 1) * (z - t))) := by
      dsimp [q₂, q₁, q₀]
      field_simp [hb₂, hα₁0, hz0, sub_ne_zero.mpr hz1, sub_ne_zero.mpr hzt]
    have hlow : b₂₀ * (α₁ * z) ^ 2 + b₁₀ * (α₁ * z) + 0 =
        b₂ * α₁ ^ 2 * z ^ 2 * (z - 1) * (z - t) *
          (((b₂₀ / b₂) * z - B) / (z * (z - 1) * (z - t))) := by
      dsimp [B]
      field_simp [hb₂, hα₁0, hz0, sub_ne_zero.mpr hz1, sub_ne_zero.mpr hzt]
      ring
    dsimp only at heq ⊢
    rw [hlead, hmid, hlow] at heq
    have hfac : (b₂ * α₁ ^ 2 * z ^ 2 * (z - 1) * (z - t)) *
        (1 * deriv (deriv (fun z ↦ g (α₁ * z))) z +
          ((q₂ * z ^ 2 + q₁ * z + q₀) / (z * (z - 1) * (z - t))) *
            deriv (fun z ↦ g (α₁ * z)) z +
          (((b₂₀ / b₂) * z - B) / (z * (z - 1) * (z - t))) * g (α₁ * z)) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp hfac).resolve_left hnz

/-- General reduction of `IsLimitHeunODESolOn` (arbitrary $b_{0,0}$) to Heun's differential
equation (HE) on open subsets of $\mathbb{C} \setminus (-\infty, 0]$ when $b_2 \neq 0$,
$b_0 \neq 0$, and $b_1^2 \neq 4 b_0 b_2$. -/
theorem exists_isHeunODESolOn_of_isLimitHeunODESolOn
    {b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ}
    (hb₂ : b₂ ≠ 0) (hb₀ : b₀ ≠ 0) (hdisc : b₁ ^ 2 ≠ 4 * b₀ * b₂)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') (hSlit : S' ⊆ Complex.slitPlane)
    (hg : IsLimitHeunODESolOn b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ g S') :
    ∃ ρ α β γ δ ε t B α₁ : ℂ, α₁ ≠ 0 ∧ t ≠ 0 ∧ t ≠ 1 ∧
      IsHeunODESolOn α β γ δ ε t B
        (fun z ↦ (α₁ * z) ^ (-ρ) * g (α₁ * z)) {z | α₁ * z ∈ S'} := by
  obtain ⟨ρ, hρ⟩ :=
    exists_cpow_elim_limitHeun_zero (b₀ := b₀) (b₀₁ := b₀₁) (b₀₀ := b₀₀) (Or.inl hb₀)
  have hgauge := (isLimitHeunODESolOn_cpow_gauge_iff ρ hS' hSlit).mp hg
  rw [hρ] at hgauge
  obtain ⟨α, β, γ, δ, ε, t, B, α₁, hα₁, ht0, ht1, hheun⟩ :=
    isHeunODESolOn_of_isLimitHeunODESolOn_zero hb₂ hb₀ hdisc hS' hgauge
  exact ⟨ρ, α, β, γ, δ, ε, t, B, α₁, hα₁, ht0, ht1, hheun⟩

/-- Reduction of the limit ODE (`b₂ = 0`, `b_{0,0} = 0`, `b₁ ≠ 0`, `b₀ ≠ 0`, `b₂₁ ≠ 0`) to the
confluent Heun differential equation (CHE). -/
theorem isConfluentHeunODESolOn_of_isLimitHeunODESolOn_zero
    {b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ : ℂ}
    (hb₁ : b₁ ≠ 0) (hb₀ : b₀ ≠ 0) (hb₂₁ : b₂₁ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') :
    IsLimitHeunODESolOn 0 b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ 0 g S' →
      ∃ α β γ δ B c : ℂ, c ≠ 0 ∧
        IsConfluentHeunODESolOn α β γ δ B (fun z ↦ g (c * z)) {z | c * z ∈ S'} := by
  intro hg
  let c : ℂ := -b₀ / b₁
  have hc0 : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb₀) hb₁
  let β : ℂ := b₀ * b₂₁ / b₁ ^ 2
  let γ : ℂ := (b₀₁ + b₀) / b₀
  let δ : ℂ := (b₂₁ * c ^ 2 + (b₁₁ + b₁) * c + (b₀₁ + b₀)) / (b₁ * c)
  let B : ℂ := b₁₀ / b₁
  let α : ℂ := -(b₂₀ * c / b₁) / β
  refine ⟨α, β, γ, δ, B, c, hc0, ?_⟩
  have hscale := isSecondOrderLinearODESolOn_comp_const_mul hS' hc0 (S := {z | c * z ∈ S'} \ {0, 1})
    (fun z hz ↦ hz.1) hg
  intro z hz
  obtain ⟨hd1, hd2, heq⟩ := hscale z hz
  refine ⟨hd1, hd2, ?_⟩
  have hz0 : z ≠ 0 := fun h ↦ hz.2 (by simp [h])
  have hz1 : z ≠ 1 := fun h ↦ hz.2 (by simp [h])
  have hnz : b₁ * c * z ^ 2 * (z - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hb₁ hc0) (pow_ne_zero 2 hz0)) (sub_ne_zero.mpr hz1)
  have hlead : (c * z) ^ 2 * (0 * (c * z) ^ 2 + b₁ * (c * z) + b₀) / c ^ 2 =
      b₁ * c * z ^ 2 * (z - 1) := by
    dsimp [c]; field_simp [hb₁]; ring
  have hmid : (c * z) * ((b₂₁ + 0) * (c * z) ^ 2 + (b₁₁ + b₁) * (c * z) + (b₀₁ + b₀)) / c =
      b₁ * c * z ^ 2 * (z - 1) * (γ / z + δ / (z - 1) - β) := by
    dsimp [γ, δ, β, c]
    field_simp [hb₁, hb₀, hz0, sub_ne_zero.mpr hz1]
    ring
  have hlow : b₂₀ * (c * z) ^ 2 + b₁₀ * (c * z) + 0 =
      b₁ * c * z ^ 2 * (z - 1) * ((-α * β * z + B) / (z * (z - 1))) := by
    dsimp [α, B, β, c]
    field_simp [hb₁, hb₀, hb₂₁, hz0, sub_ne_zero.mpr hz1]
    ring
  dsimp only at heq ⊢
  rw [hlead, hmid, hlow] at heq
  have hfac : (b₁ * c * z ^ 2 * (z - 1)) *
      (1 * deriv (deriv (fun z ↦ g (c * z))) z +
        (γ / z + δ / (z - 1) - β) * deriv (fun z ↦ g (c * z)) z +
        ((-α * β * z + B) / (z * (z - 1))) * g (c * z)) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hfac).resolve_left hnz

/-- General reduction of `IsLimitHeunODESolOn` (`b₂ = 0`, `b₁ ≠ 0`, `b₀ ≠ 0`, `b₂₁ ≠ 0`) to CHE
via a power gauge transformation $x^\rho$. -/
theorem exists_isConfluentHeunODESolOn_of_isLimitHeunODESolOn
    {b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ}
    (hb₁ : b₁ ≠ 0) (hb₀ : b₀ ≠ 0) (hb₂₁ : b₂₁ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') (hSlit : S' ⊆ Complex.slitPlane)
    (hg : IsLimitHeunODESolOn 0 b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ g S') :
    ∃ ρ α β γ δ B c : ℂ, c ≠ 0 ∧
      IsConfluentHeunODESolOn α β γ δ B
        (fun z ↦ (c * z) ^ (-ρ) * g (c * z)) {z | c * z ∈ S'} := by
  obtain ⟨ρ, hρ⟩ :=
    exists_cpow_elim_limitHeun_zero (b₀ := b₀) (b₀₁ := b₀₁) (b₀₀ := b₀₀) (Or.inl hb₀)
  have hgauge := (isLimitHeunODESolOn_cpow_gauge_iff ρ hS' hSlit).mp hg
  rw [hρ] at hgauge
  have h21 : b₂₁ + 2 * ρ * 0 = b₂₁ := by ring
  rw [h21] at hgauge
  obtain ⟨α, β, γ, δ, B, c, hc0, hche⟩ :=
    isConfluentHeunODESolOn_of_isLimitHeunODESolOn_zero hb₁ hb₀ hb₂₁ hS' hgauge
  exact ⟨ρ, α, β, γ, δ, B, c, hc0, hche⟩

/-- Reduction of the limit ODE (`b₂ = b₂₁ = 0`, `b₁ ≠ 0`, `b₀ ≠ 0`) to the reduced confluent Heun
differential equation. -/
theorem isReducedConfluentHeunODESolOn_of_isLimitHeunODESolOn
    {b₁ b₀ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ} (hb₁ : b₁ ≠ 0) (hb₀ : b₀ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') (hSlit : S' ⊆ Complex.slitPlane)
    (hg : IsLimitHeunODESolOn 0 b₁ b₀ 0 b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ g S') :
    ∃ ρ γ δ c_lin B c : ℂ, c ≠ 0 ∧
      IsReducedConfluentHeunODESolOn γ δ c_lin B
        (fun z ↦ (c * z) ^ (-ρ) * g (c * z)) {z | c * z ∈ S'} := by
  obtain ⟨ρ, hρ⟩ :=
    exists_cpow_elim_limitHeun_zero (b₀ := b₀) (b₀₁ := b₀₁) (b₀₀ := b₀₀) (Or.inl hb₀)
  have hgauge := (isLimitHeunODESolOn_cpow_gauge_iff ρ hS' hSlit).mp hg
  rw [hρ] at hgauge
  let c : ℂ := -b₀ / b₁
  have hc0 : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb₀) hb₁
  let γ : ℂ := (b₀₁ + 2 * ρ * b₀ + b₀) / b₀
  let δ : ℂ := ((b₁₁ + 2 * ρ * b₁ + b₁) * c + (b₀₁ + 2 * ρ * b₀ + b₀)) / (b₁ * c)
  let c_lin : ℂ := (ρ ^ 2 * 0 + ρ * 0 + b₂₀) * c / b₁
  let B : ℂ := (ρ ^ 2 * b₁ + ρ * b₁₁ + b₁₀) / b₁
  refine ⟨ρ, γ, δ, c_lin, B, c, hc0, ?_⟩
  have hscale := isSecondOrderLinearODESolOn_comp_const_mul hS' hc0 (S := {z | c * z ∈ S'} \ {0, 1})
    (fun z hz ↦ hz.1) hgauge
  intro z hz
  obtain ⟨hd1, hd2, heq⟩ := hscale z hz
  refine ⟨hd1, hd2, ?_⟩
  have hz0 : z ≠ 0 := fun h ↦ hz.2 (by simp [h])
  have hz1 : z ≠ 1 := fun h ↦ hz.2 (by simp [h])
  have hnz : b₁ * c * z ^ 2 * (z - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hb₁ hc0) (pow_ne_zero 2 hz0)) (sub_ne_zero.mpr hz1)
  have hlead : (c * z) ^ 2 * (0 * (c * z) ^ 2 + b₁ * (c * z) + b₀) / c ^ 2 =
      b₁ * c * z ^ 2 * (z - 1) := by
    dsimp [c]; field_simp [hb₁]; ring
  have hmid : (c * z) * ((0 + 2 * ρ * 0 + 0) * (c * z) ^ 2 +
        (b₁₁ + 2 * ρ * b₁ + b₁) * (c * z) + (b₀₁ + 2 * ρ * b₀ + b₀)) / c =
      b₁ * c * z ^ 2 * (z - 1) * (γ / z + δ / (z - 1)) := by
    dsimp [γ, δ, c]
    field_simp [hb₁, hb₀, hz0, sub_ne_zero.mpr hz1]
    ring
  have hlow : (ρ ^ 2 * 0 + ρ * 0 + b₂₀) * (c * z) ^ 2 +
        (ρ ^ 2 * b₁ + ρ * b₁₁ + b₁₀) * (c * z) + 0 =
      b₁ * c * z ^ 2 * (z - 1) * ((c_lin * z + B) / (z * (z - 1))) := by
    dsimp [c_lin, B, c]
    field_simp [hb₁, hb₀, hz0, sub_ne_zero.mpr hz1]
    ring
  dsimp only at heq ⊢
  rw [hlead, hmid, hlow] at heq
  have hfac : (b₁ * c * z ^ 2 * (z - 1)) *
      (1 * deriv (deriv (fun z ↦ (c * z) ^ (-ρ) * g (c * z))) z +
        (γ / z + δ / (z - 1)) * deriv (fun z ↦ (c * z) ^ (-ρ) * g (c * z)) z +
        ((c_lin * z + B) / (z * (z - 1))) * ((c * z) ^ (-ρ) * g (c * z))) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hfac).resolve_left hnz

/-- Reduction of the limit ODE (`b₂ = b₁ = b₀₀ = 0`, `b₀ ≠ 0`, `b₂₁ ≠ 0`) to the biconfluent Heun
differential equation (BHE). -/
theorem isBiconfluentHeunODESolOn_of_isLimitHeunODESolOn_zero
    {b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ : ℂ} (hb₀ : b₀ ≠ 0) (hb₂₁ : b₂₁ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') :
    IsLimitHeunODESolOn 0 0 b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ 0 g S' →
      ∃ α γ δ B c : ℂ, c ≠ 0 ∧
        IsBiconfluentHeunODESolOn α γ δ B (fun z ↦ g (c * z)) {z | c * z ∈ S'} := by
  intro hg
  obtain ⟨c, hc⟩ := Complex.isSquare (-b₀ / b₂₁)
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hc
    exact hb₀ (neg_eq_zero.mp ((div_eq_zero_iff.mp hc).resolve_right hb₂₁))
  let δ : ℂ := -(b₁₁ * c / b₀)
  let γ : ℂ := (b₀₁ + b₀) / b₀
  let α : ℂ := -(b₂₀ * c ^ 2 / b₀)
  let B : ℂ := b₁₀ * c / b₀
  refine ⟨α, γ, δ, B, c, hc0, ?_⟩
  have hscale := isSecondOrderLinearODESolOn_comp_const_mul hS' hc0 (S := {z | c * z ∈ S'} \ {0})
    (fun z hz ↦ hz.1) hg
  intro z hz
  obtain ⟨hd1, hd2, heq⟩ := hscale z hz
  refine ⟨hd1, hd2, ?_⟩
  have hz0 : z ≠ 0 := fun h ↦ hz.2 (by simp [h])
  have hnz : b₀ * z ^ 2 ≠ 0 := mul_ne_zero hb₀ (pow_ne_zero 2 hz0)
  have hc2 : b₂₁ * c ^ 2 = -b₀ := by
    rw [sq, ← hc]
    field_simp [hb₂₁]
  have hlead : (c * z) ^ 2 * (0 * (c * z) ^ 2 + 0 * (c * z) + b₀) / c ^ 2 = b₀ * z ^ 2 := by
    field_simp [hc0]; ring
  have hmid : (c * z) * ((b₂₁ + 0) * (c * z) ^ 2 + (b₁₁ + 0) * (c * z) + (b₀₁ + b₀)) / c =
      b₀ * z ^ 2 * (-z - δ + γ / z) := by
    dsimp [δ, γ]
    have hmid' : (c * z) * ((b₂₁ + 0) * (c * z) ^ 2 + (b₁₁ + 0) * (c * z) + (b₀₁ + b₀)) / c =
        (b₂₁ * c ^ 2) * z ^ 3 + b₁₁ * c * z ^ 2 + (b₀₁ + b₀) * z := by
      field_simp [hc0]; ring
    rw [hmid', hc2]
    field_simp [hb₀, hz0]
    ring
  have hlow : b₂₀ * (c * z) ^ 2 + b₁₀ * (c * z) + 0 = b₀ * z ^ 2 * (-α + B / z) := by
    dsimp [α, B]
    field_simp [hb₀, hz0]
    ring
  dsimp only at heq ⊢
  rw [hlead, hmid, hlow] at heq
  have hfac : (b₀ * z ^ 2) *
      (1 * deriv (deriv (fun z ↦ g (c * z))) z +
        (-z - δ + γ / z) * deriv (fun z ↦ g (c * z)) z +
        (-α + B / z) * g (c * z)) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hfac).resolve_left hnz

/-- General reduction of `IsLimitHeunODESolOn` (`b₂ = b₁ = 0`, `b₀ ≠ 0`, `b₂₁ ≠ 0`) to BHE via
a power gauge transformation $x^\rho$. -/
theorem exists_isBiconfluentHeunODESolOn_of_isLimitHeunODESolOn
    {b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ} (hb₀ : b₀ ≠ 0) (hb₂₁ : b₂₁ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') (hSlit : S' ⊆ Complex.slitPlane)
    (hg : IsLimitHeunODESolOn 0 0 b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ g S') :
    ∃ ρ α γ δ B c : ℂ, c ≠ 0 ∧
      IsBiconfluentHeunODESolOn α γ δ B
        (fun z ↦ (c * z) ^ (-ρ) * g (c * z)) {z | c * z ∈ S'} := by
  obtain ⟨ρ, hρ⟩ :=
    exists_cpow_elim_limitHeun_zero (b₀ := b₀) (b₀₁ := b₀₁) (b₀₀ := b₀₀) (Or.inl hb₀)
  have hgauge := (isLimitHeunODESolOn_cpow_gauge_iff ρ hS' hSlit).mp hg
  rw [hρ] at hgauge
  have h21 : b₂₁ + 2 * ρ * 0 = b₂₁ := by ring
  rw [h21] at hgauge
  obtain ⟨α, γ, δ, B, c, hc0, hbhe⟩ :=
    isBiconfluentHeunODESolOn_of_isLimitHeunODESolOn_zero hb₀ hb₂₁ hS' hgauge
  exact ⟨ρ, α, γ, δ, B, c, hc0, hbhe⟩

/-- Reduction of the limit ODE (`b₂ = b₀ = b₀₀ = 0`, `b₁ ≠ 0`, `b₂₁ ≠ 0`) to the doubly confluent
Heun differential equation (DHE). -/
theorem isDoublyConfluentHeunODESolOn_of_isLimitHeunODESolOn_zero
    {b₁ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ : ℂ} (hb₁ : b₁ ≠ 0) (hb₂₁ : b₂₁ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') :
    IsLimitHeunODESolOn 0 b₁ 0 b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ 0 g S' →
      ∃ α γ δ B c : ℂ, c ≠ 0 ∧
        IsDoublyConfluentHeunODESolOn α γ δ B (fun z ↦ g (c * z)) {z | c * z ∈ S'} := by
  intro hg
  let c : ℂ := -b₁ / b₂₁
  have hc0 : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb₁) hb₂₁
  let γ : ℂ := -(b₁₁ + b₁) / b₁
  let δ : ℂ := -(b₀₁ / (b₁ * c))
  let α : ℂ := -(b₂₀ * c / b₁)
  let B : ℂ := b₁₀ / b₁
  refine ⟨α, γ, δ, B, c, hc0, ?_⟩
  have hscale := isSecondOrderLinearODESolOn_comp_const_mul hS' hc0 (S := {z | c * z ∈ S'} \ {0})
    (fun z hz ↦ hz.1) hg
  intro z hz
  obtain ⟨hd1, hd2, heq⟩ := hscale z hz
  refine ⟨hd1, hd2, ?_⟩
  have hz0 : z ≠ 0 := fun h ↦ hz.2 (by simp [h])
  have hnz : b₁ * c * z ^ 3 ≠ 0 := mul_ne_zero (mul_ne_zero hb₁ hc0) (pow_ne_zero 3 hz0)
  have hlead : (c * z) ^ 2 * (0 * (c * z) ^ 2 + b₁ * (c * z) + 0) / c ^ 2 = b₁ * c * z ^ 3 := by
    field_simp [hc0]; ring
  have hmid : (c * z) * ((b₂₁ + 0) * (c * z) ^ 2 + (b₁₁ + b₁) * (c * z) + (b₀₁ + 0)) / c =
      b₁ * c * z ^ 3 * (-1 - γ / z - δ / z ^ 2) := by
    dsimp [γ, δ, c]
    field_simp [hb₁, hb₂₁, hz0]
    ring
  have hlow : b₂₀ * (c * z) ^ 2 + b₁₀ * (c * z) + 0 =
      b₁ * c * z ^ 3 * (-α / z + B / z ^ 2) := by
    dsimp [α, B, c]
    field_simp [hb₁, hb₂₁, hz0]
    ring
  dsimp only at heq ⊢
  rw [hlead, hmid, hlow] at heq
  have hfac : (b₁ * c * z ^ 3) *
      (1 * deriv (deriv (fun z ↦ g (c * z))) z +
        (-1 - γ / z - δ / z ^ 2) * deriv (fun z ↦ g (c * z)) z +
        (-α / z + B / z ^ 2) * g (c * z)) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hfac).resolve_left hnz

/-- General reduction of `IsLimitHeunODESolOn` (`b₂ = b₀ = 0`, `b₁ ≠ 0`, `b₂₁ ≠ 0`, `b₀₁ ≠ 0`) to
DHE via the power gauge transformation with $\rho = -b_{0,0} / b_{0,1}$. Notice that
$b_{0,1} \neq 0$ is essential when $b_{0,0} \neq 0$
(`not_exists_cpow_elim_limitHeun_of_b0_zero_of_b01_zero`). -/
theorem exists_isDoublyConfluentHeunODESolOn_of_isLimitHeunODESolOn
    {b₁ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ} (hb₁ : b₁ ≠ 0) (hb₂₁ : b₂₁ ≠ 0) (hb₀₁ : b₀₁ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') (hSlit : S' ⊆ Complex.slitPlane)
    (hg : IsLimitHeunODESolOn 0 b₁ 0 b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ g S') :
    ∃ ρ α γ δ B c : ℂ, c ≠ 0 ∧
      IsDoublyConfluentHeunODESolOn α γ δ B
        (fun z ↦ (c * z) ^ (-ρ) * g (c * z)) {z | c * z ∈ S'} := by
  obtain ⟨ρ, hρ⟩ :=
    exists_cpow_elim_limitHeun_zero (b₀ := 0) (b₀₁ := b₀₁) (b₀₀ := b₀₀) (Or.inr hb₀₁)
  have hgauge := (isLimitHeunODESolOn_cpow_gauge_iff ρ hS' hSlit).mp hg
  rw [hρ] at hgauge
  have h21 : b₂₁ + 2 * ρ * 0 = b₂₁ := by ring
  rw [h21] at hgauge
  obtain ⟨α, γ, δ, B, c, hc0, hdhe⟩ :=
    isDoublyConfluentHeunODESolOn_of_isLimitHeunODESolOn_zero hb₁ hb₂₁ hS' hgauge
  exact ⟨ρ, α, γ, δ, B, c, hc0, hdhe⟩

/-- Reduction of the singly-reduced limit ODE (`b₂ = b₀ = b₀₀ = 0`, `b₁ ≠ 0`, and
`b₂₁ = 0` or `b₀₁ = 0`) to `IsReducedDoublyConfluentHeunODESolOn`. -/
theorem isReducedDoublyConfluentHeunODESolOn_of_isLimitHeunODESolOn_zero
    {b₁ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ : ℂ} (hb₁ : b₁ ≠ 0) (hred : b₂₁ = 0 ∨ b₀₁ = 0)
    {g : ℂ → ℂ} {S' : Set ℂ} :
    IsLimitHeunODESolOn 0 b₁ 0 b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ 0 g S' →
      ∃ c₀ γ δ c₁ B : ℂ,
        IsReducedDoublyConfluentHeunODESolOn c₀ γ δ c₁ B g S' := by
  intro hg
  refine ⟨b₂₁ / b₁, -((b₁₁ + b₁) / b₁), -(b₀₁ / b₁), b₂₀ / b₁, b₁₀ / b₁, ?_, fun x hx ↦ ?_⟩
  · rcases hred with h21 | h01
    · left; simp [h21]
    · right; simp [h01]
  · obtain ⟨hd1, hd2, heq⟩ := hg x hx.1
    refine ⟨hd1, hd2, ?_⟩
    have hx0 : x ≠ 0 := fun h ↦ hx.2 (by simp [h])
    have hnz : b₁ * x ^ 3 ≠ 0 := mul_ne_zero hb₁ (pow_ne_zero 3 hx0)
    have hfac : (b₁ * x ^ 3) *
        (1 * deriv (deriv g) x +
          (b₂₁ / b₁ - -((b₁₁ + b₁) / b₁) / x - -(b₀₁ / b₁) / x ^ 2) * deriv g x +
          (b₂₀ / b₁ / x + b₁₀ / b₁ / x ^ 2) * g x) = 0 := by
      have hrew : (b₁ * x ^ 3) *
          (1 * deriv (deriv g) x +
            (b₂₁ / b₁ - -((b₁₁ + b₁) / b₁) / x - -(b₀₁ / b₁) / x ^ 2) * deriv g x +
            (b₂₀ / b₁ / x + b₁₀ / b₁ / x ^ 2) * g x) =
          x ^ 2 * (0 * x ^ 2 + b₁ * x + 0) * deriv (deriv g) x +
            x * ((b₂₁ + 0) * x ^ 2 + (b₁₁ + b₁) * x + (b₀₁ + 0)) * deriv g x +
            (b₂₀ * x ^ 2 + b₁₀ * x + 0) * g x := by
        field_simp [hb₁, hx0]; ring
      rw [hrew]; exact heq
    exact (mul_eq_zero.mp hfac).resolve_left hnz

/-- Reduction of the doubly-reduced limit ODE (`b₂ = b₂₁ = b₀ = b₀₁ = b₀₀ = 0`, `b₁ ≠ 0`) to
`IsDoublyReducedDoublyConfluentHeunODESolOn`. -/
theorem isDoublyReducedDoublyConfluentHeunODESolOn_of_isLimitHeunODESolOn_zero
    {b₁ b₁₁ b₂₀ b₁₀ : ℂ} (hb₁ : b₁ ≠ 0) {g : ℂ → ℂ} {S' : Set ℂ} :
    IsLimitHeunODESolOn 0 b₁ 0 0 b₁₁ 0 b₂₀ b₁₀ 0 g S' →
      IsDoublyReducedDoublyConfluentHeunODESolOn
        (-((b₁₁ + b₁) / b₁)) (b₂₀ / b₁) (b₁₀ / b₁) g S' := fun hg x hx ↦ by
  obtain ⟨hd1, hd2, heq⟩ := hg x hx.1
  refine ⟨hd1, hd2, ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ hx.2 (by simp [h])
  have hnz : b₁ * x ^ 3 ≠ 0 := mul_ne_zero hb₁ (pow_ne_zero 3 hx0)
  have hfac : (b₁ * x ^ 3) *
      (1 * deriv (deriv g) x +
        (-(-((b₁₁ + b₁) / b₁) / x)) * deriv g x +
        (b₂₀ / b₁ / x + b₁₀ / b₁ / x ^ 2) * g x) = 0 := by
    have hrew : (b₁ * x ^ 3) *
        (1 * deriv (deriv g) x +
          (-(-((b₁₁ + b₁) / b₁) / x)) * deriv g x +
          (b₂₀ / b₁ / x + b₁₀ / b₁ / x ^ 2) * g x) =
        x ^ 2 * (0 * x ^ 2 + b₁ * x + 0) * deriv (deriv g) x +
          x * ((0 + 0) * x ^ 2 + (b₁₁ + b₁) * x + (0 + 0)) * deriv g x +
          (b₂₀ * x ^ 2 + b₁₀ * x + 0) * g x := by
      field_simp [hb₁, hx0]; ring
    rw [hrew]; exact heq
  exact (mul_eq_zero.mp hfac).resolve_left hnz

end HeunODEReductions

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: $y(z) = z$ solves Heun's differential equation with
$(\alpha, \beta, \gamma, \delta, \epsilon, t, B) = (0, -1, 0, 0, 0, 2, 0)$ on
$\mathbb{C} \setminus \{0, 1, 2\}$. -/
theorem exists_isHeunODESolOn_witness :
    IsHeunODESolOn 0 (-1) 0 0 0 2 0 id Set.univ := by
  refine ⟨by norm_num, fun z _ ↦ ⟨differentiableAt_id, ?_, ?_⟩⟩
  · have hdid : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := by ext w; exact deriv_id w
    rw [hdid]
    exact differentiableAt_const 1
  · have hdid : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := by ext w; exact deriv_id w
    rw [hdid, deriv_const]
    simp

/-- Sharpness witness: $y(z) = z$ does not solve CHE with $(\alpha, \beta, \gamma, \delta, B) =
(0, 1, 0, 0, 0)$ on $\mathbb{C} \setminus \{0, 1\}$. -/
theorem not_isConfluentHeunODESolOn_witness :
    ¬ IsConfluentHeunODESolOn 0 1 0 0 0 id Set.univ := by
  intro h
  obtain ⟨_, _, h2⟩ := h 2 ⟨Set.mem_univ 2, by simp⟩
  have hdid : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := by ext w; exact deriv_id w
  rw [hdid, deriv_const] at h2
  norm_num at h2

end Witnesses

end ODE
