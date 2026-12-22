module

public import PaperLib.Analysis.PDE.SemilinearParabolicODE.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Forcing Regularity and Classical Solutions for Coupled Parabolic--ODE Systems

Coupled forcing regularity predicates and classical solution theory on $[t_0, T)$
($T \in (t_0, \infty]$) for one-dimensional semilinear parabolic--ODE systems on $(0, l)$ ($l > 0$):
$$\partial_t x = a^2 \partial_{zz} x + f_1(t, x, y), \qquad
  \dot{y} = c^2 y + f_2(t, x, y), \qquad x(0, t) = x(l, t) = 0.$$

All declarations in this file are proved under standard Lean axioms.

## Main declarations

* `SemilinearParabolicODE.IsLocHolderLocLipCoupledOn`: local Hölder-in-time and local
  Lipschitz-in-state regularity of $(f_1, f_2)$ on $I \subseteq \mathbb{R}$, with `mono` and
  `shift_iff`.
* `SemilinearParabolicODE.IsBoundedOnBoundedCoupledOn`: boundedness on bounded sets on
  $I \subseteq \mathbb{R}$, with `mono` and `shift_iff`.
* `SemilinearParabolicODE.IsClassicalCoupledParabolicODESol`: classical solution predicate on
  $[t_0, T)$ with $C([t_0, T); H_0^1(0, l)) \cap C^1((t_0, T); H_0^1(0, l))$ regularity, spatial
  $H^2(0, l) \cap H_0^1(0, l)$ regularity, and horizon-restriction, subinterval-restart,
  time-shift, and congruence invariances.

## References

* Sergey Dashkovskiy, Vitalii Slynko, *Dwell-time stability conditions for infinite dimensional
  impulsive systems*, arXiv:2106.11224 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace SemilinearParabolicODE

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Real Topology

/-! ### 1. Coupled Parabolic--ODE Forcing Regularity -/

section ForcingRegularity

/-- Local Hölder-in-time and local Lipschitz-in-state regularity on `I ⊆ ℝ` for coupled
parabolic--ODE forcing `(f₁, f₂) : ℝ × H₀¹(0, l) × ℝ → H₀¹(0, l) × ℝ`. -/
def IsLocHolderLocLipCoupledOn (l : ℝ) (I : Set ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ) : Prop :=
  ∀ tStar ∈ I, ∀ (xStar : DirichletH10Space l) (yStar : ℝ),
    ∃ ρ > (0 : ℝ), ∃ L : ℝ, 0 ≤ L ∧ ∃ ν ∈ Set.Ioc (0 : ℝ) 1,
      ∀ t₁ ∈ I, ∀ t₂ ∈ I, ∀ x₁ x₂ : DirichletH10Space l, ∀ y₁ y₂ : ℝ,
        |t₁ - tStar| < ρ → ‖x₁ - xStar‖ < ρ → |y₁ - yStar| < ρ →
        |t₂ - tStar| < ρ → ‖x₂ - xStar‖ < ρ → |y₂ - yStar| < ρ →
          ‖f₁ t₁ x₁ y₁ - f₁ t₂ x₂ y₂‖ + |f₂ t₁ x₁ y₁ - f₂ t₂ x₂ y₂| ≤
            L * (|t₁ - t₂| ^ ν + ‖x₁ - x₂‖ + |y₁ - y₂|)

/-- Definitional equality for `SemilinearParabolicODE.IsLocHolderLocLipCoupledOn`. -/
theorem isLocHolderLocLipCoupledOn_def (l : ℝ) (I : Set ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ) :
    IsLocHolderLocLipCoupledOn l I f₁ f₂ =
      (∀ tStar ∈ I, ∀ (xStar : DirichletH10Space l) (yStar : ℝ),
        ∃ ρ > (0 : ℝ), ∃ L : ℝ, 0 ≤ L ∧ ∃ ν ∈ Set.Ioc (0 : ℝ) 1,
          ∀ t₁ ∈ I, ∀ t₂ ∈ I, ∀ x₁ x₂ : DirichletH10Space l, ∀ y₁ y₂ : ℝ,
            |t₁ - tStar| < ρ → ‖x₁ - xStar‖ < ρ → |y₁ - yStar| < ρ →
            |t₂ - tStar| < ρ → ‖x₂ - xStar‖ < ρ → |y₂ - yStar| < ρ →
              ‖f₁ t₁ x₁ y₁ - f₁ t₂ x₂ y₂‖ + |f₂ t₁ x₁ y₁ - f₂ t₂ x₂ y₂| ≤
                L * (|t₁ - t₂| ^ ν + ‖x₁ - x₂‖ + |y₁ - y₂|)) :=
  by rfl

@[simp, grind =]
theorem isLocHolderLocLipCoupledOn_iff (l : ℝ) (I : Set ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ) :
    IsLocHolderLocLipCoupledOn l I f₁ f₂ ↔
      ∀ tStar ∈ I, ∀ (xStar : DirichletH10Space l) (yStar : ℝ),
        ∃ ρ > (0 : ℝ), ∃ L : ℝ, 0 ≤ L ∧ ∃ ν ∈ Set.Ioc (0 : ℝ) 1,
          ∀ t₁ ∈ I, ∀ t₂ ∈ I, ∀ x₁ x₂ : DirichletH10Space l, ∀ y₁ y₂ : ℝ,
            |t₁ - tStar| < ρ → ‖x₁ - xStar‖ < ρ → |y₁ - yStar| < ρ →
            |t₂ - tStar| < ρ → ‖x₂ - xStar‖ < ρ → |y₂ - yStar| < ρ →
              ‖f₁ t₁ x₁ y₁ - f₁ t₂ x₂ y₂‖ + |f₂ t₁ x₁ y₁ - f₂ t₂ x₂ y₂| ≤
                L * (|t₁ - t₂| ^ ν + ‖x₁ - x₂‖ + |y₁ - y₂|) :=
  by exact Iff.rfl

/-- Subset monotonicity of `IsLocHolderLocLipCoupledOn`. -/
theorem IsLocHolderLocLipCoupledOn.mono {l : ℝ} {I J : Set ℝ}
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf : IsLocHolderLocLipCoupledOn l J f₁ f₂) (hIJ : I ⊆ J) :
    IsLocHolderLocLipCoupledOn l I f₁ f₂ := by
  intro tStar htStar xStar yStar
  obtain ⟨ρ, hρ, L, hL, ν, hν, hbd⟩ := hf tStar (hIJ htStar) xStar yStar
  exact ⟨ρ, hρ, L, hL, ν, hν, fun t₁ ht₁ t₂ ht₂ x₁ x₂ y₁ y₂ ht₁d hx₁d hy₁d ht₂d hx₂d hy₂d ↦
    hbd t₁ (hIJ ht₁) t₂ (hIJ ht₂) x₁ x₂ y₁ y₂ ht₁d hx₁d hy₁d ht₂d hx₂d hy₂d⟩

/-- Time-shift invariance of `IsLocHolderLocLipCoupledOn`. -/
theorem isLocHolderLocLipCoupledOn_shift_iff {l : ℝ} (I : Set ℝ) (τ : ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ) :
    IsLocHolderLocLipCoupledOn l ((fun s ↦ s + τ) ⁻¹' I)
        (fun s x y ↦ f₁ (s + τ) x y) (fun s x y ↦ f₂ (s + τ) x y) ↔
      IsLocHolderLocLipCoupledOn l I f₁ f₂ := by
  constructor
  · intro hf tStar htStar xStar yStar
    obtain ⟨ρ, hρ, L, hL, ν, hν, hbd⟩ := hf (tStar - τ) (by simpa using htStar) xStar yStar
    refine ⟨ρ, hρ, L, hL, ν, hν, fun t₁ ht₁ t₂ ht₂ x₁ x₂ y₁ y₂ h1t h1x h1y h2t h2x h2y ↦ ?_⟩
    have h := hbd (t₁ - τ) (by simpa using ht₁) (t₂ - τ) (by simpa using ht₂) x₁ x₂ y₁ y₂
      (by simpa [sub_sub] using h1t) h1x h1y (by simpa [sub_sub] using h2t) h2x h2y
    simpa [show (t₁ - τ) - (t₂ - τ) = t₁ - t₂ by ring] using h
  · intro hf sStar hsStar xStar yStar
    obtain ⟨ρ, hρ, L, hL, ν, hν, hbd⟩ := hf (sStar + τ) hsStar xStar yStar
    refine ⟨ρ, hρ, L, hL, ν, hν, fun s₁ hs₁ s₂ hs₂ x₁ x₂ y₁ y₂ h1s h1x h1y h2s h2x h2y ↦ ?_⟩
    have h := hbd (s₁ + τ) hs₁ (s₂ + τ) hs₂ x₁ x₂ y₁ y₂
      (by simpa [show s₁ + τ - (sStar + τ) = s₁ - sStar by ring] using h1s) h1x h1y
      (by simpa [show s₂ + τ - (sStar + τ) = s₂ - sStar by ring] using h2s) h2x h2y
    simpa [show (s₁ + τ) - (s₂ + τ) = s₁ - s₂ by ring] using h

/-- Boundedness on bounded sets on `I ⊆ ℝ` for coupled forcing `(f₁, f₂)`. -/
def IsBoundedOnBoundedCoupledOn (l : ℝ) (I : Set ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ) : Prop :=
  ∀ T₁ T₂ R : ℝ, 0 ≤ R →
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ I ∩ Set.Icc T₁ T₂, ∀ x : DirichletH10Space l, ‖x‖ ≤ R →
        ∀ y : ℝ, |y| ≤ R → ‖f₁ t x y‖ + |f₂ t x y| ≤ M

/-- Definitional equality for `SemilinearParabolicODE.IsBoundedOnBoundedCoupledOn`. -/
theorem isBoundedOnBoundedCoupledOn_def (l : ℝ) (I : Set ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ) :
    IsBoundedOnBoundedCoupledOn l I f₁ f₂ =
      (∀ T₁ T₂ R : ℝ, 0 ≤ R →
        ∃ M : ℝ, 0 ≤ M ∧
          ∀ t ∈ I ∩ Set.Icc T₁ T₂, ∀ x : DirichletH10Space l, ‖x‖ ≤ R →
            ∀ y : ℝ, |y| ≤ R → ‖f₁ t x y‖ + |f₂ t x y| ≤ M) :=
  by rfl

@[simp, grind =]
theorem isBoundedOnBoundedCoupledOn_iff (l : ℝ) (I : Set ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ) :
    IsBoundedOnBoundedCoupledOn l I f₁ f₂ ↔
      ∀ T₁ T₂ R : ℝ, 0 ≤ R →
        ∃ M : ℝ, 0 ≤ M ∧
          ∀ t ∈ I ∩ Set.Icc T₁ T₂, ∀ x : DirichletH10Space l, ‖x‖ ≤ R →
            ∀ y : ℝ, |y| ≤ R → ‖f₁ t x y‖ + |f₂ t x y| ≤ M :=
  by exact Iff.rfl

/-- Subset monotonicity of `IsBoundedOnBoundedCoupledOn`. -/
theorem IsBoundedOnBoundedCoupledOn.mono {l : ℝ} {I J : Set ℝ}
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf : IsBoundedOnBoundedCoupledOn l J f₁ f₂) (hIJ : I ⊆ J) :
    IsBoundedOnBoundedCoupledOn l I f₁ f₂ := by
  intro T₁ T₂ R hR
  obtain ⟨M, hM, hbd⟩ := hf T₁ T₂ R hR
  exact ⟨M, hM, fun t ⟨htI, htT⟩ x hx y hy ↦ hbd t ⟨hIJ htI, htT⟩ x hx y hy⟩

/-- Time-shift invariance of `IsBoundedOnBoundedCoupledOn`. -/
theorem isBoundedOnBoundedCoupledOn_shift_iff {l : ℝ} (I : Set ℝ) (τ : ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ) :
    IsBoundedOnBoundedCoupledOn l ((fun s ↦ s + τ) ⁻¹' I)
        (fun s x y ↦ f₁ (s + τ) x y) (fun s x y ↦ f₂ (s + τ) x y) ↔
      IsBoundedOnBoundedCoupledOn l I f₁ f₂ := by
  constructor
  · intro hf T₁ T₂ R hR
    obtain ⟨M, hM, hbd⟩ := hf (T₁ - τ) (T₂ - τ) R hR
    refine ⟨M, hM, fun t ⟨htI, htT₁, htT₂⟩ x hx y hy ↦ ?_⟩
    exact hbd (t - τ) ⟨by simpa using htI, by linarith, by linarith⟩ x hx y hy
      |> fun h ↦ by simpa using h
  · intro hf S₁ S₂ R hR
    obtain ⟨M, hM, hbd⟩ := hf (S₁ + τ) (S₂ + τ) R hR
    refine ⟨M, hM, fun s ⟨hsI, hsS₁, hsS₂⟩ x hx y hy ↦ ?_⟩
    exact hbd (s + τ) ⟨hsI, by linarith, by linarith⟩ x hx y hy

end ForcingRegularity

/-! ### 2. Classical Coupled Parabolic--ODE Solutions and Invariances -/

section ClassicalSolutions

private lemma isOpen_spoOpen (t₀ : ℝ) (T : WithTop ℝ) :
    IsOpen {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T} := by
  cases T with
  | top =>
    have heq : {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < (⊤ : WithTop ℝ)} = Set.Ioi t₀ := by
      ext t; simp [Set.mem_Ioi]
    rw [heq]; exact isOpen_Ioi
  | coe t₁ =>
    have heq : {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < (t₁ : WithTop ℝ)} = Set.Ioo t₀ t₁ := by
      ext t; simp [Set.mem_Ioo]
    rw [heq]; exact isOpen_Ioo

/-- Classical solution of the coupled parabolic--ODE system
$\partial_t x = a^2 \partial_{zz} x + f_1(t, x, y)$, $\dot{y} = c^2 y + f_2(t, x, y)$
with homogeneous Dirichlet boundary conditions on $[t_0, T)$ ($T \in (t_0, \infty]$) and initial
datum $(x_0, y_0) \in H_0^1(0, l) \times \mathbb{R}$. -/
def IsClassicalCoupledParabolicODESol (l a c t₀ : ℝ) (T : WithTop ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ)
    (x₀ : DirichletH10Space l) (y₀ : ℝ)
    (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ) : Prop :=
  (t₀ : WithTop ℝ) < T ∧
    x t₀ = x₀ ∧ y t₀ = y₀ ∧
    ContinuousOn x {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} ∧
    ContDiffOn ℝ 1 x {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T} ∧
    ContinuousOn y {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} ∧
    ContDiffOn ℝ 1 y {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T} ∧
    ∀ t : ℝ, t₀ < t → (t : WithTop ℝ) < T →
      ∃ w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2,
        ((x t).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w ∧
        dirichletH10ToL2L l (deriv x t) =
          a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w) +
            dirichletH10ToL2L l (f₁ t (x t) (y t)) ∧
        deriv y t = c ^ 2 * y t + f₂ t (x t) (y t)

/-- Definitional equality for `SemilinearParabolicODE.IsClassicalCoupledParabolicODESol`. -/
theorem isClassicalCoupledParabolicODESol_def (l a c t₀ : ℝ) (T : WithTop ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ)
    (x₀ : DirichletH10Space l) (y₀ : ℝ)
    (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ) :
    IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y =
      ((t₀ : WithTop ℝ) < T ∧
        x t₀ = x₀ ∧ y t₀ = y₀ ∧
        ContinuousOn x {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} ∧
        ContDiffOn ℝ 1 x {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T} ∧
        ContinuousOn y {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} ∧
        ContDiffOn ℝ 1 y {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T} ∧
        ∀ t : ℝ, t₀ < t → (t : WithTop ℝ) < T →
          ∃ w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2,
            ((x t).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w ∧
            dirichletH10ToL2L l (deriv x t) =
              a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w) +
                dirichletH10ToL2L l (f₁ t (x t) (y t)) ∧
            deriv y t = c ^ 2 * y t + f₂ t (x t) (y t)) :=
  by rfl

@[simp, grind =]
theorem isClassicalCoupledParabolicODESol_iff (l a c t₀ : ℝ) (T : WithTop ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ)
    (x₀ : DirichletH10Space l) (y₀ : ℝ)
    (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ) :
    IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y ↔
      (t₀ : WithTop ℝ) < T ∧
        x t₀ = x₀ ∧ y t₀ = y₀ ∧
        ContinuousOn x {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} ∧
        ContDiffOn ℝ 1 x {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T} ∧
        ContinuousOn y {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} ∧
        ContDiffOn ℝ 1 y {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T} ∧
        ∀ t : ℝ, t₀ < t → (t : WithTop ℝ) < T →
          ∃ w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2,
            ((x t).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w ∧
            dirichletH10ToL2L l (deriv x t) =
              a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w) +
                dirichletH10ToL2L l (f₁ t (x t) (y t)) ∧
            deriv y t = c ^ 2 * y t + f₂ t (x t) (y t) :=
  by exact Iff.rfl

section ClassicalProjections

variable {l a c t₀ : ℝ} {T : WithTop ℝ}
  {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
  {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
  {x₀ : DirichletH10Space l} {y₀ : ℝ}
  {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}

theorem IsClassicalCoupledParabolicODESol.lt_horizon
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y) :
    (t₀ : WithTop ℝ) < T := h.1

theorem IsClassicalCoupledParabolicODESol.init_x
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y) :
    x t₀ = x₀ := h.2.1

theorem IsClassicalCoupledParabolicODESol.init_y
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y) :
    y t₀ = y₀ := h.2.2.1

theorem IsClassicalCoupledParabolicODESol.continuousOn_x
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y) :
    ContinuousOn x {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} := h.2.2.2.1

theorem IsClassicalCoupledParabolicODESol.contDiffOn_x
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y) :
    ContDiffOn ℝ 1 x {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T} := h.2.2.2.2.1

theorem IsClassicalCoupledParabolicODESol.continuousOn_y
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y) :
    ContinuousOn y {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} := h.2.2.2.2.2.1

theorem IsClassicalCoupledParabolicODESol.contDiffOn_y
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y) :
    ContDiffOn ℝ 1 y {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T} := h.2.2.2.2.2.2.1

/-- Fréchet time differentiability of the `H₀¹(0, l)` component at every `t ∈ (t₀, T)`. -/
theorem IsClassicalCoupledParabolicODESol.hasDerivAt_x
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y)
    {t : ℝ} (ht₀ : t₀ < t) (htT : (t : WithTop ℝ) < T) :
    HasDerivAt x (deriv x t) t :=
  (((h.contDiffOn_x t ⟨ht₀, htT⟩).contDiffAt
    ((isOpen_spoOpen t₀ T).mem_nhds ⟨ht₀, htT⟩)).differentiableAt one_ne_zero).hasDerivAt

/-- Classical time differentiability of the scalar ODE component at every `t ∈ (t₀, T)`. -/
theorem IsClassicalCoupledParabolicODESol.hasDerivAt_y
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y)
    {t : ℝ} (ht₀ : t₀ < t) (htT : (t : WithTop ℝ) < T) :
    HasDerivAt y (deriv y t) t :=
  (((h.contDiffOn_y t ⟨ht₀, htT⟩).contDiffAt
    ((isOpen_spoOpen t₀ T).mem_nhds ⟨ht₀, htT⟩)).differentiableAt one_ne_zero).hasDerivAt

/-- Extracting `H²(0, l) ∩ H₀¹(0, l)` spatial regularity and the coupled evolution equations
at `t ∈ (t₀, T)`. -/
theorem IsClassicalCoupledParabolicODESol.evolution_at
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y)
    {t : ℝ} (ht₀ : t₀ < t) (htT : (t : WithTop ℝ) < T) :
    ∃ w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2,
      ((x t).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w ∧
      dirichletH10ToL2L l (deriv x t) =
        a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w) +
          dirichletH10ToL2L l (f₁ t (x t) (y t)) ∧
      deriv y t = c ^ 2 * y t + f₂ t (x t) (y t) :=
  h.2.2.2.2.2.2.2 t ht₀ htT

/-- **Horizon restriction**: a classical solution on `[t₀, T)` restricts to a classical solution
on `[t₀, T')` for every `(t₀ : WithTop ℝ) < T' ≤ T`. -/
theorem IsClassicalCoupledParabolicODESol.mono
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y)
    {T' : WithTop ℝ} (ht₀ : (t₀ : WithTop ℝ) < T') (hT' : T' ≤ T) :
    IsClassicalCoupledParabolicODESol l a c t₀ T' f₁ f₂ x₀ y₀ x y :=
  ⟨ht₀, h.init_x, h.init_y,
    h.continuousOn_x.mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_le hT'⟩,
    h.contDiffOn_x.mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_le hT'⟩,
    h.continuousOn_y.mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_le hT'⟩,
    h.contDiffOn_y.mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_le hT'⟩,
    fun _ h1 h2 ↦ h.evolution_at h1 (h2.trans_le hT')⟩

/-- **Global classical solution characterization**: `(x, y)` solves on `[t₀, ∞)` if and only if
it solves on `[t₀, T₁)` for every finite `T₁ > t₀`. -/
theorem isClassicalCoupledParabolicODESol_top_iff (l a c t₀ : ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ)
    (x₀ : DirichletH10Space l) (y₀ : ℝ)
    (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ) :
    IsClassicalCoupledParabolicODESol l a c t₀ ⊤ f₁ f₂ x₀ y₀ x y ↔
      ∀ T₁ : ℝ, t₀ < T₁ →
        IsClassicalCoupledParabolicODESol l a c t₀ (T₁ : WithTop ℝ) f₁ f₂ x₀ y₀ x y := by
  constructor
  · intro h T₁ hT₁
    exact h.mono (WithTop.coe_lt_coe.mpr hT₁) le_top
  · intro hall
    have h1 := hall (t₀ + 1) (lt_add_one t₀)
    have hcont_x : ContinuousOn x {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < (⊤ : WithTop ℝ)} := by
      intro t ⟨ht₀, _⟩
      have hT₁ := (hall (t + 1) (lt_of_le_of_lt ht₀ (lt_add_one t))).continuousOn_x
      have hmem : {s : ℝ | t₀ ≤ s ∧ (s : WithTop ℝ) < ((t + 1 : ℝ) : WithTop ℝ)} ∈
          𝓝[{s : ℝ | t₀ ≤ s ∧ (s : WithTop ℝ) < (⊤ : WithTop ℝ)}] t := by
        rw [mem_nhdsWithin]
        refine ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s ⟨hsIio, hs⟩ ↦ ⟨hs.1, ?_⟩⟩
        exact WithTop.coe_lt_coe.mpr hsIio
      exact (hT₁ t ⟨ht₀, WithTop.coe_lt_coe.mpr (lt_add_one t)⟩).mono_of_mem_nhdsWithin hmem
    have hcont_y : ContinuousOn y {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < (⊤ : WithTop ℝ)} := by
      intro t ⟨ht₀, _⟩
      have hT₁ := (hall (t + 1) (lt_of_le_of_lt ht₀ (lt_add_one t))).continuousOn_y
      have hmem : {s : ℝ | t₀ ≤ s ∧ (s : WithTop ℝ) < ((t + 1 : ℝ) : WithTop ℝ)} ∈
          𝓝[{s : ℝ | t₀ ≤ s ∧ (s : WithTop ℝ) < (⊤ : WithTop ℝ)}] t := by
        rw [mem_nhdsWithin]
        refine ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s ⟨hsIio, hs⟩ ↦ ⟨hs.1, ?_⟩⟩
        exact WithTop.coe_lt_coe.mpr hsIio
      exact (hT₁ t ⟨ht₀, WithTop.coe_lt_coe.mpr (lt_add_one t)⟩).mono_of_mem_nhdsWithin hmem
    have hcd_x : ContDiffOn ℝ 1 x {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < (⊤ : WithTop ℝ)} := by
      intro t ⟨ht₀, _⟩
      have hT₁ := (hall (t + 1) (lt_trans ht₀ (lt_add_one t))).contDiffOn_x
      have hca : ContDiffAt ℝ 1 x t :=
        (hT₁ t ⟨ht₀, WithTop.coe_lt_coe.mpr (lt_add_one t)⟩).contDiffAt
          ((isOpen_spoOpen t₀ (t + 1 : ℝ)).mem_nhds ⟨ht₀, WithTop.coe_lt_coe.mpr (lt_add_one t)⟩)
      exact hca.contDiffWithinAt
    have hcd_y : ContDiffOn ℝ 1 y {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < (⊤ : WithTop ℝ)} := by
      intro t ⟨ht₀, _⟩
      have hT₁ := (hall (t + 1) (lt_trans ht₀ (lt_add_one t))).contDiffOn_y
      have hca : ContDiffAt ℝ 1 y t :=
        (hT₁ t ⟨ht₀, WithTop.coe_lt_coe.mpr (lt_add_one t)⟩).contDiffAt
          ((isOpen_spoOpen t₀ (t + 1 : ℝ)).mem_nhds ⟨ht₀, WithTop.coe_lt_coe.mpr (lt_add_one t)⟩)
      exact hca.contDiffWithinAt
    refine ⟨WithTop.coe_lt_top t₀, h1.init_x, h1.init_y, hcont_x, hcd_x, hcont_y, hcd_y, ?_⟩
    intro t ht₀ _
    exact (hall (t + 1) (lt_trans ht₀ (lt_add_one t))).evolution_at ht₀
      (WithTop.coe_lt_coe.mpr (lt_add_one t))

/-- **Subinterval restart**: a classical solution on `[t₀, T)` restricts to a classical solution
on `[t₁, T)` with initial datum `(x t₁, y t₁)` whenever `t₀ ≤ t₁ < T`. -/
theorem IsClassicalCoupledParabolicODESol.restart
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y)
    {t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (ht₁T : (t₁ : WithTop ℝ) < T) :
    IsClassicalCoupledParabolicODESol l a c t₁ T f₁ f₂ (x t₁) (y t₁) x y :=
  ⟨ht₁T, rfl, rfl,
    h.continuousOn_x.mono fun _ ⟨h1, h2⟩ ↦ ⟨ht₀₁.trans h1, h2⟩,
    h.contDiffOn_x.mono fun _ ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_lt ht₀₁ h1, h2⟩,
    h.continuousOn_y.mono fun _ ⟨h1, h2⟩ ↦ ⟨ht₀₁.trans h1, h2⟩,
    h.contDiffOn_y.mono fun _ ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_lt ht₀₁ h1, h2⟩,
    fun _ h1 h2 ↦ h.evolution_at (lt_of_le_of_lt ht₀₁ h1) h2⟩

private lemma coe_lt_map_sub_iff {t τ : ℝ} {T : WithTop ℝ} :
    (t : WithTop ℝ) < T.map (· - τ) ↔ ((t + τ : ℝ) : WithTop ℝ) < T := by
  cases T with
  | top => simp
  | coe t₁ =>
    simp only [WithTop.map_coe, WithTop.coe_lt_coe]
    exact lt_sub_iff_add_lt

/-- **Time-shift invariance**: translating time by `τ : ℝ` transforms classical solutions on
`[t₀, T)` into classical solutions on `[t₀ - τ, T - τ)` for the shifted forcing. -/
theorem isClassicalCoupledParabolicODESol_shift_iff (l a c t₀ τ : ℝ) (T : WithTop ℝ)
    (f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l)
    (f₂ : ℝ → DirichletH10Space l → ℝ → ℝ)
    (x₀ : DirichletH10Space l) (y₀ : ℝ)
    (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ) :
    IsClassicalCoupledParabolicODESol l a c (t₀ - τ) (T.map (· - τ))
        (fun s u r ↦ f₁ (s + τ) u r) (fun s u r ↦ f₂ (s + τ) u r)
        x₀ y₀ (fun s ↦ x (s + τ)) (fun s ↦ y (s + τ)) ↔
      IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y := by
  have hlt_iff : ((t₀ - τ : ℝ) : WithTop ℝ) < T.map (· - τ) ↔ (t₀ : WithTop ℝ) < T := by
    rw [coe_lt_map_sub_iff, sub_add_cancel]
  have hsub_at : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s - τ) 1 t := fun t ↦
    (hasDerivAt_id t).sub_const τ
  have hadd_at : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u + τ) 1 s := fun s ↦
    (hasDerivAt_id s).add_const τ
  constructor
  · intro hs
    have hmap_co : ∀ t ∈ {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T},
        t - τ ∈ {s : ℝ | t₀ - τ ≤ s ∧ (s : WithTop ℝ) < T.map (· - τ)} := fun t ⟨h1, h2⟩ ↦
      ⟨sub_le_sub_right h1 τ, by rwa [coe_lt_map_sub_iff, sub_add_cancel]⟩
    have hmap_oo : ∀ t ∈ {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T},
        t - τ ∈ {s : ℝ | t₀ - τ < s ∧ (s : WithTop ℝ) < T.map (· - τ)} := fun t ⟨h1, h2⟩ ↦
      ⟨sub_lt_sub_right h1 τ, by rwa [coe_lt_map_sub_iff, sub_add_cancel]⟩
    refine ⟨hlt_iff.mp hs.lt_horizon, by simpa [sub_add_cancel] using hs.init_x,
      by simpa [sub_add_cancel] using hs.init_y, ?_, ?_, ?_, ?_, ?_⟩
    · have hx_comp := hs.continuousOn_x.comp
        (continuous_id.sub continuous_const).continuousOn hmap_co
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_add_cancel] using hx_comp
    · have hcd_sub : ContDiff ℝ 1 (fun t : ℝ ↦ t - τ) := contDiff_id.sub contDiff_const
      have hx_comp := hs.contDiffOn_x.comp hcd_sub.contDiffOn hmap_oo
      simpa only [Function.comp_def, sub_add_cancel] using hx_comp
    · have hy_comp := hs.continuousOn_y.comp
        (continuous_id.sub continuous_const).continuousOn hmap_co
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_add_cancel] using hy_comp
    · have hcd_sub : ContDiff ℝ 1 (fun t : ℝ ↦ t - τ) := contDiff_id.sub contDiff_const
      have hy_comp := hs.contDiffOn_y.comp hcd_sub.contDiffOn hmap_oo
      simpa only [Function.comp_def, sub_add_cancel] using hy_comp
    · intro t ht₀ htT
      have hs0 : t₀ - τ < t - τ := sub_lt_sub_right ht₀ τ
      have hsT : ((t - τ : ℝ) : WithTop ℝ) < T.map (· - τ) := by
        rw [coe_lt_map_sub_iff, sub_add_cancel]; exact htT
      obtain ⟨w, hw_lo, hw_pde, hw_ode⟩ := hs.evolution_at hs0 hsT
      have hdx : deriv (fun s ↦ x (s + τ)) (t - τ) = deriv x t := by
        have h1 : ContDiffAt ℝ 1 (fun s ↦ x (s + τ)) (t - τ) :=
          (hs.contDiffOn_x (t - τ) ⟨hs0, hsT⟩).contDiffAt
            ((isOpen_spoOpen (t₀ - τ) (T.map (· - τ))).mem_nhds ⟨hs0, hsT⟩)
        have hx_at : HasDerivAt x (deriv (fun s ↦ x (s + τ)) (t - τ)) t := by
          simpa only [Function.comp_def, sub_add_cancel, one_smul] using
            (h1.differentiableAt one_ne_zero).hasDerivAt.scomp t (hsub_at t)
        exact hx_at.deriv.symm
      have hdy : deriv (fun s ↦ y (s + τ)) (t - τ) = deriv y t := by
        have h1 : ContDiffAt ℝ 1 (fun s ↦ y (s + τ)) (t - τ) :=
          (hs.contDiffOn_y (t - τ) ⟨hs0, hsT⟩).contDiffAt
            ((isOpen_spoOpen (t₀ - τ) (T.map (· - τ))).mem_nhds ⟨hs0, hsT⟩)
        have hy_at : HasDerivAt y (deriv (fun s ↦ y (s + τ)) (t - τ)) t := by
          simpa only [Function.comp_def, sub_add_cancel, mul_one] using
            (h1.differentiableAt one_ne_zero).hasDerivAt.comp t (hsub_at t)
        exact hy_at.deriv.symm
      refine ⟨w, ?_, ?_, ?_⟩
      · simpa only [sub_add_cancel] using hw_lo
      · simpa only [hdx, sub_add_cancel] using hw_pde
      · simpa only [hdy, sub_add_cancel] using hw_ode
  · intro ht
    have hmap_co : ∀ s ∈ {s : ℝ | t₀ - τ ≤ s ∧ (s : WithTop ℝ) < T.map (· - τ)},
        s + τ ∈ {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} := fun s ⟨h1, h2⟩ ↦
      ⟨by linarith, coe_lt_map_sub_iff.mp h2⟩
    have hmap_oo : ∀ s ∈ {s : ℝ | t₀ - τ < s ∧ (s : WithTop ℝ) < T.map (· - τ)},
        s + τ ∈ {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T} := fun s ⟨h1, h2⟩ ↦
      ⟨by linarith, coe_lt_map_sub_iff.mp h2⟩
    refine ⟨hlt_iff.mpr ht.lt_horizon, by simpa [sub_add_cancel] using ht.init_x,
      by simpa [sub_add_cancel] using ht.init_y, ?_, ?_, ?_, ?_, ?_⟩
    · exact ht.continuousOn_x.comp (continuous_id.add continuous_const).continuousOn hmap_co
    · exact ht.contDiffOn_x.comp (contDiff_id.add contDiff_const).contDiffOn hmap_oo
    · exact ht.continuousOn_y.comp (continuous_id.add continuous_const).continuousOn hmap_co
    · exact ht.contDiffOn_y.comp (contDiff_id.add contDiff_const).contDiffOn hmap_oo
    · intro s hs₀ hsT
      have ht0 : t₀ < s + τ := by linarith
      have htT : ((s + τ : ℝ) : WithTop ℝ) < T := coe_lt_map_sub_iff.mp hsT
      obtain ⟨w, hw_lo, hw_pde, hw_ode⟩ := ht.evolution_at ht0 htT
      have hdx : deriv (fun u ↦ x (u + τ)) s = deriv x (s + τ) := by
        simpa only [Function.comp_def, one_smul] using
          ((ht.hasDerivAt_x ht0 htT).scomp s (hadd_at s)).deriv
      have hdy : deriv (fun u ↦ y (u + τ)) s = deriv y (s + τ) := by
        simpa only [Function.comp_def, mul_one] using
          ((ht.hasDerivAt_y ht0 htT).comp s (hadd_at s)).deriv
      exact ⟨w, hw_lo, by simpa only [hdx] using hw_pde, by simpa only [hdy] using hw_ode⟩

/-- **Congruence invariance**: classical solutions depend only on the values of `(x, y)` on
`[t₀, T)` and of `(f₁, f₂)` on `(t₀, T) × H₀¹(0, l) × ℝ`. -/
theorem IsClassicalCoupledParabolicODESol.congr
    {g₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {g₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    {x' : ℝ → DirichletH10Space l} {y' : ℝ → ℝ}
    (h : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y)
    (hx : ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T → x t = x' t)
    (hy : ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T → y t = y' t)
    (hf₁ : ∀ t : ℝ, t₀ < t → (t : WithTop ℝ) < T → ∀ u r, f₁ t u r = g₁ t u r)
    (hf₂ : ∀ t : ℝ, t₀ < t → (t : WithTop ℝ) < T → ∀ u r, f₂ t u r = g₂ t u r) :
    IsClassicalCoupledParabolicODESol l a c t₀ T g₁ g₂ x₀ y₀ x' y' := by
  have hx_eqOn : Set.EqOn x x' {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} :=
    fun t ⟨h1, h2⟩ ↦ hx t h1 h2
  have hy_eqOn : Set.EqOn y y' {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} :=
    fun t ⟨h1, h2⟩ ↦ hy t h1 h2
  have hx_open : Set.EqOn x x' {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T} :=
    fun t ⟨h1, h2⟩ ↦ hx t h1.le h2
  have hy_open : Set.EqOn y y' {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < T} :=
    fun t ⟨h1, h2⟩ ↦ hy t h1.le h2
  refine ⟨h.lt_horizon, ?_, ?_, h.continuousOn_x.congr fun t ht ↦ (hx_eqOn ht).symm,
    h.contDiffOn_x.congr fun t ht ↦ (hx_open ht).symm,
    h.continuousOn_y.congr fun t ht ↦ (hy_eqOn ht).symm,
    h.contDiffOn_y.congr fun t ht ↦ (hy_open ht).symm,
    fun t ht₀ htT ↦ ?_⟩
  · rw [← hx t₀ le_rfl h.lt_horizon, h.init_x]
  · rw [← hy t₀ le_rfl h.lt_horizon, h.init_y]
  · obtain ⟨w, hw_lo, hw_pde, hw_ode⟩ := h.evolution_at ht₀ htT
    have hnhds : x =ᶠ[𝓝 t] x' :=
      Filter.eventuallyEq_of_mem ((isOpen_spoOpen t₀ T).mem_nhds ⟨ht₀, htT⟩) fun s hs ↦ hx_open hs
    have hnhds_y : y =ᶠ[𝓝 t] y' :=
      Filter.eventuallyEq_of_mem ((isOpen_spoOpen t₀ T).mem_nhds ⟨ht₀, htT⟩) fun s hs ↦ hy_open hs
    refine ⟨w, ?_, ?_, ?_⟩
    · rwa [← hx t ht₀.le htT]
    · rw [← hnhds.deriv_eq, hw_pde, ← hx t ht₀.le htT, ← hy t ht₀.le htT, hf₁ t ht₀ htT]
    · rw [← hnhds_y.deriv_eq, hw_ode, ← hx t ht₀.le htT, ← hy t ht₀.le htT, hf₂ t ht₀ htT]

/-- Congruence equivalence for `IsClassicalCoupledParabolicODESol`. -/
theorem isClassicalCoupledParabolicODESol_congr_iff
    {g₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {g₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    {x' : ℝ → DirichletH10Space l} {y' : ℝ → ℝ}
    (hx : ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T → x t = x' t)
    (hy : ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T → y t = y' t)
    (hf₁ : ∀ t : ℝ, t₀ < t → (t : WithTop ℝ) < T → ∀ u r, f₁ t u r = g₁ t u r)
    (hf₂ : ∀ t : ℝ, t₀ < t → (t : WithTop ℝ) < T → ∀ u r, f₂ t u r = g₂ t u r) :
    IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y ↔
      IsClassicalCoupledParabolicODESol l a c t₀ T g₁ g₂ x₀ y₀ x' y' :=
  ⟨fun h ↦ h.congr hx hy hf₁ hf₂,
    fun h ↦ h.congr (fun t h1 h2 ↦ (hx t h1 h2).symm) (fun t h1 h2 ↦ (hy t h1 h2).symm)
      (fun t h1 h2 u r ↦ (hf₁ t h1 h2 u r).symm) (fun t h1 h2 u r ↦ (hf₂ t h1 h2 u r).symm)⟩

end ClassicalProjections

end ClassicalSolutions

end SemilinearParabolicODE

end
