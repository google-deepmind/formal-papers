/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Second, Third, and Fourth Painlevé Equations: Definitions, Regularity, and Witnesses

Local and global $C^2$ solution predicates and analytic APIs for the classical second, third,
and fourth Painlevé differential equations on open subsets $s \subseteq \mathbb{R}$ and on all
of $\mathbb{R}$:

- $P_{\mathrm{II}}(\alpha)$: $q''(\tau) = 2 q(\tau)^3 + \tau q(\tau) + \alpha$,
- $P_{\mathrm{III}}(\alpha, \beta, \gamma, \delta)$:
  $\tau q(\tau) q''(\tau) = \tau (q'(\tau))^2 - q(\tau) q'(\tau) + \gamma \tau q(\tau)^4
    + \alpha q(\tau)^3 + \beta q(\tau) + \delta \tau$,
- $P_{\mathrm{IV}}(\alpha, \beta)$:
  $q(\tau) q''(\tau) = \frac{1}{2} (q'(\tau))^2 + \frac{3}{2} q(\tau)^4 + 4 \tau q(\tau)^3
    + 2 (\tau^2 - \alpha) q(\tau)^2 + \beta$.

The module establishes restriction/congruence/reflection APIs, smoothness bootstrapping away
from singular loci (for $P_{\mathrm{II}}$ unconditionally to $C^\infty$, for $P_{\mathrm{IV}}$
away from $q = 0$, and for $P_{\mathrm{III}}$ away from $\tau q = 0$), and concrete positive and
negative solution witnesses under standard Lean axioms.

## Main declarations

- **Painlevé II**: `ODE.IsPainleveIIOn`, `ODE.isPainleveIIOn_def`, `ODE.isPainleveIIOn_iff`,
  `ODE.IsPainleveIIOn.isOpen`, `ODE.IsPainleveIIOn.contDiffOn`,
  `ODE.IsPainleveIIOn.deriv_deriv_eq`, `ODE.IsPainleveIIOn.continuousOn`,
  `ODE.IsPainleveIIOn.differentiableAt`, `ODE.IsPainleveIIOn.differentiableAt_deriv`,
  `ODE.IsPainleveIIOn.mono`, `ODE.IsPainleveIIOn.congr`, `ODE.IsPainleveIIOn.neg`,
  `ODE.IsPainleveIIOn.contDiffOn_nat`, `ODE.IsPainleveIIOn.contDiffOn_top`,
  `ODE.IsPainleveII`, `ODE.isPainleveII_def`, `ODE.isPainleveII_iff`,
  `ODE.isPainleveII_iff_isPainleveIIOn_univ`, `ODE.IsPainleveII.on`, `ODE.IsPainleveII.neg`,
  `ODE.IsPainleveII.contDiff_top`.
- **Painlevé III**: `ODE.IsPainleveIIIOn`, `ODE.isPainleveIIIOn_def`, `ODE.isPainleveIIIOn_iff`,
  `ODE.IsPainleveIIIOn.isOpen`, `ODE.IsPainleveIIIOn.contDiffOn`, `ODE.IsPainleveIIIOn.eq`,
  `ODE.IsPainleveIIIOn.continuousOn`, `ODE.IsPainleveIIIOn.differentiableAt`,
  `ODE.IsPainleveIIIOn.differentiableAt_deriv`, `ODE.IsPainleveIIIOn.mono`,
  `ODE.IsPainleveIIIOn.congr`, `ODE.IsPainleveIIIOn.contDiffOn_nat_of_ne_zero`,
  `ODE.IsPainleveIIIOn.contDiffOn_top_of_ne_zero`, `ODE.IsPainleveIII`, `ODE.isPainleveIII_def`,
  `ODE.isPainleveIII_iff`, `ODE.isPainleveIII_iff_isPainleveIIIOn_univ`, `ODE.IsPainleveIII.on`.
- **Painlevé IV**: `ODE.IsPainleveIVOn`, `ODE.isPainleveIVOn_def`, `ODE.isPainleveIVOn_iff`,
  `ODE.IsPainleveIVOn.isOpen`, `ODE.IsPainleveIVOn.contDiffOn`, `ODE.IsPainleveIVOn.eq`,
  `ODE.IsPainleveIVOn.continuousOn`, `ODE.IsPainleveIVOn.differentiableAt`,
  `ODE.IsPainleveIVOn.differentiableAt_deriv`, `ODE.IsPainleveIVOn.mono`,
  `ODE.IsPainleveIVOn.congr`, `ODE.IsPainleveIVOn.contDiffOn_nat_of_ne_zero`,
  `ODE.IsPainleveIVOn.contDiffOn_top_of_ne_zero`, `ODE.IsPainleveIV`, `ODE.isPainleveIV_def`,
  `ODE.isPainleveIV_iff`, `ODE.isPainleveIV_iff_isPainleveIVOn_univ`, `ODE.IsPainleveIV.on`.
- **Witnesses**: `ODE.isPainleveII_zero`, `ODE.isPainleveIIOn_neg_inv`,
  `ODE.not_isPainleveII_const_one`, `ODE.isPainleveIII_const_one`,
  `ODE.isPainleveIIIOn_rpow_neg_third`, `ODE.not_isPainleveIII_const_one`,
  `ODE.isPainleveIV_neg_two_mul`, `ODE.isPainleveIVOn_neg_two_mul_sub_inv`,
  `ODE.not_isPainleveIV_const_one`.

## References

* Maciej Błaszak, *Nonhomogeneous Dispersive Water Waves and Painlev\'{e} equations*,
  arXiv:2106.07388 (2021) (source licensed under CC0 1.0).
-/

public section

namespace ODE

open Filter Set
open scoped ContDiff Topology

/-! ### 1. The Second Painlevé Equation -/

section PainleveII

/-- Predicate asserting that `q : ℝ → ℝ` is a classical $C^2$ solution of the second Painlevé
equation $q''(\tau) = 2 q(\tau)^3 + \tau q(\tau) + \alpha$ on an open set `s ⊆ ℝ`. -/
def IsPainleveIIOn (q : ℝ → ℝ) (α : ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 q s ∧ ∀ τ ∈ s, deriv (deriv q) τ = 2 * q τ ^ 3 + τ * q τ + α

lemma isPainleveIIOn_def (q : ℝ → ℝ) (α : ℝ) (s : Set ℝ) :
    IsPainleveIIOn q α s =
      (IsOpen s ∧ ContDiffOn ℝ 2 q s ∧ ∀ τ ∈ s, deriv (deriv q) τ = 2 * q τ ^ 3 + τ * q τ + α) := by
  rfl

lemma isPainleveIIOn_iff {q : ℝ → ℝ} {α : ℝ} {s : Set ℝ} :
    IsPainleveIIOn q α s ↔
      IsOpen s ∧ ContDiffOn ℝ 2 q s ∧ ∀ τ ∈ s, deriv (deriv q) τ = 2 * q τ ^ 3 + τ * q τ + α := by
  rfl

/-- Openness of the domain of a local Painlevé II solution. -/
theorem IsPainleveIIOn.isOpen {q : ℝ → ℝ} {α : ℝ} {s : Set ℝ} (hq : IsPainleveIIOn q α s) :
    IsOpen s := hq.1

/-- $C^2$ regularity of a local Painlevé II solution on `s`. -/
theorem IsPainleveIIOn.contDiffOn {q : ℝ → ℝ} {α : ℝ} {s : Set ℝ} (hq : IsPainleveIIOn q α s) :
    ContDiffOn ℝ 2 q s := hq.2.1

/-- Pointwise differential equation $q''(\tau) = 2 q(\tau)^3 + \tau q(\tau) + \alpha$ for
$\tau \in s$. -/
theorem IsPainleveIIOn.deriv_deriv_eq {q : ℝ → ℝ} {α : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIOn q α s) {τ : ℝ} (hτ : τ ∈ s) :
    deriv (deriv q) τ = 2 * q τ ^ 3 + τ * q τ + α :=
  hq.2.2 τ hτ

/-- Continuity of a local Painlevé II solution on `s`. -/
theorem IsPainleveIIOn.continuousOn {q : ℝ → ℝ} {α : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIOn q α s) : ContinuousOn q s :=
  hq.contDiffOn.continuousOn

/-- Pointwise differentiability of a local Painlevé II solution at every point of `s`. -/
theorem IsPainleveIIOn.differentiableAt {q : ℝ → ℝ} {α : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIOn q α s) {τ : ℝ} (hτ : τ ∈ s) : DifferentiableAt ℝ q τ :=
  (hq.contDiffOn.contDiffAt (hq.isOpen.mem_nhds hτ)).differentiableAt (by norm_num)

/-- Pointwise differentiability of `deriv q` at every point of `s` for a local Painlevé II
solution. -/
theorem IsPainleveIIOn.differentiableAt_deriv {q : ℝ → ℝ} {α : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIOn q α s) {τ : ℝ} (hτ : τ ∈ s) : DifferentiableAt ℝ (deriv q) τ :=
  ((hq.contDiffOn.deriv_of_isOpen hq.isOpen (by norm_num)).contDiffAt
    (hq.isOpen.mem_nhds hτ)).differentiableAt one_ne_zero

/-- Restriction of a local Painlevé II solution to an open subset `s ⊆ t`. -/
theorem IsPainleveIIOn.mono {q : ℝ → ℝ} {α : ℝ} {s t : Set ℝ} (hq : IsPainleveIIOn q α t)
    (hst : s ⊆ t) (hs : IsOpen s) : IsPainleveIIOn q α s :=
  ⟨hs, hq.contDiffOn.mono hst, fun _ hτ ↦ hq.deriv_deriv_eq (hst hτ)⟩

/-- Congruence of `ODE.IsPainleveIIOn` under pointwise equality on `s`. -/
theorem IsPainleveIIOn.congr {q₁ q₂ : ℝ → ℝ} {α : ℝ} {s : Set ℝ} (hq : IsPainleveIIOn q₁ α s)
    (heq : EqOn q₁ q₂ s) : IsPainleveIIOn q₂ α s := by
  refine ⟨hq.isOpen, hq.contDiffOn.congr heq.symm, fun τ hτ ↦ ?_⟩
  have hnhds : q₁ =ᶠ[𝓝 τ] q₂ := eventuallyEq_iff_exists_mem.mpr ⟨s, hq.isOpen.mem_nhds hτ, heq⟩
  rw [← hnhds.deriv.deriv_eq, hq.deriv_deriv_eq hτ, heq hτ]

/-- Negation symmetry of Painlevé II: if `q` solves $P_{\mathrm{II}}(\alpha)$, then `-q` solves
$P_{\mathrm{II}}(-\alpha)$. -/
theorem IsPainleveIIOn.neg {q : ℝ → ℝ} {α : ℝ} {s : Set ℝ} (hq : IsPainleveIIOn q α s) :
    IsPainleveIIOn (-q) (-α) s := by
  refine ⟨hq.isOpen, hq.contDiffOn.neg, fun τ hτ ↦ ?_⟩
  have h1 : deriv (-q) = -deriv q := funext fun _ ↦ deriv.neg
  rw [h1, show deriv (-deriv q) τ = -deriv (deriv q) τ from deriv.neg, hq.deriv_deriv_eq hτ]
  simp only [Pi.neg_apply]
  ring

private lemma contDiffOn_two_add_of_eqOn {q : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hq : ContDiffOn ℝ 2 q s)
    (hstep : ∀ n : ℕ, ContDiffOn ℝ n q s → ContDiffOn ℝ n (deriv (deriv q)) s) :
    ∀ n : ℕ, ContDiffOn ℝ n q s := by
  have hrec : ∀ k : ℕ, ContDiffOn ℝ k q s → ContDiffOn ℝ (k + 2) q s := by
    intro k hk
    have hd2 : ContDiffOn ℝ k (deriv (deriv q)) s := hstep k hk
    have hd1 : ContDiffOn ℝ (k + 1) (deriv q) s := by
      refine (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr ⟨?_, ?_, hd2⟩
      · exact ((hq.deriv_of_isOpen hs (by norm_num)).differentiableOn one_ne_zero)
      · exact by simp
    refine (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr ⟨?_, ?_, hd1⟩
    · exact hq.differentiableOn (by norm_num)
    · exact by simp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · exact hq.of_le (by exact_mod_cast (by omega : n ≤ 2))
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact hrec k (ih k (by omega))

/-- Every $C^2$ local Painlevé II solution is $C^n$ on `s` for every natural number `n`. -/
theorem IsPainleveIIOn.contDiffOn_nat {q : ℝ → ℝ} {α : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIOn q α s) (n : ℕ) : ContDiffOn ℝ n q s := by
  refine contDiffOn_two_add_of_eqOn hq.isOpen hq.contDiffOn (fun k hk ↦ ?_) n
  have hrhs : ContDiffOn ℝ k (fun τ : ℝ ↦ 2 * q τ ^ 3 + τ * q τ + α) s :=
    (((contDiffOn_const.mul (hk.pow 3)).add (contDiffOn_id.mul hk)).add contDiffOn_const)
  exact hrhs.congr fun τ hτ ↦ hq.deriv_deriv_eq hτ

/-- Smoothness bootstrap: every $C^2$ local Painlevé II solution is $C^\infty$ on `s`. -/
theorem IsPainleveIIOn.contDiffOn_top {q : ℝ → ℝ} {α : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIOn q α s) : ContDiffOn ℝ (⊤ : ℕ∞) q s :=
  contDiffOn_infty.mpr hq.contDiffOn_nat

/-- Predicate asserting that `q : ℝ → ℝ` is a global $C^2$ solution of the second Painlevé
equation $q''(\tau) = 2 q(\tau)^3 + \tau q(\tau) + \alpha$ on $\mathbb{R}$. -/
def IsPainleveII (q : ℝ → ℝ) (α : ℝ) : Prop :=
  ContDiff ℝ 2 q ∧ ∀ τ : ℝ, deriv (deriv q) τ = 2 * q τ ^ 3 + τ * q τ + α

lemma isPainleveII_def (q : ℝ → ℝ) (α : ℝ) :
    IsPainleveII q α =
      (ContDiff ℝ 2 q ∧ ∀ τ : ℝ, deriv (deriv q) τ = 2 * q τ ^ 3 + τ * q τ + α) := by
  rfl

lemma isPainleveII_iff {q : ℝ → ℝ} {α : ℝ} :
    IsPainleveII q α ↔
      ContDiff ℝ 2 q ∧ ∀ τ : ℝ, deriv (deriv q) τ = 2 * q τ ^ 3 + τ * q τ + α := by
  rfl

/-- Equivalence between global Painlevé II solutions on $\mathbb{R}$ and `IsPainleveIIOn` on
`Set.univ`. -/
theorem isPainleveII_iff_isPainleveIIOn_univ {q : ℝ → ℝ} {α : ℝ} :
    IsPainleveII q α ↔ IsPainleveIIOn q α univ := by
  simp [isPainleveII_iff, isPainleveIIOn_iff, contDiffOn_univ]

/-- Restriction of a global Painlevé II solution to any open subset `s ⊆ ℝ`. -/
theorem IsPainleveII.on {q : ℝ → ℝ} {α : ℝ} (hq : IsPainleveII q α) {s : Set ℝ}
    (hs : IsOpen s) : IsPainleveIIOn q α s :=
  (isPainleveII_iff_isPainleveIIOn_univ.mp hq).mono (subset_univ _) hs

/-- Global negation symmetry of Painlevé II. -/
theorem IsPainleveII.neg {q : ℝ → ℝ} {α : ℝ} (hq : IsPainleveII q α) :
    IsPainleveII (-q) (-α) :=
  isPainleveII_iff_isPainleveIIOn_univ.mpr (isPainleveII_iff_isPainleveIIOn_univ.mp hq).neg

/-- Every global $C^2$ Painlevé II solution is $C^\infty$ on $\mathbb{R}$. -/
theorem IsPainleveII.contDiff_top {q : ℝ → ℝ} {α : ℝ} (hq : IsPainleveII q α) :
    ContDiff ℝ (⊤ : ℕ∞) q :=
  contDiffOn_univ.mp (isPainleveII_iff_isPainleveIIOn_univ.mp hq).contDiffOn_top

end PainleveII

/-! ### 2. The Third Painlevé Equation -/

section PainleveIII

/-- Predicate asserting that `q : ℝ → ℝ` is a classical $C^2$ solution of the third Painlevé
equation
$$\tau q q_{\tau\tau} = \tau q_\tau^2 - q q_\tau + \gamma \tau q^4 + \alpha q^3 + \beta q
  + \delta \tau$$
on an open set `s ⊆ ℝ`. -/
def IsPainleveIIIOn (q : ℝ → ℝ) (α β γ δ : ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 q s ∧
    ∀ τ ∈ s,
      τ * q τ * deriv (deriv q) τ =
        τ * deriv q τ ^ 2 - q τ * deriv q τ +
          γ * τ * q τ ^ 4 + α * q τ ^ 3 + β * q τ + δ * τ

lemma isPainleveIIIOn_def (q : ℝ → ℝ) (α β γ δ : ℝ) (s : Set ℝ) :
    IsPainleveIIIOn q α β γ δ s =
      (IsOpen s ∧ ContDiffOn ℝ 2 q s ∧
        ∀ τ ∈ s,
          τ * q τ * deriv (deriv q) τ =
            τ * deriv q τ ^ 2 - q τ * deriv q τ +
              γ * τ * q τ ^ 4 + α * q τ ^ 3 + β * q τ + δ * τ) := by
  rfl

lemma isPainleveIIIOn_iff {q : ℝ → ℝ} {α β γ δ : ℝ} {s : Set ℝ} :
    IsPainleveIIIOn q α β γ δ s ↔
      IsOpen s ∧ ContDiffOn ℝ 2 q s ∧
        ∀ τ ∈ s,
          τ * q τ * deriv (deriv q) τ =
            τ * deriv q τ ^ 2 - q τ * deriv q τ +
              γ * τ * q τ ^ 4 + α * q τ ^ 3 + β * q τ + δ * τ := by
  rfl

/-- Openness of the domain of a local Painlevé III solution. -/
theorem IsPainleveIIIOn.isOpen {q : ℝ → ℝ} {α β γ δ : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIIOn q α β γ δ s) : IsOpen s := hq.1

/-- $C^2$ regularity of a local Painlevé III solution on `s`. -/
theorem IsPainleveIIIOn.contDiffOn {q : ℝ → ℝ} {α β γ δ : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIIOn q α β γ δ s) : ContDiffOn ℝ 2 q s := hq.2.1

/-- Pointwise Painlevé III identity for $\tau \in s$. -/
theorem IsPainleveIIIOn.eq {q : ℝ → ℝ} {α β γ δ : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIIOn q α β γ δ s) {τ : ℝ} (hτ : τ ∈ s) :
    τ * q τ * deriv (deriv q) τ =
      τ * deriv q τ ^ 2 - q τ * deriv q τ +
        γ * τ * q τ ^ 4 + α * q τ ^ 3 + β * q τ + δ * τ :=
  hq.2.2 τ hτ

/-- Continuity of a local Painlevé III solution on `s`. -/
theorem IsPainleveIIIOn.continuousOn {q : ℝ → ℝ} {α β γ δ : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIIOn q α β γ δ s) : ContinuousOn q s :=
  hq.contDiffOn.continuousOn

/-- Pointwise differentiability of a local Painlevé III solution at every point of `s`. -/
theorem IsPainleveIIIOn.differentiableAt {q : ℝ → ℝ} {α β γ δ : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIIOn q α β γ δ s) {τ : ℝ} (hτ : τ ∈ s) : DifferentiableAt ℝ q τ :=
  (hq.contDiffOn.contDiffAt (hq.isOpen.mem_nhds hτ)).differentiableAt (by norm_num)

/-- Pointwise differentiability of `deriv q` at every point of `s` for a local Painlevé III
solution. -/
theorem IsPainleveIIIOn.differentiableAt_deriv {q : ℝ → ℝ} {α β γ δ : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIIOn q α β γ δ s) {τ : ℝ} (hτ : τ ∈ s) : DifferentiableAt ℝ (deriv q) τ :=
  ((hq.contDiffOn.deriv_of_isOpen hq.isOpen (by norm_num)).contDiffAt
    (hq.isOpen.mem_nhds hτ)).differentiableAt one_ne_zero

/-- Restriction of a local Painlevé III solution to an open subset `s ⊆ t`. -/
theorem IsPainleveIIIOn.mono {q : ℝ → ℝ} {α β γ δ : ℝ} {s t : Set ℝ}
    (hq : IsPainleveIIIOn q α β γ δ t) (hst : s ⊆ t) (hs : IsOpen s) :
    IsPainleveIIIOn q α β γ δ s :=
  ⟨hs, hq.contDiffOn.mono hst, fun _ hτ ↦ hq.eq (hst hτ)⟩

/-- Congruence of `ODE.IsPainleveIIIOn` under pointwise equality on `s`. -/
theorem IsPainleveIIIOn.congr {q₁ q₂ : ℝ → ℝ} {α β γ δ : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIIOn q₁ α β γ δ s) (heq : EqOn q₁ q₂ s) :
    IsPainleveIIIOn q₂ α β γ δ s := by
  refine ⟨hq.isOpen, hq.contDiffOn.congr heq.symm, fun τ hτ ↦ ?_⟩
  have hnhds : q₁ =ᶠ[𝓝 τ] q₂ := eventuallyEq_iff_exists_mem.mpr ⟨s, hq.isOpen.mem_nhds hτ, heq⟩
  rw [← hnhds.deriv.deriv_eq, ← hnhds.deriv_eq, ← heq hτ]
  exact hq.eq hτ

/-- Away from the singular locus $\tau q(\tau) = 0$, every $C^2$ Painlevé III solution is $C^n$
for every natural number `n`. -/
theorem IsPainleveIIIOn.contDiffOn_nat_of_ne_zero {q : ℝ → ℝ} {α β γ δ : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIIOn q α β γ δ s) (hτ0 : ∀ τ ∈ s, τ ≠ 0) (hq0 : ∀ τ ∈ s, q τ ≠ 0)
    (n : ℕ) : ContDiffOn ℝ n q s := by
  have hrec : ∀ k : ℕ, ContDiffOn ℝ (k + 1) q s → ContDiffOn ℝ (k + 2) q s := by
    intro k hk
    have hdq : ContDiffOn ℝ k (deriv q) s := hk.deriv_of_isOpen hq.isOpen (by norm_num)
    have hk_q : ContDiffOn ℝ k q s := hk.of_le (by exact_mod_cast Nat.le_succ k)
    have hnum : ContDiffOn ℝ k
        (fun τ : ℝ ↦
          τ * deriv q τ ^ 2 - q τ * deriv q τ +
            γ * τ * q τ ^ 4 + α * q τ ^ 3 + β * q τ + δ * τ) s :=
      (((((contDiffOn_id.mul (hdq.pow 2)).sub (hk_q.mul hdq)).add
        ((contDiffOn_const.mul contDiffOn_id).mul (hk_q.pow 4))).add
        (contDiffOn_const.mul (hk_q.pow 3))).add (contDiffOn_const.mul hk_q)).add
        (contDiffOn_const.mul contDiffOn_id)
    have hden : ContDiffOn ℝ k (fun τ : ℝ ↦ τ * q τ) s := contDiffOn_id.mul hk_q
    have hd2 : ContDiffOn ℝ k (deriv (deriv q)) s := by
      refine (hnum.div hden fun τ hτ ↦ mul_ne_zero (hτ0 τ hτ) (hq0 τ hτ)).congr fun τ hτ ↦ ?_
      have hne : τ * q τ ≠ 0 := mul_ne_zero (hτ0 τ hτ) (hq0 τ hτ)
      dsimp only [Pi.div_apply]
      rw [eq_div_iff hne, mul_comm (deriv (deriv q) τ)]
      exact hq.eq hτ
    have hd1 : ContDiffOn ℝ (k + 1) (deriv q) s :=
      (contDiffOn_succ_iff_deriv_of_isOpen hq.isOpen).mpr
        ⟨(hq.contDiffOn.deriv_of_isOpen hq.isOpen (by norm_num)).differentiableOn one_ne_zero,
          by simp, hd2⟩
    exact (contDiffOn_succ_iff_deriv_of_isOpen hq.isOpen).mpr
      ⟨hq.contDiffOn.differentiableOn (by norm_num), by simp, hd1⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 3 with hn | hn
    · exact hq.contDiffOn.of_le (by exact_mod_cast (by omega : n ≤ 2))
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact hrec k (ih (k + 1) (by omega))

/-- Smoothness bootstrap: away from the singular locus $\tau q(\tau) = 0$, every $C^2$
Painlevé III solution is $C^\infty$ on `s`. -/
theorem IsPainleveIIIOn.contDiffOn_top_of_ne_zero {q : ℝ → ℝ} {α β γ δ : ℝ} {s : Set ℝ}
    (hq : IsPainleveIIIOn q α β γ δ s) (hτ0 : ∀ τ ∈ s, τ ≠ 0) (hq0 : ∀ τ ∈ s, q τ ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) q s :=
  contDiffOn_infty.mpr (hq.contDiffOn_nat_of_ne_zero hτ0 hq0)

/-- Predicate asserting that `q : ℝ → ℝ` is a global $C^2$ solution of the third Painlevé
equation on $\mathbb{R}$. -/
def IsPainleveIII (q : ℝ → ℝ) (α β γ δ : ℝ) : Prop :=
  ContDiff ℝ 2 q ∧
    ∀ τ : ℝ,
      τ * q τ * deriv (deriv q) τ =
        τ * deriv q τ ^ 2 - q τ * deriv q τ +
          γ * τ * q τ ^ 4 + α * q τ ^ 3 + β * q τ + δ * τ

lemma isPainleveIII_def (q : ℝ → ℝ) (α β γ δ : ℝ) :
    IsPainleveIII q α β γ δ =
      (ContDiff ℝ 2 q ∧
        ∀ τ : ℝ,
          τ * q τ * deriv (deriv q) τ =
            τ * deriv q τ ^ 2 - q τ * deriv q τ +
              γ * τ * q τ ^ 4 + α * q τ ^ 3 + β * q τ + δ * τ) := by
  rfl

lemma isPainleveIII_iff {q : ℝ → ℝ} {α β γ δ : ℝ} :
    IsPainleveIII q α β γ δ ↔
      ContDiff ℝ 2 q ∧
        ∀ τ : ℝ,
          τ * q τ * deriv (deriv q) τ =
            τ * deriv q τ ^ 2 - q τ * deriv q τ +
              γ * τ * q τ ^ 4 + α * q τ ^ 3 + β * q τ + δ * τ := by
  rfl

/-- Equivalence between global Painlevé III solutions on $\mathbb{R}$ and `IsPainleveIIIOn` on
`Set.univ`. -/
theorem isPainleveIII_iff_isPainleveIIIOn_univ {q : ℝ → ℝ} {α β γ δ : ℝ} :
    IsPainleveIII q α β γ δ ↔ IsPainleveIIIOn q α β γ δ univ := by
  simp [isPainleveIII_iff, isPainleveIIIOn_iff, contDiffOn_univ]

/-- Restriction of a global Painlevé III solution to any open subset `s ⊆ ℝ`. -/
theorem IsPainleveIII.on {q : ℝ → ℝ} {α β γ δ : ℝ} (hq : IsPainleveIII q α β γ δ) {s : Set ℝ}
    (hs : IsOpen s) : IsPainleveIIIOn q α β γ δ s :=
  (isPainleveIII_iff_isPainleveIIIOn_univ.mp hq).mono (subset_univ _) hs

end PainleveIII

/-! ### 3. The Fourth Painlevé Equation -/

section PainleveIV

/-- Predicate asserting that `q : ℝ → ℝ` is a classical $C^2$ solution of the fourth Painlevé
equation
$$q q_{\tau\tau} = \frac{1}{2} q_\tau^2 + \frac{3}{2} q^4 + 4 \tau q^3
  + 2(\tau^2 - \alpha) q^2 + \beta$$
on an open set `s ⊆ ℝ`. -/
def IsPainleveIVOn (q : ℝ → ℝ) (α β : ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 q s ∧
    ∀ τ ∈ s,
      q τ * deriv (deriv q) τ =
        (1 / 2 : ℝ) * deriv q τ ^ 2 + (3 / 2 : ℝ) * q τ ^ 4 + 4 * τ * q τ ^ 3 +
          2 * (τ ^ 2 - α) * q τ ^ 2 + β

lemma isPainleveIVOn_def (q : ℝ → ℝ) (α β : ℝ) (s : Set ℝ) :
    IsPainleveIVOn q α β s =
      (IsOpen s ∧ ContDiffOn ℝ 2 q s ∧
        ∀ τ ∈ s,
          q τ * deriv (deriv q) τ =
            (1 / 2 : ℝ) * deriv q τ ^ 2 + (3 / 2 : ℝ) * q τ ^ 4 + 4 * τ * q τ ^ 3 +
              2 * (τ ^ 2 - α) * q τ ^ 2 + β) := by
  rfl

lemma isPainleveIVOn_iff {q : ℝ → ℝ} {α β : ℝ} {s : Set ℝ} :
    IsPainleveIVOn q α β s ↔
      IsOpen s ∧ ContDiffOn ℝ 2 q s ∧
        ∀ τ ∈ s,
          q τ * deriv (deriv q) τ =
            (1 / 2 : ℝ) * deriv q τ ^ 2 + (3 / 2 : ℝ) * q τ ^ 4 + 4 * τ * q τ ^ 3 +
              2 * (τ ^ 2 - α) * q τ ^ 2 + β := by
  rfl

/-- Openness of the domain of a local Painlevé IV solution. -/
theorem IsPainleveIVOn.isOpen {q : ℝ → ℝ} {α β : ℝ} {s : Set ℝ}
    (hq : IsPainleveIVOn q α β s) : IsOpen s := hq.1

/-- $C^2$ regularity of a local Painlevé IV solution on `s`. -/
theorem IsPainleveIVOn.contDiffOn {q : ℝ → ℝ} {α β : ℝ} {s : Set ℝ}
    (hq : IsPainleveIVOn q α β s) : ContDiffOn ℝ 2 q s := hq.2.1

/-- Pointwise Painlevé IV identity for $\tau \in s$. -/
theorem IsPainleveIVOn.eq {q : ℝ → ℝ} {α β : ℝ} {s : Set ℝ}
    (hq : IsPainleveIVOn q α β s) {τ : ℝ} (hτ : τ ∈ s) :
    q τ * deriv (deriv q) τ =
      (1 / 2 : ℝ) * deriv q τ ^ 2 + (3 / 2 : ℝ) * q τ ^ 4 + 4 * τ * q τ ^ 3 +
        2 * (τ ^ 2 - α) * q τ ^ 2 + β :=
  hq.2.2 τ hτ

/-- Continuity of a local Painlevé IV solution on `s`. -/
theorem IsPainleveIVOn.continuousOn {q : ℝ → ℝ} {α β : ℝ} {s : Set ℝ}
    (hq : IsPainleveIVOn q α β s) : ContinuousOn q s :=
  hq.contDiffOn.continuousOn

/-- Pointwise differentiability of a local Painlevé IV solution at every point of `s`. -/
theorem IsPainleveIVOn.differentiableAt {q : ℝ → ℝ} {α β : ℝ} {s : Set ℝ}
    (hq : IsPainleveIVOn q α β s) {τ : ℝ} (hτ : τ ∈ s) : DifferentiableAt ℝ q τ :=
  (hq.contDiffOn.contDiffAt (hq.isOpen.mem_nhds hτ)).differentiableAt (by norm_num)

/-- Pointwise differentiability of `deriv q` at every point of `s` for a local Painlevé IV
solution. -/
theorem IsPainleveIVOn.differentiableAt_deriv {q : ℝ → ℝ} {α β : ℝ} {s : Set ℝ}
    (hq : IsPainleveIVOn q α β s) {τ : ℝ} (hτ : τ ∈ s) : DifferentiableAt ℝ (deriv q) τ :=
  ((hq.contDiffOn.deriv_of_isOpen hq.isOpen (by norm_num)).contDiffAt
    (hq.isOpen.mem_nhds hτ)).differentiableAt one_ne_zero

/-- Restriction of a local Painlevé IV solution to an open subset `s ⊆ t`. -/
theorem IsPainleveIVOn.mono {q : ℝ → ℝ} {α β : ℝ} {s t : Set ℝ}
    (hq : IsPainleveIVOn q α β t) (hst : s ⊆ t) (hs : IsOpen s) :
    IsPainleveIVOn q α β s :=
  ⟨hs, hq.contDiffOn.mono hst, fun _ hτ ↦ hq.eq (hst hτ)⟩

/-- Congruence of `ODE.IsPainleveIVOn` under pointwise equality on `s`. -/
theorem IsPainleveIVOn.congr {q₁ q₂ : ℝ → ℝ} {α β : ℝ} {s : Set ℝ}
    (hq : IsPainleveIVOn q₁ α β s) (heq : EqOn q₁ q₂ s) :
    IsPainleveIVOn q₂ α β s := by
  refine ⟨hq.isOpen, hq.contDiffOn.congr heq.symm, fun τ hτ ↦ ?_⟩
  have hnhds : q₁ =ᶠ[𝓝 τ] q₂ := eventuallyEq_iff_exists_mem.mpr ⟨s, hq.isOpen.mem_nhds hτ, heq⟩
  rw [← hnhds.deriv.deriv_eq, ← hnhds.deriv_eq, ← heq hτ]
  exact hq.eq hτ

/-- Away from the zero locus $q(\tau) = 0$, every $C^2$ Painlevé IV solution is $C^n$ for every
natural number `n`. -/
theorem IsPainleveIVOn.contDiffOn_nat_of_ne_zero {q : ℝ → ℝ} {α β : ℝ} {s : Set ℝ}
    (hq : IsPainleveIVOn q α β s) (hq0 : ∀ τ ∈ s, q τ ≠ 0) (n : ℕ) : ContDiffOn ℝ n q s := by
  have hrec : ∀ k : ℕ, ContDiffOn ℝ (k + 1) q s → ContDiffOn ℝ (k + 2) q s := by
    intro k hk
    have hdq : ContDiffOn ℝ k (deriv q) s := hk.deriv_of_isOpen hq.isOpen (by norm_num)
    have hk_q : ContDiffOn ℝ k q s := hk.of_le (by exact_mod_cast Nat.le_succ k)
    have hnum : ContDiffOn ℝ k
        (fun τ : ℝ ↦
          (1 / 2 : ℝ) * deriv q τ ^ 2 + (3 / 2 : ℝ) * q τ ^ 4 + 4 * τ * q τ ^ 3 +
            2 * (τ ^ 2 - α) * q τ ^ 2 + β) s :=
      ((((contDiffOn_const.mul (hdq.pow 2)).add (contDiffOn_const.mul (hk_q.pow 4))).add
        ((contDiffOn_const.mul contDiffOn_id).mul (hk_q.pow 3))).add
        ((contDiffOn_const.mul ((contDiffOn_id.pow 2).sub contDiffOn_const)).mul
          (hk_q.pow 2))).add contDiffOn_const
    have hd2 : ContDiffOn ℝ k (deriv (deriv q)) s := by
      refine (hnum.div hk_q hq0).congr fun τ hτ ↦ ?_
      dsimp only [Pi.div_apply]
      rw [eq_div_iff (hq0 τ hτ), mul_comm (deriv (deriv q) τ)]
      exact hq.eq hτ
    have hd1 : ContDiffOn ℝ (k + 1) (deriv q) s :=
      (contDiffOn_succ_iff_deriv_of_isOpen hq.isOpen).mpr
        ⟨(hq.contDiffOn.deriv_of_isOpen hq.isOpen (by norm_num)).differentiableOn one_ne_zero,
          by simp, hd2⟩
    exact (contDiffOn_succ_iff_deriv_of_isOpen hq.isOpen).mpr
      ⟨hq.contDiffOn.differentiableOn (by norm_num), by simp, hd1⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 3 with hn | hn
    · exact hq.contDiffOn.of_le (by exact_mod_cast (by omega : n ≤ 2))
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact hrec k (ih (k + 1) (by omega))

/-- Smoothness bootstrap: away from the zero locus $q(\tau) = 0$, every $C^2$ Painlevé IV
solution is $C^\infty$ on `s`. -/
theorem IsPainleveIVOn.contDiffOn_top_of_ne_zero {q : ℝ → ℝ} {α β : ℝ} {s : Set ℝ}
    (hq : IsPainleveIVOn q α β s) (hq0 : ∀ τ ∈ s, q τ ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) q s :=
  contDiffOn_infty.mpr (hq.contDiffOn_nat_of_ne_zero hq0)

/-- Predicate asserting that `q : ℝ → ℝ` is a global $C^2$ solution of the fourth Painlevé
equation on $\mathbb{R}$. -/
def IsPainleveIV (q : ℝ → ℝ) (α β : ℝ) : Prop :=
  ContDiff ℝ 2 q ∧
    ∀ τ : ℝ,
      q τ * deriv (deriv q) τ =
        (1 / 2 : ℝ) * deriv q τ ^ 2 + (3 / 2 : ℝ) * q τ ^ 4 + 4 * τ * q τ ^ 3 +
          2 * (τ ^ 2 - α) * q τ ^ 2 + β

lemma isPainleveIV_def (q : ℝ → ℝ) (α β : ℝ) :
    IsPainleveIV q α β =
      (ContDiff ℝ 2 q ∧
        ∀ τ : ℝ,
          q τ * deriv (deriv q) τ =
            (1 / 2 : ℝ) * deriv q τ ^ 2 + (3 / 2 : ℝ) * q τ ^ 4 + 4 * τ * q τ ^ 3 +
              2 * (τ ^ 2 - α) * q τ ^ 2 + β) := by
  rfl

lemma isPainleveIV_iff {q : ℝ → ℝ} {α β : ℝ} :
    IsPainleveIV q α β ↔
      ContDiff ℝ 2 q ∧
        ∀ τ : ℝ,
          q τ * deriv (deriv q) τ =
            (1 / 2 : ℝ) * deriv q τ ^ 2 + (3 / 2 : ℝ) * q τ ^ 4 + 4 * τ * q τ ^ 3 +
              2 * (τ ^ 2 - α) * q τ ^ 2 + β := by
  rfl

/-- Equivalence between global Painlevé IV solutions on $\mathbb{R}$ and `IsPainleveIVOn` on
`Set.univ`. -/
theorem isPainleveIV_iff_isPainleveIVOn_univ {q : ℝ → ℝ} {α β : ℝ} :
    IsPainleveIV q α β ↔ IsPainleveIVOn q α β univ := by
  simp [isPainleveIV_iff, isPainleveIVOn_iff, contDiffOn_univ]

/-- Restriction of a global Painlevé IV solution to any open subset `s ⊆ ℝ`. -/
theorem IsPainleveIV.on {q : ℝ → ℝ} {α β : ℝ} (hq : IsPainleveIV q α β) {s : Set ℝ}
    (hs : IsOpen s) : IsPainleveIVOn q α β s :=
  (isPainleveIV_iff_isPainleveIVOn_univ.mp hq).mono (subset_univ _) hs

end PainleveIV

/-! ### 4. Positive Witnesses and Negative Counterexamples -/

section Witnesses

/-- Base-case witness: the zero function solves homogeneous Painlevé II ($P_{\mathrm{II}}(0)$). -/
theorem isPainleveII_zero : IsPainleveII 0 0 := by
  refine ⟨contDiff_const, fun τ ↦ ?_⟩
  change deriv (deriv fun _ : ℝ ↦ (0 : ℝ)) τ = 2 * (0 : ℝ) ^ 3 + τ * 0 + 0
  simp

/-- Rational witness for Painlevé II: $q(\tau) = -\tau^{-1}$ solves $P_{\mathrm{II}}(1)$ on
$\{\tau \in \mathbb{R} \mid \tau \neq 0\}$. -/
theorem isPainleveIIOn_neg_inv :
    IsPainleveIIOn (fun τ : ℝ ↦ -τ⁻¹) 1 {τ : ℝ | τ ≠ 0} := by
  refine ⟨isOpen_ne, (contDiffOn_id.inv fun _ h ↦ h).neg, fun τ (hτ : τ ≠ 0) ↦ ?_⟩
  have heq1 : deriv (fun x : ℝ ↦ -x⁻¹) =ᶠ[𝓝 τ] fun x : ℝ ↦ x ^ (-2 : ℤ) := by
    filter_upwards [isOpen_ne.mem_nhds hτ] with x hx
    have h1 := (hasDerivAt_inv hx).fun_neg.deriv
    rw [h1, neg_neg, zpow_neg, zpow_two, sq]
  have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (-2 : ℤ)) (-2 * τ ^ (-3 : ℤ)) τ := by
    have h := hasDerivAt_zpow (-2 : ℤ) τ (Or.inl hτ)
    convert h using 1
    push_cast
    ring
  rw [(hd2.congr_of_eventuallyEq heq1).deriv]
  have h1 : (-τ⁻¹) ^ 3 = -τ ^ (-3 : ℤ) := by
    rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]; ring
  rw [h1]
  field_simp
  ring

/-- Non-tautology counterexample: the constant function $q \equiv 1$ fails $P_{\mathrm{II}}(0)$. -/
theorem not_isPainleveII_const_one : ¬ IsPainleveII (fun _ : ℝ ↦ 1) 0 := by
  intro h
  have h0 := h.2 0
  simp at h0

/-- Constant non-trivial witness for Painlevé III: $q \equiv 1$ solves
$P_{\mathrm{III}}(\alpha, \beta, \gamma, \delta)$ whenever $\alpha + \beta = 0$ and
$\gamma + \delta = 0$. -/
theorem isPainleveIII_const_one {α β γ δ : ℝ} (h1 : α + β = 0) (h2 : γ + δ = 0) :
    IsPainleveIII (fun _ : ℝ ↦ 1) α β γ δ := by
  refine ⟨contDiff_const, fun τ ↦ ?_⟩
  simp only [deriv_const', one_pow, mul_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, zero_add]
  calc (0 : ℝ) = τ * (γ + δ) + (α + β) := by rw [h1, h2]; ring
    _ = γ * τ + α + β + δ * τ := by ring

/-- Power-law witness for Painlevé III: $q(\tau) = \tau^{-1/3}$ solves
$P_{\mathrm{III}}(0, -4, 4, 0)$ on $(0, \infty)$. -/
theorem isPainleveIIIOn_rpow_neg_third :
    IsPainleveIIIOn (fun τ : ℝ ↦ τ ^ (-(1 / 3 : ℝ))) 0 (-4) 4 0 (Set.Ioi 0) := by
  have hcd : ContDiffOn ℝ 2 (fun τ : ℝ ↦ τ ^ (-(1 / 3 : ℝ))) (Set.Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx
  refine ⟨isOpen_Ioi, hcd, fun τ (hτ : 0 < τ) ↦ ?_⟩
  have hq : ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ))) x =
        -(1 / 3 : ℝ) * x ^ (-(4 / 3 : ℝ)) := by
    intro x (hx : 0 < x)
    have hd := Real.hasDerivAt_rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hx.ne')
    rw [hd.deriv]
    congr 2
    norm_num
  have heq1 : deriv (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ))) =ᶠ[𝓝 τ]
      fun x : ℝ ↦ -(1 / 3 : ℝ) * x ^ (-(4 / 3 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with x hx
    exact hq x hx
  have hd2 : HasDerivAt (fun x : ℝ ↦ -(1 / 3 : ℝ) * x ^ (-(4 / 3 : ℝ)))
      ((4 / 9 : ℝ) * τ ^ (-(7 / 3 : ℝ))) τ := by
    have hd := (Real.hasDerivAt_rpow_const (p := -(4 / 3 : ℝ)) (Or.inl hτ.ne')).const_mul
      (-(1 / 3 : ℝ))
    refine hd.congr_deriv ?_
    rw [show -(4 / 3 : ℝ) - 1 = -(7 / 3 : ℝ) by norm_num]
    ring
  rw [(hd2.congr_of_eventuallyEq heq1).deriv, hq τ hτ]
  have hpow4 : (τ ^ (-(1 / 3 : ℝ))) ^ 4 = τ ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; congr 1; norm_num
  have hmul1 : τ * τ ^ (-(1 / 3 : ℝ)) * τ ^ (-(7 / 3 : ℝ)) = τ ^ (-(5 / 3 : ℝ)) := by
    calc τ * τ ^ (-(1 / 3 : ℝ)) * τ ^ (-(7 / 3 : ℝ))
      _ = τ ^ (1 : ℝ) * τ ^ (-(1 / 3 : ℝ)) * τ ^ (-(7 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = τ ^ ((1 : ℝ) + -(1 / 3 : ℝ) + -(7 / 3 : ℝ)) := by
        rw [← Real.rpow_add hτ, ← Real.rpow_add hτ]
      _ = τ ^ (-(5 / 3 : ℝ)) := by congr 1; norm_num
  have hmul2 : τ * (τ ^ (-(4 / 3 : ℝ))) ^ 2 = τ ^ (-(5 / 3 : ℝ)) := by
    calc τ * (τ ^ (-(4 / 3 : ℝ))) ^ 2
      _ = τ ^ (1 : ℝ) * (τ ^ (-(4 / 3 : ℝ))) ^ (2 : ℕ) := by rw [Real.rpow_one]
      _ = τ ^ (1 : ℝ) * τ ^ (-(4 / 3 : ℝ) * (2 : ℕ)) := by
        rw [← Real.rpow_natCast (τ ^ (-(4 / 3 : ℝ))) 2, ← Real.rpow_mul hτ.le]
      _ = τ ^ ((1 : ℝ) + -(4 / 3 : ℝ) * 2) := by
        push_cast; rw [← Real.rpow_add hτ]
      _ = τ ^ (-(5 / 3 : ℝ)) := by congr 1; norm_num
  have hmul3 : τ ^ (-(1 / 3 : ℝ)) * τ ^ (-(4 / 3 : ℝ)) = τ ^ (-(5 / 3 : ℝ)) := by
    rw [← Real.rpow_add hτ]; congr 1; norm_num
  have hmul4 : τ * τ ^ (-(4 / 3 : ℝ)) = τ ^ (-(1 / 3 : ℝ)) := by
    calc τ * τ ^ (-(4 / 3 : ℝ))
      _ = τ ^ (1 : ℝ) * τ ^ (-(4 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = τ ^ ((1 : ℝ) + -(4 / 3 : ℝ)) := by rw [← Real.rpow_add hτ]
      _ = τ ^ (-(1 / 3 : ℝ)) := by congr 1; norm_num
  calc τ * τ ^ (-(1 / 3 : ℝ)) * ((4 / 9 : ℝ) * τ ^ (-(7 / 3 : ℝ)))
    _ = (4 / 9 : ℝ) * (τ * τ ^ (-(1 / 3 : ℝ)) * τ ^ (-(7 / 3 : ℝ))) := by ring
    _ = (4 / 9 : ℝ) * τ ^ (-(5 / 3 : ℝ)) := by rw [hmul1]
    _ = (1 / 9 : ℝ) * τ ^ (-(5 / 3 : ℝ)) + (1 / 3 : ℝ) * τ ^ (-(5 / 3 : ℝ)) := by ring
    _ = (1 / 9 : ℝ) * (τ * (τ ^ (-(4 / 3 : ℝ))) ^ 2) +
        (1 / 3 : ℝ) * (τ ^ (-(1 / 3 : ℝ)) * τ ^ (-(4 / 3 : ℝ))) +
        4 * (τ * τ ^ (-(4 / 3 : ℝ))) + (-4) * τ ^ (-(1 / 3 : ℝ)) := by
      rw [hmul2, hmul3, hmul4]; ring
    _ = τ * (-(1 / 3 : ℝ) * τ ^ (-(4 / 3 : ℝ))) ^ 2 -
        τ ^ (-(1 / 3 : ℝ)) * (-(1 / 3 : ℝ) * τ ^ (-(4 / 3 : ℝ))) +
        4 * τ * (τ ^ (-(1 / 3 : ℝ))) ^ 4 + 0 * (τ ^ (-(1 / 3 : ℝ))) ^ 3 +
        (-4) * τ ^ (-(1 / 3 : ℝ)) + 0 * τ := by
      rw [hpow4]; ring

/-- Non-tautology counterexample: the constant function $q \equiv 1$ fails
$P_{\mathrm{III}}(0, 0, 4, 0)$. -/
theorem not_isPainleveIII_const_one : ¬ IsPainleveIII (fun _ : ℝ ↦ 1) 0 0 4 0 := by
  intro h
  have h1 := h.2 1
  simp at h1

/-- Linear polynomial witness for Painlevé IV: $q(\tau) = -2\tau$ solves
$P_{\mathrm{IV}}(0, -2)$ globally on $\mathbb{R}$. -/
theorem isPainleveIV_neg_two_mul : IsPainleveIV (fun τ : ℝ ↦ -2 * τ) 0 (-2) := by
  have hcd : ContDiff ℝ 2 (fun τ : ℝ ↦ -2 * τ) := contDiff_const.mul contDiff_id
  refine ⟨hcd, fun τ ↦ ?_⟩
  have h1 : deriv (fun x : ℝ ↦ -2 * x) = fun _ : ℝ ↦ (-2 : ℝ) := by
    ext x
    exact ((hasDerivAt_id x).const_mul (-2 : ℝ)).congr_deriv (mul_one _) |>.deriv
  rw [h1, deriv_const']
  simp only [mul_zero]
  ring

/-- Rational witness for Painlevé IV with both parameters nonzero:
$q(\tau) = -2\tau - \tau^{-1}$ solves $P_{\mathrm{IV}}(1, -8)$ on
$\{\tau \in \mathbb{R} \mid \tau \neq 0\}$. -/
theorem isPainleveIVOn_neg_two_mul_sub_inv :
    IsPainleveIVOn (fun τ : ℝ ↦ -2 * τ - τ⁻¹) 1 (-8) {τ : ℝ | τ ≠ 0} := by
  have hcd : ContDiffOn ℝ 2 (fun τ : ℝ ↦ -2 * τ - τ⁻¹) {τ : ℝ | τ ≠ 0} :=
    (contDiff_const.mul contDiff_id).contDiffOn.sub (contDiffOn_id.inv fun _ h ↦ h)
  refine ⟨isOpen_ne, hcd, fun τ (hτ : τ ≠ 0) ↦ ?_⟩
  have hq : ∀ x : ℝ, x ≠ 0 →
      deriv (fun t : ℝ ↦ -2 * t - t⁻¹) x = -2 + x ^ (-2 : ℤ) := by
    intro x hx
    have hd := (((hasDerivAt_id x).const_mul (-2 : ℝ)).fun_sub (hasDerivAt_inv hx)).deriv
    change deriv (fun t : ℝ ↦ -2 * t - t⁻¹) x = -2 * 1 - -(x ^ 2)⁻¹ at hd
    rw [hd, zpow_neg, zpow_two]
    ring
  have heq1 : deriv (fun t : ℝ ↦ -2 * t - t⁻¹) =ᶠ[𝓝 τ] fun x : ℝ ↦ -2 + x ^ (-2 : ℤ) := by
    filter_upwards [isOpen_ne.mem_nhds hτ] with x hx
    exact hq x hx
  have hd2 : HasDerivAt (fun x : ℝ ↦ -2 + x ^ (-2 : ℤ)) (-2 * τ ^ (-3 : ℤ)) τ := by
    have hd := (hasDerivAt_const τ (-2 : ℝ)).add (hasDerivAt_zpow (-2 : ℤ) τ (Or.inl hτ))
    refine hd.congr_deriv ?_
    push_cast
    ring
  rw [(hd2.congr_of_eventuallyEq heq1).deriv, hq τ hτ]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- Non-tautology counterexample: the constant function $q \equiv 1$ fails
$P_{\mathrm{IV}}(0, 0)$. -/
theorem not_isPainleveIV_const_one : ¬ IsPainleveIV (fun _ : ℝ ↦ 1) 0 0 := by
  intro h
  have h0 := h.2 0
  simp at h0
  norm_num at h0

end Witnesses

end ODE

end
