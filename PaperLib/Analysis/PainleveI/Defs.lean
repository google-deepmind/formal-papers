module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The First Painlevé Equation: Movable Poles, Formal Recurrence, and Real Asymptotics

Standard Lean axioms for the first Painlevé differential equation
$$y''(x) = 6 y(x)^2 - x$$
on open subsets of $\mathbb{R}$, its autonomous Weierstrass double-pole model $y'' = 6 y^2$,
finite-time movable-pole blowup on every left half-line $(-\infty, x_0)$ (and consequent
nonexistence of global real solutions on $\mathbb{R}$), the formal asymptotic recurrence sequence
`ODE.painleveIAlpha` and its unconditional Joshi–Kitaev normalized limit `ODE.painleveIStokesConst`,
Poincaré asymptotic series predicates as $x \to +\infty$ for both branches $\pm\sqrt{x / 6}$ with
asymptotic coefficient uniqueness, and the Legendre-duplication Gamma asymptotic bridge.

## Main declarations

- **Painlevé I and autonomous Weierstrass limit**: `ODE.IsPainleveIOn`, `ODE.IsPainleveI`,
  `ODE.isPainleveI_iff_isPainleveIOn_univ`, `ODE.IsAutonomousPainleveIOn`, `ODE.doublePoleModel`,
  `ODE.isAutonomousPainleveIOn_doublePoleModel`, `ODE.isAutonomousPainleveIOn_doublePoleModel_Ioi`,
  `ODE.isAutonomousPainleveIOn_doublePoleModel_Iio`, `ODE.not_isPainleveIOn_doublePoleModel`.
- **Movable-pole blowup and global nonexistence (sharpness (under standard Lean axioms))**:
  `ODE.not_exists_isPainleveIOn_Iio`, `ODE.not_exists_isPainleveIOn_of_Iio_subset`,
  `ODE.not_exists_isPainleveI`.
- **Formal Painlevé I recurrence and Joshi–Kitaev convergence**:
  `ODE.painleveIAlpha`, `ODE.painleveIAlpha_pos`, `ODE.painleveIAlpha_succ`,
  `ODE.painleveIAlpha_succ_full`, `ODE.painleveIStokesConst`,
  `ODE.tendsto_painleveIAlpha_div_factorial_sq`, `ODE.painleveIStokesConst_pos`,
  `ODE.painleveIStokesConst_mem_Icc`, `ODE.not_summable_painleveIAlpha_mul_pow`.
- **Poincaré asymptotic expansions as $x \to +\infty$ and uniqueness**:
  `ODE.painleveIPosTerm`, `ODE.painleveINegTerm`, `ODE.painleveIPosTerm_zero`,
  `ODE.painleveIPosTerm_one`, `ODE.painleveINegTerm_zero`, `ODE.painleveINegTerm_one`,
  `ODE.HasPainleveIScaleExpansion`, `ODE.HasPainleveIPosExpansion`, `ODE.HasPainleveINegExpansion`,
  `ODE.HasPainleveIPosExpansion.tendsto_div_sqrt`, `ODE.HasPainleveINegExpansion.tendsto_div_sqrt`,
  `ODE.not_hasPainleveIPosExpansion_and_negExpansion`, `ODE.painleveIScaleExpansion_unique`.
- **Gamma-function duplication bridge**: `ODE.tendsto_gamma_two_mul_sub_half_div_factorial_sq`,
  `ODE.tendsto_painleveIAlpha_div_gamma_eq_stokes_div`, `ODE.stokesTargetConst_approx`.
-/

public section

namespace ODE

open Asymptotics Filter
open scoped Nat Topology

/-! ### 1. The First Painlevé ODE, Autonomous Double-Pole Witness, and Movable-Pole Blowup -/

section PainleveIODE

open Set

/-- Predicate asserting that `y : ℝ → ℝ` is a classical $C^2$ solution of the first Painlevé
differential equation $y''(x) = 6 y(x)^2 - x$ on an open subset `s ⊆ ℝ`. Requiring `IsOpen s`
ensures that iterated Mathlib `deriv` coincides on `s` with classical interior derivatives. -/
def IsPainleveIOn (y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ ∀ x ∈ s, deriv (deriv y) x = 6 * (y x) ^ 2 - x

lemma isPainleveIOn_def (y : ℝ → ℝ) (s : Set ℝ) :
    IsPainleveIOn y s =
      (IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ ∀ x ∈ s, deriv (deriv y) x = 6 * (y x) ^ 2 - x) := by rfl

@[simp, grind =]
lemma isPainleveIOn_iff {y : ℝ → ℝ} {s : Set ℝ} :
    IsPainleveIOn y s ↔
      IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ ∀ x ∈ s, deriv (deriv y) x = 6 * (y x) ^ 2 - x := by rfl

/-- Openness of the domain of a local Painlevé I solution. -/
theorem IsPainleveIOn.isOpen {y : ℝ → ℝ} {s : Set ℝ} (hy : IsPainleveIOn y s) : IsOpen s := hy.1

/-- $C^2$ regularity of a local Painlevé I solution on `s`. -/
theorem IsPainleveIOn.contDiffOn {y : ℝ → ℝ} {s : Set ℝ} (hy : IsPainleveIOn y s) :
    ContDiffOn ℝ 2 y s := hy.2.1

/-- Pointwise second-derivative identity $y''(x) = 6 y(x)^2 - x$ for $x \in s$. -/
theorem IsPainleveIOn.deriv_deriv_eq {y : ℝ → ℝ} {s : Set ℝ} (hy : IsPainleveIOn y s)
    {x : ℝ} (hx : x ∈ s) : deriv (deriv y) x = 6 * (y x) ^ 2 - x := hy.2.2 x hx

/-- Continuity of a local Painlevé I solution on `s`. -/
theorem IsPainleveIOn.continuousOn {y : ℝ → ℝ} {s : Set ℝ} (hy : IsPainleveIOn y s) :
    ContinuousOn y s := hy.contDiffOn.continuousOn

/-- Pointwise differentiability of a local Painlevé I solution at every point of `s`. -/
theorem IsPainleveIOn.differentiableAt {y : ℝ → ℝ} {s : Set ℝ} (hy : IsPainleveIOn y s)
    {x : ℝ} (hx : x ∈ s) : DifferentiableAt ℝ y x :=
  (hy.contDiffOn.contDiffAt (hy.isOpen.mem_nhds hx)).differentiableAt (by norm_num)

/-- Pointwise differentiability of `deriv y` at every point of `s` for a local Painlevé I
solution. -/
theorem IsPainleveIOn.differentiableAt_deriv {y : ℝ → ℝ} {s : Set ℝ} (hy : IsPainleveIOn y s)
    {x : ℝ} (hx : x ∈ s) : DifferentiableAt ℝ (deriv y) x :=
  ((hy.contDiffOn.deriv_of_isOpen hy.isOpen (by norm_num)).contDiffAt
    (hy.isOpen.mem_nhds hx)).differentiableAt one_ne_zero

/-- Restriction of a Painlevé I solution to any open subset `s ⊆ t`. -/
theorem IsPainleveIOn.mono {y : ℝ → ℝ} {s t : Set ℝ} (hy : IsPainleveIOn y t)
    (hst : s ⊆ t) (hs : IsOpen s) : IsPainleveIOn y s :=
  ⟨hs, hy.contDiffOn.mono hst, fun _ hx ↦ hy.deriv_deriv_eq (hst hx)⟩

/-- Congruence of `ODE.IsPainleveIOn` under pointwise equality on the open set `s`. -/
theorem IsPainleveIOn.congr {y₁ y₂ : ℝ → ℝ} {s : Set ℝ} (hy : IsPainleveIOn y₁ s)
    (heq : EqOn y₁ y₂ s) : IsPainleveIOn y₂ s := by
  refine ⟨hy.isOpen, hy.contDiffOn.congr heq.symm, fun x hx ↦ ?_⟩
  have hnhds : y₁ =ᶠ[𝓝 x] y₂ := eventuallyEq_iff_exists_mem.mpr ⟨s, hy.isOpen.mem_nhds hx, heq⟩
  rw [← hnhds.deriv.deriv_eq, hy.deriv_deriv_eq hx, heq hx]

/-- Predicate asserting that `y : ℝ → ℝ` is a global $C^2$ solution of the first Painlevé
differential equation $y''(x) = 6 y(x)^2 - x$ on all of $\mathbb{R}$. -/
def IsPainleveI (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 y ∧ ∀ x : ℝ, deriv (deriv y) x = 6 * (y x) ^ 2 - x

lemma isPainleveI_def (y : ℝ → ℝ) :
    IsPainleveI y = (ContDiff ℝ 2 y ∧ ∀ x : ℝ, deriv (deriv y) x = 6 * (y x) ^ 2 - x) := by rfl

@[simp, grind =]
lemma isPainleveI_iff {y : ℝ → ℝ} :
    IsPainleveI y ↔ ContDiff ℝ 2 y ∧ ∀ x : ℝ, deriv (deriv y) x = 6 * (y x) ^ 2 - x := by rfl

/-- Equivalence between global Painlevé I solutions on $\mathbb{R}$ and `IsPainleveIOn` on
`Set.univ`. -/
theorem isPainleveI_iff_isPainleveIOn_univ {y : ℝ → ℝ} :
    IsPainleveI y ↔ IsPainleveIOn y univ := by
  simp [contDiffOn_univ]

/-- Predicate asserting that `y : ℝ → ℝ` is a classical $C^2$ solution of the autonomous
Painlevé I (degenerate Weierstrass elliptic) equation $y''(x) = 6 y(x)^2$ on an open subset
`s ⊆ ℝ`. -/
def IsAutonomousPainleveIOn (y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ ∀ x ∈ s, deriv (deriv y) x = 6 * (y x) ^ 2

lemma isAutonomousPainleveIOn_def (y : ℝ → ℝ) (s : Set ℝ) :
    IsAutonomousPainleveIOn y s =
      (IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ ∀ x ∈ s, deriv (deriv y) x = 6 * (y x) ^ 2) := by rfl

@[simp, grind =]
lemma isAutonomousPainleveIOn_iff {y : ℝ → ℝ} {s : Set ℝ} :
    IsAutonomousPainleveIOn y s ↔
      IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ ∀ x ∈ s, deriv (deriv y) x = 6 * (y x) ^ 2 := by rfl

/-- Restriction of an autonomous Painlevé I solution to an open subset `s ⊆ t`. -/
theorem IsAutonomousPainleveIOn.mono {y : ℝ → ℝ} {s t : Set ℝ}
    (hy : IsAutonomousPainleveIOn y t) (hst : s ⊆ t) (hs : IsOpen s) :
    IsAutonomousPainleveIOn y s :=
  ⟨hs, hy.2.1.mono hst, fun x hx ↦ hy.2.2 x (hst hx)⟩

/-- Canonical movable double-pole profile $(x - c)^{-2}$ centered at $c \in \mathbb{R}$, governing
both the autonomous Weierstrass limit $y'' = 6 y^2$ and the leading Laurent singularity of every
movable pole of Painlevé I. -/
noncomputable def doublePoleModel (c : ℝ) (x : ℝ) : ℝ :=
  (x - c) ^ (-2 : ℤ)

lemma doublePoleModel_def (c x : ℝ) : doublePoleModel c x = (x - c) ^ (-2 : ℤ) := by rfl

@[simp]
lemma doublePoleModel_self (c : ℝ) : doublePoleModel c c = 0 := by
  rw [doublePoleModel_def, sub_self]; norm_num

/-- Strict positivity of `doublePoleModel c x` away from the pole $x = c$. -/
theorem doublePoleModel_pos {c x : ℝ} (hx : x ≠ c) : 0 < doublePoleModel c x := by
  rw [doublePoleModel_def, zpow_neg, zpow_ofNat]
  exact inv_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))

/-- First derivative of `doublePoleModel c` at $x \neq c$:
$\frac{d}{dx}(x - c)^{-2} = -2 (x - c)^{-3}$. -/
theorem hasDerivAt_doublePoleModel {c x : ℝ} (hx : x ≠ c) :
    HasDerivAt (doublePoleModel c) (-2 * (x - c) ^ (-3 : ℤ)) x := by
  rw [funext (doublePoleModel_def c)]
  have h := (hasDerivAt_zpow (-2 : ℤ) (x - c) (Or.inl (sub_ne_zero.mpr hx))).comp x
    ((hasDerivAt_id x).sub_const c)
  exact h.congr_deriv (by push_cast; ring)

/-- Pointwise formula for `deriv (doublePoleModel c) x` away from $c$. -/
theorem deriv_doublePoleModel {c x : ℝ} (hx : x ≠ c) :
    deriv (doublePoleModel c) x = -2 * (x - c) ^ (-3 : ℤ) :=
  (hasDerivAt_doublePoleModel hx).deriv

/-- Second derivative of `doublePoleModel c` at $x \neq c$:
$\frac{d^2}{dx^2}(x - c)^{-2} = 6 (x - c)^{-4} = 6 ((x - c)^{-2})^2$. -/
theorem deriv_deriv_doublePoleModel {c x : ℝ} (hx : x ≠ c) :
    deriv (deriv (doublePoleModel c)) x = 6 * (doublePoleModel c x) ^ 2 := by
  have hsub : x - c ≠ 0 := sub_ne_zero.mpr hx
  have heq : deriv (doublePoleModel c) =ᶠ[𝓝 x] fun z ↦ -2 * (z - c) ^ (-3 : ℤ) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    exact deriv_doublePoleModel hz
  have hd : HasDerivAt (fun z : ℝ ↦ -2 * (z - c) ^ (-3 : ℤ))
      ((-2 : ℝ) * ((-3 : ℤ) * (x - c) ^ (-3 - 1 : ℤ) * 1)) x :=
    ((hasDerivAt_zpow (-3 : ℤ) (x - c) (Or.inl hsub)).comp x
      ((hasDerivAt_id x).sub_const c)).const_mul (-2)
  rw [(hd.congr_of_eventuallyEq heq).deriv, doublePoleModel_def,
    show (-3 - 1 : ℤ) = -4 by norm_num,
    show (x - c) ^ (-4 : ℤ) = ((x - c) ^ (-2 : ℤ)) ^ 2 by rw [sq, ← zpow_add₀ hsub]; norm_num]
  push_cast; ring

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `doublePoleModel c` on the punctured line
$\{x \in \mathbb{R} \mid x \neq c\}$. -/
theorem contDiffOn_doublePoleModel (c : ℝ) :
    ContDiffOn ℝ ⊤ (doublePoleModel c) {x : ℝ | x ≠ c} := by
  have heq : EqOn (doublePoleModel c) (fun x : ℝ ↦ ((x - c) ^ 2)⁻¹) {x : ℝ | x ≠ c} :=
    fun x _ ↦ by rw [doublePoleModel_def, zpow_neg, zpow_ofNat]
  exact (ContDiffOn.inv (((contDiff_id.sub contDiff_const).pow 2).contDiffOn)
    fun x hx ↦ pow_ne_zero 2 (sub_ne_zero.mpr hx)).congr heq

/-- **Base-case (under standard Lean axioms) witness:** for every $c \in \mathbb{R}$,
  `doublePoleModel c` solves the
autonomous Painlevé I equation $y'' = 6 y^2$ on $\{x \in \mathbb{R} \mid x \neq c\}$. -/
theorem isAutonomousPainleveIOn_doublePoleModel (c : ℝ) :
    IsAutonomousPainleveIOn (doublePoleModel c) {x : ℝ | x ≠ c} :=
  ⟨isOpen_ne, (contDiffOn_doublePoleModel c).of_le le_top,
    fun _ hx ↦ deriv_deriv_doublePoleModel hx⟩

/-- For every $c \in \mathbb{R}$, `doublePoleModel c` solves the autonomous Painlevé I equation on
the right half-line $(c, \infty)$. -/
theorem isAutonomousPainleveIOn_doublePoleModel_Ioi (c : ℝ) :
    IsAutonomousPainleveIOn (doublePoleModel c) (Ioi c) :=
  (isAutonomousPainleveIOn_doublePoleModel c).mono (fun _ hx ↦ ne_of_gt hx) isOpen_Ioi

/-- For every $c \in \mathbb{R}$, `doublePoleModel c` solves the autonomous Painlevé I equation on
the left half-line $(-\infty, c)$. -/
theorem isAutonomousPainleveIOn_doublePoleModel_Iio (c : ℝ) :
    IsAutonomousPainleveIOn (doublePoleModel c) (Iio c) :=
  (isAutonomousPainleveIOn_doublePoleModel c).mono (fun _ hx ↦ ne_of_lt hx) isOpen_Iio

/-- Non-autonomous separation witness: `doublePoleModel c` never solves the non-autonomous
Painlevé I equation $y'' = 6 y^2 - x$ on any nonempty open set $s \subseteq \mathbb{R}$. -/
theorem not_isPainleveIOn_doublePoleModel (c : ℝ) {s : Set ℝ} (hs_ne : s.Nonempty) :
    ¬ IsPainleveIOn (doublePoleModel c) s := by
  intro hy
  obtain ⟨x₁, hx₁⟩ := hs_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hy.isOpen x₁ hx₁
  let z₁ : ℝ := x₁ + r / 4
  let z₂ : ℝ := x₁ + r / 2
  let z₃ : ℝ := x₁ + 3 * r / 4
  have hz₁ : z₁ ∈ s := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; dsimp [z₁]; rw [abs_of_pos (by linarith)]; linarith)
  have hz₂ : z₂ ∈ s := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; dsimp [z₂]; rw [abs_of_pos (by linarith)]; linarith)
  have hz₃ : z₃ ∈ s := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; dsimp [z₃]; rw [abs_of_pos (by linarith)]; linarith)
  have h12 : z₁ ≠ z₂ := by dsimp [z₁, z₂]; linarith
  have h13 : z₁ ≠ z₃ := by dsimp [z₁, z₃]; linarith
  have h23 : z₂ ≠ z₃ := by dsimp [z₂, z₃]; linarith
  have hex : ∃ x ∈ s, x ≠ c ∧ x ≠ 0 := by
    by_cases hc1 : z₁ = c
    · by_cases hz20 : z₂ = 0
      · exact ⟨z₃, hz₃, fun h ↦ h13 (hc1.trans h.symm), fun h ↦ h23 (hz20.trans h.symm)⟩
      · exact ⟨z₂, hz₂, fun h ↦ h12 (hc1.trans h.symm), hz20⟩
    · by_cases hz10 : z₁ = 0
      · by_cases hc2 : z₂ = c
        · exact ⟨z₃, hz₃, fun h ↦ h23 (hc2.trans h.symm), fun h ↦ h13 (hz10.trans h.symm)⟩
        · exact ⟨z₂, hz₂, hc2, fun h ↦ h12 (hz10.trans h.symm)⟩
      · exact ⟨z₁, hz₁, hc1, hz10⟩
  obtain ⟨x, hxs, hxc, hx0⟩ := hex
  have h1 := hy.deriv_deriv_eq hxs
  have h2 := deriv_deriv_doublePoleModel hxc
  exact hx0 (by linarith)

private lemma add_mul_sub_le_of_hasDerivAt_ge {f f' : ℝ → ℝ} {b m : ℝ}
    (hf : ∀ t ≥ b, HasDerivAt f (f' t) t) (hge : ∀ t ≥ b, m ≤ f' t) {t : ℝ} (ht : b ≤ t) :
    f b + m * (t - b) ≤ f t := by
  let h : ℝ → ℝ := fun s ↦ f s - m * s
  have hh : ∀ s ≥ b, HasDerivAt h (f' s - m) s := fun s hs ↦
    (hf s hs).sub (((hasDerivAt_id s).const_mul m).congr_deriv (mul_one m))
  have hmono : MonotoneOn h (Ici b) :=
    monotoneOn_of_deriv_nonneg (convex_Ici b)
      (fun s hs ↦ (hh s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hh s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hh s (interior_subset hs)).deriv]; linarith [hge s (interior_subset hs)])
  have hle : h b ≤ h t := hmono (le_rfl : b ∈ Ici b) ht ht
  dsimp only [h] at hle; linarith

/-- **Movable-pole blowup theorem: (under standard Lean axioms)** no real $C^2$ solution of the
  first Painlevé
equation $y''(x) = 6 y(x)^2 - x$ exists on any left half-line $(-\infty, x_0)$. Every local real
solution continued toward $-\infty$ encounters a finite-time movable pole. -/
theorem not_exists_isPainleveIOn_Iio (x₀ : ℝ) :
    ¬ ∃ y : ℝ → ℝ, IsPainleveIOn y (Iio x₀) := by
  rintro ⟨y, hy⟩
  let a : ℝ := max 1 (1 - x₀)
  have ha1 : 1 ≤ a := le_max_left 1 (1 - x₀)
  have hmem : ∀ t ≥ a, -t ∈ Iio x₀ := fun t ht ↦ by
    rw [mem_Iio]; linarith [le_max_right 1 (1 - x₀)]
  let g : ℝ → ℝ := fun t ↦ y (-t)
  let v : ℝ → ℝ := fun t ↦ -deriv y (-t)
  have hg_deriv : ∀ t ≥ a, HasDerivAt g (v t) t := fun t ht ↦
    ((hy.differentiableAt (hmem t ht)).hasDerivAt.comp t (hasDerivAt_id t).neg).congr_deriv
      (by dsimp [v]; ring)
  have hv_deriv : ∀ t ≥ a, HasDerivAt v (6 * (g t) ^ 2 + t) t := fun t ht ↦ by
    have hd := ((hy.differentiableAt_deriv (hmem t ht)).hasDerivAt.comp t
      (hasDerivAt_id t).neg).neg
    refine hd.congr_deriv ?_
    rw [hy.deriv_deriv_eq (hmem t ht)]; dsimp [g]; ring
  have hv_aff : ∀ t ≥ a, v a + 1 * (t - a) ≤ v t := fun t ht ↦
    add_mul_sub_le_of_hasDerivAt_ge hv_deriv
      (fun s hs ↦ by nlinarith [sq_nonneg (g s), ha1.trans hs]) ht
  let t₀ : ℝ := a + max 0 (1 - v a)
  have hat₀ : a ≤ t₀ := by dsimp [t₀]; linarith [le_max_left (0 : ℝ) (1 - v a)]
  have hv_ge_one : ∀ t ≥ t₀, 1 ≤ v t := fun t ht ↦ by
    have h := hv_aff t (hat₀.trans ht)
    dsimp [t₀] at ht; linarith [le_max_right 0 (1 - v a)]
  have hg_aff : ∀ t ≥ t₀, g t₀ + 1 * (t - t₀) ≤ g t := fun t ht ↦
    add_mul_sub_le_of_hasDerivAt_ge (fun s hs ↦ hg_deriv s (hat₀.trans hs)) hv_ge_one ht
  let t₁ : ℝ := t₀ + max 0 (1 - g t₀)
  have ht₀t₁ : t₀ ≤ t₁ := by dsimp [t₁]; linarith [le_max_left (0 : ℝ) (1 - g t₀)]
  have hat₁ : a ≤ t₁ := hat₀.trans ht₀t₁
  have hg_ge_one : ∀ t ≥ t₁, 1 ≤ g t := fun t ht ↦ by
    have h := hg_aff t (ht₀t₁.trans ht)
    dsimp [t₁] at ht; linarith [le_max_right 0 (1 - g t₀)]
  let E : ℝ → ℝ := fun t ↦ (v t) ^ 2 - 4 * (g t) ^ 3
  have hE_deriv : ∀ t ≥ t₁, HasDerivAt E (2 * t * v t) t := fun t ht ↦ by
    have hta : a ≤ t := hat₁.trans ht
    exact ((hv_deriv t hta).pow 2 |>.sub (((hg_deriv t hta).pow 3).const_mul 4)).congr_deriv
      (by ring)
  have hE_mono : ∀ t ≥ t₁, E t₁ ≤ E t := fun t ht ↦ by
    have h := add_mul_sub_le_of_hasDerivAt_ge (m := 0) hE_deriv
      (fun s hs ↦ by
        have hsv : 1 ≤ v s := hv_ge_one s (ht₀t₁.trans hs)
        have hst : 1 ≤ s := ha1.trans (hat₁.trans hs)
        nlinarith) ht
    linarith
  let M : ℝ := max 1 (-E t₁)
  let t₂ : ℝ := t₁ + max 0 (M - g t₀)
  have ht₁t₂ : t₁ ≤ t₂ := by dsimp [t₂]; linarith [le_max_left (0 : ℝ) (M - g t₀)]
  have hat₂ : a ≤ t₂ := hat₁.trans ht₁t₂
  have hv_sq_ge : ∀ t ≥ t₂, 2 * (g t) ^ 3 ≤ (v t) ^ 2 := fun t ht ↦ by
    have ht₁ : t₁ ≤ t := ht₁t₂.trans ht
    have hg_aff_t := hg_aff t (ht₀t₁.trans ht₁)
    have hM_le : M - g t₀ ≤ max 0 (M - g t₀) := le_max_right 0 (M - g t₀)
    have hgM : M ≤ g t := by dsimp [t₂] at ht; linarith
    have hg1 : 1 ≤ g t := (le_max_left 1 (-E t₁)).trans hgM
    have hgE : -E t₁ ≤ g t := (le_max_right 1 (-E t₁)).trans hgM
    have hcube : g t ≤ (g t) ^ 3 := by nlinarith [sq_nonneg (g t - 1)]
    have hEt : E t₁ ≤ (v t) ^ 2 - 4 * (g t) ^ 3 := hE_mono t ht₁
    nlinarith
  let Φ : ℝ → ℝ := fun t ↦ -2 * (Real.sqrt (g t))⁻¹
  have hΦ_deriv : ∀ t ≥ t₂, HasDerivAt Φ (v t / (g t * Real.sqrt (g t))) t := fun t ht ↦ by
    have hgt : 0 < g t := lt_of_lt_of_le zero_lt_one (hg_ge_one t (ht₁t₂.trans ht))
    have hsq_ne : Real.sqrt (g t) ≠ 0 := (Real.sqrt_pos.mpr hgt).ne'
    refine (((hg_deriv t (hat₂.trans ht)).sqrt hgt.ne').inv hsq_ne |>.const_mul (-2)).congr_deriv ?_
    rw [Real.sq_sqrt hgt.le]; field_simp
  have hΦ_slope : ∀ t ≥ t₂, Real.sqrt 2 ≤ v t / (g t * Real.sqrt (g t)) := fun t ht ↦ by
    have hgt : 0 < g t := lt_of_lt_of_le zero_lt_one (hg_ge_one t (ht₁t₂.trans ht))
    have hvt : 0 ≤ v t := le_trans zero_le_one (hv_ge_one t (ht₀t₁.trans (ht₁t₂.trans ht)))
    rw [le_div_iff₀ (mul_pos hgt (Real.sqrt_pos.mpr hgt))]
    have hsq : (Real.sqrt 2 * (g t * Real.sqrt (g t))) ^ 2 ≤ (v t) ^ 2 := by
      calc (Real.sqrt 2 * (g t * Real.sqrt (g t))) ^ 2
        _ = Real.sqrt 2 ^ 2 * ((g t) ^ 2 * Real.sqrt (g t) ^ 2) := by ring
        _ = 2 * (g t) ^ 3 := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hgt.le]; ring
        _ ≤ (v t) ^ 2 := hv_sq_ge t ht
    exact (abs_le_of_sq_le_sq' hsq hvt).2
  have hgt₂ : 0 < g t₂ := lt_of_lt_of_le zero_lt_one (hg_ge_one t₂ ht₁t₂)
  let T : ℝ := t₂ + (2 * (Real.sqrt (g t₂))⁻¹ + 1) / Real.sqrt 2
  have ht₂T : t₂ ≤ T := by
    dsimp [T]; linarith [show 0 ≤ (2 * (Real.sqrt (g t₂))⁻¹ + 1) / Real.sqrt 2 by positivity]
  have hΦ_le_zero : Φ T ≤ 0 := by
    have hgT : 0 < g T := lt_of_lt_of_le zero_lt_one (hg_ge_one T (ht₁t₂.trans ht₂T))
    dsimp [Φ]; linarith [inv_pos.mpr (Real.sqrt_pos.mpr hgT)]
  have hΦ_ge : Φ t₂ + Real.sqrt 2 * (T - t₂) ≤ Φ T :=
    add_mul_sub_le_of_hasDerivAt_ge hΦ_deriv hΦ_slope ht₂T
  have hcancel : Φ t₂ + Real.sqrt 2 * (T - t₂) = 1 := by
    dsimp [Φ, T]; have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; ring
  linarith

/-- No local Painlevé I solution exists on any open set containing a left half-line
$(-\infty, x_0)$. -/
theorem not_exists_isPainleveIOn_of_Iio_subset {s : Set ℝ} {x₀ : ℝ} (hs : Iio x₀ ⊆ s) :
    ¬ ∃ y : ℝ → ℝ, IsPainleveIOn y s := by
  rintro ⟨y, hy⟩
  exact not_exists_isPainleveIOn_Iio x₀ ⟨y, hy.mono hs isOpen_Iio⟩

/-- **Global nonexistence on $\mathbb{R}$:** there exists no global $C^2$ real solution of the
first Painlevé equation $y''(x) = 6 y(x)^2 - x$ on all of $\mathbb{R}$. -/
theorem not_exists_isPainleveI : ¬ ∃ y : ℝ → ℝ, IsPainleveI y := by
  rintro ⟨y, hy⟩
  exact not_exists_isPainleveIOn_Iio 0
    ⟨y, (isPainleveI_iff_isPainleveIOn_univ.mp hy).mono (subset_univ _) isOpen_Iio⟩

end PainleveIODE

/-! ### 2. Formal Asymptotic Coefficient Sequence and Standard Lean axioms Joshi–Kitaev Convergence
-/

section FormalRecurrenceAndStokes

open Finset

/-- Rational coefficient sequence $\alpha_n$ of the formal Painlevé I asymptotic series, defined by
$\alpha_0 = -1/2$, $\alpha_1 = 1/50$, $\alpha_2 = 49/2500$, and for $n \ge 2$:
$$\alpha_{n+1} = n^2 \alpha_n + \sum_{j=2}^{n-1} \alpha_j \alpha_{n+1-j}.$$ -/
def painleveIAlpha (n : ℕ) : ℚ :=
  if n = 0 then -1 / 2
  else if n = 1 then 1 / 50
  else if n = 2 then 49 / 2500
  else
    ((n - 1 : ℕ) : ℚ) ^ 2 * painleveIAlpha (n - 1) +
      ∑ j ∈ (Ico 2 (n - 1)).attach,
        have : j.val < n := by rcases mem_Ico.mp j.property with ⟨_, hj2⟩; omega
        have : n - j.val < n := by rcases mem_Ico.mp j.property with ⟨hj1, _⟩; omega
        painleveIAlpha j.val * painleveIAlpha (n - j.val)
termination_by n

@[simp, grind =]
lemma painleveIAlpha_zero : painleveIAlpha 0 = -1 / 2 := by rw [painleveIAlpha]; simp

@[simp, grind =]
lemma painleveIAlpha_one : painleveIAlpha 1 = 1 / 50 := by rw [painleveIAlpha]; simp

@[simp, grind =]
lemma painleveIAlpha_two : painleveIAlpha 2 = 49 / 2500 := by rw [painleveIAlpha]; simp

/-- Reduced convolutional recurrence for `painleveIAlpha` ($n \ge 2$):
$\alpha_{n+1} = n^2 \alpha_n + \sum_{j=2}^{n-1} \alpha_j \alpha_{n+1-j}$. -/
theorem painleveIAlpha_succ {n : ℕ} (hn : 2 ≤ n) :
    painleveIAlpha (n + 1) =
      (n : ℚ) ^ 2 * painleveIAlpha n +
        ∑ j ∈ Ico 2 n, painleveIAlpha j * painleveIAlpha (n + 1 - j) := by
  rw [painleveIAlpha]
  simp only [show n + 1 ≠ 0 by omega, show n + 1 ≠ 1 by omega, show n + 1 ≠ 2 by omega,
    ↓reduceIte, Nat.add_sub_cancel]
  exact congrArg _ (sum_attach (Ico 2 n) fun j ↦ painleveIAlpha j * painleveIAlpha (n + 1 - j))

@[simp]
lemma painleveIAlpha_three : painleveIAlpha 3 = 49 / 625 := by
  rw [painleveIAlpha_succ (by decide : 2 ≤ 2), show Ico 2 2 = ∅ from rfl]
  simp; norm_num

/-- Strict positivity of `painleveIAlpha n` for all $n \ge 1$. -/
theorem painleveIAlpha_pos {n : ℕ} (hn : 1 ≤ n) : 0 < painleveIAlpha n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · interval_cases n <;> simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm2 : 2 ≤ m := by omega
      rw [painleveIAlpha_succ hm2]
      have hterm : 0 < (m : ℚ) ^ 2 * painleveIAlpha m :=
        mul_pos (by positivity) (ih m (by omega) (by omega))
      have hsum : 0 ≤ ∑ j ∈ Ico 2 m, painleveIAlpha j * painleveIAlpha (m + 1 - j) :=
        sum_nonneg fun j hj ↦ by
          rcases mem_Ico.mp hj with ⟨_, _⟩
          exact mul_nonneg (ih j (by omega) (by omega)).le (ih (m + 1 - j) (by omega) (by omega)).le
      linarith

/-- Full convolutional recurrence for `painleveIAlpha` ($n \ge 1$):
$$\alpha_{n+1} = \frac{25 n^2 - 1}{25} \alpha_n + \sum_{j=1}^n \alpha_j \alpha_{n+1-j}.$$ -/
theorem painleveIAlpha_succ_full {n : ℕ} (hn : 1 ≤ n) :
    painleveIAlpha (n + 1) =
      (25 * (n : ℚ) ^ 2 - 1) / 25 * painleveIAlpha n +
        ∑ j ∈ Icc 1 n, painleveIAlpha j * painleveIAlpha (n + 1 - j) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [show Icc 1 1 = {1} from rfl, sum_singleton]
    simp only [Nat.reduceAdd, painleveIAlpha_two, Nat.cast_one, painleveIAlpha_one, Nat.reduceSub]
    norm_num
  · have hsplit : Icc 1 n = insert 1 (insert n (Ico 2 n)) := by
      ext j; simp only [mem_Icc, mem_Ico, mem_insert]; omega
    rw [painleveIAlpha_succ hn2, hsplit, sum_insert (by simp; omega), sum_insert (by simp),
      Nat.add_sub_cancel_right, show n + 1 - n = 1 by omega, painleveIAlpha_one]
    ring

/-- Lower growth inequality $\alpha_{n+1} \ge n^2 \alpha_n$ for all $n \ge 2$. -/
theorem painleveIAlpha_succ_ge_sq_mul {n : ℕ} (hn : 2 ≤ n) :
    (n : ℚ) ^ 2 * painleveIAlpha n ≤ painleveIAlpha (n + 1) := by
  rw [painleveIAlpha_succ hn]
  suffices 0 ≤ ∑ j ∈ Ico 2 n, painleveIAlpha j * painleveIAlpha (n + 1 - j) by linarith
  refine sum_nonneg fun j hj ↦ ?_
  rcases mem_Ico.mp hj with ⟨_, _⟩
  exact mul_nonneg (painleveIAlpha_pos (by omega)).le (painleveIAlpha_pos (by omega)).le

/-- **Everywhere Gevrey-1 divergence:** for every $r > 0$, the power-weighted sequence
$k \mapsto \alpha_k r^k$ is not summable. -/
theorem not_summable_painleveIAlpha_mul_pow {r : ℝ} (hr : 0 < r) :
    ¬ Summable fun k : ℕ ↦ (painleveIAlpha k : ℝ) * r ^ k := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
  let K := max 2 M
  have hK2 : 2 ≤ K := le_max_left 2 M
  have hKr : 1 ≤ (K : ℝ) ^ 2 * r := by
    have hMK : (M : ℝ) ≤ K := by exact_mod_cast le_max_right 2 M
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    have h1r : 1 < (K : ℝ) * r := (div_lt_iff₀ hr).mp (hM.trans_le hMK)
    nlinarith
  have hmono : ∀ k ≥ K, (painleveIAlpha K : ℝ) * r ^ K ≤ (painleveIAlpha k : ℝ) * r ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hstep : (k : ℝ) ^ 2 * (painleveIAlpha k : ℝ) ≤ (painleveIAlpha (k + 1) : ℝ) := by
        exact_mod_cast painleveIAlpha_succ_ge_sq_mul (hK2.trans hk)
      have hk_sq : (K : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
        have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith [show (0 : ℝ) ≤ K by positivity]
      have hkr : 1 ≤ (k : ℝ) ^ 2 * r := hKr.trans (mul_le_mul_of_nonneg_right hk_sq hr.le)
      have hak : 0 < (painleveIAlpha k : ℝ) := by
        exact_mod_cast painleveIAlpha_pos (by omega : 1 ≤ k)
      calc (painleveIAlpha K : ℝ) * r ^ K
        _ ≤ (painleveIAlpha k : ℝ) * r ^ k := ih
        _ ≤ ((k : ℝ) ^ 2 * r) * ((painleveIAlpha k : ℝ) * r ^ k) :=
          le_mul_of_one_le_left (by positivity) hkr
        _ = ((k : ℝ) ^ 2 * (painleveIAlpha k : ℝ)) * r ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ (painleveIAlpha (k + 1) : ℝ) * r ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
  intro hsum
  have haK : 0 < (painleveIAlpha K : ℝ) := by exact_mod_cast painleveIAlpha_pos (by omega : 1 ≤ K)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp hsum.tendsto_atTop_zero).2 _
      (by positivity : 0 < (painleveIAlpha K : ℝ) * r ^ K))
  linarith [hN (max K N) (le_max_right K N), hmono (max K N) (le_max_left K N)]

private lemma self_le_choose {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m - 1) : m ≤ m.choose r := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hr1 with rfl | _
    · simp
    rcases eq_or_lt_of_le hrm with _ | _
    · rw [show r = m by omega, Nat.choose_succ_self_right]
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
      have := ih (r := k) (by omega) (by omega)
      have := ih (r := k + 1) (by omega) (by omega)
      omega

private lemma sum_inv_choose_sq_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Ico 2 n, (1 : ℝ) / (((n - 1).choose (j - 1) : ℝ) ^ 2)) ≤ 1 / ((n : ℝ) - 1) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc ∑ j ∈ Ico 2 n, (1 : ℝ) / (((n - 1).choose (j - 1) : ℝ) ^ 2)
    _ ≤ ∑ _j ∈ Ico 2 n, 1 / (((n : ℝ) - 1) ^ 2) := sum_le_sum fun j hj ↦ by
      rcases mem_Ico.mp hj with ⟨_, _⟩
      have hch : (n : ℝ) - 1 ≤ ((n - 1).choose (j - 1) : ℝ) := by
        have h : ((n - 1 : ℕ) : ℝ) ≤ ((n - 1).choose (j - 1) : ℝ) := by
          exact_mod_cast self_le_choose (m := n - 1) (r := j - 1) (by omega) (by omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
      exact one_div_le_one_div_of_le (sq_pos_of_pos hn1_pos) (pow_le_pow_left₀ hn1_pos.le hch 2)
    _ = ((n - 2 : ℕ) : ℝ) * (1 / (((n : ℝ) - 1) ^ 2)) := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ((n : ℝ) - 1) * (1 / (((n : ℝ) - 1) ^ 2)) :=
      mul_le_mul_of_nonneg_right (by rw [Nat.cast_sub hn, Nat.cast_ofNat]; linarith) (by positivity)
    _ = 1 / ((n : ℝ) - 1) := by have := hn1_pos.ne'; field_simp

private noncomputable def alphaNorm (n : ℕ) : ℝ :=
  (painleveIAlpha n : ℝ) / (((n - 1)! : ℝ) ^ 2)

private lemma alphaNorm_two : alphaNorm 2 = 49 / 2500 := by dsimp [alphaNorm]; simp

private lemma alphaNorm_pos {n : ℕ} (hn : 1 ≤ n) : 0 < alphaNorm n := by
  dsimp [alphaNorm]
  have : (0 : ℝ) < (painleveIAlpha n : ℝ) := by exact_mod_cast painleveIAlpha_pos hn
  positivity

private lemma alphaNorm_succ {n : ℕ} (hn : 2 ≤ n) :
    alphaNorm (n + 1) =
      alphaNorm n +
        (1 / (n : ℝ) ^ 2) *
          ∑ j ∈ Ico 2 n,
            alphaNorm j * alphaNorm (n + 1 - j) / (((n - 1).choose (j - 1) : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfact : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  have hrec : (painleveIAlpha (n + 1) : ℝ) =
      (n : ℝ) ^ 2 * (painleveIAlpha n : ℝ) +
        ∑ j ∈ Ico 2 n, (painleveIAlpha j : ℝ) * (painleveIAlpha (n + 1 - j) : ℝ) := by
    exact_mod_cast painleveIAlpha_succ hn
  dsimp only [alphaNorm]
  rw [Nat.add_sub_cancel, hrec, add_div, sum_div]
  congr 1
  · rw [hfact, mul_pow]; field_simp
  · rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rcases mem_Ico.mp hj with ⟨_, _⟩
    have hch : (((n - 1).choose (j - 1) : ℝ) * ((j - 1)! : ℝ) * ((n - j)! : ℝ)) =
        ((n - 1)! : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : j - 1 ≤ n - 1)
      rw [show n - 1 - (j - 1) = n - j by omega] at h
      exact_mod_cast h
    have hch_ne : ((n - 1).choose (j - 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : j - 1 ≤ n - 1)).ne'
    rw [show n + 1 - j - 1 = n - j by omega, hfact, ← hch]
    field_simp

private lemma alphaNorm_monotone : Monotone fun n : ℕ ↦ alphaNorm (n + 2) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [show n + 1 + 2 = (n + 2) + 1 by omega, alphaNorm_succ (by omega : 2 ≤ n + 2)]
  have hsum : 0 ≤ ∑ j ∈ Ico 2 (n + 2),
      alphaNorm j * alphaNorm (n + 2 + 1 - j) / (((n + 2 - 1).choose (j - 1) : ℝ) ^ 2) :=
    sum_nonneg fun j hj ↦ by
      rcases mem_Ico.mp hj with ⟨_, _⟩
      have := (alphaNorm_pos (by omega : 1 ≤ j)).le
      have := (alphaNorm_pos (by omega : 1 ≤ n + 2 + 1 - j)).le
      positivity
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ 2) hsum]

private lemma alphaNorm_le_of_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    alphaNorm m ≤ alphaNorm n := by
  have h := alphaNorm_monotone (show m - 2 ≤ n - 2 by omega)
  dsimp only at h
  rwa [Nat.sub_add_cancel hm, Nat.sub_add_cancel (hm.trans hmn)] at h

private lemma alphaNorm_le_bound {n : ℕ} (hn : 2 ≤ n) : alphaNorm n ≤ 49 / 2451 := by
  have htel : 1 / alphaNorm 2 - 1 / alphaNorm n ≤ 1 / ((2 : ℝ) - 1) - 1 / ((n : ℝ) - 1) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk_two : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hk_pos : (0 : ℝ) < k := by linarith
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hxk := alphaNorm_pos (by omega : 1 ≤ k)
      have hxk1 := alphaNorm_pos (by omega : 1 ≤ k + 1)
      have hle := alphaNorm_le_of_le hk (Nat.le_succ k)
      have hstep : alphaNorm (k + 1) - alphaNorm k ≤
          1 / ((k : ℝ) * ((k : ℝ) - 1)) * (alphaNorm k) ^ 2 := by
        rw [alphaNorm_succ hk, add_sub_cancel_left]
        have hconv : (∑ j ∈ Ico 2 k,
            alphaNorm j * alphaNorm (k + 1 - j) / (((k - 1).choose (j - 1) : ℝ) ^ 2)) ≤
            (alphaNorm k) ^ 2 * ∑ j ∈ Ico 2 k, (1 : ℝ) / (((k - 1).choose (j - 1) : ℝ) ^ 2) := by
          rw [mul_sum]
          refine sum_le_sum fun j hj ↦ ?_
          rcases mem_Ico.mp hj with ⟨hj2, _⟩
          rw [mul_one_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [sq]
          exact mul_le_mul (alphaNorm_le_of_le hj2 (by omega))
            (alphaNorm_le_of_le (by omega) (by omega))
            (alphaNorm_pos (by omega)).le (alphaNorm_pos (by omega)).le
        calc (1 / (k : ℝ) ^ 2) * ∑ j ∈ Ico 2 k,
              alphaNorm j * alphaNorm (k + 1 - j) / (((k - 1).choose (j - 1) : ℝ) ^ 2)
          _ ≤ (1 / (k : ℝ) ^ 2) *
              ((alphaNorm k) ^ 2 * ∑ j ∈ Ico 2 k, (1 : ℝ) / (((k - 1).choose (j - 1) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hconv (by positivity)
          _ ≤ (1 / (k : ℝ) ^ 2) * ((alphaNorm k) ^ 2 * (1 / ((k : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_inv_choose_sq_le hk) (sq_nonneg _)) (by positivity)
          _ ≤ (1 / (k : ℝ)) * ((alphaNorm k) ^ 2 * (1 / ((k : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hk_pos (by nlinarith))
              (by positivity)
          _ = 1 / ((k : ℝ) * ((k : ℝ) - 1)) * (alphaNorm k) ^ 2 := by
            have := hk1_pos.ne'; field_simp
      have hinc : 1 / alphaNorm k - 1 / alphaNorm (k + 1) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) :=
        calc 1 / alphaNorm k - 1 / alphaNorm (k + 1)
          _ = (alphaNorm (k + 1) - alphaNorm k) / (alphaNorm k * alphaNorm (k + 1)) := by
            rw [div_sub_div _ _ hxk.ne' hxk1.ne']; ring
          _ ≤ (alphaNorm (k + 1) - alphaNorm k) / (alphaNorm k) ^ 2 :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr hle) (sq_pos_of_pos hxk)
              (by rw [sq]; exact mul_le_mul_of_nonneg_left hle hxk.le)
          _ ≤ (1 / ((k : ℝ) * ((k : ℝ) - 1)) * (alphaNorm k) ^ 2) / (alphaNorm k) ^ 2 :=
            div_le_div_of_nonneg_right hstep (sq_nonneg _)
          _ = 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
            have := (sq_pos_of_pos hxk).ne'; have := hk1_pos.ne'; field_simp; ring
      rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring]; linarith
  have hn1 : (0 : ℝ) ≤ ((n : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  rw [alphaNorm_two] at htel
  have hinv : (2451 : ℝ) / 49 ≤ 1 / alphaNorm n := by
    simp only [one_div] at htel ⊢; norm_num at htel; linarith
  simpa using one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2451 / 49) hinv

/-- The normalized Painlevé I Stokes/formal-asymptotic limit constant
$$c_{\mathrm{PI}} = \lim_{n \to \infty} \frac{\alpha_n}{((n - 1)!)^2}.$$ -/
noncomputable def painleveIStokesConst : ℝ :=
  limUnder atTop (fun n : ℕ ↦ (painleveIAlpha n : ℝ) / (((n - 1).factorial : ℝ) ^ 2))

lemma painleveIStokesConst_def :
    painleveIStokesConst =
      limUnder atTop (fun n : ℕ ↦ (painleveIAlpha n : ℝ) / (((n - 1).factorial : ℝ) ^ 2)) := by rfl

private lemma bddAbove_alphaNorm : BddAbove (Set.range fun n : ℕ ↦ alphaNorm (n + 2)) :=
  ⟨49 / 2451, by rintro _ ⟨n, rfl⟩; exact alphaNorm_le_bound (by omega)⟩

private lemma painleveIStokesConst_eq_sSup :
    painleveIStokesConst = sSup (Set.range fun n : ℕ ↦ alphaNorm (n + 2)) := by
  have hlim : Tendsto alphaNorm atTop (𝓝 (sSup (Set.range fun n : ℕ ↦ alphaNorm (n + 2)))) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    exact tendsto_atTop_ciSup alphaNorm_monotone bddAbove_alphaNorm
  exact hlim.limUnder_eq

/-- **Joshi–Kitaev convergence: (under standard Lean axioms)** the normalized Painlevé I
  coefficients
$\alpha_n / ((n - 1)!)^2$ converge as $n \to \infty$ to `painleveIStokesConst`. -/
theorem tendsto_painleveIAlpha_div_factorial_sq :
    Tendsto (fun n : ℕ ↦ (painleveIAlpha n : ℝ) / (((n - 1).factorial : ℝ) ^ 2))
      atTop (𝓝 painleveIStokesConst) := by
  rw [painleveIStokesConst_eq_sSup, ← tendsto_add_atTop_iff_nat 2]
  exact tendsto_atTop_ciSup alphaNorm_monotone bddAbove_alphaNorm

/-- Explicit standard Lean axioms rational enclosure $49 / 2500 \le c_{\mathrm{PI}} \le 49 / 2451$.
-/
theorem painleveIStokesConst_mem_Icc :
    painleveIStokesConst ∈ Set.Icc (49 / 2500 : ℝ) (49 / 2451) := by
  rw [painleveIStokesConst_eq_sSup, Set.mem_Icc]
  refine ⟨?_, csSup_le (Set.range_nonempty _) ?_⟩
  · rw [← alphaNorm_two]; exact le_csSup bddAbove_alphaNorm ⟨0, rfl⟩
  · rintro _ ⟨n, rfl⟩; exact alphaNorm_le_bound (by omega)

/-- **Positivity of the Painlevé I Stokes constant: (under standard Lean axioms)** `0 <
  painleveIStokesConst`. -/
theorem painleveIStokesConst_pos : 0 < painleveIStokesConst :=
  lt_of_lt_of_le (by norm_num) painleveIStokesConst_mem_Icc.1

end FormalRecurrenceAndStokes

/-! ### 3. Poincaré Asymptotic Series Terms and Predicates as $x \to +\infty$ -/

section PoincareAsymptotics

open Finset

/-- $k$-th term of the positive-branch formal Painlevé I asymptotic series as $x \to +\infty$:
$$-\frac{2}{\sqrt{6}}\,\alpha_k \left(\frac{25}{8\sqrt{6}}\right)^k x^{-(5k - 1)/2}.$$ -/
noncomputable def painleveIPosTerm (k : ℕ) (x : ℝ) : ℝ :=
  -(2 / Real.sqrt 6) *
    ((painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k * x ^ (-((5 * (k : ℝ) - 1) / 2)))

lemma painleveIPosTerm_def (k : ℕ) (x : ℝ) :
    painleveIPosTerm k x =
      -(2 / Real.sqrt 6) *
        ((painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k *
          x ^ (-((5 * (k : ℝ) - 1) / 2))) := by rfl

/-- $k$-th term of the negative-branch formal Painlevé I asymptotic series as $x \to +\infty$:
$$\frac{2}{\sqrt{6}}\,(-1)^k \alpha_k \left(\frac{25}{8\sqrt{6}}\right)^k x^{-(5k - 1)/2}.$$ -/
noncomputable def painleveINegTerm (k : ℕ) (x : ℝ) : ℝ :=
  (2 / Real.sqrt 6) *
    ((-1 : ℝ) ^ k * (painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k *
      x ^ (-((5 * (k : ℝ) - 1) / 2)))

lemma painleveINegTerm_def (k : ℕ) (x : ℝ) :
    painleveINegTerm k x =
      (2 / Real.sqrt 6) *
        ((-1 : ℝ) ^ k * (painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k *
          x ^ (-((5 * (k : ℝ) - 1) / 2))) := by rfl

/-- Sign-alternation relation between `painleveINegTerm` and `painleveIPosTerm`. -/
@[simp, grind =]
theorem painleveINegTerm_eq_neg_pow_mul (k : ℕ) (x : ℝ) :
    painleveINegTerm k x = -((-1 : ℝ) ^ k) * painleveIPosTerm k x := by
  rw [painleveINegTerm_def, painleveIPosTerm_def]; ring

/-- Leading $k = 0$ term of the positive branch for $x > 0$:
`painleveIPosTerm 0 x = √(x / 6)`. -/
theorem painleveIPosTerm_zero {x : ℝ} (hx : 0 < x) :
    painleveIPosTerm 0 x = Real.sqrt (x / 6) := by
  rw [painleveIPosTerm_def, painleveIAlpha_zero,
    show -((5 * ((0 : ℕ) : ℝ) - 1) / 2) = (1 / 2 : ℝ) by norm_num, pow_zero, ← Real.sqrt_eq_rpow,
    Real.sqrt_div hx.le]
  push_cast; ring

/-- Subleading $k = 1$ term of the positive branch:
`painleveIPosTerm 1 x = -(1 / 48) * x ^ (-2 : ℝ)`. -/
@[simp]
theorem painleveIPosTerm_one (x : ℝ) :
    painleveIPosTerm 1 x = -(1 / 48) * x ^ (-2 : ℝ) := by
  rw [painleveIPosTerm_def, painleveIAlpha_one,
    show -((5 * ((1 : ℕ) : ℝ) - 1) / 2) = (-2 : ℝ) by norm_num, pow_one]
  have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have : Real.sqrt 6 ≠ 0 := by positivity
  push_cast
  calc -(2 / Real.sqrt 6) * (1 / 50 * (25 / (8 * Real.sqrt 6)) * x ^ (-2 : ℝ))
    _ = -(50 / (400 * (Real.sqrt 6 * Real.sqrt 6))) * x ^ (-2 : ℝ) := by field_simp; ring
    _ = -(1 / 48) * x ^ (-2 : ℝ) := by rw [hsq6]; norm_num

/-- Quotient form of the $k = 1$ positive-branch term for $x > 0$:
`painleveIPosTerm 1 x = -1 / (48 * x ^ 2)`. -/
theorem painleveIPosTerm_one_eq_neg_div_sq {x : ℝ} (hx : 0 < x) :
    painleveIPosTerm 1 x = -1 / (48 * x ^ 2) := by
  rw [painleveIPosTerm_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_natCast]
  ring

/-- Leading $k = 0$ term of the negative branch for $x > 0$:
`painleveINegTerm 0 x = -√(x / 6)`. -/
theorem painleveINegTerm_zero {x : ℝ} (hx : 0 < x) :
    painleveINegTerm 0 x = -Real.sqrt (x / 6) := by
  rw [painleveINegTerm_eq_neg_pow_mul, pow_zero, painleveIPosTerm_zero hx]; ring

/-- Subleading $k = 1$ term of the negative branch:
`painleveINegTerm 1 x = -(1 / 48) * x ^ (-2 : ℝ)`. -/
theorem painleveINegTerm_one (x : ℝ) :
    painleveINegTerm 1 x = -(1 / 48) * x ^ (-2 : ℝ) := by
  rw [painleveINegTerm_eq_neg_pow_mul, pow_one, painleveIPosTerm_one]; ring

/-- Quotient form of the $k = 1$ negative-branch term for $x > 0$:
`painleveINegTerm 1 x = -1 / (48 * x ^ 2)`. -/
theorem painleveINegTerm_one_eq_neg_div_sq {x : ℝ} (hx : 0 < x) :
    painleveINegTerm 1 x = -1 / (48 * x ^ 2) := by
  rw [painleveINegTerm_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_natCast]
  ring

/-- Everywhere divergence of the positive-branch Painlevé I asymptotic series for every $x > 0$. -/
theorem not_summable_painleveIPosTerm {x : ℝ} (hx : 0 < x) :
    ¬ Summable fun k : ℕ ↦ painleveIPosTerm k x := by
  intro hsum
  let r : ℝ := 25 / (8 * Real.sqrt 6) * x ^ (-(5 / 2 : ℝ))
  apply not_summable_painleveIAlpha_mul_pow (by dsimp [r]; positivity : 0 < r)
  refine (hsum.mul_left (-(Real.sqrt 6 / 2) * x ^ (-(1 / 2 : ℝ)))).congr fun k ↦ ?_
  rw [painleveIPosTerm_def]
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  have hpow : r ^ k = (25 / (8 * Real.sqrt 6)) ^ k * x ^ (-(5 * (k : ℝ) / 2)) := by
    dsimp [r]; rw [mul_pow, ← Real.rpow_natCast (x ^ (-(5 / 2 : ℝ))) k, ← Real.rpow_mul hx.le]
    congr 2; ring
  have hxexp : x ^ (-(1 / 2 : ℝ)) * x ^ (-((5 * (k : ℝ) - 1) / 2)) = x ^ (-(5 * (k : ℝ) / 2)) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [hpow]
  calc -(Real.sqrt 6 / 2) * x ^ (-(1 / 2 : ℝ)) *
        (-(2 / Real.sqrt 6) * ((painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k *
          x ^ (-((5 * (k : ℝ) - 1) / 2))))
    _ = ((Real.sqrt 6 / 2) * (2 / Real.sqrt 6)) *
          ((painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k *
            (x ^ (-(1 / 2 : ℝ)) * x ^ (-((5 * (k : ℝ) - 1) / 2)))) := by ring
    _ = (painleveIAlpha k : ℝ) * ((25 / (8 * Real.sqrt 6)) ^ k * x ^ (-(5 * (k : ℝ) / 2))) := by
      rw [hxexp]; field_simp

/-- Everywhere divergence of the negative-branch Painlevé I asymptotic series for every $x > 0$. -/
theorem not_summable_painleveINegTerm {x : ℝ} (hx : 0 < x) :
    ¬ Summable fun k : ℕ ↦ painleveINegTerm k x := by
  intro hsum
  apply not_summable_painleveIPosTerm hx
  refine (summable_nat_add_iff 1).mp ?_
  refine (((summable_nat_add_iff 1).mpr hsum.norm).neg).congr fun k ↦ ?_
  have hak : 0 < (painleveIAlpha (k + 1) : ℝ) := by
    exact_mod_cast painleveIAlpha_pos (by omega : 1 ≤ k + 1)
  have hp_neg : painleveIPosTerm (k + 1) x < 0 := by
    rw [painleveIPosTerm_def]
    linarith [show 0 < (2 / Real.sqrt 6) * ((painleveIAlpha (k + 1) : ℝ) *
      (25 / (8 * Real.sqrt 6)) ^ (k + 1) * x ^ (-((5 * ((k + 1 : ℕ) : ℝ) - 1) / 2))) by positivity]
  rw [Real.norm_eq_abs, painleveINegTerm_eq_neg_pow_mul, abs_mul, abs_neg, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_neg hp_neg, neg_neg]

/-- Poincaré asymptotic expansion predicate along `atTop` on the Painlevé I fractional power scale
$x^{-(5k - 1)/2}$ with arbitrary real coefficients `c : ℕ → ℝ`. -/
def HasPainleveIScaleExpansion (y : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ N : ℕ,
    IsBigO atTop
      (fun x : ℝ ↦ y x - ∑ k ∈ range (N + 1), c k * x ^ (-((5 * (k : ℝ) - 1) / 2)))
      (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2)))

lemma hasPainleveIScaleExpansion_def (y : ℝ → ℝ) (c : ℕ → ℝ) :
    HasPainleveIScaleExpansion y c =
      ∀ N : ℕ,
        IsBigO atTop
          (fun x : ℝ ↦ y x - ∑ k ∈ range (N + 1), c k * x ^ (-((5 * (k : ℝ) - 1) / 2)))
          (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) := by rfl

@[simp, grind =]
lemma hasPainleveIScaleExpansion_iff {y : ℝ → ℝ} {c : ℕ → ℝ} :
    HasPainleveIScaleExpansion y c ↔
      ∀ N : ℕ,
        IsBigO atTop
          (fun x : ℝ ↦ y x - ∑ k ∈ range (N + 1), c k * x ^ (-((5 * (k : ℝ) - 1) / 2)))
          (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) := by rfl

/-- Poincaré asymptotic expansion predicate for the positive branch
$y(x) \sim +\sqrt{x / 6} - \frac{1}{48} x^{-2} - \cdots$ as $x \to +\infty$. -/
def HasPainleveIPosExpansion (y : ℝ → ℝ) : Prop :=
  ∀ N : ℕ,
    IsBigO atTop
      (fun x : ℝ ↦ y x - ∑ k ∈ range (N + 1), painleveIPosTerm k x)
      (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2)))

lemma hasPainleveIPosExpansion_def (y : ℝ → ℝ) :
    HasPainleveIPosExpansion y =
      ∀ N : ℕ,
        IsBigO atTop
          (fun x : ℝ ↦ y x - ∑ k ∈ range (N + 1), painleveIPosTerm k x)
          (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) := by rfl

@[simp, grind =]
lemma hasPainleveIPosExpansion_iff {y : ℝ → ℝ} :
    HasPainleveIPosExpansion y ↔
      ∀ N : ℕ,
        IsBigO atTop
          (fun x : ℝ ↦ y x - ∑ k ∈ range (N + 1), painleveIPosTerm k x)
          (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) := by rfl

/-- Poincaré asymptotic expansion predicate for the negative (tritronquée) branch
$y(x) \sim -\sqrt{x / 6} - \frac{1}{48} x^{-2} + \cdots$ as $x \to +\infty$. -/
def HasPainleveINegExpansion (y : ℝ → ℝ) : Prop :=
  ∀ N : ℕ,
    IsBigO atTop
      (fun x : ℝ ↦ y x - ∑ k ∈ range (N + 1), painleveINegTerm k x)
      (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2)))

lemma hasPainleveINegExpansion_def (y : ℝ → ℝ) :
    HasPainleveINegExpansion y =
      ∀ N : ℕ,
        IsBigO atTop
          (fun x : ℝ ↦ y x - ∑ k ∈ range (N + 1), painleveINegTerm k x)
          (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) := by rfl

@[simp, grind =]
lemma hasPainleveINegExpansion_iff {y : ℝ → ℝ} :
    HasPainleveINegExpansion y ↔
      ∀ N : ℕ,
        IsBigO atTop
          (fun x : ℝ ↦ y x - ∑ k ∈ range (N + 1), painleveINegTerm k x)
          (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) := by rfl

/-- Embedding of `HasPainleveIPosExpansion` into `HasPainleveIScaleExpansion`. -/
theorem HasPainleveIPosExpansion.hasPainleveIScaleExpansion {y : ℝ → ℝ}
    (hy : HasPainleveIPosExpansion y) :
    HasPainleveIScaleExpansion y
      (fun k ↦ -(2 / Real.sqrt 6) * ((painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k)) := by
  intro N
  refine (hy N).congr_left fun x ↦ ?_
  congr 1; refine sum_congr rfl fun k _ ↦ ?_; rw [painleveIPosTerm_def]; ring

/-- Embedding of `HasPainleveINegExpansion` into `HasPainleveIScaleExpansion`. -/
theorem HasPainleveINegExpansion.hasPainleveIScaleExpansion {y : ℝ → ℝ}
    (hy : HasPainleveINegExpansion y) :
    HasPainleveIScaleExpansion y
      (fun k ↦ (2 / Real.sqrt 6) *
        ((-1 : ℝ) ^ k * (painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k)) := by
  intro N
  refine (hy N).congr_left fun x ↦ ?_
  congr 1; refine sum_congr rfl fun k _ ↦ ?_; rw [painleveINegTerm_def]; ring

/-- **Poincaré asymptotic coefficient extraction:** if `HasPainleveIScaleExpansion y c`, then the
$N$-th coefficient $c_N$ is uniquely recovered as a limit as $x \to +\infty$. -/
theorem tendsto_painleveIScaleExpansion_coeff {y : ℝ → ℝ} {c : ℕ → ℝ}
    (hy : HasPainleveIScaleExpansion y c) (N : ℕ) :
    Tendsto
      (fun x : ℝ ↦
        (y x - ∑ k ∈ range N, c k * x ^ (-((5 * (k : ℝ) - 1) / 2))) *
          x ^ ((5 * (N : ℝ) - 1) / 2))
      atTop (𝓝 (c N)) := by
  obtain ⟨M, hM⟩ := (hy N).bound
  have hlim0 : Tendsto (fun x : ℝ ↦ M * x ^ (-(5 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2))
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0)
  filter_upwards [hM, eventually_gt_atTop (0 : ℝ)] with x hxM hx0
  have hmul1 : x ^ (-((5 * (N : ℝ) - 1) / 2)) * x ^ ((5 * (N : ℝ) - 1) / 2) = 1 := by
    rw [← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero]
  have hdiff : (y x - ∑ k ∈ range N, c k * x ^ (-((5 * (k : ℝ) - 1) / 2))) *
        x ^ ((5 * (N : ℝ) - 1) / 2) - c N =
      (y x - ∑ k ∈ range (N + 1), c k * x ^ (-((5 * (k : ℝ) - 1) / 2))) *
        x ^ ((5 * (N : ℝ) - 1) / 2) := by
    rw [sum_range_succ]; linear_combination c N * hmul1
  rw [hdiff, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  calc ‖y x - ∑ k ∈ range (N + 1), c k * x ^ (-((5 * (k : ℝ) - 1) / 2))‖ *
        x ^ ((5 * (N : ℝ) - 1) / 2)
    _ ≤ (M * ‖x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))‖) * x ^ ((5 * (N : ℝ) - 1) / 2) :=
      mul_le_mul_of_nonneg_right hxM (Real.rpow_nonneg hx0.le _)
    _ = M * (x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2)) * x ^ ((5 * (N : ℝ) - 1) / 2)) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), mul_assoc]
    _ = M * x ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_add hx0]; congr 2; push_cast; ring

/-- **Poincaré asymptotic uniqueness: (under standard Lean axioms)** if `y` admits two asymptotic
  expansions on the
Painlevé I fractional power scale as $x \to +\infty$, their coefficient sequences are identical. -/
theorem painleveIScaleExpansion_unique {y : ℝ → ℝ} {c d : ℕ → ℝ}
    (hc : HasPainleveIScaleExpansion y c) (hd : HasPainleveIScaleExpansion y d) : c = d := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hsum : ∀ x : ℝ,
        (∑ k ∈ range n, c k * x ^ (-((5 * (k : ℝ) - 1) / 2))) =
          ∑ k ∈ range n, d k * x ^ (-((5 * (k : ℝ) - 1) / 2)) := fun x ↦
      sum_congr rfl fun k hk ↦ by rw [ih k (mem_range.mp hk)]
    exact tendsto_nhds_unique (tendsto_painleveIScaleExpansion_coeff hc n)
      ((tendsto_painleveIScaleExpansion_coeff hd n).congr fun x ↦ by rw [← hsum x])

/-- Leading-order limit $y(x) / \sqrt{x / 6} \to 1$ as $x \to +\infty$ for any function satisfying
`HasPainleveIPosExpansion`. -/
theorem HasPainleveIPosExpansion.tendsto_div_sqrt {y : ℝ → ℝ}
    (hy : HasPainleveIPosExpansion y) :
    Tendsto (fun x : ℝ ↦ y x / Real.sqrt (x / 6)) atTop (𝓝 1) := by
  have h0 := tendsto_painleveIScaleExpansion_coeff hy.hasPainleveIScaleExpansion 0
  simp only [range_zero, sum_empty, sub_zero, Nat.cast_zero, mul_zero, zero_sub,
    painleveIAlpha_zero, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, pow_zero,
    mul_one] at h0
  have hmul := h0.const_mul (Real.sqrt 6)
  have hval : Real.sqrt 6 * (-(2 / Real.sqrt 6) * (-1 / 2)) = 1 := by
    have : Real.sqrt 6 ≠ 0 := by positivity
    field_simp
  rw [hval] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow,
    Real.sqrt_div hx.le]
  have : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have : Real.sqrt 6 ≠ 0 := by positivity
  field_simp

/-- Subleading limit $(y(x) - \sqrt{x / 6}) x^2 \to -1/48$ as $x \to +\infty$ for any function
satisfying `HasPainleveIPosExpansion`. -/
theorem HasPainleveIPosExpansion.tendsto_sub_sqrt_mul_sq {y : ℝ → ℝ}
    (hy : HasPainleveIPosExpansion y) :
    Tendsto (fun x : ℝ ↦ (y x - Real.sqrt (x / 6)) * x ^ 2) atTop (𝓝 (-1 / 48)) := by
  have h1 := tendsto_painleveIScaleExpansion_coeff hy.hasPainleveIScaleExpansion 1
  have hc1 : -(2 / Real.sqrt 6) * ((painleveIAlpha 1 : ℝ) * (25 / (8 * Real.sqrt 6)) ^ 1) =
      -1 / 48 := by
    have h := painleveIPosTerm_one 1
    rw [painleveIPosTerm_def, Real.one_rpow, mul_one] at h; linarith
  rw [hc1] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [range_one, sum_singleton, show (5 * ((1 : ℕ) : ℝ) - 1) / 2 = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  congr 1; congr 1
  rw [← painleveIPosTerm_zero hx, painleveIPosTerm_def]; ring

/-- Leading-order limit $y(x) / \sqrt{x / 6} \to -1$ as $x \to +\infty$ for any function satisfying
`HasPainleveINegExpansion`. -/
theorem HasPainleveINegExpansion.tendsto_div_sqrt {y : ℝ → ℝ}
    (hy : HasPainleveINegExpansion y) :
    Tendsto (fun x : ℝ ↦ y x / Real.sqrt (x / 6)) atTop (𝓝 (-1)) := by
  have h0 := tendsto_painleveIScaleExpansion_coeff hy.hasPainleveIScaleExpansion 0
  simp only [range_zero, sum_empty, sub_zero, Nat.cast_zero, mul_zero, zero_sub,
    painleveIAlpha_zero, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, pow_zero,
    one_mul, mul_one] at h0
  have hmul := h0.const_mul (Real.sqrt 6)
  have hval : Real.sqrt 6 * (2 / Real.sqrt 6 * (-1 / 2)) = -1 := by
    have : Real.sqrt 6 ≠ 0 := by positivity
    field_simp
  rw [hval] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow,
    Real.sqrt_div hx.le]
  have : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have : Real.sqrt 6 ≠ 0 := by positivity
  field_simp

/-- Mutual exclusivity of the positive and negative Painlevé I asymptotic branches. -/
theorem not_hasPainleveIPosExpansion_and_negExpansion (y : ℝ → ℝ) :
    ¬ (HasPainleveIPosExpansion y ∧ HasPainleveINegExpansion y) := by
  rintro ⟨hpos, hneg⟩
  have heq : (1 : ℝ) = -1 := tendsto_nhds_unique hpos.tendsto_div_sqrt hneg.tendsto_div_sqrt
  norm_num at heq

/-- Super-algebraic decay of the difference of any two functions satisfying
`HasPainleveIPosExpansion` to every fractional order $x^{-(5(N+1)-1)/2}$. -/
theorem isBigO_sub_of_hasPainleveIPosExpansion {y₁ y₂ : ℝ → ℝ}
    (h₁ : HasPainleveIPosExpansion y₁) (h₂ : HasPainleveIPosExpansion y₂) (N : ℕ) :
    IsBigO atTop (fun x : ℝ ↦ y₁ x - y₂ x)
      (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) :=
  ((h₁ N).sub (h₂ N)).congr_left fun _ ↦ by ring

/-- Super-algebraic decay of the difference of any two functions satisfying
`HasPainleveINegExpansion` to every fractional order $x^{-(5(N+1)-1)/2}$. -/
theorem isBigO_sub_of_hasPainleveINegExpansion {y₁ y₂ : ℝ → ℝ}
    (h₁ : HasPainleveINegExpansion y₁) (h₂ : HasPainleveINegExpansion y₂) (N : ℕ) :
    IsBigO atTop (fun x : ℝ ↦ y₁ x - y₂ x)
      (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) :=
  ((h₁ N).sub (h₂ N)).congr_left fun _ ↦ by ring

end PoincareAsymptotics

/-! ### 4. Gautschi–Wendel & Legendre Duplication Gamma Asymptotic Bridge (under standard Lean
  axioms) -/

section GammaBridge

private lemma gamma_add_half_le {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) ≤ Real.sqrt x * Real.Gamma x := by
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (by linarith : 0 < x + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hgx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (x + 1) = x + 1 / 2 by ring,
    Real.Gamma_add_one hx.ne', Real.mul_rpow hx.le hgx.le, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow] at hconv
  calc Real.Gamma (x + 1 / 2)
    _ ≤ Real.sqrt (Real.Gamma x) * (Real.sqrt x * Real.sqrt (Real.Gamma x)) := hconv
    _ = Real.sqrt x * Real.sqrt (Real.Gamma x) ^ 2 := by ring
    _ = Real.sqrt x * Real.Gamma x := by rw [Real.sq_sqrt hgx.le]

private lemma mul_gamma_le_gamma_add_half {x : ℝ} (hx : 0 < x) :
    x / Real.sqrt (x + 1 / 2) * Real.Gamma x ≤ Real.Gamma (x + 1 / 2) := by
  have hxh : 0 < x + 1 / 2 := by linarith
  have hup := gamma_add_half_le hxh
  rw [show x + 1 / 2 + 1 / 2 = x + 1 by ring, Real.Gamma_add_one hx.ne'] at hup
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr hxh)]; linarith

private lemma tendsto_gamma_add_half_div_of_tendsto {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun n ↦ Real.Gamma (u n + 1 / 2) / (Real.sqrt (u n) * Real.Gamma (u n)))
      atTop (𝓝 1) := by
  have hlow : Tendsto (fun n ↦ (Real.sqrt (1 + (1 / 2 : ℝ) / u n))⁻¹) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n ↦ 1 + (1 / 2 : ℝ) / u n) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hu)
    have hsq1 : Tendsto (fun n ↦ Real.sqrt (1 + (1 / 2 : ℝ) / u n)) atTop (𝓝 1) := by
      simpa only [Real.sqrt_one] using hbase.sqrt
    simpa only [inv_one] using hsq1.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hu.eventually_gt_atTop 0] with n hn
    have hgu : 0 < Real.Gamma (u n) := Real.Gamma_pos_of_pos hn
    have hxh : 0 < u n + 1 / 2 := by linarith
    have hsq_eq : (Real.sqrt (1 + (1 / 2 : ℝ) / u n))⁻¹ =
        Real.sqrt (u n) / Real.sqrt (u n + 1 / 2) := by
      rw [show 1 + (1 / 2 : ℝ) / u n = (u n + 1 / 2) / u n by field_simp,
        Real.sqrt_div hxh.le, inv_div]
    rw [hsq_eq, le_div_iff₀ (by positivity)]
    calc Real.sqrt (u n) / Real.sqrt (u n + 1 / 2) * (Real.sqrt (u n) * Real.Gamma (u n))
      _ = Real.sqrt (u n) ^ 2 / Real.sqrt (u n + 1 / 2) * Real.Gamma (u n) := by ring
      _ = u n / Real.sqrt (u n + 1 / 2) * Real.Gamma (u n) := by rw [Real.sq_sqrt hn.le]
      _ ≤ Real.Gamma (u n + 1 / 2) := mul_gamma_le_gamma_add_half hn
  · filter_upwards [hu.eventually_gt_atTop 0] with n hn
    have hgu : 0 < Real.Gamma (u n) := Real.Gamma_pos_of_pos hn
    rw [div_le_one (by positivity)]; exact gamma_add_half_le hn

/-- **Legendre duplication asymptotic: (under standard Lean axioms)**
$$\frac{\Gamma(2n - 1/2)}{4^n ((n - 1)!)^2 / (2\sqrt{2\pi})} \longrightarrow 1
  \qquad (n \to \infty).$$ -/
theorem tendsto_gamma_two_mul_sub_half_div_factorial_sq :
    Tendsto
      (fun n : ℕ ↦
        Real.Gamma (2 * (n : ℝ) - 1 / 2) /
          (4 ^ n * (((n - 1).factorial : ℝ) ^ 2) / (2 * Real.sqrt (2 * Real.pi))))
      atTop (𝓝 1) := by
  have hu1 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) - 1 / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  have hg1_inv : Tendsto
      (fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ) - 1 / 2) * Real.Gamma (2 * (n : ℝ) - 1 / 2) /
        Real.Gamma (2 * (n : ℝ))) atTop (𝓝 1) := by
    have hg1 : Tendsto
        (fun n : ℕ ↦ Real.Gamma (2 * (n : ℝ)) /
          (Real.sqrt (2 * (n : ℝ) - 1 / 2) * Real.Gamma (2 * (n : ℝ) - 1 / 2))) atTop (𝓝 1) := by
      simpa only [sub_add_cancel] using tendsto_gamma_add_half_div_of_tendsto hu1
    simpa only [inv_div, inv_one] using hg1.inv₀ one_ne_zero
  have hg2 := tendsto_gamma_add_half_div_of_tendsto tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto
      (fun n : ℕ ↦ Real.sqrt 2 * Real.sqrt (n : ℝ) / Real.sqrt (2 * (n : ℝ) - 1 / 2))
      atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ 1 - (1 / 4 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hinv : Tendsto (fun n : ℕ ↦ Real.sqrt ((1 - (1 / 4 : ℝ) / (n : ℝ))⁻¹)) atTop (𝓝 1) := by
      simpa only [inv_one, Real.sqrt_one] using (hbase.inv₀ one_ne_zero).sqrt
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h2n_pos : 0 < 2 * (n : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1; field_simp; ring
  have hprod := (hg1_inv.mul hg2).mul hsqrt
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hgn : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa using Real.Gamma_nat_eq_factorial m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n_pos : 0 < 2 * (n : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdup := Real.Gamma_mul_Gamma_add_half (n : ℝ)
  have hrpow : (2 : ℝ) ^ (1 - 2 * (n : ℝ)) = 2 / (4 : ℝ) ^ n := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, Real.rpow_mul (by positivity),
      Real.rpow_natCast, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  rw [hrpow] at hdup
  have h4n_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hdup' : (4 : ℝ) ^ n * (Real.Gamma (n : ℝ) * Real.Gamma ((n : ℝ) + 1 / 2)) =
      Real.Gamma (2 * (n : ℝ)) * 2 * Real.sqrt Real.pi := by
    rw [hdup]; field_simp
  have h2n_ne : Real.Gamma (2 * (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgn_ne : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq1 : Real.sqrt (2 * (n : ℝ) - 1 / 2) ≠ 0 := (Real.sqrt_pos.mpr h2n_pos).ne'
  have hsq2 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [← hgn, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
  set s1 := Real.sqrt (2 * (n : ℝ) - 1 / 2)
  set s2 := Real.sqrt (n : ℝ)
  set g1 := Real.Gamma (2 * (n : ℝ) - 1 / 2)
  set g2 := Real.Gamma ((n : ℝ) + 1 / 2)
  set g3 := Real.Gamma (2 * (n : ℝ))
  set g4 := Real.Gamma (n : ℝ)
  field_simp
  linear_combination g1 * hdup'

/-- **Gamma asymptotic ratio for `painleveIAlpha`: (under standard Lean axioms)**
$$\frac{\alpha_n}{\frac{1}{2\pi}\sqrt{\frac{6}{5\pi}}\,(1/4)^n\,\Gamma(2n - 1/2)}
  \longrightarrow \frac{c_{\mathrm{PI}}}{\sqrt{15} / (20 \pi^2)} \qquad (n \to \infty).$$ -/
theorem tendsto_painleveIAlpha_div_gamma_eq_stokes_div :
    Tendsto
      (fun n : ℕ ↦
        (painleveIAlpha n : ℝ) /
          (1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi)) * (1 / 4 : ℝ) ^ n *
            Real.Gamma (2 * (n : ℝ) - 1 / 2)))
      atTop (𝓝 (painleveIStokesConst / (Real.sqrt 15 / (20 * Real.pi ^ 2)))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let C : ℝ := Real.sqrt 15 / (20 * Real.pi ^ 2)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hconst : (1 / (2 * Real.pi)) * Real.sqrt (6 / (5 * Real.pi)) /
      (2 * Real.sqrt (2 * Real.pi)) = C := by
    dsimp [C]
    rw [← sq_eq_sq₀ (by positivity) (by positivity)]
    simp only [div_pow, mul_pow, one_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    field_simp; ring
  have hmod : Tendsto
      (fun n : ℕ ↦
        (1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi)) * (1 / 4 : ℝ) ^ n *
          Real.Gamma (2 * (n : ℝ) - 1 / 2)) / (C * (((n - 1).factorial : ℝ) ^ 2)))
      atTop (𝓝 1) := by
    refine tendsto_gamma_two_mul_sub_half_div_factorial_sq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [← hconst, show (1 / 4 : ℝ) ^ n = ((4 : ℝ) ^ n)⁻¹ by rw [one_div, inv_pow]]
    have : Real.sqrt (6 / (5 * Real.pi)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  have hdiv := (tendsto_painleveIAlpha_div_factorial_sq.div_const C).div hmod one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have harg : 0 < 2 * (n : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hg_pos : 0 < Real.Gamma (2 * (n : ℝ) - 1 / 2) := Real.Gamma_pos_of_pos harg
  have hmod_ne : 1 / (2 * Real.pi) * Real.sqrt (6 / (5 * Real.pi)) * (1 / 4 : ℝ) ^ n *
      Real.Gamma (2 * (n : ℝ) - 1 / 2) ≠ 0 := by positivity
  have hC_ne : C ≠ 0 := hC_pos.ne'
  have hfact_ne : (((n - 1).factorial : ℝ) ^ 2) ≠ 0 := by positivity
  dsimp only [Pi.div_apply]
  field_simp

/-- Numerical enclosure $0.01962076 < \sqrt{15} / (20 \pi^2) < 0.01962077$. -/
theorem stokesTargetConst_approx :
    (0.01962076 : ℝ) < Real.sqrt 15 / (20 * Real.pi ^ 2) ∧
      Real.sqrt 15 / (20 * Real.pi ^ 2) < 0.01962077 := by
  have hpi_lo : (3.14159265 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  have hpi_hi : Real.pi < 3.14159266 := lt_trans Real.pi_lt_d20 (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq_lo : (3.14159265 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hsq_hi : Real.pi ^ 2 < (3.14159266 : ℝ) ^ 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _)
      (by nlinarith : (0.01962076 * (20 * Real.pi ^ 2)) ^ 2 < 15)
    rwa [Real.sqrt_sq (by positivity)] at hlt
  · rw [div_lt_iff₀ (by positivity)]
    have hlt := Real.sqrt_lt_sqrt (by norm_num)
      (by nlinarith : 15 < (0.01962077 * (20 * Real.pi ^ 2)) ^ 2)
    rwa [Real.sqrt_sq (by positivity)] at hlt

end GammaBridge

end ODE

end
