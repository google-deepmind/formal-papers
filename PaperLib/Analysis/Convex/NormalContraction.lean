/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.JumpDirichletHeatKernel.DirichletForm
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Normal Contractions and the Finite-Dimensional Nonlinear Beurling–Deny Theorem

Origin-fixing $1$-Lipschitz normal contractions $C : \mathbb{R} \to \mathbb{R}$ (reusing
`ProbabilityTheory.IsNormalContraction`), the Beurling–Deny operating property
$\Phi(f + C \circ g) + \Phi(f - C \circ g) \le \Phi(f + g) + \Phi(f - g)$ for extended-real and
real-valued functionals, equivalence between upper truncations $t \mapsto \min(t, \alpha)$
($\alpha > 0$) and shifted-modulus contractions $t \mapsto |t - \beta| - |\beta|$
($\beta \in \mathbb{R}$), and the finite-dimensional nonlinear Beurling–Deny truncation theorem:
every normal contraction operates on a convex functional on a finite coordinate space (and on a
product-continuous functional on an arbitrary index space) whenever every positive upper
truncation operates on it.

## Main declarations

* **Normal contractions**: `ProbabilityTheory.IsNormalContraction.abs_sub_le`,
  `ProbabilityTheory.IsNormalContraction.map_zero`,
  `ProbabilityTheory.IsNormalContraction.abs_le_abs`,
  `ProbabilityTheory.IsNormalContraction.continuous`, `Convex.isNormalContraction_zero`,
  `ProbabilityTheory.IsNormalContraction.neg`, `Convex.truncContraction`,
  `Convex.isNormalContraction_truncContraction`, `Convex.absShiftContraction`,
  `Convex.isNormalContraction_absShiftContraction`,
  `Convex.truncContraction_eq_half_id_sub_absShiftContraction`,
  `Convex.absShiftContraction_eq_id_sub_two_mul_truncContraction`.
* **Operating property**: `Convex.OperatesOn`, `Convex.OperatesOnReal`,
  `Convex.operatesOn_ofReal_iff`, `Convex.operatesOn_toReal_iff`, `Convex.operatesOn_neg_iff`,
  `Convex.operatesOnReal_neg_iff`, `Convex.operatesOn_id`, `Convex.operatesOnReal_id`,
  `Convex.operatesOnReal_zero`, `Convex.OperatesOn.apply_le_of_even`,
  `Convex.OperatesOnReal.apply_le_of_even`,
  `Convex.operatesOnReal_truncContraction_of_absShiftContraction`,
  `Convex.operatesOn_truncContraction_of_absShiftContraction`.
* **Finite-dimensional nonlinear Beurling–Deny theorem**:
  `Convex.operatesOnReal_all_of_operatesOnReal_truncContraction`,
  `Convex.operatesOn_all_of_operatesOn_truncContraction_of_finite`,
  `Convex.operatesOnReal_truncContraction_iff_absShiftContraction`,
  `Convex.operatesOn_truncContraction_iff_absShiftContraction`,
  `Convex.operatesOnReal_all_of_continuous_of_operatesOnReal_truncContraction`.
* **Witnesses and sharpness**: `Convex.twoPointDirichletReal`, `Convex.twoPointDirichlet`,
  `Convex.convexOn_twoPointDirichletReal`,
  `Convex.operatesOnReal_twoPointDirichletReal_of_isNormalContraction`,
  `Convex.operatesOn_twoPointDirichlet_of_isNormalContraction`, `Convex.twoPointSumSqReal`,
  `Convex.convexOn_twoPointSumSqReal`,
  `Convex.not_operatesOnReal_twoPointSumSqReal_truncContraction`,
  `Convex.not_operatesOnReal_twoPointSumSqReal_abs`.

## References

* Simon Puchert, Marcel Schmidt, *Nonlinear resistance forms*, arXiv:2507.03426 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Convolution ContDiff ENNReal

namespace ProbabilityTheory

/-- A normal contraction is $1$-Lipschitz in absolute value: $|C(x) - C(y)| \le |x - y|$. -/
theorem IsNormalContraction.abs_sub_le {C : ℝ → ℝ} (hC : IsNormalContraction C) (x y : ℝ) :
    |C x - C y| ≤ |x - y| := ((isNormalContraction_iff_abs_sub_le C).mp hC).2 x y

/-- A normal contraction vanishes at $0$. -/
theorem IsNormalContraction.map_zero {C : ℝ → ℝ} (hC : IsNormalContraction C) : C 0 = 0 := hC.1

/-- A normal contraction does not increase magnitude: $|C(x)| \le |x|$. -/
theorem IsNormalContraction.abs_le_abs {C : ℝ → ℝ} (hC : IsNormalContraction C) (x : ℝ) :
    |C x| ≤ |x| := by simpa [hC.map_zero] using hC.abs_sub_le x 0

/-- Every normal contraction is continuous. -/
theorem IsNormalContraction.continuous {C : ℝ → ℝ} (hC : IsNormalContraction C) : Continuous C :=
  hC.2.continuous

/-- The negation $-C$ of a normal contraction $C$ is a normal contraction. -/
theorem IsNormalContraction.neg {C : ℝ → ℝ} (hC : IsNormalContraction C) :
    IsNormalContraction (-C) := ⟨by simp [hC.map_zero], hC.2.neg⟩

end ProbabilityTheory

namespace Convex

open ProbabilityTheory (IsNormalContraction isNormalContraction_iff_abs_sub_le)

/-! ### Normal contractions and elementary families -/

section NormalContraction

/-- The zero map on $\mathbb{R}$ is a normal contraction. -/
theorem isNormalContraction_zero : IsNormalContraction (0 : ℝ → ℝ) :=
  ⟨rfl, (LipschitzWith.const 0).weaken zero_le_one⟩

/-- Upper truncation at level $\alpha \in \mathbb{R}$, given by $t \mapsto \min(t, \alpha)$. -/
def truncContraction (α : ℝ) (t : ℝ) : ℝ := min t α

/-- Definitional unfolding of `truncContraction`. -/
lemma truncContraction_def (α : ℝ) : truncContraction α = fun t ↦ min t α := by rfl

/-- Evaluation formula for `truncContraction`. -/
@[simp, grind =]
lemma truncContraction_apply (α t : ℝ) : truncContraction α t = min t α := by rfl

/-- For $\alpha \ge 0$, upper truncation `truncContraction α` is a normal contraction. -/
theorem isNormalContraction_truncContraction {α : ℝ} (hα : 0 ≤ α) :
    IsNormalContraction (truncContraction α) := by
  refine (isNormalContraction_iff_abs_sub_le _).mpr ⟨min_eq_left hα, fun x y ↦ ?_⟩
  rcases le_total x α with hx | hx <;> rcases le_total y α with hy | hy <;>
    simp only [truncContraction_apply, min_eq_left, min_eq_right, hx, hy] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

/-- Shifted-modulus contraction $t \mapsto |t - \beta| - |\beta|$ for $\beta \in \mathbb{R}$. -/
def absShiftContraction (β : ℝ) (t : ℝ) : ℝ := |t - β| - |β|

/-- Definitional unfolding of `absShiftContraction`. -/
lemma absShiftContraction_def (β : ℝ) : absShiftContraction β = fun t ↦ |t - β| - |β| := by rfl

/-- Evaluation formula for `absShiftContraction`. -/
@[simp, grind =]
lemma absShiftContraction_apply (β t : ℝ) : absShiftContraction β t = |t - β| - |β| := by rfl

/-- For every $\beta \in \mathbb{R}$, `absShiftContraction β` is a normal contraction. -/
theorem isNormalContraction_absShiftContraction (β : ℝ) :
    IsNormalContraction (absShiftContraction β) := by
  refine (isNormalContraction_iff_abs_sub_le _).mpr ⟨by simp, fun x y ↦ ?_⟩
  simp only [absShiftContraction_apply, sub_sub_sub_cancel_right]
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - β) (y - β)

/-- For $\alpha \ge 0$, `truncContraction α` is the midpoint of `id` and
`-absShiftContraction α`. -/
theorem truncContraction_eq_half_id_sub_absShiftContraction {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    truncContraction α t = (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * (-absShiftContraction α t) := by
  simp only [truncContraction_apply, absShiftContraction_apply, abs_of_nonneg hα]
  rcases le_total t α with ht | ht
  · rw [min_eq_left ht, abs_of_nonpos (sub_nonpos.mpr ht)]; ring
  · rw [min_eq_right ht, abs_of_nonneg (sub_nonneg.mpr ht)]; ring

/-- For $\beta \ge 0$, `absShiftContraction β t = t - 2 * truncContraction β t`. -/
theorem absShiftContraction_eq_id_sub_two_mul_truncContraction {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    absShiftContraction β t = t - 2 * truncContraction β t := by
  linarith [truncContraction_eq_half_id_sub_absShiftContraction hβ t]

end NormalContraction

/-! ### Operating property and truncation-modulus midpoint reduction -/

section OperatingProperty

/-- A map $C : \mathbb{R} \to \mathbb{R}$ operates on an extended-real functional
$\Phi : (X \to \mathbb{R}) \to [0, \infty]$ if
$\Phi(f + C \circ g) + \Phi(f - C \circ g) \le \Phi(f + g) + \Phi(f - g)$ for all $f, g$. -/
def OperatesOn {X : Type*} (Φ : (X → ℝ) → ℝ≥0∞) (C : ℝ → ℝ) : Prop :=
  ∀ f g : X → ℝ, Φ (f + C ∘ g) + Φ (f - C ∘ g) ≤ Φ (f + g) + Φ (f - g)

/-- Definitional unfolding of `OperatesOn`. -/
lemma operatesOn_def {X : Type*} (Φ : (X → ℝ) → ℝ≥0∞) (C : ℝ → ℝ) :
    OperatesOn Φ C =
      (∀ f g : X → ℝ, Φ (f + C ∘ g) + Φ (f - C ∘ g) ≤ Φ (f + g) + Φ (f - g)) := by rfl

/-- Characterization of `OperatesOn`. -/
lemma operatesOn_iff {X : Type*} (Φ : (X → ℝ) → ℝ≥0∞) (C : ℝ → ℝ) :
    OperatesOn Φ C ↔
      ∀ f g : X → ℝ, Φ (f + C ∘ g) + Φ (f - C ∘ g) ≤ Φ (f + g) + Φ (f - g) := Iff.rfl

/-- A map $C : \mathbb{R} \to \mathbb{R}$ operates on a real-valued functional
$\Psi : (X \to \mathbb{R}) \to \mathbb{R}$ if
$\Psi(f + C \circ g) + \Psi(f - C \circ g) \le \Psi(f + g) + \Psi(f - g)$ for all $f, g$. -/
def OperatesOnReal {X : Type*} (Ψ : (X → ℝ) → ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ f g : X → ℝ, Ψ (f + C ∘ g) + Ψ (f - C ∘ g) ≤ Ψ (f + g) + Ψ (f - g)

/-- Definitional unfolding of `OperatesOnReal`. -/
lemma operatesOnReal_def {X : Type*} (Ψ : (X → ℝ) → ℝ) (C : ℝ → ℝ) :
    OperatesOnReal Ψ C =
      (∀ f g : X → ℝ, Ψ (f + C ∘ g) + Ψ (f - C ∘ g) ≤ Ψ (f + g) + Ψ (f - g)) := by rfl

/-- Characterization of `OperatesOnReal`. -/
lemma operatesOnReal_iff {X : Type*} (Ψ : (X → ℝ) → ℝ) (C : ℝ → ℝ) :
    OperatesOnReal Ψ C ↔
      ∀ f g : X → ℝ, Ψ (f + C ∘ g) + Ψ (f - C ∘ g) ≤ Ψ (f + g) + Ψ (f - g) := Iff.rfl

/-- Compatibility between `OperatesOn` and `OperatesOnReal` under `ENNReal.ofReal` for
nonnegative functionals. -/
theorem operatesOn_ofReal_iff {X : Type*} {Ψ : (X → ℝ) → ℝ} (hnn : ∀ f, 0 ≤ Ψ f)
    (C : ℝ → ℝ) : OperatesOn (fun f ↦ ENNReal.ofReal (Ψ f)) C ↔ OperatesOnReal Ψ C := by
  refine ⟨fun h f g ↦ ?_, fun h f g ↦ ?_⟩
  · have hfg := h f g
    rw [← ENNReal.ofReal_add (hnn _) (hnn _), ← ENNReal.ofReal_add (hnn _) (hnn _)] at hfg
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnn _) (hnn _))).mp hfg
  · rw [← ENNReal.ofReal_add (hnn _) (hnn _), ← ENNReal.ofReal_add (hnn _) (hnn _)]
    exact ENNReal.ofReal_le_ofReal (h f g)

/-- Compatibility between `OperatesOn` and `OperatesOnReal` under `ENNReal.toReal` for
finite-valued extended-real functionals. -/
theorem operatesOn_toReal_iff {X : Type*} {Φ : (X → ℝ) → ℝ≥0∞} (hfin : ∀ f, Φ f < ⊤)
    (C : ℝ → ℝ) : OperatesOn Φ C ↔ OperatesOnReal (fun f ↦ (Φ f).toReal) C := by
  have hconv : (fun f ↦ ENNReal.ofReal ((Φ f).toReal)) = Φ := by
    ext f; exact ENNReal.ofReal_toReal (hfin f).ne
  have hiff := operatesOn_ofReal_iff (Ψ := fun f ↦ (Φ f).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) C
  rwa [hconv] at hiff

/-- Negation symmetry of `OperatesOn`: `-C` operates on `Φ` iff `C` operates on `Φ`. -/
theorem operatesOn_neg_iff {X : Type*} (Φ : (X → ℝ) → ℝ≥0∞) (C : ℝ → ℝ) :
    OperatesOn Φ (-C) ↔ OperatesOn Φ C := by
  have hcomp : ∀ g : X → ℝ, (-C) ∘ g = -(C ∘ g) := fun _ ↦ rfl
  refine ⟨fun h f g ↦ ?_, fun h f g ↦ ?_⟩
  · have hfg := h f g
    rwa [hcomp, ← sub_eq_add_neg, sub_neg_eq_add, add_comm (Φ (f - C ∘ g))] at hfg
  · rw [hcomp, ← sub_eq_add_neg, sub_neg_eq_add, add_comm (Φ (f - C ∘ g))]
    exact h f g

/-- Negation symmetry of `OperatesOnReal`: `-C` operates on `Ψ` iff `C` operates on `Ψ`. -/
theorem operatesOnReal_neg_iff {X : Type*} (Ψ : (X → ℝ) → ℝ) (C : ℝ → ℝ) :
    OperatesOnReal Ψ (-C) ↔ OperatesOnReal Ψ C := by
  have hcomp : ∀ g : X → ℝ, (-C) ∘ g = -(C ∘ g) := fun _ ↦ rfl
  refine ⟨fun h f g ↦ ?_, fun h f g ↦ ?_⟩
  · have hfg := h f g
    rwa [hcomp, ← sub_eq_add_neg, sub_neg_eq_add, add_comm (Ψ (f - C ∘ g))] at hfg
  · rw [hcomp, ← sub_eq_add_neg, sub_neg_eq_add, add_comm (Ψ (f - C ∘ g))]
    exact h f g

/-- The identity map operates on every extended-real functional `Φ`. -/
theorem operatesOn_id {X : Type*} (Φ : (X → ℝ) → ℝ≥0∞) : OperatesOn Φ id := fun _ _ ↦ le_rfl

/-- The identity map operates on every real-valued functional `Ψ`. -/
theorem operatesOnReal_id {X : Type*} (Ψ : (X → ℝ) → ℝ) : OperatesOnReal Ψ id := fun _ _ ↦ le_rfl

/-- The zero map operates on every convex real-valued functional `Ψ`. -/
theorem operatesOnReal_zero {X : Type*} {Ψ : (X → ℝ) → ℝ} (hconv : ConvexOn ℝ Set.univ Ψ) :
    OperatesOnReal Ψ 0 := by
  intro f g
  have hmid : f = (1 / 2 : ℝ) • (f + g) + (1 / 2 : ℝ) • (f - g) := by ext x; simp; ring
  have hle := hconv.2 (mem_univ (f + g)) (mem_univ (f - g))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← hmid, smul_eq_mul, smul_eq_mul] at hle
  change Ψ (f + 0) + Ψ (f - 0) ≤ Ψ (f + g) + Ψ (f - g)
  rw [add_zero, sub_zero]; linarith

/-- If `C` operates on an even functional `Φ` (`∀ u, Φ (-u) = Φ u`), then `Φ (C ∘ g) ≤ Φ g`. -/
theorem OperatesOn.apply_le_of_even {X : Type*} {Φ : (X → ℝ) → ℝ≥0∞} {C : ℝ → ℝ}
    (hC : OperatesOn Φ C) (heven : ∀ u : X → ℝ, Φ (-u) = Φ u) (g : X → ℝ) :
    Φ (C ∘ g) ≤ Φ g := by
  have h0 := hC 0 g
  rw [zero_add, zero_sub, heven (C ∘ g), zero_add, zero_sub, heven g, ← two_mul, ← two_mul] at h0
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h0

/-- If `C` operates on an even real-valued functional `Ψ`, then `Ψ (C ∘ g) ≤ Ψ g`. -/
theorem OperatesOnReal.apply_le_of_even {X : Type*} {Ψ : (X → ℝ) → ℝ} {C : ℝ → ℝ}
    (hC : OperatesOnReal Ψ C) (heven : ∀ u : X → ℝ, Ψ (-u) = Ψ u) (g : X → ℝ) :
    Ψ (C ∘ g) ≤ Ψ g := by
  have h0 := hC 0 g
  rw [zero_add, zero_sub, heven (C ∘ g), zero_add, zero_sub, heven g] at h0
  linarith

private lemma midpoint_le_of_le {X : Type*} {Φ : (X → ℝ) → ℝ≥0∞}
    (hconv : ∀ u v : X → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      Φ (a • u + b • v) ≤ ENNReal.ofReal a * Φ u + ENNReal.ofReal b * Φ v)
    (u v : X → ℝ) :
    Φ ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ≤ (1 / 2 : ℝ≥0∞) * Φ u + (1 / 2 : ℝ≥0∞) * Φ v := by
  have h := hconv u v (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rwa [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h

private lemma convexOn_toReal_of_le {X : Type*} {Φ : (X → ℝ) → ℝ≥0∞}
    (hconv : ∀ u v : X → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      Φ (a • u + b • v) ≤ ENNReal.ofReal a * Φ u + ENNReal.ofReal b * Φ v)
    (hfin : ∀ f, Φ f < ⊤) :
    ConvexOn ℝ Set.univ (fun f ↦ (Φ f).toReal) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hle := hconv u v a b ha hb hab
  have hrhs : ENNReal.ofReal a * Φ u + ENNReal.ofReal b * Φ v =
      ENNReal.ofReal (a * (Φ u).toReal + b * (Φ v).toReal) := by
    rw [ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg)
      (mul_nonneg hb ENNReal.toReal_nonneg), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,
      ENNReal.ofReal_toReal (hfin u).ne, ENNReal.ofReal_toReal (hfin v).ne]
  rw [hrhs] at hle
  simpa only [smul_eq_mul] using ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (mul_nonneg ha ENNReal.toReal_nonneg) (mul_nonneg hb ENNReal.toReal_nonneg)) hle

private lemma add_truncContraction_eq_midpoint {X : Type*} {α : ℝ} (hα : 0 ≤ α) (f g : X → ℝ) :
    f + truncContraction α ∘ g =
      (1 / 2 : ℝ) • (f + g) + (1 / 2 : ℝ) • (f + (-absShiftContraction α) ∘ g) := by
  ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.neg_apply,
    truncContraction_eq_half_id_sub_absShiftContraction hα]; ring

private lemma sub_truncContraction_eq_midpoint {X : Type*} {α : ℝ} (hα : 0 ≤ α) (f g : X → ℝ) :
    f - truncContraction α ∘ g =
      (1 / 2 : ℝ) • (f - g) + (1 / 2 : ℝ) • (f - (-absShiftContraction α) ∘ g) := by
  ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Pi.neg_apply, truncContraction_eq_half_id_sub_absShiftContraction hα]; ring

/-- If all shifted-modulus contractions `absShiftContraction β` operate on a convex real
functional `Ψ`, then every nonnegative upper truncation `truncContraction α` operates on `Ψ`. -/
theorem operatesOnReal_truncContraction_of_absShiftContraction {X : Type*} {Ψ : (X → ℝ) → ℝ}
    (hconv : ConvexOn ℝ Set.univ Ψ)
    (habs : ∀ β : ℝ, OperatesOnReal Ψ (absShiftContraction β))
    {α : ℝ} (hα : 0 ≤ α) : OperatesOnReal Ψ (truncContraction α) := by
  intro f g
  have h1 := hconv.2 (mem_univ (f + g)) (mem_univ (f + (-absShiftContraction α) ∘ g))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 := hconv.2 (mem_univ (f - g)) (mem_univ (f - (-absShiftContraction α) ∘ g))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← add_truncContraction_eq_midpoint hα, smul_eq_mul, smul_eq_mul] at h1
  rw [← sub_truncContraction_eq_midpoint hα, smul_eq_mul, smul_eq_mul] at h2
  linarith [(operatesOnReal_neg_iff Ψ (absShiftContraction α)).mpr (habs α) f g]

/-- If all shifted-modulus contractions `absShiftContraction β` operate on an extended-real
convex functional `Φ`, then every nonnegative upper truncation `truncContraction α` operates on
`Φ`. -/
theorem operatesOn_truncContraction_of_absShiftContraction {X : Type*} {Φ : (X → ℝ) → ℝ≥0∞}
    (hconv : ∀ u v : X → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      Φ (a • u + b • v) ≤ ENNReal.ofReal a * Φ u + ENNReal.ofReal b * Φ v)
    (habs : ∀ β : ℝ, OperatesOn Φ (absShiftContraction β))
    {α : ℝ} (hα : 0 ≤ α) : OperatesOn Φ (truncContraction α) := by
  intro f g
  have h1 := midpoint_le_of_le hconv (f + g) (f + (-absShiftContraction α) ∘ g)
  have h2 := midpoint_le_of_le hconv (f - g) (f - (-absShiftContraction α) ∘ g)
  rw [← add_truncContraction_eq_midpoint hα] at h1
  rw [← sub_truncContraction_eq_midpoint hα] at h2
  have hneg := (operatesOn_neg_iff Φ (absShiftContraction α)).mpr (habs α) f g
  calc Φ (f + truncContraction α ∘ g) + Φ (f - truncContraction α ∘ g)
      ≤ ((1 / 2 : ℝ≥0∞) * Φ (f + g) + (1 / 2 : ℝ≥0∞) * Φ (f + (-absShiftContraction α) ∘ g)) +
          ((1 / 2 : ℝ≥0∞) * Φ (f - g) +
            (1 / 2 : ℝ≥0∞) * Φ (f - (-absShiftContraction α) ∘ g)) := add_le_add h1 h2
    _ = (1 / 2 : ℝ≥0∞) * (Φ (f + g) + Φ (f - g)) +
          (1 / 2 : ℝ≥0∞) * (Φ (f + (-absShiftContraction α) ∘ g) +
            Φ (f - (-absShiftContraction α) ∘ g)) := by ring
    _ ≤ (1 / 2 : ℝ≥0∞) * (Φ (f + g) + Φ (f - g)) +
          (1 / 2 : ℝ≥0∞) * (Φ (f + g) + Φ (f - g)) := by gcongr
    _ = Φ (f + g) + Φ (f - g) := by rw [← add_mul, ENNReal.add_halves, one_mul]

end OperatingProperty

/-! ### Smooth mollification on finite coordinate spaces -/

section Mollification

private def mollifyBump (n k : ℕ) : ContDiffBump (0 : Fin n → ℝ) where
  rIn := 1 / (2 * ((k : ℝ) + 1))
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; linarith

private def mollify (n : ℕ) (Ψ : (Fin n → ℝ) → ℝ) (k : ℕ) : (Fin n → ℝ) → ℝ :=
  ((mollifyBump n k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ

private lemma contDiff_mollify {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ} (hcont : Continuous Ψ) (k : ℕ) :
    ContDiff ℝ ∞ (mollify n Ψ k) :=
  (mollifyBump n k).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollifyBump n k).contDiff_normed hcont.locallyIntegrable

private lemma operatesOnReal_mollify_truncContraction {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hcont : Continuous Ψ) (htrunc : ∀ α : ℝ, 0 < α → OperatesOnReal Ψ (truncContraction α))
    (k : ℕ) {α : ℝ} (hα : 0 < α) : OperatesOnReal (mollify n Ψ k) (truncContraction α) := by
  intro f g
  set ρ : (Fin n → ℝ) → ℝ := (mollifyBump n k).normed volume
  set c : Fin n → ℝ := truncContraction α ∘ g
  have hint : ∀ w : Fin n → ℝ, Integrable (fun y ↦ ρ y * Ψ (w - y)) volume := fun w ↦
    (mollifyBump n k).hasCompactSupport_normed.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      ((mollifyBump n k).contDiff_normed (n := (⊤ : ℕ∞))).continuous hcont.locallyIntegrable w
  simp only [mollify, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_add (hint (f + c)) (hint (f - c)), ← integral_add (hint (f + g)) (hint (f - g))]
  refine integral_mono ((hint (f + c)).add (hint (f - c))) ((hint (f + g)).add (hint (f - g)))
    fun y ↦ ?_
  have hpt := htrunc α hα (f - y) g
  rw [show (f + c) - y = (f - y) + c from by ext i; simp; ring,
    show (f - c) - y = (f - y) - c from by ext i; simp; ring,
    show (f + g) - y = (f - y) + g from by ext i; simp; ring,
    show (f - g) - y = (f - y) - g from by ext i; simp; ring]
  have hρ : 0 ≤ ρ y := (mollifyBump n k).nonneg_normed y
  nlinarith

private lemma tendsto_mollify {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ} (hcont : Continuous Ψ)
    (u : Fin n → ℝ) : Tendsto (fun k ↦ mollify n Ψ k u) atTop (𝓝 (Ψ u)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous
    tendsto_one_div_add_atTop_nhds_zero_nat hcont u

end Mollification

/-! ### Directional second-derivative M-matrix inequalities -/

section SecondDerivMMatrix

private def stdBasis (n : ℕ) (i : Fin n) : Fin n → ℝ := Pi.single i (1 : ℝ)

@[simp]
private lemma stdBasis_apply (n : ℕ) (i j : Fin n) :
    stdBasis n i j = if j = i then 1 else 0 := by simp [stdBasis, Pi.single_apply, eq_comm]

private lemma sum_smul_stdBasis {n : ℕ} (u : Fin n → ℝ) :
    ∑ i : Fin n, u i • stdBasis n i = u := by ext j; simp [Finset.sum_apply, stdBasis_apply]

private def hessEntry {n : ℕ} (Ψ : (Fin n → ℝ) → ℝ) (x y : Fin n) (w : Fin n → ℝ) : ℝ :=
  fderiv ℝ (fun v ↦ fderiv ℝ Ψ v (stdBasis n y)) w (stdBasis n x)

private lemma hasDerivAt_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : Differentiable ℝ f)
    (w d : E) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (w + t • d)) (fderiv ℝ f (w + r • d) d) r := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ w + t • d) d r := by
    convert (hasDerivAt_const r w).add ((hasDerivAt_id r).smul_const d) using 1
    · ext t; rfl
    · simp
  exact hf.differentiableAt.hasFDerivAt.comp_hasDerivAt r hcurve

private lemma hasFDerivAt_fderiv_apply {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (v w : Fin n → ℝ) :
    HasFDerivAt (fun u ↦ fderiv ℝ Ψ u v) ((fderiv ℝ (fderiv ℝ Ψ) w).flip v) w := by
  have hdf' : Differentiable ℝ (fderiv ℝ Ψ) :=
    (hΨ.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  simpa using hdf'.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_const v w)

private lemma hessEntry_eq_sndFDeriv {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (x y : Fin n) (w : Fin n → ℝ) :
    hessEntry Ψ x y w = fderiv ℝ (fderiv ℝ Ψ) w (stdBasis n x) (stdBasis n y) := by
  rw [hessEntry, (hasFDerivAt_fderiv_apply hΨ (stdBasis n y) w).fderiv]; rfl

private lemma hessEntry_symm {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (x y : Fin n) (w : Fin n → ℝ) :
    hessEntry Ψ x y w = hessEntry Ψ y x w := by
  rw [hessEntry_eq_sndFDeriv hΨ x y w, hessEntry_eq_sndFDeriv hΨ y x w]
  exact (hΨ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (stdBasis n x) (stdBasis n y)

private lemma hasDerivAt_fderiv_line {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (w d v : Fin n → ℝ) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ Ψ (w + t • d) v)
      (fderiv ℝ (fderiv ℝ Ψ) (w + r • d) d v) r := by
  have hdf : Differentiable ℝ (fun u ↦ fderiv ℝ Ψ u v) := fun u ↦
    (hasFDerivAt_fderiv_apply hΨ v u).differentiableAt
  have h := hasDerivAt_line hdf w d r
  rwa [(hasFDerivAt_fderiv_apply hΨ v (w + r • d)).fderiv] at h

private lemma tendsto_two_step_slope {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' 0) :
    Tendsto (fun h : ℝ ↦ (φ (2 * h) - φ h) / h) (𝓝[>] 0) (𝓝 φ') := by
  have h1 : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h) (𝓝[>] 0) (𝓝 φ') := by
    simpa [smul_eq_mul, inv_mul_eq_div] using hφ.tendsto_slope_zero_right
  have hm : Tendsto (fun h : ℝ ↦ 2 * h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hh ↦ mul_pos two_pos hh⟩
  have h2 : Tendsto (fun h : ℝ ↦ (φ (2 * h) - φ 0) / (2 * h)) (𝓝[>] 0) (𝓝 φ') := h1.comp hm
  have heq : (fun h : ℝ ↦ (φ (2 * h) - φ h) / h) =
      fun h : ℝ ↦ 2 * ((φ (2 * h) - φ 0) / (2 * h)) - (φ h - φ 0) / h := by
    ext h; rcases eq_or_ne h 0 with rfl | hh; · simp
    field_simp; ring
  rw [heq]; simpa [two_mul] using ((tendsto_const_nhds (x := (2 : ℝ))).mul h2).sub h1

private lemma fderiv_sub_two_smul_le {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (htrunc : ∀ α : ℝ, 0 < α → OperatesOnReal Ψ (truncContraction α))
    (w u v : Fin n → ℝ)
    (hα : ∀ h : ℝ, 0 < h → ∃ α : ℝ, 0 < α ∧ truncContraction α ∘ (u + (2 * h) • v) = u + h • v) :
    fderiv ℝ Ψ (w - 2 • u) v ≤ fderiv ℝ Ψ w v := by
  have hdf : Differentiable ℝ Ψ := hΨ.differentiable (by simp)
  have hdiff_ineq : ∀ h : ℝ, 0 < h →
      (Ψ ((w - 2 • u) - h • v) - Ψ ((w - 2 • u) - (2 * h) • v)) / h ≤
        (Ψ (w + (2 * h) • v) - Ψ (w + h • v)) / h := by
    intro h hh; obtain ⟨α, hαpos, hcg⟩ := hα h hh
    have hop := htrunc α hαpos (w - u) (u + (2 * h) • v)
    rw [show (w - u) + truncContraction α ∘ (u + (2 * h) • v) = w + h • v from by
        rw [hcg]; ext z; simp; ring,
      show (w - u) - truncContraction α ∘ (u + (2 * h) • v) = (w - 2 • u) - h • v from by
        rw [hcg]; ext z; simp; ring,
      show (w - u) + (u + (2 * h) • v) = w + (2 * h) • v from by ext z; simp; ring,
      show (w - u) - (u + (2 * h) • v) = (w - 2 • u) - (2 * h) • v from by
        ext z; simp; ring] at hop
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  let φ₁ : ℝ → ℝ := fun r ↦ Ψ (w + r • v)
  let φ₂ : ℝ → ℝ := fun r ↦ Ψ ((w - 2 • u) + r • (-v))
  have hφ₁ : HasDerivAt φ₁ (fderiv ℝ Ψ w v) 0 := by simpa [φ₁] using hasDerivAt_line hdf w v 0
  have hφ₂ : HasDerivAt φ₂ (-fderiv ℝ Ψ (w - 2 • u) v) 0 := by
    simpa only [φ₂, zero_smul, add_zero, map_neg] using hasDerivAt_line hdf (w - 2 • u) (-v) 0
  have ht1 : Tendsto (fun h : ℝ ↦ (Ψ (w + (2 * h) • v) - Ψ (w + h • v)) / h)
      (𝓝[>] 0) (𝓝 (fderiv ℝ Ψ w v)) := by simpa [φ₁] using tendsto_two_step_slope hφ₁
  have ht2 : Tendsto (fun h : ℝ ↦ (Ψ ((w - 2 • u) - h • v) -
      Ψ ((w - 2 • u) - (2 * h) • v)) / h) (𝓝[>] 0) (𝓝 (fderiv ℝ Ψ (w - 2 • u) v)) := by
    have hneg := (tendsto_two_step_slope hφ₂).neg
    have heq : (fun h : ℝ ↦ -((φ₂ (2 * h) - φ₂ h) / h)) =
        fun h : ℝ ↦ (Ψ ((w - 2 • u) - h • v) - Ψ ((w - 2 • u) - (2 * h) • v)) / h := by
      ext h; simp only [φ₂, smul_neg, ← sub_eq_add_neg]; ring
    rwa [heq, neg_neg] at hneg
  exact le_of_tendsto_of_tendsto ht2 ht1 (eventually_nhdsWithin_of_forall hdiff_ineq)

private lemma hessEntry_nonpos_of_ne {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (htrunc : ∀ α : ℝ, 0 < α → OperatesOnReal Ψ (truncContraction α))
    {x y : Fin n} (hxy : x ≠ y) (w : Fin n → ℝ) : hessEntry Ψ x y w ≤ 0 := by
  have hdfy : Differentiable ℝ (fun v ↦ fderiv ℝ Ψ v (stdBasis n y)) := fun v ↦
    (hasFDerivAt_fderiv_apply hΨ (stdBasis n y) v).differentiableAt
  have hline : HasDerivAt (fun u : ℝ ↦ fderiv ℝ Ψ (w + u • stdBasis n x) (stdBasis n y))
      (hessEntry Ψ x y w) 0 := by simpa [hessEntry] using hasDerivAt_line hdfy w (stdBasis n x) 0
  have hslope : Tendsto (fun u : ℝ ↦ (fderiv ℝ Ψ (w + u • stdBasis n x) (stdBasis n y) -
      fderiv ℝ Ψ w (stdBasis n y)) / u) (𝓝[>] 0) (𝓝 (hessEntry Ψ x y w)) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using hline.tendsto_slope_zero_right
  refine le_of_tendsto hslope (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
  rw [mem_Ioi] at hu
  have hs := fderiv_sub_two_smul_le hΨ htrunc w (-(u / 2) • stdBasis n x) (stdBasis n y)
    fun h hh ↦ ⟨h, hh, by
      ext z; simp only [Function.comp_apply, truncContraction_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, stdBasis_apply]
      by_cases hzx : z = x
      · subst hzx; simp only [↓reduceIte, hxy, mul_one, mul_zero, add_zero]
        exact min_eq_left (by linarith)
      · by_cases hzy : z = y
        · subst hzy; simp only [hzx, ↓reduceIte, mul_zero, mul_one, zero_add]
          exact min_eq_right (by linarith)
        · simp only [hzx, hzy, ↓reduceIte, mul_zero, add_zero]; exact min_eq_left hh.le⟩
  have hu2 : w - 2 • (-(u / 2) • stdBasis n x) = w + u • stdBasis n x := by ext z; simp
  rw [hu2] at hs
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hu.le

private lemma sum_hessEntry_nonneg {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (htrunc : ∀ α : ℝ, 0 < α → OperatesOnReal Ψ (truncContraction α))
    (x : Fin n) (w : Fin n → ℝ) : 0 ≤ ∑ y : Fin n, hessEntry Ψ x y w := by
  set ones : Fin n → ℝ := fun _ ↦ 1
  have hdfx : Differentiable ℝ (fun v ↦ fderiv ℝ Ψ v (stdBasis n x)) := fun v ↦
    (hasFDerivAt_fderiv_apply hΨ (stdBasis n x) v).differentiableAt
  have hsum : fderiv ℝ (fun v ↦ fderiv ℝ Ψ v (stdBasis n x)) w ones =
      ∑ y : Fin n, hessEntry Ψ x y w := by
    have hones : ones = ∑ y : Fin n, stdBasis n y := by
      ext z; simp [ones, Finset.sum_apply, stdBasis_apply]
    rw [hones, map_sum]; exact Finset.sum_congr rfl fun y _ ↦ hessEntry_symm hΨ y x w
  have hline : HasDerivAt (fun u : ℝ ↦ fderiv ℝ Ψ (w + u • ones) (stdBasis n x))
      (∑ y : Fin n, hessEntry Ψ x y w) 0 := by
    simpa only [zero_smul, add_zero, hsum] using hasDerivAt_line hdfx w ones 0
  have hslope : Tendsto (fun u : ℝ ↦ (fderiv ℝ Ψ (w + u • ones) (stdBasis n x) -
      fderiv ℝ Ψ w (stdBasis n x)) / u) (𝓝[<] 0) (𝓝 (∑ y : Fin n, hessEntry Ψ x y w)) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using hline.tendsto_slope_zero_left
  refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
  rw [mem_Iio] at hu
  have hs := fderiv_sub_two_smul_le hΨ htrunc w ((-u / 2) • ones) (stdBasis n x)
    fun h hh ↦ ⟨-u / 2 + h, add_pos (half_pos (neg_pos.mpr hu)) hh, by
      ext z; simp only [Function.comp_apply, truncContraction_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, ones, mul_one, stdBasis_apply]
      by_cases hzx : z = x
      · subst hzx; simp only [↓reduceIte, mul_one]; exact min_eq_right (by linarith)
      · simp only [hzx, ↓reduceIte, mul_zero, add_zero]; exact min_eq_left (by linarith)⟩
  have hu2 : w - 2 • ((-u / 2) • ones) = w + u • ones := by ext z; simp; ring
  rw [hu2] at hs
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hs) hu.le

private lemma sndFDeriv_apply_eq_sum {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (w u v : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ Ψ) w u v =
      ∑ x : Fin n, ∑ y : Fin n, hessEntry Ψ x y w * (u x * v y) := by
  conv_lhs => rw [← sum_smul_stdBasis u, ← sum_smul_stdBasis v]
  simp_rw [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, ← hessEntry_eq_sndFDeriv hΨ]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private lemma bilinear_symm_eq_diag_add_offdiag {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ x y, A x y = A y x) (u v : Fin n → ℝ) :
    ∑ x : Fin n, ∑ y : Fin n, A x y * (u x * v y) =
      ∑ x : Fin n, (∑ y : Fin n, A x y) * (u x * v x) +
        (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n, (-A x y) * ((u x - u y) * (v x - v y)) := by
  have hexp : ∀ x y : Fin n, (-A x y) * ((u x - u y) * (v x - v y)) =
      -(A x y * (u x * v x)) + A x y * (u x * v y) +
        A x y * (u y * v x) - A x y * (u y * v y) := fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hs1 : ∑ x : Fin n, ∑ y : Fin n, A x y * (u x * v x) =
      ∑ x : Fin n, (∑ y : Fin n, A x y) * (u x * v x) :=
    Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hs2 : ∑ x : Fin n, ∑ y : Fin n, A x y * (u y * v x) =
      ∑ x : Fin n, ∑ y : Fin n, A x y * (u x * v y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hA y x]
  have hs3 : ∑ x : Fin n, ∑ y : Fin n, A x y * (u y * v y) =
      ∑ x : Fin n, (∑ y : Fin n, A x y) * (u x * v x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul]
    exact congrArg (· * _) (Finset.sum_congr rfl fun y _ ↦ hA y x)
  rw [hs1, hs2, hs3]; ring

end SecondDerivMMatrix

/-! ### Zero-anchored cumulative sums, supermodularity, and contraction homotopy -/

section CumSumAndSupermodularity

private def cumSumNat (k₀ : ℕ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < k₀ then -∑ m ∈ Finset.Ico i k₀, d m else ∑ m ∈ Finset.Ico k₀ (i + 1), d m

private def cumSumInvNat (k₀ : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < k₀ then (if j + 1 < k₀ then u (j + 1) - u j else -u j)
  else (if k₀ < j then u j - u (j - 1) else u j)

private lemma cumSumNat_congr {k₀ n : ℕ} (hk₀ : k₀ ≤ n) {d₁ d₂ : ℕ → ℝ}
    (hd : ∀ m < n, d₁ m = d₂ m) {i : ℕ} (hi : i < n) :
    cumSumNat k₀ d₁ i = cumSumNat k₀ d₂ i := by
  simp only [cumSumNat]
  split_ifs
  · exact congrArg Neg.neg (Finset.sum_congr rfl fun m hm ↦
      hd m ((Finset.mem_Ico.mp hm).2.trans_le hk₀))
  · exact Finset.sum_congr rfl fun m hm ↦
      hd m (Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hi)

private lemma cumSumInvNat_congr {k₀ n : ℕ} (hk₀ : k₀ ≤ n) {u₁ u₂ : ℕ → ℝ}
    (hu : ∀ m < n, u₁ m = u₂ m) {j : ℕ} (hj : j < n) :
    cumSumInvNat k₀ u₁ j = cumSumInvNat k₀ u₂ j := by
  simp only [cumSumInvNat]
  split_ifs with h1 h2 h3
  · rw [hu (j + 1) (h2.trans_le hk₀), hu j hj]
  · rw [hu j hj]
  · rw [hu j hj, hu (j - 1) (by omega)]
  · rw [hu j hj]

private lemma cumSumNat_cumSumInvNat (k₀ : ℕ) (u : ℕ → ℝ) (i : ℕ) :
    cumSumNat k₀ (cumSumInvNat k₀ u) i = u i := by
  simp only [cumSumNat]
  split_ifs with hi
  · let g : ℕ → ℝ := fun m ↦ if m = k₀ then 0 else u m
    have hterm : ∀ m ∈ Finset.Ico i k₀, cumSumInvNat k₀ u m = g (m + 1) - g m := fun m hm ↦ by
      obtain ⟨_, hm2⟩ := Finset.mem_Ico.mp hm; have hmk : m ≠ k₀ := hm2.ne
      by_cases h1 : m + 1 < k₀
      · simp [cumSumInvNat, hm2, h1, g, hmk, h1.ne]
      · simp [cumSumInvNat, hm2, g, hmk, show m + 1 = k₀ by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_Ico_sub (f := g) hi.le]; simp [g, hi.ne]
  · let g : ℕ → ℝ := fun m ↦ if m ≤ k₀ then 0 else u (m - 1)
    have hterm : ∀ m ∈ Finset.Ico k₀ (i + 1), cumSumInvNat k₀ u m = g (m + 1) - g m := fun m hm ↦ by
      obtain ⟨hm1, _⟩ := Finset.mem_Ico.mp hm; have hmk : ¬ (m + 1 ≤ k₀) := by omega
      by_cases h1 : k₀ < m
      · simp [cumSumInvNat, not_lt.mpr hm1, h1, g, hmk, not_le.mpr h1]
      · obtain rfl : m = k₀ := by omega
        simp [cumSumInvNat, g]
    rw [Finset.sum_congr rfl hterm, Finset.sum_Ico_sub (f := g) (by omega)]; simp [g, hi]

private lemma cumSumInvNat_cumSumNat (k₀ : ℕ) (d : ℕ → ℝ) (j : ℕ) :
    cumSumInvNat k₀ (cumSumNat k₀ d) j = d j := by
  simp only [cumSumInvNat]
  split_ifs with hj hj1 hj2
  · simp only [cumSumNat, hj1, ↓reduceIte, hj]
    rw [Finset.sum_eq_sum_Ico_succ_bot hj d]; ring
  · obtain rfl : k₀ = j + 1 := by omega
    simp [cumSumNat]
  · simp only [cumSumNat, not_lt.mpr (not_lt.mp hj), ↓reduceIte, show ¬ (j - 1 < k₀) by omega,
      show j - 1 + 1 = j by omega]
    rw [Finset.sum_Ico_succ_top (not_lt.mp hj) d]; ring
  · obtain rfl : k₀ = j := by omega
    simp [cumSumNat]

private def extNat (n : ℕ) (u : Fin n → ℝ) (m : ℕ) : ℝ :=
  if hm : m < n then u ⟨m, hm⟩ else 0

private def cumSumLinear (n k₀ : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun d i := cumSumNat k₀ (extNat n d) i
  map_add' d₁ d₂ := by
    ext i
    have hadd : ∀ m, extNat n (d₁ + d₂) m = extNat n d₁ m + extNat n d₂ m := fun m ↦ by
      simp only [extNat]; split_ifs <;> simp
    simp only [cumSumNat, Pi.add_apply, hadd]
    split_ifs <;> simp [Finset.sum_add_distrib, add_comm]
  map_smul' c d := by
    ext i
    have hmul : ∀ m, extNat n (c • d) m = c * extNat n d m := fun m ↦ by
      simp only [extNat]; split_ifs <;> simp
    simp only [cumSumNat, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hmul]
    split_ifs <;> simp [← Finset.mul_sum]

private def cumSumInv (n k₀ : ℕ) (u : Fin n → ℝ) (j : Fin n) : ℝ :=
  cumSumInvNat k₀ (extNat n u) j

private lemma cumSumLinear_cumSumInv {n k₀ : ℕ} (hk₀ : k₀ ≤ n) (u : Fin n → ℝ) :
    cumSumLinear n k₀ (cumSumInv n k₀ u) = u := by
  ext i; change cumSumNat k₀ (extNat n (cumSumInv n k₀ u)) i = u i
  rw [cumSumNat_congr hk₀ (d₂ := cumSumInvNat k₀ (extNat n u))
      (fun m hm ↦ by simp [extNat, hm, cumSumInv]) i.isLt, cumSumNat_cumSumInvNat]
  simp [extNat, i.isLt]

private lemma cumSumInv_cumSumLinear {n k₀ : ℕ} (hk₀ : k₀ ≤ n) (d : Fin n → ℝ) :
    cumSumInv n k₀ (cumSumLinear n k₀ d) = d := by
  ext j; change cumSumInvNat k₀ (extNat n (cumSumLinear n k₀ d)) j = d j
  rw [cumSumInvNat_congr hk₀ (u₂ := cumSumNat k₀ (extNat n d))
      (fun m hm ↦ by simp [extNat, hm]; rfl) j.isLt, cumSumInvNat_cumSumNat]
  simp [extNat, j.isLt]

private def negCount {n : ℕ} (g : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ g i ≤ 0).card

private lemma negCount_le {n : ℕ} (g : Fin n → ℝ) : negCount g ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

private lemma lt_negCount_iff {n : ℕ} {g : Fin n → ℝ} (hg : Monotone g) (i : Fin n) :
    (i : ℕ) < negCount g ↔ g i ≤ 0 := by
  set S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ g j ≤ 0
  change (i : ℕ) < S.card ↔ g i ≤ 0
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · by_contra! hgt
    have hsub : S ⊆ Finset.Iio i := fun j hj ↦ Finset.mem_Iio.mpr <| by
      by_contra! hij; exact absurd ((hg hij).trans (Finset.mem_filter.mp hj).2) hgt.not_ge
    have hcard := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i); omega
  · have hsub : Finset.Iic i ⊆ S := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hg (Finset.mem_Iic.mp hj)).trans hi⟩
    have hcard := (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub); omega

private lemma negCount_le_iff {n : ℕ} {g : Fin n → ℝ} (hg : Monotone g) (i : Fin n) :
    negCount g ≤ (i : ℕ) ↔ 0 < g i := by rw [← not_lt, lt_negCount_iff hg, not_le]

private lemma abs_cumSumInv_comp_le_of_monotone {n : ℕ} {g : Fin n → ℝ} (hg : Monotone g)
    {C : ℝ → ℝ} (hC : IsNormalContraction C) (j : Fin n) :
    |cumSumInv n (negCount g) (C ∘ g) j| ≤ cumSumInv n (negCount g) g j := by
  have hk₀ := negCount_le g
  simp only [cumSumInv, cumSumInvNat]
  split_ifs with hj hj1 hj2
  · simp only [extNat, j.isLt, hj1.trans_le hk₀, ↓reduceDIte, Function.comp_apply]
    exact (hC.abs_sub_le _ _).trans (abs_of_nonneg (sub_nonneg.mpr (hg (Nat.le_succ _)))).le
  · simp only [extNat, j.isLt, ↓reduceDIte, Function.comp_apply, abs_neg]
    exact (hC.abs_le_abs (g j)).trans (abs_of_nonpos ((lt_negCount_iff hg j).mp hj)).le
  · simp only [extNat, j.isLt, show (j : ℕ) - 1 < n by omega, ↓reduceDIte, Function.comp_apply]
    exact (hC.abs_sub_le _ _).trans (abs_of_nonneg (sub_nonneg.mpr (hg (Nat.sub_le _ _)))).le
  · simp only [extNat, j.isLt, ↓reduceDIte, Function.comp_apply]
    exact (hC.abs_le_abs (g j)).trans
      (abs_of_nonneg ((negCount_le_iff hg j).mp (not_lt.mp hj)).le).le

private lemma extNat_stdBasis {n : ℕ} (j : Fin n) (m : ℕ) :
    extNat n (stdBasis n j) m = if m = (j : ℕ) then 1 else 0 := by
  by_cases hmn : m < n
  · simp [extNat, hmn, stdBasis_apply, Fin.ext_iff]
  · simp [extNat, hmn, show m ≠ j from fun h ↦ hmn (h ▸ j.isLt)]

private lemma cumSumLinear_stdBasis_of_lt {n k₀ : ℕ} {j : Fin n} (hj : (j : ℕ) < k₀) :
    cumSumLinear n k₀ (stdBasis n j) =
      -∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ x ≤ j), stdBasis n x := by
  ext i; change cumSumNat k₀ (extNat n (stdBasis n j)) i = _
  simp_rw [cumSumNat, extNat_stdBasis, Finset.sum_ite_eq', Finset.mem_Ico]
  simp only [Pi.neg_apply, Finset.sum_apply, stdBasis_apply, Finset.sum_ite_eq,
    Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  by_cases hi : (i : ℕ) < k₀ <;> by_cases hij : (i : ℕ) ≤ j
  · simp [hi, hij, hj]
  · simp [hi, hij]
  · omega
  · simp [hi, hij, show ¬ (k₀ ≤ (j : ℕ)) by omega]

private lemma cumSumLinear_stdBasis_of_ge {n k₀ : ℕ} {j : Fin n} (hj : k₀ ≤ (j : ℕ)) :
    cumSumLinear n k₀ (stdBasis n j) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ j ≤ x), stdBasis n x := by
  ext i; change cumSumNat k₀ (extNat n (stdBasis n j)) i = _
  simp_rw [cumSumNat, extNat_stdBasis, Finset.sum_ite_eq', Finset.mem_Ico]
  simp only [Finset.sum_apply, stdBasis_apply, Finset.sum_ite_eq,
    Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  by_cases hi : (i : ℕ) < k₀ <;> by_cases hji : (j : ℕ) ≤ i
  · omega
  · simp [hi, hji, show ¬ ((j : ℕ) < k₀) by omega]
  · simp [hi, hji, hj, show (j : ℕ) < (i : ℕ) + 1 by omega]
  · simp [hi, hji, show ¬ ((j : ℕ) < (i : ℕ) + 1) by omega]

private lemma sum_filter_hessEntry_nonneg {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (htrunc : ∀ α : ℝ, 0 < α → OperatesOnReal Ψ (truncContraction α))
    (P : Fin n → Prop) [DecidablePred P] (x : Fin n) (w : Fin n → ℝ) (hx : P x) :
    0 ≤ ∑ y ∈ Finset.univ.filter P, hessEntry Ψ x y w := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ P
    (fun y ↦ hessEntry Ψ x y w)).symm
  have hrow := sum_hessEntry_nonneg hΨ htrunc x w
  have hrest : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ P y), hessEntry Ψ x y w ≤ 0 :=
    Finset.sum_nonpos fun y hy ↦ hessEntry_nonpos_of_ne hΨ htrunc
      (fun h ↦ (Finset.mem_filter.mp hy).2 (by subst h; exact hx)) w
  linarith

private lemma sndFDeriv_sum_sum {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (w : Fin n → ℝ) (S T : Finset (Fin n)) :
    fderiv ℝ (fderiv ℝ Ψ) w (∑ x ∈ S, stdBasis n x) (∑ y ∈ T, stdBasis n y) =
      ∑ x ∈ S, ∑ y ∈ T, hessEntry Ψ x y w := by
  simp_rw [map_sum, sum_apply, ← hessEntry_eq_sndFDeriv hΨ]
  exact Finset.sum_comm

private lemma hessEntry_comp_cumSumLinear_nonneg {n : ℕ} (k₀ : ℕ) {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (htrunc : ∀ α : ℝ, 0 < α → OperatesOnReal Ψ (truncContraction α))
    {i j : Fin n} (hij : i < j) (d : Fin n → ℝ) :
    0 ≤ hessEntry (fun v ↦ Ψ (cumSumLinear n k₀ v)) i j d := by
  set L := (cumSumLinear n k₀).toContinuousLinearMap
  have hdf : Differentiable ℝ Ψ := hΨ.differentiable (by simp)
  have hfd1 : ∀ v : Fin n → ℝ,
      fderiv ℝ (fun u ↦ Ψ (L u)) v (stdBasis n j) = fderiv ℝ Ψ (L v) (L (stdBasis n j)) :=
    fun v ↦ by
    have hc : HasFDerivAt (fun u ↦ Ψ (L u)) ((fderiv ℝ Ψ (L v)).comp L) v :=
      hdf.differentiableAt.hasFDerivAt.comp v L.hasFDerivAt
    rw [hc.fderiv]; rfl
  have hfd2 : fderiv ℝ (fun v ↦ fderiv ℝ (fun u ↦ Ψ (L u)) v (stdBasis n j)) d (stdBasis n i) =
      fderiv ℝ (fderiv ℝ Ψ) (L d) (L (stdBasis n i)) (L (stdBasis n j)) := by
    simp_rw [hfd1]
    have h2 : HasFDerivAt (fun v ↦ fderiv ℝ Ψ (L v) (L (stdBasis n j)))
        (((fderiv ℝ (fderiv ℝ Ψ) (L d)).flip (L (stdBasis n j))).comp L) d :=
      (hasFDerivAt_fderiv_apply hΨ (L (stdBasis n j)) (L d)).comp d L.hasFDerivAt
    rw [h2.fderiv]; rfl
  change 0 ≤ fderiv ℝ (fun v ↦ fderiv ℝ (fun u ↦ Ψ (L u)) v (stdBasis n j)) d (stdBasis n i)
  rw [hfd2]
  set w : Fin n → ℝ := L d
  by_cases hjk : (j : ℕ) < k₀
  · rw [show L (stdBasis n i) = -∑ x ∈ Finset.univ.filter (· ≤ i), stdBasis n x from
        cumSumLinear_stdBasis_of_lt (lt_trans (Fin.lt_def.mp hij) hjk),
      show L (stdBasis n j) = -∑ y ∈ Finset.univ.filter (· ≤ j), stdBasis n y from
        cumSumLinear_stdBasis_of_lt hjk]
    simp_rw [map_neg, neg_apply, neg_neg, sndFDeriv_sum_sum hΨ]
    exact Finset.sum_nonneg fun x hx ↦
      sum_filter_hessEntry_nonneg hΨ htrunc (· ≤ j) x w ((Finset.mem_filter.mp hx).2.trans hij.le)
  · by_cases hik : (i : ℕ) < k₀
    · rw [show L (stdBasis n i) = -∑ x ∈ Finset.univ.filter (· ≤ i), stdBasis n x from
          cumSumLinear_stdBasis_of_lt hik,
        show L (stdBasis n j) = ∑ y ∈ Finset.univ.filter (j ≤ ·), stdBasis n y from
          cumSumLinear_stdBasis_of_ge (not_lt.mp hjk)]
      simp_rw [map_neg, neg_apply, sndFDeriv_sum_sum hΨ, ← Finset.sum_neg_distrib]
      exact Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦
        neg_nonneg.mpr (hessEntry_nonpos_of_ne hΨ htrunc
          (lt_of_le_of_lt (Finset.mem_filter.mp hx).2
            (lt_of_lt_of_le hij (Finset.mem_filter.mp hy).2)).ne w)
    · rw [show L (stdBasis n i) = ∑ x ∈ Finset.univ.filter (i ≤ ·), stdBasis n x from
          cumSumLinear_stdBasis_of_ge (not_lt.mp hik),
        show L (stdBasis n j) = ∑ y ∈ Finset.univ.filter (j ≤ ·), stdBasis n y from
          cumSumLinear_stdBasis_of_ge (not_lt.mp hjk),
        sndFDeriv_sum_sum hΨ, Finset.sum_comm]
      refine Finset.sum_nonneg fun y hy ↦ ?_
      rw [Finset.sum_congr rfl fun x _ ↦ hessEntry_symm hΨ x y w]
      exact sum_filter_hessEntry_nonneg hΨ htrunc (i ≤ ·) y w
        (hij.le.trans (Finset.mem_filter.mp hy).2)

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Icc a b, 0 ≤ f' x) :
    f a ≤ f b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hnn x (interior_subset hx)) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private lemma supermodular_step {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hhess : ∀ ⦃i j : Fin n⦄, i < j → ∀ d, 0 ≤ hessEntry F i j d)
    (u : Fin n → ℝ) {i j : Fin n} (hij : i < j) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    F (u + q • stdBasis n j) - F u ≤
      F (u + p • stdBasis n i + q • stdBasis n j) - F (u + p • stdBasis n i) := by
  have hdf : Differentiable ℝ F := hF.differentiable (by simp)
  let φ : ℝ → ℝ := fun t ↦ F (u + t • stdBasis n i + q • stdBasis n j) - F (u + t • stdBasis n i)
  let φ' : ℝ → ℝ := fun t ↦
    fderiv ℝ F (u + t • stdBasis n i + q • stdBasis n j) (stdBasis n i) -
      fderiv ℝ F (u + t • stdBasis n i) (stdBasis n i)
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 := hasDerivAt_line hdf (u + q • stdBasis n j) (stdBasis n i) t
    have h2 := hasDerivAt_line hdf u (stdBasis n i) t
    have heq1 : (fun r : ℝ ↦ F ((u + q • stdBasis n j) + r • stdBasis n i)) =
        fun r : ℝ ↦ F (u + r • stdBasis n i + q • stdBasis n j) := by ext r; rw [add_right_comm]
    rw [heq1, add_right_comm] at h1; exact h1.sub h2
  have hφ' : ∀ t : ℝ, 0 ≤ φ' t := fun t ↦ by
    let ψ : ℝ → ℝ := fun s ↦ fderiv ℝ F (u + t • stdBasis n i + s • stdBasis n j) (stdBasis n i)
    have hψ : ∀ s : ℝ, HasDerivAt ψ
        (hessEntry F j i (u + t • stdBasis n i + s • stdBasis n j)) s := fun s ↦ by
      simpa [ψ, hessEntry_eq_sndFDeriv hF] using
        hasDerivAt_fderiv_line hF (u + t • stdBasis n i) (stdBasis n j) (stdBasis n i) s
    have hψnn : ∀ s : ℝ, 0 ≤ hessEntry F j i (u + t • stdBasis n i + s • stdBasis n j) :=
      fun s ↦ by rw [hessEntry_symm hF j i]; exact hhess hij _
    simpa [ψ, φ'] using sub_nonneg.mpr
      (le_of_hasDerivAt_nonneg hq (fun s _ ↦ hψ s) (fun s _ ↦ hψnn s))
  simpa [φ] using le_of_hasDerivAt_nonneg hp (fun t _ ↦ hφ t) (fun t _ ↦ hφ' t)

private def prefixVec {n : ℕ} (k : ℕ) (z : Fin n → ℝ) : Fin n → ℝ :=
  ∑ i : Fin n, if (i : ℕ) < k then z i • stdBasis n i else 0

private lemma prefixVec_succ {n : ℕ} (k : ℕ) (hk : k < n) (z : Fin n → ℝ) :
    prefixVec (k + 1) z = prefixVec k z + z ⟨k, hk⟩ • stdBasis n ⟨k, hk⟩ := by
  set j : Fin n := ⟨k, hk⟩
  have hs1 := (Finset.sum_erase_add Finset.univ (fun i : Fin n ↦
    if (i : ℕ) < k + 1 then z i • stdBasis n i else 0) (Finset.mem_univ j)).symm
  have hs2 := (Finset.sum_erase_add Finset.univ (fun i : Fin n ↦
    if (i : ℕ) < k then z i • stdBasis n i else 0) (Finset.mem_univ j)).symm
  rw [ite_eq_right (lt_irrefl k), add_zero] at hs2
  have her : (∑ i ∈ Finset.univ.erase j, if (i : ℕ) < k + 1 then z i • stdBasis n i else 0) =
      ∑ i ∈ Finset.univ.erase j, if (i : ℕ) < k then z i • stdBasis n i else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hij : (i : ℕ) ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [Nat.lt_succ_iff_lt_or_eq.trans (or_iff_left hij)]
  change prefixVec (k + 1) z = _; rw [prefixVec, hs1, her, ← hs2]; simp [prefixVec, j]

private lemma supermodular_shift_add {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hhess : ∀ ⦃i j : Fin n⦄, i < j → ∀ d, 0 ≤ hessEntry F i j d)
    (u y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) {k m : ℕ} (hkm : k ≤ m) (hm : m < n)
    {q : ℝ} (hq : 0 ≤ q) :
    F (u + q • stdBasis n ⟨m, hm⟩) - F u ≤
      F (u + prefixVec k y + q • stdBasis n ⟨m, hm⟩) - F (u + prefixVec k y) := by
  induction k with
  | zero => simp [prefixVec]
  | succ k ih =>
    have hk : k < n := by omega
    rw [prefixVec_succ k hk y, ← add_assoc]
    linarith [ih (Nat.le_of_succ_le hkm), supermodular_step hF hhess (u + prefixVec k y)
      (show (⟨k, hk⟩ : Fin n) < ⟨m, hm⟩ from hkm) (hy ⟨k, hk⟩) hq]

private lemma supermodular_of_hess_nonneg {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hhess : ∀ ⦃i j : Fin n⦄, i < j → ∀ d, 0 ≤ hessEntry F i j d)
    (X Y : Fin n → ℝ) : F X + F Y ≤ F (X ⊔ Y) + F (X ⊓ Y) := by
  set m : Fin n → ℝ := X ⊓ Y
  set x : Fin n → ℝ := X - m
  set y : Fin n → ℝ := Y - m
  have hx : ∀ i, 0 ≤ x i := fun _ ↦ sub_nonneg.mpr inf_le_left
  have hy : ∀ i, 0 ≤ y i := fun _ ↦ sub_nonneg.mpr inf_le_right
  have hxy0 : ∀ i, x i = 0 ∨ y i = 0 := fun i ↦ by
    rcases le_total (X i) (Y i) with h | h
    · left; simp [x, m, min_eq_left h]
    · right; simp [y, m, min_eq_right h]
  have hkey : ∀ k ≤ n,
      F (m + prefixVec k x) + F (m + prefixVec k y) ≤
        F (m + prefixVec k x + prefixVec k y) + F m := by
    intro k hk
    induction k with
    | zero => simp [prefixVec]
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_le hk
      have hprev := ih hk'.le
      rw [prefixVec_succ k hk' x, prefixVec_succ k hk' y]
      rcases hxy0 ⟨k, hk'⟩ with hxj | hyj
      · have hsh := supermodular_shift_add hF hhess (m + prefixVec k y) x hx le_rfl hk'
          (hy ⟨k, hk'⟩)
        have heq1 : m + prefixVec k x + (prefixVec k y + y ⟨k, hk'⟩ • stdBasis n ⟨k, hk'⟩) =
            m + prefixVec k x + prefixVec k y + y ⟨k, hk'⟩ • stdBasis n ⟨k, hk'⟩ := by
          ext i; simp; ring
        have heq2 : m + prefixVec k y + prefixVec k x = m + prefixVec k x + prefixVec k y := by
          ext i; simp; ring
        rw [heq2] at hsh; rw [hxj, zero_smul, add_zero, ← add_assoc, heq1]; linarith
      · have hsh := supermodular_shift_add hF hhess (m + prefixVec k x) y hy le_rfl hk'
          (hx ⟨k, hk'⟩)
        have heq1 : m + (prefixVec k x + x ⟨k, hk'⟩ • stdBasis n ⟨k, hk'⟩) + prefixVec k y =
            m + prefixVec k x + prefixVec k y + x ⟨k, hk'⟩ • stdBasis n ⟨k, hk'⟩ := by
          ext i; simp; ring
        rw [hyj, zero_smul, add_zero, heq1, ← add_assoc (a := m)]; linarith
  have hmain := hkey n le_rfl
  have hpx : prefixVec n x = x :=
    (Finset.sum_congr rfl fun i _ ↦ ite_eq_left i.isLt).trans (sum_smul_stdBasis x)
  have hpy : prefixVec n y = y :=
    (Finset.sum_congr rfl fun i _ ↦ ite_eq_left i.isLt).trans (sum_smul_stdBasis y)
  have hX : m + x = X := by ext i; simp [x]
  have hY : m + y = Y := by ext i; simp [y]
  have hsup : m + x + y = X ⊔ Y := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.sup_apply, Pi.inf_apply, x, y, m]
    rcases le_total (X i) (Y i) with h | h <;> simp [h]
  rw [hpx, hpy, hsup, hX, hY] at hmain; exact hmain

private lemma extNat_nonneg {n : ℕ} {c : Fin n → ℝ} (hc : ∀ j, 0 ≤ c j) (m : ℕ) :
    0 ≤ extNat n c m := by
  simp only [extNat]
  split_ifs
  · exact hc _
  · exact le_rfl

private lemma cumSumLinear_nonpos_of_lt {n k₀ : ℕ} {c : Fin n → ℝ} (hc : ∀ j, 0 ≤ c j)
    {x : Fin n} (hx : (x : ℕ) < k₀) : cumSumLinear n k₀ c x ≤ 0 := by
  change cumSumNat k₀ (extNat n c) x ≤ 0
  rw [cumSumNat, ite_eq_left hx, neg_nonpos]
  exact Finset.sum_nonneg fun m _ ↦ extNat_nonneg hc m

private lemma cumSumLinear_nonneg_of_ge {n k₀ : ℕ} {c : Fin n → ℝ} (hc : ∀ j, 0 ≤ c j)
    {x : Fin n} (hx : k₀ ≤ (x : ℕ)) : 0 ≤ cumSumLinear n k₀ c x := by
  change 0 ≤ cumSumNat k₀ (extNat n c) x
  rw [cumSumNat, ite_eq_right (not_lt.mpr hx)]
  exact Finset.sum_nonneg fun m _ ↦ extNat_nonneg hc m

private lemma monotone_cumSumLinear_of_nonneg {n k₀ : ℕ} {c : Fin n → ℝ} (hc : ∀ j, 0 ≤ c j) :
    Monotone (cumSumLinear n k₀ c) := by
  intro y x hyx
  change cumSumNat k₀ (extNat n c) y ≤ cumSumNat k₀ (extNat n c) x
  simp only [cumSumNat]
  split_ifs with hyk hxk hxk
  · exact neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hyx)
      fun m _ _ ↦ extNat_nonneg hc m)
  · exact (neg_nonpos.mpr (Finset.sum_nonneg fun m _ ↦ extNat_nonneg hc m)).trans
      (Finset.sum_nonneg fun m _ ↦ extNat_nonneg hc m)
  · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hyx) hxk) hyk
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right (Nat.succ_le_succ hyx)) fun m _ _ ↦ extNat_nonneg hc m

private lemma operatesOnReal_of_contDiff_of_monotone {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (htrunc : ∀ α : ℝ, 0 < α → OperatesOnReal Ψ (truncContraction α))
    {C : ℝ → ℝ} (hC : IsNormalContraction C) (f g : Fin n → ℝ) (hg : Monotone g) :
    Ψ (f + C ∘ g) + Ψ (f - C ∘ g) ≤ Ψ (f + g) + Ψ (f - g) := by
  set k₀ : ℕ := negCount g
  have hk₀ : k₀ ≤ n := negCount_le g
  set L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (cumSumLinear n k₀).toContinuousLinearMap
  have hLinv : ∀ u : Fin n → ℝ, L (cumSumInv n k₀ u) = u := cumSumLinear_cumSumInv hk₀
  set a : Fin n → ℝ := cumSumInv n k₀ f
  set b : Fin n → ℝ := cumSumInv n k₀ g
  set btilde : Fin n → ℝ := cumSumInv n k₀ (C ∘ g)
  set absbtilde : Fin n → ℝ := fun j ↦ |btilde j|
  have hbtilde_le : ∀ j, absbtilde j ≤ b j := abs_cumSumInv_comp_le_of_monotone hg hC
  let F : (Fin n → ℝ) → ℝ := fun d ↦ Ψ (L d)
  have hF : ContDiff ℝ ∞ F := hΨ.comp L.contDiff
  have hhess : ∀ ⦃i j : Fin n⦄, i < j → ∀ d, 0 ≤ hessEntry F i j d := fun i j hij d ↦
    hessEntry_comp_cumSumLinear_nonneg k₀ hΨ htrunc hij d
  have hsup := supermodular_of_hess_nonneg hF hhess (a + btilde) (a - btilde)
  have hXsupY : (a + btilde) ⊔ (a - btilde) = a + absbtilde := by
    ext j
    simp only [Pi.sup_apply, Pi.add_apply, Pi.sub_apply, absbtilde]
    rcases le_total (btilde j) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right (by linarith), sub_eq_add_neg]
    · rw [abs_of_nonneg h, max_eq_left (by linarith)]
  have hXinfY : (a + btilde) ⊓ (a - btilde) = a - absbtilde := by
    ext j
    simp only [Pi.inf_apply, Pi.add_apply, Pi.sub_apply, absbtilde]
    rcases le_total (btilde j) 0 with h | h
    · rw [abs_of_nonpos h, min_eq_left (by linarith), sub_neg_eq_add]
    · rw [abs_of_nonneg h, min_eq_right (by linarith)]
  rw [hXsupY, hXinfY] at hsup
  set ghat : Fin n → ℝ := L absbtilde
  have hstep1 : Ψ (f + C ∘ g) + Ψ (f - C ∘ g) ≤ Ψ (f + ghat) + Ψ (f - ghat) := by
    have h1 : L (a + btilde) = f + C ∘ g := by rw [map_add, hLinv, hLinv]
    have h2 : L (a - btilde) = f - C ∘ g := by rw [map_sub, hLinv, hLinv]
    have h3 : L (a + absbtilde) = f + ghat := by rw [map_add, hLinv]
    have h4 : L (a - absbtilde) = f - ghat := by rw [map_sub, hLinv]
    simpa only [F, h1, h2, h3, h4] using hsup
  set v : Fin n → ℝ := g - ghat
  have hv_eq : v = L (b - absbtilde) := by rw [map_sub, hLinv]
  have hghat_mono : Monotone ghat := monotone_cumSumLinear_of_nonneg (fun _ ↦ abs_nonneg _)
  have hv_mono : Monotone v :=
    hv_eq ▸ monotone_cumSumLinear_of_nonneg (fun j ↦ sub_nonneg.mpr (hbtilde_le j))
  have hdiag_prod : ∀ x : Fin n, 0 ≤ ghat x * v x := fun x ↦ by
    by_cases hx : (x : ℕ) < k₀
    · exact mul_nonneg_of_nonpos_of_nonpos (cumSumLinear_nonpos_of_lt (fun _ ↦ abs_nonneg _) hx)
        (hv_eq ▸ cumSumLinear_nonpos_of_lt (fun j ↦ sub_nonneg.mpr (hbtilde_le j)) hx)
    · have hx' := not_lt.mp hx
      exact mul_nonneg (cumSumLinear_nonneg_of_ge (fun _ ↦ abs_nonneg _) hx')
        (hv_eq ▸ cumSumLinear_nonneg_of_ge (fun j ↦ sub_nonneg.mpr (hbtilde_le j)) hx')
  have hoff_prod : ∀ x y : Fin n, 0 ≤ (ghat x - ghat y) * (v x - v y) := fun x y ↦ by
    rcases le_total y x with hyx | hxy
    · exact mul_nonneg (sub_nonneg.mpr (hghat_mono hyx)) (sub_nonneg.mpr (hv_mono hyx))
    · have h := mul_nonneg (sub_nonneg.mpr (hghat_mono hxy)) (sub_nonneg.mpr (hv_mono hxy))
      linarith
  have hdf : Differentiable ℝ Ψ := hΨ.differentiable (by simp)
  let Φline : ℝ → ℝ := fun t ↦ Ψ (f + (ghat + t • v)) + Ψ (f - (ghat + t • v))
  let Φline' : ℝ → ℝ := fun t ↦
    fderiv ℝ Ψ (f + (ghat + t • v)) v - fderiv ℝ Ψ (f - (ghat + t • v)) v
  have hΦline : ∀ t : ℝ, HasDerivAt Φline (Φline' t) t := fun t ↦ by
    have h1 := hasDerivAt_line hdf (f + ghat) v t
    have h2 := hasDerivAt_line hdf (f - ghat) (-v) t
    have heq1 : (fun r : ℝ ↦ Ψ ((f + ghat) + r • v)) =
        fun r : ℝ ↦ Ψ (f + (ghat + r • v)) := by ext r; rw [add_assoc]
    have heq2 : (fun r : ℝ ↦ Ψ ((f - ghat) + r • (-v))) =
        fun r : ℝ ↦ Ψ (f - (ghat + r • v)) := by
      ext r; rw [smul_neg, ← sub_eq_add_neg, sub_add_eq_sub_sub]
    have hpt2 : f - ghat + t • (-v) = f - (ghat + t • v) := by ext x; simp; ring
    rw [heq1, add_assoc] at h1
    rw [heq2, hpt2, map_neg] at h2
    exact h1.add h2
  have hΦline' : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Φline' t := fun t ht ↦ by
    set u : Fin n → ℝ := ghat + t • v
    let γ : ℝ → ℝ := fun s ↦ fderiv ℝ Ψ (f + (2 * s - 1) • u) v
    have hγ : ∀ s : ℝ, HasDerivAt γ
        (2 * fderiv ℝ (fderiv ℝ Ψ) (f + (2 * s - 1) • u) u v) s := fun s ↦ by
      have hc : HasDerivAt (fun r : ℝ ↦ f + (2 * r - 1) • u) ((2 : ℝ) • u) s := by
        convert (hasDerivAt_const s f).add
          ((((hasDerivAt_id s).const_mul 2).sub_const 1).smul_const u) using 1
        · ext r; rfl
        · simp
      have hcomp := (hasFDerivAt_fderiv_apply hΨ v (f + (2 * s - 1) • u)).comp_hasDerivAt s hc
      change HasDerivAt γ
        (((fderiv ℝ (fderiv ℝ Ψ) (f + (2 * s - 1) • u)).flip v) ((2 : ℝ) • u)) s at hcomp
      rwa [ContinuousLinearMap.flip_apply, map_smul, smul_apply, smul_eq_mul] at hcomp
    have hγnn : ∀ s : ℝ, 0 ≤ 2 * fderiv ℝ (fderiv ℝ Ψ) (f + (2 * s - 1) • u) u v := fun s ↦ by
      set w : Fin n → ℝ := f + (2 * s - 1) • u
      rw [sndFDeriv_apply_eq_sum hΨ w u v,
        bilinear_symm_eq_diag_add_offdiag (fun x y ↦ hessEntry Ψ x y w)
          (fun x y ↦ hessEntry_symm hΨ x y w) u v]
      refine mul_nonneg (by norm_num) (add_nonneg ?_ ?_)
      · refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (sum_hessEntry_nonneg hΨ htrunc x w) ?_
        rw [show u x * v x = ghat x * v x + t * (v x) ^ 2 by simp [u]; ring]
        exact add_nonneg (hdiag_prod x) (mul_nonneg ht.1 (sq_nonneg (v x)))
      · refine mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_)
        by_cases hxy : x = y
        · subst hxy; simp
        · refine mul_nonneg (neg_nonneg.mpr (hessEntry_nonpos_of_ne hΨ htrunc hxy w)) ?_
          rw [show (u x - u y) * (v x - v y) =
            (ghat x - ghat y) * (v x - v y) + t * (v x - v y) ^ 2 by simp [u]; ring]
          exact add_nonneg (hoff_prod x y) (mul_nonneg ht.1 (sq_nonneg (v x - v y)))
    have hle := le_of_hasDerivAt_nonneg zero_le_one (fun s _ ↦ hγ s) (fun s _ ↦ hγnn s)
    rw [show γ 0 = fderiv ℝ Ψ (f - u) v by simp [γ, sub_eq_add_neg],
      show γ 1 = fderiv ℝ Ψ (f + u) v by norm_num [γ]] at hle
    exact sub_nonneg.mpr hle
  have hstep2 := le_of_hasDerivAt_nonneg zero_le_one (fun t _ ↦ hΦline t) hΦline'
  rw [show Φline 0 = Ψ (f + ghat) + Ψ (f - ghat) by simp [Φline],
    show Φline 1 = Ψ (f + g) + Ψ (f - g) by
      dsimp [Φline]; rw [one_smul, show ghat + v = g by ext x; simp [v]]] at hstep2
  exact hstep1.trans hstep2

private lemma operatesOnReal_of_contDiff {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (htrunc : ∀ α : ℝ, 0 < α → OperatesOnReal Ψ (truncContraction α))
    {C : ℝ → ℝ} (hC : IsNormalContraction C) : OperatesOnReal Ψ C := by
  intro f g; set σ : Equiv.Perm (Fin n) := Tuple.sort g
  let P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    { toFun := fun u i ↦ u (σ.symm i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_pi fun i ↦ continuous_apply (σ.symm i) }
  let Ψσ : (Fin n → ℝ) → ℝ := fun u ↦ Ψ (P u)
  have hΨσ : ContDiff ℝ ∞ Ψσ := hΨ.comp P.contDiff
  have hmain := operatesOnReal_of_contDiff_of_monotone hΨσ
    (fun α hα u v ↦ htrunc α hα (P u) (P v)) hC (f ∘ σ) (g ∘ σ) (Tuple.monotone_sort g)
  have hf1 : P (f ∘ σ + C ∘ (g ∘ σ)) = f + C ∘ g := by ext i; simp [P]
  have hf2 : P (f ∘ σ - C ∘ (g ∘ σ)) = f - C ∘ g := by ext i; simp [P]
  have hf3 : P (f ∘ σ + g ∘ σ) = f + g := by ext i; simp [P]
  have hf4 : P (f ∘ σ - g ∘ σ) = f - g := by ext i; simp [P]
  simpa only [Ψσ, hf1, hf2, hf3, hf4] using hmain

end CumSumAndSupermodularity

/-! ### Finite-dimensional nonlinear Beurling–Deny theorem and equivalences -/

section FiniteBeurlingDeny

private lemma operatesOnReal_of_continuous_finite {K : Type*} [Finite K] {Ψ : (K → ℝ) → ℝ}
    (hcont : Continuous Ψ) (htrunc : ∀ α : ℝ, 0 < α → OperatesOnReal Ψ (truncContraction α))
    {C : ℝ → ℝ} (hC : IsNormalContraction C) : OperatesOnReal Ψ C := by
  let _ : Fintype K := Fintype.ofFinite K
  let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let Ψfin : (Fin (Fintype.card K) → ℝ) → ℝ := fun u ↦ Ψ (u ∘ e)
  have hcont_fin : Continuous Ψfin := hcont.comp (continuous_pi fun k ↦ continuous_apply (e k))
  have htrunc_fin : ∀ α : ℝ, 0 < α → OperatesOnReal Ψfin (truncContraction α) :=
    fun α hα u v ↦ htrunc α hα (u ∘ e) (v ∘ e)
  have hfin : OperatesOnReal Ψfin C := fun u v ↦
    le_of_tendsto_of_tendsto
      ((tendsto_mollify hcont_fin (u + C ∘ v)).add (tendsto_mollify hcont_fin (u - C ∘ v)))
      ((tendsto_mollify hcont_fin (u + v)).add (tendsto_mollify hcont_fin (u - v)))
      (Eventually.of_forall fun k ↦ operatesOnReal_of_contDiff (contDiff_mollify hcont_fin k)
        (fun α hα ↦ operatesOnReal_mollify_truncContraction hcont_fin htrunc_fin k hα) hC u v)
  intro f g
  have h1 : (f ∘ e.symm + C ∘ (g ∘ e.symm)) ∘ e = f + C ∘ g := by ext k; simp
  have h2 : (f ∘ e.symm - C ∘ (g ∘ e.symm)) ∘ e = f - C ∘ g := by ext k; simp
  have h3 : (f ∘ e.symm + g ∘ e.symm) ∘ e = f + g := by ext k; simp
  have h4 : (f ∘ e.symm - g ∘ e.symm) ∘ e = f - g := by ext k; simp
  simpa only [Ψfin, h1, h2, h3, h4] using hfin (f ∘ e.symm) (g ∘ e.symm)

/-- **Finite-dimensional nonlinear Beurling–Deny theorem (real-valued form)**: if
$\Psi : (K \to \mathbb{R}) \to \mathbb{R}$ is convex on a finite index type $K$, and every positive
upper truncation $t \mapsto \min(t, \alpha)$ ($\alpha > 0$) operates on $\Psi$, then every normal
contraction $C : \mathbb{R} \to \mathbb{R}$ operates on $\Psi$. -/
theorem operatesOnReal_all_of_operatesOnReal_truncContraction
    {K : Type*} [Finite K] {Ψ : (K → ℝ) → ℝ}
    (hconv : ConvexOn ℝ Set.univ Ψ)
    (htrunc : ∀ α : ℝ, 0 < α → OperatesOnReal Ψ (truncContraction α))
    {C : ℝ → ℝ} (hC : IsNormalContraction C) : OperatesOnReal Ψ C := by
  let _ : Fintype K := Fintype.ofFinite K
  exact operatesOnReal_of_continuous_finite hconv.locallyLipschitz.continuous htrunc hC

/-- **Finite-dimensional nonlinear Beurling–Deny theorem (extended-real form)**: if
$\Phi : (K \to \mathbb{R}) \to [0, \infty]$ is convex and finite-valued on a finite index type $K$,
and every positive upper truncation $t \mapsto \min(t, \alpha)$ ($\alpha > 0$) operates on $\Phi$,
then every normal contraction $C : \mathbb{R} \to \mathbb{R}$ operates on $\Phi$. -/
theorem operatesOn_all_of_operatesOn_truncContraction_of_finite
    {K : Type*} [Finite K] {Φ : (K → ℝ) → ℝ≥0∞}
    (hconv : ∀ u v : K → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      Φ (a • u + b • v) ≤ ENNReal.ofReal a * Φ u + ENNReal.ofReal b * Φ v)
    (hfin : ∀ f, Φ f < ⊤)
    (htrunc : ∀ α : ℝ, 0 < α → OperatesOn Φ (truncContraction α))
    {C : ℝ → ℝ} (hC : IsNormalContraction C) : OperatesOn Φ C :=
  (operatesOn_toReal_iff hfin C).mpr
    (operatesOnReal_all_of_operatesOnReal_truncContraction (convexOn_toReal_of_le hconv hfin)
      (fun α hα ↦ (operatesOn_toReal_iff hfin (truncContraction α)).mp (htrunc α hα)) hC)

/-- Equivalence between operating of all positive upper truncations `truncContraction α`
($\alpha > 0$) and operating of all shifted-modulus contractions `absShiftContraction β`
($\beta \in \mathbb{R}$) for convex real functionals on finite coordinate spaces. -/
theorem operatesOnReal_truncContraction_iff_absShiftContraction
    {K : Type*} [Finite K] {Ψ : (K → ℝ) → ℝ} (hconv : ConvexOn ℝ Set.univ Ψ) :
    (∀ α : ℝ, 0 < α → OperatesOnReal Ψ (truncContraction α)) ↔
      (∀ β : ℝ, OperatesOnReal Ψ (absShiftContraction β)) :=
  ⟨fun htrunc β ↦ operatesOnReal_all_of_operatesOnReal_truncContraction hconv htrunc
      (isNormalContraction_absShiftContraction β),
    fun habs _ hα ↦ operatesOnReal_truncContraction_of_absShiftContraction hconv habs hα.le⟩

/-- Equivalence between operating of all positive upper truncations `truncContraction α`
($\alpha > 0$) and operating of all shifted-modulus contractions `absShiftContraction β`
($\beta \in \mathbb{R}$) for finite-valued convex extended-real functionals on finite coordinate
spaces. -/
theorem operatesOn_truncContraction_iff_absShiftContraction
    {K : Type*} [Finite K] {Φ : (K → ℝ) → ℝ≥0∞}
    (hconv : ∀ u v : K → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      Φ (a • u + b • v) ≤ ENNReal.ofReal a * Φ u + ENNReal.ofReal b * Φ v)
    (hfin : ∀ f, Φ f < ⊤) :
    (∀ α : ℝ, 0 < α → OperatesOn Φ (truncContraction α)) ↔
      (∀ β : ℝ, OperatesOn Φ (absShiftContraction β)) := by
  have hiff := operatesOnReal_truncContraction_iff_absShiftContraction
    (convexOn_toReal_of_le hconv hfin)
  simp only [← operatesOn_toReal_iff hfin] at hiff
  exact hiff

private def extFinset {X : Type*} [DecidableEq X] (S : Finset X) : (S → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v x := if hx : x ∈ S then v ⟨x, hx⟩ else 0
  map_add' _ _ := by ext x; by_cases hx : x ∈ S <;> simp [hx]
  map_smul' _ _ := by ext x; by_cases hx : x ∈ S <;> simp [hx]

private lemma comp_extFinset {X : Type*} [DecidableEq X] (S : Finset X) {φ : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (v : S → ℝ) : φ ∘ extFinset S v = extFinset S (φ ∘ v) := by
  ext x; by_cases hx : x ∈ S <;> simp [extFinset, hx, hφ0]

/-- Product-continuous extension of the finite-dimensional nonlinear Beurling–Deny theorem to
arbitrary index types $X$: if $\Psi : (X \to \mathbb{R}) \to \mathbb{R}$ is continuous in the
product topology and every positive upper truncation operates on $\Psi$, then every normal
contraction operates on $\Psi$. -/
theorem operatesOnReal_all_of_continuous_of_operatesOnReal_truncContraction
    {X : Type*} {Ψ : (X → ℝ) → ℝ} (hcont : Continuous Ψ)
    (htrunc : ∀ α : ℝ, 0 < α → OperatesOnReal Ψ (truncContraction α))
    {C : ℝ → ℝ} (hC : IsNormalContraction C) : OperatesOnReal Ψ C := by
  classical
  intro f g
  have hfin_step : ∀ S : Finset X,
      Ψ (f + extFinset S (C ∘ fun i : S ↦ g i.val)) +
        Ψ (f - extFinset S (C ∘ fun i : S ↦ g i.val)) ≤
        Ψ (f + extFinset S (fun i : S ↦ g i.val)) +
          Ψ (f - extFinset S (fun i : S ↦ g i.val)) := by
    intro S; let ΨS : (S → ℝ) → ℝ := fun v ↦ Ψ (f + extFinset S v)
    have hcontS : Continuous ΨS := by
      refine hcont.comp (continuous_const.add (continuous_pi fun x ↦ ?_))
      by_cases hx : x ∈ S
      · simpa [extFinset, hx] using continuous_apply (⟨x, hx⟩ : S)
      · simpa [extFinset, hx] using continuous_const
    have htruncS : ∀ α : ℝ, 0 < α → OperatesOnReal ΨS (truncContraction α) := fun α hα u v ↦ by
      simp only [ΨS, map_add, map_sub,
        ← comp_extFinset S (isNormalContraction_truncContraction hα.le).map_zero v, ← add_assoc,
        ← add_sub_assoc]
      exact htrunc α hα (f + extFinset S u) (extFinset S v)
    simpa only [ΨS, zero_add, zero_sub, map_neg, ← sub_eq_add_neg] using
      operatesOnReal_of_continuous_finite hcontS htruncS hC 0 (fun i : S ↦ g i.val)
  have ht_ext : ∀ u : X → ℝ,
      Tendsto (fun S : Finset X ↦ extFinset S (fun i : S ↦ u i.val)) atTop (𝓝 u) := fun u ↦ by
    rw [tendsto_pi_nhds]; intro x; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({x} : Finset X)] with S hS
    simp [extFinset, hS (Finset.mem_singleton_self x)]
  have ht_lhs : Tendsto (fun S : Finset X ↦
      Ψ (f + extFinset S (C ∘ fun i : S ↦ g i.val)) +
        Ψ (f - extFinset S (C ∘ fun i : S ↦ g i.val)))
      atTop (𝓝 (Ψ (f + C ∘ g) + Ψ (f - C ∘ g))) :=
    ((hcont.tendsto _).comp (tendsto_const_nhds.add (ht_ext (C ∘ g)))).add
      ((hcont.tendsto _).comp (tendsto_const_nhds.sub (ht_ext (C ∘ g))))
  have ht_rhs : Tendsto (fun S : Finset X ↦
      Ψ (f + extFinset S (fun i : S ↦ g i.val)) + Ψ (f - extFinset S (fun i : S ↦ g i.val)))
      atTop (𝓝 (Ψ (f + g) + Ψ (f - g))) :=
    ((hcont.tendsto _).comp (tendsto_const_nhds.add (ht_ext g))).add
      ((hcont.tendsto _).comp (tendsto_const_nhds.sub (ht_ext g)))
  exact le_of_tendsto_of_tendsto' ht_lhs ht_rhs hfin_step

end FiniteBeurlingDeny

/-! ### Concrete witnesses and sharpness counterexamples -/

section Witnesses

/-- Two-point discrete Dirichlet energy $\Psi_2(u) = (u_0 - u_1)^2$ on `Fin 2 → ℝ`. -/
def twoPointDirichletReal (u : Fin 2 → ℝ) : ℝ := (u 0 - u 1) ^ 2

/-- Definitional unfolding of `twoPointDirichletReal`. -/
lemma twoPointDirichletReal_def : twoPointDirichletReal = fun u ↦ (u 0 - u 1) ^ 2 := by rfl

/-- Extended-real two-point discrete Dirichlet energy on `Fin 2 → ℝ`. -/
def twoPointDirichlet (u : Fin 2 → ℝ) : ℝ≥0∞ := ENNReal.ofReal (twoPointDirichletReal u)

/-- Definitional unfolding of `twoPointDirichlet`. -/
lemma twoPointDirichlet_def :
    twoPointDirichlet = fun u ↦ ENNReal.ofReal (twoPointDirichletReal u) := by rfl

/-- Evaluation formula for `twoPointDirichletReal`. -/
@[simp, grind =]
lemma twoPointDirichletReal_apply (u : Fin 2 → ℝ) :
    twoPointDirichletReal u = (u 0 - u 1) ^ 2 := by rfl

/-- Evaluation formula for `twoPointDirichlet`. -/
@[simp, grind =]
lemma twoPointDirichlet_apply (u : Fin 2 → ℝ) :
    twoPointDirichlet u = ENNReal.ofReal ((u 0 - u 1) ^ 2) := by rfl

/-- `twoPointDirichletReal` is convex on `Fin 2 → ℝ`. -/
theorem convexOn_twoPointDirichletReal : ConvexOn ℝ Set.univ twoPointDirichletReal := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [twoPointDirichletReal_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (a * u 0 + b * v 0) - (a * u 1 + b * v 1) =
    a * (u 0 - u 1) + b * (v 0 - v 1) by ring]
  have hsq : 0 ≤ a * b * ((u 0 - u 1) - (v 0 - v 1)) ^ 2 := by positivity
  nlinarith

/-- Every normal contraction operates on `twoPointDirichletReal`. -/
theorem operatesOnReal_twoPointDirichletReal_of_isNormalContraction
    {C : ℝ → ℝ} (hC : IsNormalContraction C) : OperatesOnReal twoPointDirichletReal C := by
  refine operatesOnReal_all_of_operatesOnReal_truncContraction convexOn_twoPointDirichletReal
    (fun α hα f g ↦ ?_) hC
  have hlip := (isNormalContraction_truncContraction hα.le).abs_sub_le (g 0) (g 1)
  have hsq : (truncContraction α (g 0) - truncContraction α (g 1)) ^ 2 ≤ (g 0 - g 1) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlip 2
  simp only [twoPointDirichletReal_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  linarith

/-- Every normal contraction operates on `twoPointDirichlet`. -/
theorem operatesOn_twoPointDirichlet_of_isNormalContraction
    {C : ℝ → ℝ} (hC : IsNormalContraction C) : OperatesOn twoPointDirichlet C :=
  (operatesOn_ofReal_iff (fun _ ↦ sq_nonneg _) C).mpr
    (operatesOnReal_twoPointDirichletReal_of_isNormalContraction hC)

/-- Sharpness witness: the coupled quadratic functional $u \mapsto (u_0 + u_1)^2$ on
`Fin 2 → ℝ` is convex and continuous, yet violates the M-matrix off-diagonal condition. -/
def twoPointSumSqReal (u : Fin 2 → ℝ) : ℝ := (u 0 + u 1) ^ 2

/-- Definitional unfolding of `twoPointSumSqReal`. -/
lemma twoPointSumSqReal_def : twoPointSumSqReal = fun u ↦ (u 0 + u 1) ^ 2 := by rfl

/-- Evaluation formula for `twoPointSumSqReal`. -/
@[simp, grind =]
lemma twoPointSumSqReal_apply (u : Fin 2 → ℝ) :
    twoPointSumSqReal u = (u 0 + u 1) ^ 2 := by rfl

/-- `twoPointSumSqReal` is convex on `Fin 2 → ℝ`. -/
theorem convexOn_twoPointSumSqReal : ConvexOn ℝ Set.univ twoPointSumSqReal := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [twoPointSumSqReal_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (a * u 0 + b * v 0) + (a * u 1 + b * v 1) =
    a * (u 0 + u 1) + b * (v 0 + v 1) by ring]
  have hsq : 0 ≤ a * b * ((u 0 + u 1) - (v 0 + v 1)) ^ 2 := by positivity
  nlinarith

/-- Negative sharpness witness: `truncContraction 1` does not operate on `twoPointSumSqReal`. -/
theorem not_operatesOnReal_twoPointSumSqReal_truncContraction :
    ¬ OperatesOnReal twoPointSumSqReal (truncContraction 1) := by
  intro h; have hfg := h ![0, 0] ![2, -2]
  simp only [twoPointSumSqReal_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply,
    truncContraction_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hfg
  norm_num at hfg

/-- Negative sharpness witness: `abs` does not operate on `twoPointSumSqReal`. -/
theorem not_operatesOnReal_twoPointSumSqReal_abs :
    ¬ OperatesOnReal twoPointSumSqReal abs := by
  intro h; have hfg := h ![0, 0] ![1, -1]
  simp only [twoPointSumSqReal_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hfg
  norm_num at hfg

end Witnesses

end Convex
