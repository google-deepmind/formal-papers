module

public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Instances.Irrational
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.Order.Interval.Finite
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Order.Interval.Jumps
import TauCeti.Topology.Order.Interval.LocallyCompact

/-!
# Piecewise Smoothness, One-Sided Jump FTC, and Moving-Breakpoint Leibniz Rules

This module develops discontinuous piecewise-$C^n$ (`IsPiecewiseContDiffOn`) and piecewise-monotone
(`IsPiecewiseMonotoneOn`) regularity on closed real intervals $[a, b]$, one-sided fundamental
theorems of calculus across jump discontinuities, and moving-breakpoint piecewise Leibniz
differentiation rules for interval integrals.

Unlike `TauCeti.IsPiecewiseC1On` (which requires global continuity on `uIcc a b`),
`IsPiecewiseContDiffOn` allows jump discontinuities at finitely many breakpoints while requiring a
$C^n$ extension to each closed cell `[c, d]` whose interior avoids the breakpoint set `S`.

## Main declarations

- `IsPiecewiseContDiffOn`, `isPiecewiseContDiffOn_iff`, `IsPiecewiseMonotoneOn`,
  `isPiecewiseMonotoneOn_iff`, `ContDiffOn.isPiecewiseContDiffOn`, `ContDiff.isPiecewiseContDiffOn`,
  `IsPiecewiseContDiffOn.of_isPiecewiseC1On`, `isPiecewiseContDiffOn_const`,
  `IsPiecewiseContDiffOn.{mono, of_le, congr_Ioo, add, sub, neg, smul, mul, ite_lt,
  comp_sub_const, comp_add_const, integrableOn_Icc, intervalIntegrable, intervalIntegrable_deriv,
  continuousOn_primitive, tendsto_nhdsGT, tendsto_nhdsLT, exists_finset_contDiffAt}`.
- `MonotoneOn.isPiecewiseMonotoneOn`, `AntitoneOn.isPiecewiseMonotoneOn`,
  `isPiecewiseMonotoneOn_const`, `IsPiecewiseMonotoneOn.{mono, congr_Ioo, ite_lt}`.
- `intervalIntegral.{integral_eq_sum_of_partition, sum_sub_eq_boundary_add_sum_jump,
  integral_deriv_eq_sub_of_contDiffOn_eqOn_Ioo,
  integral_deriv_eq_sub_limUnder_of_contDiffOn_eqOn_Ioo,
  integral_deriv_eq_sum_of_contDiffOn_eqOn_Ioo}`.
- `intervalIntegral.{eventually_strictMono_of_strictMono_continuousAt,
  hasDerivAt_integral_curvilinear_of_eqOn_Ioo,
  hasDerivAt_integral_piecewise_of_curvilinear,
  hasDerivAt_integral_piecewise_of_strictMono_tendsto}`.
- `isPiecewiseContDiffOn_step_witness`, `not_isPiecewiseC1On_step_witness`,
  `not_isPiecewiseContDiffOn_dirichlet_witness`,
  `intervalIntegral.hasDerivAt_integral_moving_jump_witness`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

section PiecewiseDefinitions

/-- Discontinuous piecewise-$C^n$ regularity on `[a, b]`: there exists a finite breakpoint set `S`
such that on every closed subinterval `[c, d] ⊆ [a, b]` with `c < d` whose open interior `(c, d)`
avoids `S`, the function `f` agrees on `(c, d)` with some function `g` that is `C^n` on `[c, d]`.
In particular, `f` may have jump discontinuities at `S` and at `a`, `b`. -/
def IsPiecewiseContDiffOn (n : WithTop ℕ∞) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ S : Finset ℝ,
    ∀ ⦃c d : ℝ⦄, a ≤ c → c < d → d ≤ b → Disjoint (↑S : Set ℝ) (Ioo c d) →
      ∃ g : ℝ → ℝ, ContDiffOn ℝ n g (Icc c d) ∧ EqOn f g (Ioo c d)

/-- `IsPiecewiseContDiffOn` unfolded to its defining breakpoint clause. -/
theorem isPiecewiseContDiffOn_iff (n : WithTop ℕ∞) (f : ℝ → ℝ) (a b : ℝ) :
    IsPiecewiseContDiffOn n f a b ↔
      ∃ S : Finset ℝ,
        ∀ ⦃c d : ℝ⦄, a ≤ c → c < d → d ≤ b → Disjoint (↑S : Set ℝ) (Ioo c d) →
          ∃ g : ℝ → ℝ, ContDiffOn ℝ n g (Icc c d) ∧ EqOn f g (Ioo c d) :=
  Iff.rfl

/-- Discontinuous piecewise monotonicity on `[a, b]`: there exists a finite breakpoint set `S`
such that on every open subinterval `(c, d) ⊆ [a, b]` avoiding `S`, `f` is either monotone or
antitone on `(c, d)`. -/
def IsPiecewiseMonotoneOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ S : Finset ℝ,
    ∀ ⦃c d : ℝ⦄, a ≤ c → c < d → d ≤ b → Disjoint (↑S : Set ℝ) (Ioo c d) →
      MonotoneOn f (Ioo c d) ∨ AntitoneOn f (Ioo c d)

/-- `IsPiecewiseMonotoneOn` unfolded to its defining breakpoint clause. -/
theorem isPiecewiseMonotoneOn_iff (f : ℝ → ℝ) (a b : ℝ) :
    IsPiecewiseMonotoneOn f a b ↔
      ∃ S : Finset ℝ,
        ∀ ⦃c d : ℝ⦄, a ≤ c → c < d → d ≤ b → Disjoint (↑S : Set ℝ) (Ioo c d) →
          MonotoneOn f (Ioo c d) ∨ AntitoneOn f (Ioo c d) :=
  Iff.rfl

end PiecewiseDefinitions

section PiecewiseContDiffAPI

/-- A function that is `C^n` on `[a, b]` is piecewise `C^n` on `[a, b]`. -/
theorem ContDiffOn.isPiecewiseContDiffOn {n : WithTop ℕ∞} {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ n f (Icc a b)) : IsPiecewiseContDiffOn n f a b :=
  ⟨∅, fun _ _ hac _ hdb _ ↦ ⟨f, hf.mono (Icc_subset_Icc hac hdb), eqOn_refl _ _⟩⟩

/-- A `ContDiff` function on `ℝ` is piecewise `C^n` on every interval `[a, b]`. -/
theorem ContDiff.isPiecewiseContDiffOn {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (a b : ℝ) : IsPiecewiseContDiffOn n f a b :=
  hf.contDiffOn.isPiecewiseContDiffOn

/-- Any globally continuous piecewise-$C^1$ function in `TauCeti.IsPiecewiseC1On` satisfies
`IsPiecewiseContDiffOn 1` on `[a, b]` (`a ≤ b`). -/
theorem IsPiecewiseContDiffOn.of_isPiecewiseC1On {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : TauCeti.IsPiecewiseC1On f a b) : IsPiecewiseContDiffOn 1 f a b := by
  obtain ⟨S, _, hC1⟩ := hf.exists_breakpoints
  exact ⟨S, fun c d hac _ hdb hdisj ↦
    ⟨f, (hC1 c d (uIcc_of_le hab ▸ Icc_subset_Icc hac hdb) hdisj).of_le le_rfl, eqOn_refl _ _⟩⟩

/-- Constant functions are piecewise `C^n` on every interval `[a, b]`. -/
theorem isPiecewiseContDiffOn_const (n : WithTop ℕ∞) (c a b : ℝ) :
    IsPiecewiseContDiffOn n (fun _ : ℝ ↦ c) a b :=
  contDiffOn_const.isPiecewiseContDiffOn

/-- Restricting `IsPiecewiseContDiffOn` to a subinterval `[a', b'] ⊆ [a, b]`. -/
theorem IsPiecewiseContDiffOn.mono {n : WithTop ℕ∞} {f : ℝ → ℝ} {a b a' b' : ℝ}
    (hf : IsPiecewiseContDiffOn n f a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsPiecewiseContDiffOn n f a' b' :=
  let ⟨S, hS⟩ := hf
  ⟨S, fun _ _ hc hcd hd hdisj ↦ hS (ha.trans hc) hcd (hd.trans hb) hdisj⟩

/-- Lowering the differentiability order preserves `IsPiecewiseContDiffOn`. -/
theorem IsPiecewiseContDiffOn.of_le {m n : WithTop ℕ∞} {f : ℝ → ℝ} {a b : ℝ} (hmn : m ≤ n)
    (hf : IsPiecewiseContDiffOn n f a b) : IsPiecewiseContDiffOn m f a b :=
  let ⟨S, hS⟩ := hf
  ⟨S, fun _ _ hac hcd hdb hdisj ↦
    let ⟨g, hg, hfg⟩ := hS hac hcd hdb hdisj
    ⟨g, hg.of_le hmn, hfg⟩⟩

/-- Agreement on `(a, b)` preserves `IsPiecewiseContDiffOn` on `[a, b]`. -/
theorem IsPiecewiseContDiffOn.congr_Ioo {n : WithTop ℕ∞} {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : IsPiecewiseContDiffOn n f₁ a b) (heq : EqOn f₁ f₂ (Ioo a b)) :
    IsPiecewiseContDiffOn n f₂ a b :=
  let ⟨S, hS⟩ := hf₁
  ⟨S, fun _ _ hac hcd hdb hdisj ↦
    let ⟨g, hg, hfg⟩ := hS hac hcd hdb hdisj
    ⟨g, hg, fun _ hx ↦ (heq ⟨hac.trans_lt hx.1, hx.2.trans_le hdb⟩).symm.trans (hfg hx)⟩⟩

private lemma IsPiecewiseContDiffOn.binop {n : WithTop ℕ∞} {op : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    {a b : ℝ} (hop : ∀ ⦃c d : ℝ⦄ ⦃g₁ g₂ : ℝ → ℝ⦄, ContDiffOn ℝ n g₁ (Icc c d) →
      ContDiffOn ℝ n g₂ (Icc c d) → ContDiffOn ℝ n (fun x ↦ op (g₁ x) (g₂ x)) (Icc c d))
    (hf₁ : IsPiecewiseContDiffOn n f₁ a b) (hf₂ : IsPiecewiseContDiffOn n f₂ a b) :
    IsPiecewiseContDiffOn n (fun x ↦ op (f₁ x) (f₂ x)) a b := by
  classical
  obtain ⟨S₁, hS₁⟩ := hf₁; obtain ⟨S₂, hS₂⟩ := hf₂
  refine ⟨S₁ ∪ S₂, fun c d hac hcd hdb hdisj ↦ ?_⟩
  rw [Finset.coe_union, disjoint_union_left] at hdisj
  obtain ⟨g₁, hg₁, hfg₁⟩ := hS₁ hac hcd hdb hdisj.1
  obtain ⟨g₂, hg₂, hfg₂⟩ := hS₂ hac hcd hdb hdisj.2
  exact ⟨fun x ↦ op (g₁ x) (g₂ x), hop hg₁ hg₂, fun _ hx ↦ by dsimp; rw [hfg₁ hx, hfg₂ hx]⟩

/-- Sum of piecewise-$C^n$ functions is piecewise-$C^n$. -/
theorem IsPiecewiseContDiffOn.add {n : WithTop ℕ∞} {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : IsPiecewiseContDiffOn n f₁ a b) (hf₂ : IsPiecewiseContDiffOn n f₂ a b) :
    IsPiecewiseContDiffOn n (fun x ↦ f₁ x + f₂ x) a b :=
  hf₁.binop (fun _ _ _ _ h₁ h₂ ↦ h₁.add h₂) hf₂

/-- Negation of a piecewise-$C^n$ function is piecewise-$C^n$. -/
theorem IsPiecewiseContDiffOn.neg {n : WithTop ℕ∞} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewiseContDiffOn n f a b) : IsPiecewiseContDiffOn n (fun x ↦ -f x) a b :=
  let ⟨S, hS⟩ := hf
  ⟨S, fun _ _ hac hcd hdb hdisj ↦
    let ⟨g, hg, hfg⟩ := hS hac hcd hdb hdisj
    ⟨fun x ↦ -g x, hg.neg, fun _ hx ↦ by dsimp; rw [hfg hx]⟩⟩

/-- Difference of piecewise-$C^n$ functions is piecewise-$C^n$. -/
theorem IsPiecewiseContDiffOn.sub {n : WithTop ℕ∞} {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : IsPiecewiseContDiffOn n f₁ a b) (hf₂ : IsPiecewiseContDiffOn n f₂ a b) :
    IsPiecewiseContDiffOn n (fun x ↦ f₁ x - f₂ x) a b :=
  hf₁.binop (fun _ _ _ _ h₁ h₂ ↦ h₁.sub h₂) hf₂

/-- Scalar multiple of a piecewise-$C^n$ function is piecewise-$C^n$. -/
theorem IsPiecewiseContDiffOn.smul {n : WithTop ℕ∞} (r : ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewiseContDiffOn n f a b) : IsPiecewiseContDiffOn n (fun x ↦ r * f x) a b :=
  (isPiecewiseContDiffOn_const n r a b).binop (fun _ _ _ _ h₁ h₂ ↦ h₁.mul h₂) hf

/-- Product of piecewise-$C^n$ functions is piecewise-$C^n$. -/
theorem IsPiecewiseContDiffOn.mul {n : WithTop ℕ∞} {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : IsPiecewiseContDiffOn n f₁ a b) (hf₂ : IsPiecewiseContDiffOn n f₂ a b) :
    IsPiecewiseContDiffOn n (fun x ↦ f₁ x * f₂ x) a b :=
  hf₁.binop (fun _ _ _ _ h₁ h₂ ↦ h₁.mul h₂) hf₂

private lemma disjoint_insert_Ioo_sides {t c d : ℝ} {U : Set ℝ}
    (hdisj : Disjoint (insert t U) (Ioo c d)) :
    (d ≤ t ∨ t ≤ c) ∧ Disjoint U (Ioo c d) := by
  rw [disjoint_insert_left] at hdisj
  exact ⟨by by_contra h; push Not at h; exact hdisj.1 ⟨h.2, h.1⟩, hdisj.2⟩

/-- Gluing two piecewise-$C^n$ functions across a threshold `t` via `if x < t then f₁ x else f₂ x`.
Notice no continuity at `t` is required. -/
theorem IsPiecewiseContDiffOn.ite_lt {n : WithTop ℕ∞} (t : ℝ) {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : IsPiecewiseContDiffOn n f₁ a (min b t))
    (hf₂ : IsPiecewiseContDiffOn n f₂ (max a t) b) :
    IsPiecewiseContDiffOn n (fun x ↦ if x < t then f₁ x else f₂ x) a b := by
  classical
  obtain ⟨S₁, hS₁⟩ := hf₁; obtain ⟨S₂, hS₂⟩ := hf₂
  refine ⟨insert t (S₁ ∪ S₂), fun c d hac hcd hdb hdisj ↦ ?_⟩
  rw [Finset.coe_insert, Finset.coe_union] at hdisj
  obtain ⟨hside, hU⟩ := disjoint_insert_Ioo_sides hdisj
  rw [disjoint_union_left] at hU
  rcases hside with hdt | htc
  · obtain ⟨g, hg, hfg⟩ := hS₁ hac hcd (le_min hdb hdt) hU.1
    exact ⟨g, hg, fun _ hx ↦ by dsimp only; rw [ite_eq_left (hx.2.trans_le hdt)]; exact hfg hx⟩
  · obtain ⟨g, hg, hfg⟩ := hS₂ (max_le hac htc) hcd hdb hU.2
    exact ⟨g, hg, fun _ hx ↦ by
      dsimp only; rw [ite_eq_right (not_lt.mpr (htc.trans hx.1.le))]; exact hfg hx⟩

/-- Translation `x ↦ f (x - s)` preserves `IsPiecewiseContDiffOn`, shifting endpoints by `+ s`. -/
theorem IsPiecewiseContDiffOn.comp_sub_const {n : WithTop ℕ∞} {f : ℝ → ℝ} {a b s : ℝ}
    (hf : IsPiecewiseContDiffOn n f a b) :
    IsPiecewiseContDiffOn n (fun x ↦ f (x - s)) (a + s) (b + s) := by
  obtain ⟨S, hS⟩ := hf
  refine ⟨S.image (· + s), fun c d hac hcd hdb hdisj ↦ ?_⟩
  have hdisj' : Disjoint (↑S : Set ℝ) (Ioo (c - s) (d - s)) :=
    Set.disjoint_left.mpr fun y hyS hy ↦ Set.disjoint_left.mp hdisj
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hyS)) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨g, hg, hfg⟩ := hS (by linarith) (by linarith) (by linarith) hdisj'
  exact ⟨fun x ↦ g (x - s), hg.comp (contDiff_id.sub contDiff_const).contDiffOn
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun _ hx ↦ hfg ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- Translation `x ↦ f (x + s)` preserves `IsPiecewiseContDiffOn`, shifting endpoints by `- s`. -/
theorem IsPiecewiseContDiffOn.comp_add_const {n : WithTop ℕ∞} {f : ℝ → ℝ} {a b s : ℝ}
    (hf : IsPiecewiseContDiffOn n f a b) :
    IsPiecewiseContDiffOn n (fun x ↦ f (x + s)) (a - s) (b - s) := by
  simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using hf.comp_sub_const (s := -s)

private lemma exists_Ioo_left_disjoint (S : Finset ℝ) {a x₀ : ℝ} (hax : a < x₀) :
    ∃ c, a ≤ c ∧ c < x₀ ∧ Disjoint (↑S : Set ℝ) (Ioo c x₀) := by
  classical
  let L := S.filter (fun y ↦ a < y ∧ y < x₀)
  rcases L.eq_empty_or_nonempty with hemp | hne
  · exact ⟨a, le_rfl, hax, Set.disjoint_left.mpr fun y hyS hy ↦ by
      have : y ∈ L := Finset.mem_filter.mpr ⟨hyS, hy⟩; simp [hemp] at this⟩
  · have hm := Finset.mem_filter.mp (L.max'_mem hne)
    exact ⟨L.max' hne, hm.2.1.le, hm.2.2, Set.disjoint_left.mpr fun y hyS hy ↦
      absurd (L.le_max' y (Finset.mem_filter.mpr ⟨hyS, hm.2.1.trans hy.1, hy.2⟩))
        (not_le.mpr hy.1)⟩

private lemma exists_Ioo_right_disjoint (S : Finset ℝ) {x₀ b : ℝ} (hxb : x₀ < b) :
    ∃ d, x₀ < d ∧ d ≤ b ∧ Disjoint (↑S : Set ℝ) (Ioo x₀ d) := by
  classical
  let R := S.filter (fun y ↦ x₀ < y ∧ y < b)
  rcases R.eq_empty_or_nonempty with hemp | hne
  · exact ⟨b, hxb, le_rfl, Set.disjoint_left.mpr fun y hyS hy ↦ by
      have : y ∈ R := Finset.mem_filter.mpr ⟨hyS, hy⟩; simp [hemp] at this⟩
  · have hm := Finset.mem_filter.mp (R.min'_mem hne)
    exact ⟨R.min' hne, hm.2.1, hm.2.2.le, Set.disjoint_left.mpr fun y hyS hy ↦
      absurd (R.min'_le y (Finset.mem_filter.mpr ⟨hyS, hy.1, hy.2.trans hm.2.2⟩))
        (not_le.mpr hy.2)⟩

private lemma tendsto_nhdsGT_of_contDiffOn {n : WithTop ℕ∞} {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ n g (Icc a b)) (hfg : EqOn f g (Ioo a b)) :
    Tendsto f (𝓝[>] a) (𝓝 (g a)) :=
  (((hg.continuousOn a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)).mono
    Ioi_subset_Ici_self).tendsto.congr'
    (by filter_upwards [Ioo_mem_nhdsGT hab] with _ hy; exact (hfg hy).symm)

private lemma tendsto_nhdsLT_of_contDiffOn {n : WithTop ℕ∞} {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ n g (Icc a b)) (hfg : EqOn f g (Ioo a b)) :
    Tendsto f (𝓝[<] b) (𝓝 (g b)) :=
  (((hg.continuousOn b ⟨hab.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)).mono
    Iio_subset_Iic_self).tendsto.congr'
    (by filter_upwards [Ioo_mem_nhdsLT hab] with _ hy; exact (hfg hy).symm)

/-- Right-hand limit existence: if `f` is piecewise `C^n` on `[a, b]` and `x₀ ∈ [a, b)`, then
`f` has a finite right-hand limit along `𝓝[>] x₀`. -/
theorem IsPiecewiseContDiffOn.tendsto_nhdsGT {n : WithTop ℕ∞} {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hf : IsPiecewiseContDiffOn n f a b) (hx₀ : x₀ ∈ Ico a b) :
    ∃ l : ℝ, Tendsto f (𝓝[>] x₀) (𝓝 l) :=
  let ⟨S, hS⟩ := hf
  let ⟨_, hxd, hdb, hdisj⟩ := exists_Ioo_right_disjoint S hx₀.2
  let ⟨g, hg, hfg⟩ := hS hx₀.1 hxd hdb hdisj
  ⟨g x₀, tendsto_nhdsGT_of_contDiffOn hxd hg hfg⟩

/-- Left-hand limit existence: if `f` is piecewise `C^n` on `[a, b]` and `x₀ ∈ (a, b]`, then
`f` has a finite left-hand limit along `𝓝[<] x₀`. -/
theorem IsPiecewiseContDiffOn.tendsto_nhdsLT {n : WithTop ℕ∞} {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hf : IsPiecewiseContDiffOn n f a b) (hx₀ : x₀ ∈ Ioc a b) :
    ∃ l : ℝ, Tendsto f (𝓝[<] x₀) (𝓝 l) :=
  let ⟨S, hS⟩ := hf
  let ⟨_, hac, hcx, hdisj⟩ := exists_Ioo_left_disjoint S hx₀.1
  let ⟨g, hg, hfg⟩ := hS hac hcx hx₀.2 hdisj
  ⟨g x₀, tendsto_nhdsLT_of_contDiffOn hcx hg hfg⟩

/-- A piecewise-`C^n` function on `[a, b]` is `C^n` at every interior point outside its finite
breakpoint set. -/
theorem IsPiecewiseContDiffOn.exists_finset_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewiseContDiffOn n f a b) :
    ∃ S : Finset ℝ, ∀ x ∈ Ioo a b \ (↑S : Set ℝ), ContDiffAt ℝ n f x := by
  obtain ⟨S, hS⟩ := hf
  refine ⟨S, fun x hx ↦ ?_⟩
  have hab : a ≤ b := (hx.1.1.trans hx.1.2).le
  obtain ⟨c, d, hxcd, hsub, hdisj⟩ :=
    TauCeti.exists_Icc_subset_uIcc_disjoint S.finite_toSet.isClosed
      (show x ∈ Ioo (min a b) (max a b) by rw [min_eq_left hab, max_eq_right hab]; exact hx.1) hx.2
  rw [uIcc_of_le hab] at hsub
  have hlt : c < d := hxcd.1.trans hxcd.2
  obtain ⟨g, hg, hfg⟩ := hS (hsub ⟨le_rfl, hlt.le⟩).1 hlt (hsub ⟨hlt.le, le_rfl⟩).2 hdisj
  have hg_at : ContDiffAt ℝ n g x :=
    (hg x (Ioo_subset_Icc_self hxcd)).contDiffAt (Icc_mem_nhds hxcd.1 hxcd.2)
  exact hg_at.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hxcd.1 hxcd.2) fun _ hy ↦ hfg hy)

private lemma intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_ii : IntervalIntegrable g volume a b) (heq : EqOn f g (Ioo a b)) :
    IntervalIntegrable f volume a b := by
  refine hg_ii.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
  have hne : ∀ᵐ x ∂volume, x ≠ b := by rw [ae_iff]; simp
  filter_upwards [hne] with _ hxb hx; exact (heq ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩).symm

/-- A piecewise-`C^n` function on `[a, b]` is Lebesgue integrable on `Icc a b`. -/
theorem IsPiecewiseContDiffOn.integrableOn_Icc {n : WithTop ℕ∞} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewiseContDiffOn n f a b) : IntegrableOn f (Icc a b) volume := by
  rcases le_or_gt b a with hba | hab
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · simp
    · simp [Icc_eq_empty_of_lt hlt]
  obtain ⟨S, hS⟩ := hf
  have hIoc : IntegrableOn f (Ioc a b) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := S) (s := Icc a b)
      (Q := fun c d ↦ IntervalIntegrable f volume c d) ?_
      (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) hab.le Subset.rfl
    intro c d hcd hsub hdisj
    rcases hcd.eq_or_lt with rfl | hlt
    · exact IntervalIntegrable.refl
    obtain ⟨g, hg, hfg⟩ := hS (hsub ⟨le_rfl, hlt.le⟩).1 hlt (hsub ⟨hlt.le, le_rfl⟩).2 hdisj
    exact intervalIntegrable_congr_Ioo hlt.le
      (hg.continuousOn.mono (uIcc_of_le hlt.le).subset).intervalIntegrable hfg
  rwa [integrableOn_Icc_iff_integrableOn_Ioc]

/-- A piecewise-`C^n` function on `[a, b]` is interval-integrable on `c..d` for any
`c, d ∈ [a, b]`. -/
theorem IsPiecewiseContDiffOn.intervalIntegrable {n : WithTop ℕ∞} {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IsPiecewiseContDiffOn n f a b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable f volume c d :=
  (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self).intervalIntegrable_of_mem_Icc hc hd

/-- The primitive `t ↦ ∫ x in x₀..t, f x` of a piecewise-`C^n` function on `[a, b]` (`x₀ ∈ [a, b]`)
is continuous on `[a, b]`. -/
theorem IsPiecewiseContDiffOn.continuousOn_primitive {n : WithTop ℕ∞} {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hf : IsPiecewiseContDiffOn n f a b) (hx₀ : x₀ ∈ Icc a b) :
    ContinuousOn (fun t ↦ ∫ x in x₀..t, f x) (Icc a b) := by
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval'
    (hf.intervalIntegrable (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)) (uIcc_of_le hab ▸ hx₀)

/-- The pointwise derivative `deriv f` of a piecewise-`C¹` function (`1 ≤ n`) on `[a, b]`
(`a ≤ b`) is interval-integrable on `a..b`. -/
theorem IsPiecewiseContDiffOn.intervalIntegrable_deriv {n : WithTop ℕ∞} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hn : 1 ≤ n) (hf : IsPiecewiseContDiffOn n f a b) :
    IntervalIntegrable (deriv f) volume a b := by
  obtain ⟨S, hS⟩ := hf
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := S) (s := Icc a b)
    (Q := fun c d ↦ IntervalIntegrable (deriv f) volume c d) ?_
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) hab Subset.rfl
  intro c d hcd hsub hdisj
  rcases hcd.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  obtain ⟨g, hg, hfg⟩ := hS (hsub ⟨le_rfl, hlt.le⟩).1 hlt (hsub ⟨hlt.le, le_rfl⟩).2 hdisj
  exact intervalIntegrable_congr_Ioo hlt.le
    ((hg.mono (uIcc_of_le hlt.le).subset).intervalIntegrable_deriv (by exact_mod_cast hn))
    fun _ hx ↦ (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦ hfg hy).deriv_eq

end PiecewiseContDiffAPI

section PiecewiseMonotoneAPI

/-- A monotone function on `[a, b]` is piecewise monotone on `[a, b]`. -/
theorem MonotoneOn.isPiecewiseMonotoneOn {f : ℝ → ℝ} {a b : ℝ} (hf : MonotoneOn f (Icc a b)) :
    IsPiecewiseMonotoneOn f a b :=
  ⟨∅, fun _ _ hac _ hdb _ ↦ Or.inl (hf.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hac hdb)))⟩

/-- An antitone function on `[a, b]` is piecewise monotone on `[a, b]`. -/
theorem AntitoneOn.isPiecewiseMonotoneOn {f : ℝ → ℝ} {a b : ℝ} (hf : AntitoneOn f (Icc a b)) :
    IsPiecewiseMonotoneOn f a b :=
  ⟨∅, fun _ _ hac _ hdb _ ↦ Or.inr (hf.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hac hdb)))⟩

/-- Constant functions are piecewise monotone on `[a, b]`. -/
theorem isPiecewiseMonotoneOn_const (c a b : ℝ) :
    IsPiecewiseMonotoneOn (fun _ : ℝ ↦ c) a b :=
  (monotoneOn_const (c := c) (s := Icc a b)).isPiecewiseMonotoneOn

/-- Restricting `IsPiecewiseMonotoneOn` to `[a', b'] ⊆ [a, b]`. -/
theorem IsPiecewiseMonotoneOn.mono {f : ℝ → ℝ} {a b a' b' : ℝ}
    (hf : IsPiecewiseMonotoneOn f a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsPiecewiseMonotoneOn f a' b' :=
  let ⟨S, hS⟩ := hf
  ⟨S, fun _ _ hc hcd hd hdisj ↦ hS (ha.trans hc) hcd (hd.trans hb) hdisj⟩

/-- Agreement on `(a, b)` preserves `IsPiecewiseMonotoneOn` on `[a, b]`. -/
theorem IsPiecewiseMonotoneOn.congr_Ioo {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : IsPiecewiseMonotoneOn f₁ a b) (heq : EqOn f₁ f₂ (Ioo a b)) :
    IsPiecewiseMonotoneOn f₂ a b := by
  obtain ⟨S, hS⟩ := hf₁
  refine ⟨S, fun c d hac hcd hdb hdisj ↦ ?_⟩
  rcases hS hac hcd hdb hdisj with hm | ha
  · exact Or.inl (hm.congr fun _ hx ↦ heq (Ioo_subset_Ioo hac hdb hx))
  · exact Or.inr (ha.congr fun _ hx ↦ heq (Ioo_subset_Ioo hac hdb hx))

/-- Gluing two piecewise-monotone functions across a threshold `t` via
`if x < t then f₁ x else f₂ x`. -/
theorem IsPiecewiseMonotoneOn.ite_lt (t : ℝ) {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : IsPiecewiseMonotoneOn f₁ a (min b t))
    (hf₂ : IsPiecewiseMonotoneOn f₂ (max a t) b) :
    IsPiecewiseMonotoneOn (fun x ↦ if x < t then f₁ x else f₂ x) a b := by
  classical
  obtain ⟨S₁, hS₁⟩ := hf₁; obtain ⟨S₂, hS₂⟩ := hf₂
  refine ⟨insert t (S₁ ∪ S₂), fun c d hac hcd hdb hdisj ↦ ?_⟩
  rw [Finset.coe_insert, Finset.coe_union] at hdisj
  obtain ⟨hside, hU⟩ := disjoint_insert_Ioo_sides hdisj
  rw [disjoint_union_left] at hU
  rcases hside with hdt | htc
  · have hcong : EqOn f₁ (fun x ↦ if x < t then f₁ x else f₂ x) (Ioo c d) :=
      fun _ hx ↦ by dsimp only; rw [ite_eq_left (hx.2.trans_le hdt)]
    exact (hS₁ hac hcd (le_min hdb hdt) hU.1).imp (·.congr hcong) (·.congr hcong)
  · have hcong : EqOn f₂ (fun x ↦ if x < t then f₁ x else f₂ x) (Ioo c d) :=
      fun _ hx ↦ by dsimp only; rw [ite_eq_right (not_lt.mpr (htc.trans hx.1.le))]
    exact (hS₂ (max_le hac htc) hcd hdb hU.2).imp (·.congr hcong) (·.congr hcong)

end PiecewiseMonotoneAPI

section PiecewiseFTC

namespace intervalIntegral

/-- Finite-partition additivity for interval integrals over a `Fin (m + 1)` grid:
$\int_{p_0}^{p_m} f(x)\,\mathrm{d}x = \sum_{j=0}^{m-1} \int_{p_j}^{p_{j+1}} f(x)\,\mathrm{d}x$. -/
theorem integral_eq_sum_of_partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : ℝ → E} (p : Fin (m + 1) → ℝ)
    (hint : ∀ j : Fin m, IntervalIntegrable f volume (p j.castSucc) (p j.succ)) :
    (∫ x in p 0..p (Fin.last m), f x) =
      ∑ j : Fin m, ∫ x in p j.castSucc..p j.succ, f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun i : Fin (m + 1) ↦ p i.castSucc) (fun j ↦ hint j.castSucc)
    have hprefix_ii : IntervalIntegrable f volume (p 0) (p (Fin.last m).castSucc) := by
      clear hprev ih; induction m with
      | zero => exact IntervalIntegrable.refl
      | succ k ihk =>
        exact (ihk (fun i : Fin (k + 2) ↦ p i.castSucc) (fun j ↦ hint j.castSucc)).trans
          (hint (Fin.last k).castSucc)
    rw [show (∑ j : Fin (m + 1), ∫ x in p j.castSucc..p j.succ, f x) =
      (∑ j : Fin m, ∫ x in p j.castSucc.castSucc..p j.succ.castSucc, f x) +
        ∫ x in p (Fin.last m).castSucc..p (Fin.last (m + 1)), f x from Fin.sum_univ_castSucc _,
      ← hprev]
    exact (integral_add_adjacent_intervals hprefix_ii (hint (Fin.last m))).symm

/-- Telescoping jump identity for a finite partition:
$\sum_{j=0}^{q} (A_j - B_j) = A_q - B_0 + \sum_{i=0}^{q-1} (A_i - B_{i+1})$. -/
theorem sum_sub_eq_boundary_add_sum_jump (q : ℕ) (A B : Fin (q + 1) → ℝ) :
    (∑ j : Fin (q + 1), (A j - B j)) =
      A (Fin.last q) - B 0 + ∑ i : Fin q, (A i.castSucc - B i.succ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_castSucc (f := fun j : Fin (q + 2) ↦ A j - B j),
      Fin.sum_univ_castSucc (f := fun i : Fin (q + 1) ↦ A i.castSucc - B i.succ),
      ih (fun j ↦ A j.castSucc) (fun j ↦ B j.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last, Fin.castSucc_succ]; ring

/-- Fundamental theorem of calculus for a function agreeing on `(a, b)` with a $C^1$ extension `g`
on `[a, b]` ($a \le b$): $\int_a^b f'(x)\,\mathrm{d}x = g(b) - g(a)$. -/
theorem integral_deriv_eq_sub_of_contDiffOn_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContDiffOn ℝ 1 g (Icc a b)) (heq : EqOn f g (Ioo a b)) :
    (∫ x in a..b, deriv f x) = g b - g a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hcongr : (∫ x in a..b, deriv f x) = ∫ x in a..b, deriv g x := by
    refine integral_congr_ae ?_
    rw [uIoc_of_le hab]
    filter_upwards [show ∀ᵐ x ∂volume, x ≠ b by rw [ae_iff]; simp] with x hxb hx
    have hx_Ioo : x ∈ Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    exact (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2) fun _ hy ↦ heq hy).deriv_eq
  rw [hcongr]
  exact integral_eq_sub_of_hasDerivAt_of_le hab hg.continuousOn
    (fun x hx ↦ ((hg x (Ioo_subset_Icc_self hx)).contDiffAt
      (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero |>.hasDerivAt)
    ((uIcc_of_le hab ▸ hg).intervalIntegrable_deriv le_rfl)

/-- One-sided jump-limit FTC on a single smooth piece ($a < b$): if `f` agrees on `(a, b)` with a
$C^1$ extension `g` on `[a, b]`, then
$\int_a^b f'(x)\,\mathrm{d}x = \lim_{x \uparrow b} f(x) - \lim_{x \downarrow a} f(x)$. -/
theorem integral_deriv_eq_sub_limUnder_of_contDiffOn_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ 1 g (Icc a b)) (heq : EqOn f g (Ioo a b)) :
    (∫ x in a..b, deriv f x) = limUnder (𝓝[<] b) f - limUnder (𝓝[>] a) f := by
  rw [integral_deriv_eq_sub_of_contDiffOn_eqOn_Ioo hab.le hg heq,
    (tendsto_nhdsLT_of_contDiffOn hab hg heq).limUnder_eq,
    (tendsto_nhdsGT_of_contDiffOn hab hg heq).limUnder_eq]

/-- Partitioned piecewise FTC with one-sided jump limits over breakpoints $p_0 < \dots < p_m$:
$\int_{p_0}^{p_m} f'(x)\,\mathrm{d}x =
\sum_{j=0}^{m-1} (\lim_{x \uparrow p_{j+1}} f(x) - \lim_{x \downarrow p_j} f(x))$. -/
theorem integral_deriv_eq_sum_of_contDiffOn_eqOn_Ioo {m : ℕ} {f : ℝ → ℝ}
    {p : Fin (m + 1) → ℝ} {g : Fin m → ℝ → ℝ} (hp : StrictMono p)
    (hg : ∀ j : Fin m, ContDiffOn ℝ 1 (g j) (Icc (p j.castSucc) (p j.succ)))
    (heq : ∀ j : Fin m, EqOn f (g j) (Ioo (p j.castSucc) (p j.succ))) :
    (∫ x in p 0..p (Fin.last m), deriv f x) =
      ∑ j : Fin m, (limUnder (𝓝[<] (p j.succ)) f - limUnder (𝓝[>] (p j.castSucc)) f) := by
  rw [integral_eq_sum_of_partition p fun j ↦
    ((hg j).isPiecewiseContDiffOn.congr_Ioo (heq j).symm).intervalIntegrable_deriv
      (hp j.castSucc_lt_succ).le le_rfl]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_deriv_eq_sub_limUnder_of_contDiffOn_eqOn_Ioo (hp j.castSucc_lt_succ) (hg j) (heq j)

end intervalIntegral

end PiecewiseFTC

section CurvilinearAndPiecewiseLeibniz

namespace intervalIntegral

/-- Strict monotonicity of finitely many continuous curves at $\theta_0$ persists in a
neighborhood of $\theta_0$. -/
theorem eventually_strictMono_of_strictMono_continuousAt {m : ℕ} {τ : Fin m → ℝ → ℝ} {θ₀ : ℝ}
    (hstrict : StrictMono (fun j : Fin m ↦ τ j θ₀))
    (hcont : ∀ j : Fin m, ContinuousAt (τ j) θ₀) :
    ∀ᶠ θ in 𝓝 θ₀, StrictMono (fun j : Fin m ↦ τ j θ) := by
  have hall : ∀ᶠ θ in 𝓝 θ₀, ∀ p : Fin m × Fin m, p.1 < p.2 → τ p.1 θ < τ p.2 θ := by
    rw [Filter.eventually_all]; intro ⟨i, j⟩
    by_cases hij : i < j
    · filter_upwards [((hcont j).sub (hcont i)).eventually
        (Ioi_mem_nhds (sub_pos.mpr (hstrict hij)))] with _ hθ _ using sub_pos.mp hθ
    · exact Eventually.of_forall fun _ h ↦ absurd h hij
  filter_upwards [hall] with _ hθ i j hij using hθ (i, j) hij

private lemma integral_eq_of_eqOn_Ioo_of_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (heq : EqOn f g (Ioo a b)) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine integral_congr_ae ?_; rw [uIoc_of_le hab]
  filter_upwards [show ∀ᵐ x ∂volume, x ≠ b by rw [ae_iff]; simp] with _ hxb hx
  exact heq ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

private lemma integral_affine_unit_eq {h : ℝ → ℝ} {r s : ℝ} (hrs : r < s) :
    (∫ u in (0 : ℝ)..1, h ((1 - u) * r + u * s) * (s - r)) = ∫ x in r..s, h x := by
  have hsub := integral_comp_mul_add (f := h) (a := 0) (b := 1) (c := s - r) (d := r)
    (sub_ne_zero.mpr hrs.ne')
  simp only [mul_zero, mul_one, zero_add, sub_add_cancel, smul_eq_mul] at hsub
  have hsmul : (s - r) * ∫ u in (0 : ℝ)..1, h ((s - r) * u + r) = ∫ x in r..s, h x := by
    rw [hsub, mul_inv_cancel_left₀ (sub_ne_zero.mpr hrs.ne')]
  rw [← hsmul, ← integral_const_mul]
  exact integral_congr fun u _ ↦ by
    rw [show (1 - u) * r + u * s = (s - r) * u + r by ring, mul_comm]

private lemma sum_sub_jumps_cell {q : ℕ} {B : Fin (q + 1) → ℝ → ℝ → ℝ}
    {τ : Fin (q + 2) → ℝ → ℝ} {τ' : Fin (q + 2) → ℝ} {θ₀ : ℝ} :
    (∑ j : Fin (q + 1), (B j θ₀ (τ j.succ θ₀) * τ' j.succ -
      B j θ₀ (τ j.castSucc θ₀) * τ' j.castSucc)) =
      (∑ i : Fin q,
        (B i.castSucc θ₀ (τ i.castSucc.succ θ₀) - B i.succ θ₀ (τ i.castSucc.succ θ₀)) *
          τ' i.castSucc.succ) +
        B (Fin.last q) θ₀ (τ (Fin.last (q + 1)) θ₀) * τ' (Fin.last (q + 1)) -
        B 0 θ₀ (τ 0 θ₀) * τ' 0 := by
  rw [sum_sub_eq_boundary_add_sum_jump q (fun j ↦ B j θ₀ (τ j.succ θ₀) * τ' j.succ)
    (fun j ↦ B j θ₀ (τ j.castSucc θ₀) * τ' j.castSucc),
    show (∑ i : Fin q, (B i.castSucc θ₀ (τ i.castSucc.succ θ₀) * τ' i.castSucc.succ -
      B i.succ θ₀ (τ i.succ.castSucc θ₀) * τ' i.succ.castSucc)) =
      ∑ i : Fin q, (B i.castSucc θ₀ (τ i.castSucc.succ θ₀) - B i.succ θ₀ (τ i.castSucc.succ θ₀)) *
        τ' i.castSucc.succ from
      Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.castSucc_succ]; ring]
  simp only [Fin.castSucc_zero, Fin.succ_last]; ring

/-- Curvilinear-strip Leibniz differentiation rule without rectangular extension:
if $r, s$ are differentiable at $\theta_0$ with $r(\theta_0) < s(\theta_0)$, and $F(\theta, x)$
agrees on $\{(\theta, x) : r(\theta) < x < s(\theta)\}$ near $\theta_0$ with a jointly $C^1$
branch $G(\theta, x)$ on $\{(\theta, x) : \theta \in [\theta_0 - \delta, \theta_0 + \delta],\,
r(\theta) \le x \le s(\theta)\}$, then
$\theta \mapsto \int_{r(\theta)}^{s(\theta)} F(\theta, x)\,\mathrm{d}x$ has derivative
$G(\theta_0, s(\theta_0))\,s' - G(\theta_0, r(\theta_0))\,r' +
\int_{r(\theta_0)}^{s(\theta_0)} G_\theta(\theta_0, x)\,\mathrm{d}x$ at $\theta_0$. -/
theorem hasDerivAt_integral_curvilinear_of_eqOn_Ioo {F G Gθ Gx : ℝ → ℝ → ℝ} {r s : ℝ → ℝ}
    {δ θ₀ r' s' : ℝ} (hδ : 0 < δ) (hrs : r θ₀ < s θ₀)
    (hr : HasDerivAt r r' θ₀) (hs : HasDerivAt s s' θ₀)
    (hr_diff : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), DifferentiableAt ℝ r θ)
    (hs_diff : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), DifferentiableAt ℝ s θ)
    (hr'_cont : ContinuousOn (deriv r) (Icc (θ₀ - δ) (θ₀ + δ)))
    (hs'_cont : ContinuousOn (deriv s) (Icc (θ₀ - δ) (θ₀ + δ)))
    (hrs_strip : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), r θ < s θ)
    (hG : ContinuousOn (Function.uncurry G)
      {p : ℝ × ℝ | p.1 ∈ Icc (θ₀ - δ) (θ₀ + δ) ∧ p.2 ∈ Icc (r p.1) (s p.1)})
    (hGθ : ContinuousOn (Function.uncurry Gθ)
      {p : ℝ × ℝ | p.1 ∈ Icc (θ₀ - δ) (θ₀ + δ) ∧ p.2 ∈ Icc (r p.1) (s p.1)})
    (hGx : ContinuousOn (Function.uncurry Gx)
      {p : ℝ × ℝ | p.1 ∈ Icc (θ₀ - δ) (θ₀ + δ) ∧ p.2 ∈ Icc (r p.1) (s p.1)})
    (hG_fderiv : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), ∀ x ∈ Icc (r θ) (s θ),
      HasFDerivWithinAt (Function.uncurry G)
        (Gθ θ x • ContinuousLinearMap.fst ℝ ℝ ℝ + Gx θ x • ContinuousLinearMap.snd ℝ ℝ ℝ)
        {p : ℝ × ℝ | p.1 ∈ Icc (θ₀ - δ) (θ₀ + δ) ∧ p.2 ∈ Icc (r p.1) (s p.1)} (θ, x))
    (heq : ∀ᶠ θ in 𝓝 θ₀, EqOn (F θ) (G θ) (Ioo (r θ) (s θ))) :
    HasDerivAt (fun θ ↦ ∫ x in r θ..s θ, F θ x)
      (G θ₀ (s θ₀) * s' - G θ₀ (r θ₀) * r' + ∫ x in r θ₀..s θ₀, Gθ θ₀ x) θ₀ := by
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (θ₀ - δ) (θ₀ + δ) ∧ p.2 ∈ Icc (r p.1) (s p.1)}
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (θ₀ - δ) (θ₀ + δ)
  let φ : ℝ → ℝ → ℝ := fun u θ ↦ (1 - u) * r θ + u * s θ
  let H : ℝ → ℝ → ℝ := fun u θ ↦ G θ (φ u θ) * (s θ - r θ)
  let Ht : ℝ → ℝ → ℝ := fun u θ ↦
    (Gθ θ (φ u θ) + Gx θ (φ u θ) * ((1 - u) * deriv r θ + u * deriv s θ)) * (s θ - r θ) +
      G θ (φ u θ) * (deriv s θ - deriv r θ)
  have hθ₀_Icc : θ₀ ∈ Icc (θ₀ - δ) (θ₀ + δ) := ⟨by linarith, by linarith⟩
  have hmap_S : ∀ {u θ}, u ∈ Icc (0 : ℝ) 1 → θ ∈ Icc (θ₀ - δ) (θ₀ + δ) → (θ, φ u θ) ∈ S := by
    intro u θ hu hθ; have hlt := (hrs_strip θ hθ).le
    exact ⟨hθ, by dsimp only [φ]; nlinarith [hu.1, hu.2], by dsimp only [φ]; nlinarith [hu.1, hu.2]⟩
  have hcomp_snd : ∀ {k : ℝ → ℝ}, ContinuousOn k (Icc (θ₀ - δ) (θ₀ + δ)) →
      ContinuousOn (fun p : ℝ × ℝ ↦ k p.2) K :=
    fun hk ↦ hk.comp (continuousOn_snd : ContinuousOn Prod.snd K) fun _ hp ↦ hp.2
  have hr_cont : ContinuousOn r (Icc (θ₀ - δ) (θ₀ + δ)) :=
    fun θ hθ ↦ (hr_diff θ hθ).continuousAt.continuousWithinAt
  have hs_cont : ContinuousOn s (Icc (θ₀ - δ) (θ₀ + δ)) :=
    fun θ hθ ↦ (hs_diff θ hθ).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, φ p.1 p.2)) K :=
    continuousOn_snd.prodMk (((continuousOn_const.sub continuousOn_fst).mul (hcomp_snd hr_cont)).add
      (continuousOn_fst.mul (hcomp_snd hs_cont)))
  have hcomp_S : ∀ {M : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry M) S →
      ContinuousOn (Function.uncurry fun u θ ↦ M θ (φ u θ)) K :=
    fun hM ↦ hM.comp hφ_cont fun _ hp ↦ hmap_S hp.1 hp.2
  have hG_comp := hcomp_S hG; have hGθ_comp := hcomp_S hGθ; have hGx_comp := hcomp_S hGx
  have hsr_snd := hcomp_snd (hs_cont.sub hr_cont)
  have hH_cont : ContinuousOn (Function.uncurry H) K := hG_comp.mul hsr_snd
  have hHt_cont : ContinuousOn (Function.uncurry Ht) K :=
    ((hGθ_comp.add (hGx_comp.mul (((continuousOn_const.sub continuousOn_fst).mul
      (hcomp_snd hr'_cont)).add (continuousOn_fst.mul (hcomp_snd hs'_cont))))).mul hsr_snd).add
      (hG_comp.mul (hcomp_snd (hs'_cont.sub hr'_cont)))
  have hH_deriv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      HasDerivWithinAt (fun τ ↦ H u τ) (Ht u θ) (Icc (θ₀ - δ) (θ₀ + δ)) θ := by
    intro u hu θ hθ
    have hr_d := (hr_diff θ hθ).hasDerivAt.hasDerivWithinAt (s := Icc (θ₀ - δ) (θ₀ + δ))
    have hs_d := (hs_diff θ hθ).hasDerivAt.hasDerivWithinAt (s := Icc (θ₀ - δ) (θ₀ + δ))
    have hpair_d : HasDerivWithinAt (fun τ ↦ (τ, φ u τ))
        (1, (1 - u) * deriv r θ + u * deriv s θ) (Icc (θ₀ - δ) (θ₀ + δ)) θ :=
      ((hasDerivWithinAt_id θ _).prodMk
        ((hr_d.const_mul (1 - u)).add (hs_d.const_mul u))).congr (fun _ _ ↦ rfl) rfl
    exact ((HasFDerivWithinAt.comp_hasDerivWithinAt θ
      (hG_fderiv θ hθ (φ u θ) (hmap_S hu hθ).2) hpair_d (fun _ hτ ↦ hmap_S hu hτ)).congr_deriv
        (by simp [mul_comm])).mul (hs_d.sub hr_d)
  have hleib_H : HasDerivAt (fun θ ↦ ∫ u in (0 : ℝ)..1, H u θ) (∫ u in (0 : ℝ)..1, Ht u θ₀) θ₀ := by
    simpa only [mul_zero, sub_zero, zero_add] using (hasDerivWithinAt_integral_of_continuousOn
      hH_cont hHt_cont hH_deriv hθ₀_Icc (Eventually.of_forall fun _ ↦ left_mem_Icc.mpr zero_le_one)
      (Eventually.of_forall fun _ ↦ right_mem_Icc.mpr zero_le_one)
      (hasDerivWithinAt_const θ₀ _ (0 : ℝ)) (hasDerivWithinAt_const θ₀ _ (1 : ℝ))).hasDerivAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hchange_eq : (fun θ ↦ ∫ x in r θ..s θ, F θ x) =ᶠ[𝓝 θ₀]
      fun θ ↦ ∫ u in (0 : ℝ)..1, H u θ := by
    filter_upwards [heq, Icc_mem_nhds (by linarith : θ₀ - δ < θ₀) (by linarith : θ₀ < θ₀ + δ)]
      with θ hθ hθ_Icc
    rw [integral_eq_of_eqOn_Ioo_of_le (hrs_strip θ hθ_Icc).le hθ]
    exact (integral_affine_unit_eq (hrs_strip θ hθ_Icc)).symm
  have hderiv_val : (∫ u in (0 : ℝ)..1, Ht u θ₀) =
      G θ₀ (s θ₀) * s' - G θ₀ (r θ₀) * r' + ∫ x in r θ₀..s θ₀, Gθ θ₀ x := by
    have hψ_deriv : ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun v ↦ G θ₀ (φ v θ₀) * ((1 - v) * r' + v * s'))
          (Gx θ₀ (φ u θ₀) * (s θ₀ - r θ₀) * ((1 - u) * r' + u * s') +
            G θ₀ (φ u θ₀) * (s' - r')) (Icc 0 1) u := by
      intro u hu
      have hlin_d : ∀ c d : ℝ, HasDerivWithinAt (fun v ↦ (1 - v) * c + v * d) (d - c) (Icc 0 1) u :=
        fun c d ↦ ((((hasDerivWithinAt_const u (Icc 0 1) (1 : ℝ)).sub
          (hasDerivWithinAt_id u (Icc 0 1))).mul_const c).add
          ((hasDerivWithinAt_id u (Icc 0 1)).mul_const d)).congr_deriv (by ring)
      have hpair : HasDerivWithinAt (fun v ↦ (θ₀, φ v θ₀)) (0, s θ₀ - r θ₀) (Icc 0 1) u :=
        ((hasDerivWithinAt_const u (Icc 0 1) θ₀).prodMk (hlin_d (r θ₀) (s θ₀))).congr
          (fun _ _ ↦ rfl) rfl
      exact ((HasFDerivWithinAt.comp_hasDerivWithinAt u
        (hG_fderiv θ₀ hθ₀_Icc (φ u θ₀) (hmap_S hu hθ₀_Icc).2) hpair
        (fun _ hv ↦ hmap_S hv hθ₀_Icc)).congr_deriv (by simp [mul_comm])).mul (hlin_d r' s')
    have hGθ_u_cont : ContinuousOn (fun u ↦ Gθ θ₀ (φ u θ₀) * (s θ₀ - r θ₀)) (Icc 0 1) :=
      (continuousOn_slice_left hGθ_comp hθ₀_Icc).mul continuousOn_const
    have hψ'_cont : ContinuousOn
        (fun u ↦ Gx θ₀ (φ u θ₀) * (s θ₀ - r θ₀) * ((1 - u) * r' + u * s') +
          G θ₀ (φ u θ₀) * (s' - r')) (Icc 0 1) :=
      (((continuousOn_slice_left hGx_comp hθ₀_Icc).mul continuousOn_const).mul
        (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
          (continuousOn_id.mul continuousOn_const))).add
        ((continuousOn_slice_left hG_comp hθ₀_Icc).mul continuousOn_const)
    simp_rw [show ∀ u, Ht u θ₀ = (Gx θ₀ (φ u θ₀) * (s θ₀ - r θ₀) * ((1 - u) * r' + u * s') +
      G θ₀ (φ u θ₀) * (s' - r')) + Gθ θ₀ (φ u θ₀) * (s θ₀ - r θ₀) from fun u ↦ by
      dsimp only [Ht]; rw [hr.deriv, hs.deriv]; ring]
    rw [integral_add (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hψ'_cont).intervalIntegrable
      (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hGθ_u_cont).intervalIntegrable]
    have hftc : (∫ u in (0 : ℝ)..1,
        (Gx θ₀ (φ u θ₀) * (s θ₀ - r θ₀) * ((1 - u) * r' + u * s') +
          G θ₀ (φ u θ₀) * (s' - r'))) = G θ₀ (s θ₀) * s' - G θ₀ (r θ₀) * r' := by
      simpa [φ] using integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun u hu ↦ (hψ_deriv u hu).continuousWithinAt)
        (fun u hu ↦ (hψ_deriv u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hψ'_cont).intervalIntegrable
    rw [hftc, integral_affine_unit_eq hrs]
  exact (hleib_H.congr_of_eventuallyEq hchange_eq).congr_deriv hderiv_val

/-- Moving-breakpoint piecewise Leibniz differentiation rule with curvilinear-strip branches:
if $\tau_0(\theta) < \dots < \tau_{q+1}(\theta)$ are $C^1$ near $\theta_0$ and on each
moving cell $(\tau_j(\theta), \tau_{j+1}(\theta))$ the integrand $F(\theta, \cdot)$ agrees with
a branch $G_j(\theta, \cdot)$ that is jointly $C^1$ on the curvilinear closed strip
$\{(\theta, x) : \theta \in [\theta_0 - \delta, \theta_0 + \delta],\,
\tau_j(\theta) \le x \le \tau_{j+1}(\theta)\}$, then
$\theta \mapsto \int_{\tau_0(\theta)}^{\tau_{q+1}(\theta)} F(\theta, x)\,\mathrm{d}x$ is
differentiable at $\theta_0$ with derivative equal to the sum of cell partial-derivative integrals
plus the moving-jump boundary terms. -/
theorem hasDerivAt_integral_piecewise_of_curvilinear {q : ℕ}
    {F : ℝ → ℝ → ℝ} {G Gθ Gx : Fin (q + 1) → ℝ → ℝ → ℝ}
    {τ : Fin (q + 2) → ℝ → ℝ} {τ' : Fin (q + 2) → ℝ} {δ θ₀ : ℝ} (hδ : 0 < δ)
    (hτ : ∀ j : Fin (q + 2), HasDerivAt (τ j) (τ' j) θ₀)
    (hτ_diff : ∀ j : Fin (q + 2), ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), DifferentiableAt ℝ (τ j) θ)
    (hτ'_cont : ∀ j : Fin (q + 2), ContinuousOn (deriv (τ j)) (Icc (θ₀ - δ) (θ₀ + δ)))
    (hstrict_strip : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), StrictMono (fun j : Fin (q + 2) ↦ τ j θ))
    (hG : ∀ j : Fin (q + 1), ContinuousOn (Function.uncurry (G j))
      {p : ℝ × ℝ | p.1 ∈ Icc (θ₀ - δ) (θ₀ + δ) ∧ p.2 ∈ Icc (τ j.castSucc p.1) (τ j.succ p.1)})
    (hGθ : ∀ j : Fin (q + 1), ContinuousOn (Function.uncurry (Gθ j))
      {p : ℝ × ℝ | p.1 ∈ Icc (θ₀ - δ) (θ₀ + δ) ∧ p.2 ∈ Icc (τ j.castSucc p.1) (τ j.succ p.1)})
    (hGx : ∀ j : Fin (q + 1), ContinuousOn (Function.uncurry (Gx j))
      {p : ℝ × ℝ | p.1 ∈ Icc (θ₀ - δ) (θ₀ + δ) ∧ p.2 ∈ Icc (τ j.castSucc p.1) (τ j.succ p.1)})
    (hG_fderiv : ∀ j : Fin (q + 1), ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      ∀ x ∈ Icc (τ j.castSucc θ) (τ j.succ θ),
      HasFDerivWithinAt (Function.uncurry (G j))
        (Gθ j θ x • ContinuousLinearMap.fst ℝ ℝ ℝ + Gx j θ x • ContinuousLinearMap.snd ℝ ℝ ℝ)
        {p : ℝ × ℝ | p.1 ∈ Icc (θ₀ - δ) (θ₀ + δ) ∧ p.2 ∈ Icc (τ j.castSucc p.1) (τ j.succ p.1)}
        (θ, x))
    (heq : ∀ᶠ θ in 𝓝 θ₀, ∀ j : Fin (q + 1),
      EqOn (F θ) (G j θ) (Ioo (τ j.castSucc θ) (τ j.succ θ))) :
    HasDerivAt (fun θ ↦ ∫ x in τ 0 θ..τ (Fin.last (q + 1)) θ, F θ x)
      ((∑ j : Fin (q + 1), ∫ x in τ j.castSucc θ₀..τ j.succ θ₀, Gθ j θ₀ x) +
        (∑ i : Fin q,
          (G i.castSucc θ₀ (τ i.castSucc.succ θ₀) - G i.succ θ₀ (τ i.castSucc.succ θ₀)) *
            τ' i.castSucc.succ) +
        G (Fin.last q) θ₀ (τ (Fin.last (q + 1)) θ₀) * τ' (Fin.last (q + 1)) -
        G 0 θ₀ (τ 0 θ₀) * τ' 0) θ₀ := by
  have hθ₀_Icc : θ₀ ∈ Icc (θ₀ - δ) (θ₀ + δ) := ⟨by linarith, by linarith⟩
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    hasDerivAt_integral_curvilinear_of_eqOn_Ioo hδ (hstrict_strip θ₀ hθ₀_Icc j.castSucc_lt_succ)
      (hτ j.castSucc) (hτ j.succ) (hτ_diff j.castSucc) (hτ_diff j.succ)
      (hτ'_cont j.castSucc) (hτ'_cont j.succ)
      (fun θ hθ ↦ hstrict_strip θ hθ j.castSucc_lt_succ)
      (hG j) (hGθ j) (hGx j) (hG_fderiv j) (heq.mono fun θ hθ ↦ hθ j)
  have hev_eq : (fun θ ↦ ∫ x in τ 0 θ..τ (Fin.last (q + 1)) θ, F θ x) =ᶠ[𝓝 θ₀]
      fun θ ↦ ∑ j : Fin (q + 1), ∫ x in τ j.castSucc θ..τ j.succ θ, F θ x := by
    filter_upwards [heq, Icc_mem_nhds (by linarith : θ₀ - δ < θ₀) (by linarith : θ₀ < θ₀ + δ)]
      with θ hθ hθ_Icc
    refine integral_eq_sum_of_partition (fun j ↦ τ j θ) fun j ↦ ?_
    have hslice : ContinuousOn (G j θ) (Icc (τ j.castSucc θ) (τ j.succ θ)) :=
      (hG j).comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hθ_Icc, hx⟩
    have hle := (hstrict_strip θ hθ_Icc j.castSucc_lt_succ).le
    exact intervalIntegrable_congr_Ioo hle (uIcc_of_le hle ▸ hslice).intervalIntegrable (hθ j)
  refine (hsum.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  rw [Finset.sum_add_distrib, sum_sub_jumps_cell]; ring

/-- Moving-breakpoint piecewise Leibniz differentiation rule for globally $C^1$ cell branches
expressed directly in terms of one-sided jump limits (`limUnder (𝓝[<] _)` and `limUnder (𝓝[>] _)`):
if $\tau_0(\theta_0) < \dots < \tau_{q+1}(\theta_0)$ are differentiable at $\theta_0$ and on each
moving cell $(\tau_j(\theta), \tau_{j+1}(\theta))$ near $\theta_0$, $F(\theta, \cdot)$ agrees
with a jointly $C^1$ branch $B_j$, then
$\theta \mapsto \int_{\tau_0(\theta)}^{\tau_{q+1}(\theta)} F(\theta, x)\,\mathrm{d}x$ has
derivative equal to the sum of cell partial-derivative integrals plus the moving-jump boundary
terms. -/
theorem hasDerivAt_integral_piecewise_of_strictMono_tendsto {q : ℕ}
    {F : ℝ → ℝ → ℝ} {B : Fin (q + 1) → ℝ → ℝ → ℝ}
    {τ : Fin (q + 2) → ℝ → ℝ} {τ' : Fin (q + 2) → ℝ} {θ₀ : ℝ}
    (hB : ∀ j : Fin (q + 1), ContDiff ℝ 1 (Function.uncurry (B j)))
    (hτ : ∀ j : Fin (q + 2), HasDerivAt (τ j) (τ' j) θ₀)
    (hstrict : StrictMono (fun j : Fin (q + 2) ↦ τ j θ₀))
    (heq : ∀ᶠ θ in 𝓝 θ₀, ∀ j : Fin (q + 1),
      EqOn (F θ) (B j θ) (Ioo (τ j.castSucc θ) (τ j.succ θ))) :
    HasDerivAt (fun θ ↦ ∫ x in τ 0 θ..τ (Fin.last (q + 1)) θ, F θ x)
      ((∑ j : Fin (q + 1),
          ∫ x in τ j.castSucc θ₀..τ j.succ θ₀, deriv (fun r ↦ B j r x) θ₀) +
        (∑ i : Fin q,
          (limUnder (𝓝[<] (τ i.castSucc.succ θ₀)) (F θ₀) -
            limUnder (𝓝[>] (τ i.castSucc.succ θ₀)) (F θ₀)) * τ' i.castSucc.succ) +
        limUnder (𝓝[<] (τ (Fin.last (q + 1)) θ₀)) (F θ₀) * τ' (Fin.last (q + 1)) -
        limUnder (𝓝[>] (τ 0 θ₀)) (F θ₀) * τ' 0) θ₀ := by
  have hstrict_ev :=
    eventually_strictMono_of_strictMono_continuousAt hstrict fun j ↦ (hτ j).continuousAt
  have hcell : ∀ j : Fin (q + 1),
      HasDerivAt (fun θ ↦ ∫ x in τ j.castSucc θ..τ j.succ θ, F θ x)
        (B j θ₀ (τ j.succ θ₀) * τ' j.succ - B j θ₀ (τ j.castSucc θ₀) * τ' j.castSucc +
          ∫ x in τ j.castSucc θ₀..τ j.succ θ₀, deriv (fun r ↦ B j r x) θ₀) θ₀ := by
    intro j
    let A : ℝ := τ j.castSucc θ₀ - 1; let C : ℝ := τ j.succ θ₀ + 1
    have hlt_j : τ j.castSucc θ₀ < τ j.succ θ₀ := hstrict j.castSucc_lt_succ
    have hB_d : ∀ x θ,
        HasDerivAt (fun r ↦ B j r x) (fderiv ℝ (Function.uncurry (B j)) (θ, x) (1, 0)) θ :=
      fun x θ ↦ (HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (r, x)) θ
        (((hB j).differentiable one_ne_zero) (θ, x)).hasFDerivAt
        ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ x))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hBθ_cont : ContinuousOn (Function.uncurry (fun x θ ↦ deriv (fun r ↦ B j r x) θ))
        (Icc A C ×ˢ Icc (θ₀ - 1) (θ₀ + 1)) :=
      ((((hB j).continuous_fderiv one_ne_zero).comp continuous_swap).clm_apply
        continuous_const).continuousOn.congr fun p _ ↦ (hB_d p.1 p.2).deriv
    have hleib := hasDerivAt_integral_of_continuousOn
      (F := fun x θ ↦ B j θ x) (Ft := fun x θ ↦ deriv (fun r ↦ B j r x) θ) one_pos
      ((hB j).continuous.comp continuous_swap).continuousOn hBθ_cont
      (fun x _ θ _ ↦ by rw [(hB_d x θ).deriv]; exact hB_d x θ)
      ((hτ j.castSucc).continuousAt.tendsto.eventually
        (Icc_mem_nhds (by dsimp [A]; linarith) (by dsimp [C]; linarith)))
      ((hτ j.succ).continuousAt.tendsto.eventually
        (Icc_mem_nhds (by dsimp [A]; linarith) (by dsimp [C]; linarith)))
      (hτ j.castSucc) (hτ j.succ)
    refine hleib.congr_of_eventuallyEq ?_
    filter_upwards [heq, hstrict_ev] with _ hθ hsm
    exact integral_eq_of_eqOn_Ioo_of_le (hsm j.castSucc_lt_succ).le (hθ j)
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hcell j
  have hev_eq : (fun θ ↦ ∫ x in τ 0 θ..τ (Fin.last (q + 1)) θ, F θ x) =ᶠ[𝓝 θ₀]
      fun θ ↦ ∑ j : Fin (q + 1), ∫ x in τ j.castSucc θ..τ j.succ θ, F θ x := by
    filter_upwards [heq, hstrict_ev] with θ hθ hsm
    exact integral_eq_sum_of_partition (fun j ↦ τ j θ) fun j ↦
      intervalIntegrable_congr_Ioo (hsm j.castSucc_lt_succ).le
        (((hB j).continuous.comp (Continuous.prodMk_right θ)).intervalIntegrable _ _) (hθ j)
  have heq₀ := heq.self_of_nhds
  have hgt_j : ∀ j : Fin (q + 1),
      Tendsto (F θ₀) (𝓝[>] (τ j.castSucc θ₀)) (𝓝 (B j θ₀ (τ j.castSucc θ₀))) := fun j ↦
    tendsto_nhdsGT_of_contDiffOn (hstrict j.castSucc_lt_succ)
      ((hB j).comp (contDiff_const.prodMk contDiff_id)).contDiffOn (heq₀ j)
  have hlt_j : ∀ j : Fin (q + 1),
      Tendsto (F θ₀) (𝓝[<] (τ j.succ θ₀)) (𝓝 (B j θ₀ (τ j.succ θ₀))) := fun j ↦
    tendsto_nhdsLT_of_contDiffOn (hstrict j.castSucc_lt_succ)
      ((hB j).comp (contDiff_const.prodMk contDiff_id)).contDiffOn (heq₀ j)
  refine (hsum.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  rw [Finset.sum_add_distrib, sum_sub_jumps_cell]
  have h1 : ∀ i : Fin q,
      B i.castSucc θ₀ (τ i.castSucc.succ θ₀) = limUnder (𝓝[<] (τ i.castSucc.succ θ₀)) (F θ₀) :=
    fun i ↦ (hlt_j i.castSucc).limUnder_eq.symm
  have h2 : ∀ i : Fin q,
      B i.succ θ₀ (τ i.castSucc.succ θ₀) = limUnder (𝓝[>] (τ i.castSucc.succ θ₀)) (F θ₀) :=
    fun i ↦ by rw [← Fin.castSucc_succ i]; exact (hgt_j i.succ).limUnder_eq.symm
  have h3 := (hlt_j (Fin.last q)).limUnder_eq; have h4 := (hgt_j 0).limUnder_eq
  simp only [Fin.succ_last, Fin.castSucc_zero] at h3 h4
  simp_rw [h1, h2, ← h3, ← h4]; ring

end intervalIntegral

end CurvilinearAndPiecewiseLeibniz

section Witnesses

/-- Positive witness separating `IsPiecewiseContDiffOn` from `TauCeti.IsPiecewiseC1On`:
the jump-discontinuous step function `x ↦ if x < 1 / 2 then 1 else 2` is piecewise $C^\infty$
on `[0, 1]`. -/
theorem isPiecewiseContDiffOn_step_witness :
    IsPiecewiseContDiffOn ⊤ (fun x : ℝ ↦ if x < 1 / 2 then (1 : ℝ) else 2) 0 1 :=
  IsPiecewiseContDiffOn.ite_lt (1 / 2)
    (isPiecewiseContDiffOn_const ⊤ 1 _ _) (isPiecewiseContDiffOn_const ⊤ 2 _ _)

/-- Separation witness: the jump-discontinuous step function `x ↦ if x < 1 / 2 then 1 else 2`
fails `TauCeti.IsPiecewiseC1On` on `[0, 1]` because it is discontinuous at `1 / 2`. -/
theorem not_isPiecewiseC1On_step_witness :
    ¬ TauCeti.IsPiecewiseC1On (fun x : ℝ ↦ if x < 1 / 2 then (1 : ℝ) else 2) 0 1 := by
  intro h
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ if x < 1 / 2 then (1 : ℝ) else 2)
      (Icc 0 1) (1 / 2) := by
    have hc := h.continuousOn (1 / 2); rw [uIcc_of_le zero_le_one] at hc; exact hc (by norm_num)
  have hlim_l : Tendsto (fun x : ℝ ↦ if x < 1 / 2 then (1 : ℝ) else 2) (𝓝[<] (1 / 2)) (𝓝 1) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with _ (hx : _ < 1 / 2); exact (ite_eq_left hx).symm)
  have hlim_r : Tendsto (fun x : ℝ ↦ if x < 1 / 2 then (1 : ℝ) else 2) (𝓝[<] (1 / 2)) (𝓝 2) := by
    have hval : (if (1 / 2 : ℝ) < 1 / 2 then (1 : ℝ) else 2) = 2 := ite_eq_right (lt_irrefl _)
    have hsub : (Icc (0 : ℝ) 1) ∈ 𝓝[≤] (1 / 2 : ℝ) := mem_nhdsWithin.mpr
      ⟨Ioo 0 1, isOpen_Ioo, by norm_num, fun _ hx ↦ Ioo_subset_Icc_self hx.1⟩
    simpa [ContinuousWithinAt, hval] using
      (hcont.mono_of_mem_nhdsWithin hsub).mono Iio_subset_Iic_self
  have h12 : (1 : ℝ) = 2 := tendsto_nhds_unique hlim_l hlim_r
  norm_num at h12

/-- Negative witness for `IsPiecewiseContDiffOn`: the Dirichlet rational indicator on `[0, 1]`
fails `IsPiecewiseContDiffOn 0` (and hence every order `n`), since every nonempty open interval
contains both rational and irrational points. -/
theorem not_isPiecewiseContDiffOn_dirichlet_witness :
    ¬ IsPiecewiseContDiffOn 0
      (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ))) 0 1 := by
  rintro ⟨S, hS⟩
  obtain ⟨d, h0d, hd1, hdisj⟩ := exists_Ioo_right_disjoint S (zero_lt_one' ℝ)
  obtain ⟨g, hg, hfg⟩ := hS le_rfl h0d hd1 hdisj
  obtain ⟨q, hq⟩ := exists_rat_btwn h0d
  have hgx_q : g (q : ℝ) = 1 := by
    rw [← hfg ⟨hq.1, hq.2⟩, Set.indicator_of_mem (mem_range_self q)]
  have hcont_q : ContinuousAt g (q : ℝ) := hg.continuousOn.continuousAt (Icc_mem_nhds hq.1 hq.2)
  have hball : ∀ᶠ y in 𝓝 (q : ℝ), y ∈ Ioo 0 d ∧ g y > 1 / 2 :=
    Filter.inter_mem (Ioo_mem_nhds hq.1 hq.2) (hcont_q.eventually (Ioi_mem_nhds (by linarith)))
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.mp hball
  obtain ⟨y, hy_dist, hy_irr⟩ := Metric.dense_iff.mp dense_irrational (q : ℝ) ε hε
  have hy_mem := hsub (show dist y (q : ℝ) < ε by simpa [dist_comm] using hy_dist)
  have hy_not_rat : y ∉ Set.range ((↑) : ℚ → ℝ) := fun ⟨r, hr⟩ ↦ hy_irr.ne_rat r hr.symm
  have hgy0 : g y = 0 := by rw [← hfg hy_mem.1, Set.indicator_of_notMem hy_not_rat]
  linarith [hy_mem.2]

namespace intervalIntegral

/-- Concrete moving-jump Leibniz witness: for every $\theta_0 \in (0, 1)$, the integral
$\theta \mapsto \int_0^1 (\text{if } x < \theta \text{ then } 1 \text{ else } 2)\,\mathrm{d}x$
has derivative $-1$ at $\theta_0$, established directly via
`intervalIntegral.hasDerivAt_integral_piecewise_of_strictMono_tendsto`. -/
theorem hasDerivAt_integral_moving_jump_witness {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun θ ↦ ∫ x in (0 : ℝ)..1, if x < θ then (1 : ℝ) else 2) (-1) θ₀ := by
  let F : ℝ → ℝ → ℝ := fun θ x ↦ if x < θ then 1 else 2
  let B : Fin 2 → ℝ → ℝ → ℝ := ![fun _ _ ↦ 1, fun _ _ ↦ 2]
  let τ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 0, fun θ ↦ θ, fun _ ↦ 1]
  let τ' : Fin 3 → ℝ := ![0, 1, 0]
  have hB : ∀ j : Fin 2, ContDiff ℝ 1 (Function.uncurry (B j)) :=
    fun j ↦ by fin_cases j <;> exact contDiff_const
  have hτ : ∀ j : Fin 3, HasDerivAt (τ j) (τ' j) θ₀ := fun j ↦ by
    fin_cases j <;> [exact hasDerivAt_const θ₀ 0; exact hasDerivAt_id θ₀;
      exact hasDerivAt_const θ₀ 1]
  have hstrict : StrictMono (fun j : Fin 3 ↦ τ j θ₀) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [τ]
  have heq : ∀ᶠ θ in 𝓝 θ₀, ∀ j : Fin 2,
      EqOn (F θ) (B j θ) (Ioo (τ j.castSucc θ) (τ j.succ θ)) := by
    filter_upwards [Ioo_mem_nhds hθ₀.1 hθ₀.2] with θ _ j _ hx
    fin_cases j <;> [exact ite_eq_left hx.2; exact ite_eq_right (not_lt.mpr hx.1.le)]
  have hpw := hasDerivAt_integral_piecewise_of_strictMono_tendsto hB hτ hstrict heq
  have hlim_l : Tendsto (F θ₀) (𝓝[<] θ₀) (𝓝 1) := tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with _ (hx : _ < θ₀); exact (ite_eq_left hx).symm)
  have hlim_r : Tendsto (F θ₀) (𝓝[>] θ₀) (𝓝 2) := tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with _ (hx : θ₀ < _)
    exact (ite_eq_right (not_lt.mpr hx.le)).symm)
  refine (hpw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [Finset.sum_eq_zero (fun j _ ↦ by fin_cases j <;> simp [B]), zero_add, Fin.sum_univ_one]
  change (limUnder (𝓝[<] θ₀) (F θ₀) - limUnder (𝓝[>] θ₀) (F θ₀)) * 1 +
    limUnder (𝓝[<] 1) (F θ₀) * 0 - limUnder (𝓝[>] 0) (F θ₀) * 0 = -1
  rw [hlim_l.limUnder_eq, hlim_r.limUnder_eq]; ring

end intervalIntegral

end Witnesses
