/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Saturation.TopologicalMonad
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.FilterProduct

/-!
# Real-Germ Standard-Part Calculus, Internal Expectations, and S-Integrability

Building on `Ultrafilter.monadSet`, `Ultrafilter.nearstandard`, `Ultrafilter.InfinitesimallyClose`,
and `Ultrafilter.st`, this module develops the ordered real-germ standard-part and infinitesimal
calculus on `Filter.Germ` together with internal lower Lebesgue and Bochner set-expectations,
internal conditional expectations, and general-measure S-integrability over an ultrafilter. All
declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Ultrafilter.internalSetLIntegral`: internal lower Lebesgue set-expectation along
  an ultrafilter.
- `PaperLib.Ultrafilter.internalSetIntegral`: internal Bochner set-expectation along an ultrafilter.
- `PaperLib.MeasureTheory.internalCondExp`: coordinatewise internal conditional expectation.
- `PaperLib.Ultrafilter.IsSIntegrable`: general-measure S-integrability (finite total $L^1$ bound,
  upper-tail vanishing, and lower-tail vanishing).

## Main results

- `PaperLib.Ultrafilter.mem_nearstandard_real_iff_exists_abs_le`,
  `PaperLib.Ultrafilter.st_mono`, `PaperLib.Ultrafilter.st_abs`,
  `PaperLib.Ultrafilter.st_mul_real`, `PaperLib.Ultrafilter.infinitesimallyClose_real_iff_lt`,
  `PaperLib.Ultrafilter.infinitesimallyClose_of_le_of_le`,
  `PaperLib.Ultrafilter.infinitesimallyClose_of_abs_sub_le`: real-germ nearstandardness,
  standard-part monotonicity and multiplicativity, $\varepsilon$-bounds, and squeeze principles.
- `PaperLib.MeasureTheory.setIntegral_le_mul_measureReal_add_tail`,
  `PaperLib.Ultrafilter.isSIntegrable_iff_of_isFiniteMeasure`,
  `PaperLib.Ultrafilter.IsSIntegrable.eventually_integrable`,
  `PaperLib.Ultrafilter.isSIntegrable_iff_internalSetIntegral_lt`,
  `PaperLib.Ultrafilter.IsSIntegrable.exists_abs_internalSetIntegral_le`,
  `PaperLib.Ultrafilter.IsSIntegrable.mem_nearstandard_internalSetIntegral`: truncation-and-tail
  inequality, finite-measure upper-tail equivalence, stagewise Bochner integrability, uniform
  standard bounds, and nearstandardness of internal set-expectations.
- `PaperLib.Ultrafilter.IsSIntegrable.abs`, `PaperLib.Ultrafilter.IsSIntegrable.neg`,
  `PaperLib.Ultrafilter.IsSIntegrable.const_mul`, `PaperLib.Ultrafilter.IsSIntegrable.mono`,
  `PaperLib.Ultrafilter.IsSIntegrable.add`, `PaperLib.Ultrafilter.isSIntegrable_of_le_integrable`,
  `PaperLib.Ultrafilter.isSIntegrable_const_of_integrable`,
  `PaperLib.Ultrafilter.isSIntegrable_of_abs_le_const`,
  `PaperLib.Ultrafilter.not_isSIntegrable_const_of_measure_univ_eq_top`: closure properties,
  domination and uniform-boundedness criteria, and infinite-measure obstructions.

## References

- R. M. Anderson, *A non-standard representation for Brownian motion and Itô integration*,
  Israel J. Math. 25 (1976), 15–46, `doi:10.1007/bf02756559`.
- N. J. Cutland, *Nonstandard measure theory and its applications*, Bull. London Math. Soc. 15
  (1983), 529–589, `doi:10.1112/blms/15.6.529`.
- S. Albeverio, J. E. Fenstad, R. Høegh-Krohn, and T. Lindstrøm, *Nonstandard Methods in
  Stochastic Analysis and Mathematical Physics*, Academic Press, 1986.
- R. Goldblatt, *Lectures on the Hyperreals*, Graduate Texts in Mathematics, Springer, 1998,
  `doi:10.1007/978-1-4612-0615-6`.
- N. J. Cutland, *Loeb Measures in Practice: Recent Advances*, Lecture Notes in Mathematics,
  Springer, 2000, `doi:10.1007/b76881`.
* Emanuele Bottazzi, Mikhail G. Katz, *Infinitesimals via Cauchy sequences: Refining the
  classical equivalence*, arXiv:2106.00229 (2021) (source licensed under CC BY 4.0).
-/

public section

section RealGermStandardPart

open Filter
open scoped Topology

namespace PaperLib.Ultrafilter

open _root_.Ultrafilter

/- Explicit universe variable `u` matches `Ultrafilter.starSet` and `Ultrafilter.st`. -/
universe u

variable {I : Type u} (U : Ultrafilter I)

/-- Internal extension of a closed interval $[a, b]$ in any preordered type $G$. -/
@[simp, grind =] theorem starSet_Icc {G : Type*} [Preorder G] (a b : G) :
    U.starSet (Set.Icc a b) = Set.Icc (a : Germ (U : Filter I) G) (b : Germ (U : Filter I) G) :=
  Set.ext fun x ↦ Germ.inductionOn x fun _ ↦ by
    simp only [coe_mem_starSet, Set.mem_Icc, eventually_and]
    exact and_congr Germ.coe_le.symm Germ.coe_le.symm

/-- Internal extension of an open interval $(a, b)$ in any preordered type $G$. -/
@[simp, grind =] theorem starSet_Ioo {G : Type*} [Preorder G] (a b : G) :
    U.starSet (Set.Ioo a b) = Set.Ioo (a : Germ (U : Filter I) G) (b : Germ (U : Filter I) G) :=
  Set.ext fun x ↦ Germ.inductionOn x fun _ ↦ by
    simp only [coe_mem_starSet, Set.mem_Ioo, eventually_and]
    exact and_congr Germ.coe_lt.symm Germ.coe_lt.symm

/-- In a Hausdorff topological space $G$, infinitesimal proximity `Ultrafilter.InfinitesimallyClose`
is transitive. -/
theorem InfinitesimallyClose.trans {G : Type*} [TopologicalSpace G] [T2Space G]
    {U : Ultrafilter I} {x y z : Germ (U : Filter I) G}
    (hxy : U.InfinitesimallyClose x y) (hyz : U.InfinitesimallyClose y z) :
    U.InfinitesimallyClose x z := by
  obtain ⟨g₁, hxg₁, hyg₁⟩ := (infinitesimallyClose_iff U).mp hxy
  obtain ⟨_, hyg₂, hzg₂⟩ := (infinitesimallyClose_iff U).mp hyz
  exact (infinitesimallyClose_iff U).mpr ⟨g₁, hxg₁, eq_of_mem_monadSet U hyg₁ hyg₂ ▸ hzg₂⟩

/-- In a Hausdorff space $G$, a sequence germ $[f]_{\mathcal{U}}$ is infinitesimally close to
${}^*g$ if and only if $f$ tends to $\mathcal{N}(g)$ along $\mathcal{U}$. -/
theorem infinitesimallyClose_coe_const_iff_tendsto {G : Type*} [TopologicalSpace G] [T2Space G]
    (f : I → G) (g : G) :
    U.InfinitesimallyClose (f : Germ (U : Filter I) G) (g : Germ (U : Filter I) G) ↔
      Tendsto f U (𝓝 g) :=
  (infinitesimallyClose_const_iff_mem_monadSet U).trans (coe_mem_monadSet_iff_tendsto_nhds U f)

/-- In a Hausdorff space $G$, $x \in {}^*G$ satisfies $x \approx {}^*(\mathrm{st}(x))$ if and only
if $x \in \mathrm{NS}(G)$. -/
theorem infinitesimallyClose_st_iff {G : Type*} [TopologicalSpace G] [T2Space G]
    {x : Germ (U : Filter I) G} :
    U.InfinitesimallyClose x ((U.st x : G) : Germ (U : Filter I) G) ↔ x ∈ U.nearstandard G :=
  ⟨fun h ↦
      let ⟨_, hxg, _⟩ := (infinitesimallyClose_iff U).mp h
      mem_nearstandard_of_mem_monadSet U hxg,
    fun hx ↦ (infinitesimallyClose_const_iff_mem_monadSet U).mpr (st_mem_monadSet U hx)⟩

/-- Every real germ bounded below by ${}^*a$ and above by ${}^*b$ for standard
$a, b \in \mathbb{R}$ is nearstandard. -/
theorem mem_nearstandard_real_of_le {a b : ℝ} {x : Germ (U : Filter I) ℝ}
    (ha : (a : Germ (U : Filter I) ℝ) ≤ x) (hb : x ≤ (b : Germ (U : Filter I) ℝ)) :
    x ∈ U.nearstandard ℝ := by
  obtain ⟨_, -, hxg⟩ := isCompact_Icc.forall_mem_starSet_exists_mem_monadSet U x
    (by rw [starSet_Icc]; exact ⟨ha, hb⟩)
  exact mem_nearstandard_of_mem_monadSet U hxg

/-- Every real germ bounded in absolute value by ${}^*C$ for some $C \in \mathbb{R}$ is
nearstandard. -/
theorem mem_nearstandard_real_of_abs_le {C : ℝ} {x : Germ (U : Filter I) ℝ}
    (hC : |x| ≤ (C : Germ (U : Filter I) ℝ)) : x ∈ U.nearstandard ℝ :=
  mem_nearstandard_real_of_le U (a := -C) (abs_le.mp hC).1 (abs_le.mp hC).2

/-- A real germ $x \in {}^*\mathbb{R}$ is nearstandard if and only if there exists
$C \in \mathbb{R}$ such that $|x| \le {}^*C$. -/
theorem mem_nearstandard_real_iff_exists_abs_le {x : Germ (U : Filter I) ℝ} :
    x ∈ U.nearstandard ℝ ↔ ∃ C : ℝ, |x| ≤ (C : Germ (U : Filter I) ℝ) := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, hC⟩ ↦ mem_nearstandard_real_of_abs_le U hC⟩
  have hmem := isOpen_Ioo.monadSet_subset_starSet U
    (u := Set.Ioo (U.st x - 1) (U.st x + 1)) ⟨by linarith, by linarith⟩ (st_mem_monadSet U hx)
  rw [starSet_Ioo] at hmem
  have hlo : (-(|U.st x| + 1) : Germ (U : Filter I) ℝ) ≤
      ((U.st x - 1 : ℝ) : Germ (U : Filter I) ℝ) :=
    Germ.const_le (x := -(|U.st x| + 1)) (by linarith [neg_abs_le (U.st x)])
  have hhi : ((U.st x + 1 : ℝ) : Germ (U : Filter I) ℝ) ≤
      ((|U.st x| + 1 : ℝ) : Germ (U : Filter I) ℝ) :=
    Germ.const_le (by linarith [le_abs_self (U.st x)])
  exact ⟨|U.st x| + 1, abs_le.mpr ⟨hlo.trans hmem.1.le, hmem.2.le.trans hhi⟩⟩

/-- The standard part map `Ultrafilter.st` on nearstandard real germs is monotone. -/
theorem st_mono {x y : Germ (U : Filter I) ℝ} (hxy : x ≤ y)
    (hx : x ∈ U.nearstandard ℝ) (hy : y ∈ U.nearstandard ℝ) : U.st x ≤ U.st y := by
  by_contra hlt
  obtain ⟨m, hmy, hmx⟩ := exists_between (lt_of_not_ge hlt)
  have hxm : (m : Germ (U : Filter I) ℝ) < x := by
    rw [← Set.mem_Ioi, ← starSet_Ioi]
    exact isOpen_Ioi.monadSet_subset_starSet U hmx (st_mem_monadSet U hx)
  have hym : y < (m : Germ (U : Filter I) ℝ) := by
    rw [← Set.mem_Iio, ← starSet_Iio]
    exact isOpen_Iio.monadSet_subset_starSet U hmy (st_mem_monadSet U hy)
  exact lt_irrefl _ ((hxm.trans_le hxy).trans hym)

/-- If ${}^*a \le x$ for $x \in \mathrm{NS}(\mathbb{R})$, then $a \le \mathrm{st}(x)$. -/
theorem le_st_of_const_le {a : ℝ} {x : Germ (U : Filter I) ℝ}
    (ha : (a : Germ (U : Filter I) ℝ) ≤ x) (hx : x ∈ U.nearstandard ℝ) : a ≤ U.st x :=
  st_const U a ▸ st_mono U ha (const_mem_nearstandard U a) hx

/-- If $x \le {}^*b$ for $x \in \mathrm{NS}(\mathbb{R})$, then $\mathrm{st}(x) \le b$. -/
theorem st_le_of_le_const {b : ℝ} {x : Germ (U : Filter I) ℝ}
    (hb : x ≤ (b : Germ (U : Filter I) ℝ)) (hx : x ∈ U.nearstandard ℝ) : U.st x ≤ b :=
  st_const U b ▸ st_mono U hb hx (const_mem_nearstandard U b)

/-- Every nonnegative nearstandard real germ has nonnegative standard part. -/
theorem st_nonneg {x : Germ (U : Filter I) ℝ} (hx₀ : 0 ≤ x) (hx : x ∈ U.nearstandard ℝ) :
    0 ≤ U.st x :=
  le_st_of_const_le U (a := 0) hx₀ hx

/-- If $|x| \le {}^*C$ in ${}^*\mathbb{R}$, then $|\mathrm{st}(x)| \le C$. -/
theorem abs_st_le_of_abs_le {C : ℝ} {x : Germ (U : Filter I) ℝ}
    (hC : |x| ≤ (C : Germ (U : Filter I) ℝ)) : |U.st x| ≤ C :=
  have hx := mem_nearstandard_real_of_abs_le U hC
  abs_le.mpr ⟨le_st_of_const_le U (a := -C) (abs_le.mp hC).1 hx,
    st_le_of_le_const U (abs_le.mp hC).2 hx⟩

/-- For any nearstandard real germ $x \in \mathrm{NS}(\mathbb{R})$,
$\mathrm{st}(|x|) = |\mathrm{st}(x)|$. -/
theorem st_abs {x : Germ (U : Filter I) ℝ} (hx : x ∈ U.nearstandard ℝ) : U.st |x| = |U.st x| :=
  Germ.abs_def x ▸ st_of_mem_monadSet U
    (continuous_abs.continuousAt.map_mem_monadSet U (st_mem_monadSet U hx))

/-- If $x \in \mu(a)$ and $y \in \mu(b)$ in ${}^*\mathbb{R}$, then $x \cdot y \in \mu(a b)$. -/
theorem mul_mem_monadSet_real {a b : ℝ} {x y : Germ (U : Filter I) ℝ}
    (hx : x ∈ U.monadSet a) (hy : y ∈ U.monadSet b) : x * y ∈ U.monadSet (a * b) :=
  Germ.inductionOn₂ x y (fun fx fy hfx hfy ↦ by
    rw [← Germ.coe_mul, coe_mem_monadSet_iff_tendsto_nhds]
    exact ((coe_mem_monadSet_iff_tendsto_nhds U fx).mp hfx).mul
      ((coe_mem_monadSet_iff_tendsto_nhds U fy).mp hfy)) hx hy

/-- The product of two nearstandard real germs is nearstandard. -/
theorem mul_mem_nearstandard_real {x y : Germ (U : Filter I) ℝ}
    (hx : x ∈ U.nearstandard ℝ) (hy : y ∈ U.nearstandard ℝ) : x * y ∈ U.nearstandard ℝ :=
  mem_nearstandard_of_mem_monadSet U
    (mul_mem_monadSet_real U (st_mem_monadSet U hx) (st_mem_monadSet U hy))

/-- On nearstandard real germs, `Ultrafilter.st` preserves multiplication:
$\mathrm{st}(x y) = \mathrm{st}(x)\,\mathrm{st}(y)$. -/
theorem st_mul_real {x y : Germ (U : Filter I) ℝ}
    (hx : x ∈ U.nearstandard ℝ) (hy : y ∈ U.nearstandard ℝ) : U.st (x * y) = U.st x * U.st y :=
  st_of_mem_monadSet U (mul_mem_monadSet_real U (st_mem_monadSet U hx) (st_mem_monadSet U hy))

/-- For $c \in \mathbb{R}$ and $x \in {}^*\mathbb{R}$, $x \in \mu(c)$ if and only if
$|x - {}^*c| < {}^*\varepsilon$ for every standard $\varepsilon > 0$. -/
theorem mem_monadSet_real_iff_lt {c : ℝ} {x : Germ (U : Filter I) ℝ} :
    x ∈ U.monadSet c ↔
      ∀ ε : ℝ, 0 < ε → |x - (c : Germ (U : Filter I) ℝ)| < (ε : Germ (U : Filter I) ℝ) := by
  refine ⟨fun hx ε hε ↦ ?_, fun hε ↦ (mem_monadSet_iff U).mpr fun u hu hcu ↦ ?_⟩
  · have h := starSet_Ioo U (c - ε) (c + ε) ▸ isOpen_Ioo.monadSet_subset_starSet U
      (u := Set.Ioo (c - ε) (c + ε)) ⟨by linarith, by linarith⟩ hx
    exact abs_sub_lt_iff.mpr ⟨sub_lt_iff_lt_add'.mpr h.2, sub_lt_comm.mp h.1⟩
  · obtain ⟨ε, hε₀, hball⟩ := Metric.isOpen_iff.mp hu c hcu
    refine starSet_mono U (A := Set.Ioo (c - ε) (c + ε)) (fun y hy ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩) ?_
    obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp (hε ε hε₀)
    rw [starSet_Ioo]
    exact ⟨sub_lt_comm.mp h2, sub_lt_iff_lt_add'.mp h1⟩

/-- For $c \in \mathbb{R}$ and $x \in {}^*\mathbb{R}$, $x \approx {}^*c$ if and only if
$|x - {}^*c| < {}^*\varepsilon$ for every standard $\varepsilon > 0$. -/
theorem infinitesimallyClose_const_real_iff_lt {c : ℝ} {x : Germ (U : Filter I) ℝ} :
    U.InfinitesimallyClose x (c : Germ (U : Filter I) ℝ) ↔
      ∀ ε : ℝ, 0 < ε → |x - (c : Germ (U : Filter I) ℝ)| < (ε : Germ (U : Filter I) ℝ) :=
  (infinitesimallyClose_const_iff_mem_monadSet U).trans (mem_monadSet_real_iff_lt U)

/-- For $c \in \mathbb{R}$ and $x \in {}^*\mathbb{R}$, $x \approx {}^*c$ if and only if
$|x - {}^*c| \le {}^*\varepsilon$ for every standard $\varepsilon > 0$. -/
theorem infinitesimallyClose_const_real_iff_le {c : ℝ} {x : Germ (U : Filter I) ℝ} :
    U.InfinitesimallyClose x (c : Germ (U : Filter I) ℝ) ↔
      ∀ ε : ℝ, 0 < ε → |x - (c : Germ (U : Filter I) ℝ)| ≤ (ε : Germ (U : Filter I) ℝ) :=
  (infinitesimallyClose_const_real_iff_lt U).trans ⟨fun h ε hε ↦ (h ε hε).le,
    fun h ε hε ↦ (h (ε / 2) (half_pos hε)).trans_lt (Germ.const_lt (half_lt_self hε))⟩

/-- Strict $\varepsilon$-bound characterization of $x \approx y$ for $x \in \mathrm{NS}(\mathbb{R})$
and any $y \in {}^*\mathbb{R}$. -/
theorem infinitesimallyClose_real_iff_lt {x y : Germ (U : Filter I) ℝ}
    (hx : x ∈ U.nearstandard ℝ) :
    U.InfinitesimallyClose x y ↔
      ∀ ε : ℝ, 0 < ε → |x - y| < (ε : Germ (U : Filter I) ℝ) := by
  have hzero : ((0 : ℝ) : Germ (U : Filter I) ℝ) = 0 := rfl
  refine ⟨fun h ε hε ↦ ?_,
    fun hε ↦ (infinitesimallyClose_iff U).mpr ⟨U.st x, st_mem_monadSet U hx, ?_⟩⟩
  · obtain ⟨g, hxg, hyg⟩ := (infinitesimallyClose_iff U).mp h
    have hsub : x - y ∈ U.monadSet 0 := sub_self g ▸ sub_mem_monadSet U hxg hyg
    have hlt := (mem_monadSet_real_iff_lt U (c := 0) (x := x - y)).mp hsub ε hε
    rwa [hzero, sub_zero] at hlt
  · have hdiff : y - x ∈ U.monadSet 0 := (mem_monadSet_real_iff_lt U).mpr fun ε hε₀ ↦ by
      rw [hzero, sub_zero, abs_sub_comm]
      exact hε ε hε₀
    have hadd : x + (y - x) ∈ U.monadSet (U.st x + 0) :=
      add_mem_monadSet U (st_mem_monadSet U hx) hdiff
    rwa [add_sub_cancel, add_zero] at hadd

/-- Non-strict $\varepsilon$-bound characterization of $x \approx y$ for
$x \in \mathrm{NS}(\mathbb{R})$ and any $y \in {}^*\mathbb{R}$. -/
theorem infinitesimallyClose_real_iff_le {x y : Germ (U : Filter I) ℝ}
    (hx : x ∈ U.nearstandard ℝ) :
    U.InfinitesimallyClose x y ↔
      ∀ ε : ℝ, 0 < ε → |x - y| ≤ (ε : Germ (U : Filter I) ℝ) :=
  (infinitesimallyClose_real_iff_lt U hx).trans ⟨fun h ε hε ↦ (h ε hε).le,
    fun h ε hε ↦ (h (ε / 2) (half_pos hε)).trans_lt (Germ.const_lt (half_lt_self hε))⟩

/-- Order squeeze principle on ${}^*\mathbb{R}$: if $a \le x \le b$ and $a \approx b$, then
$a \approx x$. -/
theorem infinitesimallyClose_of_le_of_le {a x b : Germ (U : Filter I) ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (hab : U.InfinitesimallyClose a b) :
    U.InfinitesimallyClose a x := by
  obtain ⟨g, hag, hbg⟩ := (infinitesimallyClose_iff U).mp hab
  have ha : a ∈ U.nearstandard ℝ := mem_nearstandard_of_mem_monadSet U hag
  refine (infinitesimallyClose_real_iff_le U ha).mpr fun ε hε ↦ ?_
  have hab' := (infinitesimallyClose_real_iff_le U ha).mp
    ((infinitesimallyClose_iff U).mpr ⟨g, hag, hbg⟩) ε hε
  have h1 : |a - x| = x - a := abs_sub_comm a x ▸ abs_of_nonneg (sub_nonneg.mpr hax)
  have h2 : |a - b| = b - a := abs_sub_comm a b ▸ abs_of_nonneg (sub_nonneg.mpr (hax.trans hxb))
  exact h1.trans_le ((sub_le_sub_right hxb a).trans (h2.symm.trans_le hab'))

/-- Metric squeeze principle on ${}^*\mathbb{R}$: if $x \in \mathrm{NS}(\mathbb{R})$ and
$|x - y| \le d$ with $d \approx 0$, then $x \approx y$. -/
theorem infinitesimallyClose_of_abs_sub_le {x y d : Germ (U : Filter I) ℝ}
    (hx : x ∈ U.nearstandard ℝ) (hd : |x - y| ≤ d) (hd0 : U.InfinitesimallyClose d 0) :
    U.InfinitesimallyClose x y := by
  have hzero : ((0 : ℝ) : Germ (U : Filter I) ℝ) = 0 := rfl
  refine (infinitesimallyClose_real_iff_le U hx).mpr fun ε hε ↦ ?_
  have hd_eps := (infinitesimallyClose_const_real_iff_le U (c := 0)).mp (hzero ▸ hd0) ε hε
  rw [hzero, sub_zero] at hd_eps
  exact hd.trans ((le_abs_self d).trans hd_eps)

end PaperLib.Ultrafilter

end RealGermStandardPart

section MeasureTheoryTailEstimate

open MeasureTheory

namespace PaperLib.MeasureTheory

/-- Truncation-and-tail inequality $\int_B f\,d\nu \le k\,\nu(B) + \int_{\{f \ge k\}} f\,d\nu$
for any nonnegative measurable $\nu$-integrable function $f : \alpha \to \mathbb{R}$ over a finite
measure $\nu$. -/
theorem setIntegral_le_mul_measureReal_add_tail {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] {f : α → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f ν)
    {k : ℝ} (hk : 0 ≤ k) (B : Set α) :
    ∫ ω in B, f ω ∂ν ≤ k * ν.real B + ∫ ω in {ω | k ≤ f ω}, f ω ∂ν := by
  let T : Set α := {ω | k ≤ f ω}
  have hT : MeasurableSet T := measurableSet_le measurable_const hf_meas
  have h1 : ∫ ω in B, f ω ∂ν ≤ ∫ ω in B, (k + T.indicator f ω) ∂ν :=
    integral_mono hf_int.integrableOn ((integrable_const k).add (hf_int.indicator hT).integrableOn)
      fun ω ↦ by
        by_cases hω : ω ∈ T
        · rw [Set.indicator_of_mem hω]; linarith
        · rw [Set.indicator_of_notMem hω]
          have hlt : f ω < k := lt_of_not_ge hω
          linarith
  rw [integral_add (integrable_const k) (hf_int.indicator hT).integrableOn, setIntegral_const,
    smul_eq_mul, mul_comm] at h1
  have h3 : ∫ ω in B, T.indicator f ω ∂ν ≤ ∫ ω in T, f ω ∂ν :=
    (setIntegral_le_integral (hf_int.indicator hT)
      (ae_of_all ν fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) ω)).trans_eq
      (integral_indicator hT)
  linarith

end PaperLib.MeasureTheory

end MeasureTheoryTailEstimate

section InternalSetExpectations

open Filter MeasureTheory
open scoped ENNReal Topology

namespace PaperLib.Ultrafilter

open _root_.Ultrafilter

/- Explicit universe variables `u` and `v` decouple the index type `I` from the sample space `α`. -/
universe u v

variable {I : Type u} (U : Ultrafilter I) {α : Type v} [MeasurableSpace α] (ν : Measure α)

/-- The internal lower Lebesgue set-expectation of $X = (X_i)_{i \in I}$ over
$S = (S_i)_{i \in I}$ with respect to $\nu$ along $\mathcal{U}$, represented stagewise by
$i \mapsto \int_{S_i}^- \mathrm{ofReal}(X_i(\omega))\,d\nu(\omega) \in [0, \infty]$. -/
@[expose] noncomputable def internalSetLIntegral (X : I → α → ℝ) (S : I → Set α) :
    Germ (U : Filter I) ℝ≥0∞ :=
  ((fun i ↦ ∫⁻ ω in S i, ENNReal.ofReal (X i ω) ∂ν) : Germ (U : Filter I) ℝ≥0∞)

/-- Definitional unfolding of `PaperLib.Ultrafilter.internalSetLIntegral`. -/
@[grind =] lemma internalSetLIntegral_def (X : I → α → ℝ) (S : I → Set α) :
    internalSetLIntegral U ν X S =
      ((fun i ↦ ∫⁻ ω in S i, ENNReal.ofReal (X i ω) ∂ν) : Germ (U : Filter I) ℝ≥0∞) := rfl

/-- Over the empty set, `PaperLib.Ultrafilter.internalSetLIntegral` vanishes identically. -/
@[simp, grind =] lemma internalSetLIntegral_empty (X : I → α → ℝ) :
    internalSetLIntegral U ν X (fun _ ↦ ∅) = 0 := by
  rw [internalSetLIntegral_def]
  simp only [Measure.restrict_empty, lintegral_zero_measure]
  rfl

/-- The internal Bochner set-expectation of $X = (X_i)_{i \in I}$ over $S = (S_i)_{i \in I}$ with
respect to $\nu$ along $\mathcal{U}$, represented stagewise by
$i \mapsto \int_{\omega \in S_i} X_i(\omega)\,d\nu(\omega) \in \mathbb{R}$. -/
@[expose] noncomputable def internalSetIntegral (X : I → α → ℝ) (S : I → Set α) :
    Germ (U : Filter I) ℝ :=
  ((fun i ↦ ∫ ω in S i, X i ω ∂ν) : Germ (U : Filter I) ℝ)

/-- Definitional unfolding of `PaperLib.Ultrafilter.internalSetIntegral`. -/
@[grind =] lemma internalSetIntegral_def (X : I → α → ℝ) (S : I → Set α) :
    internalSetIntegral U ν X S = ((fun i ↦ ∫ ω in S i, X i ω ∂ν) : Germ (U : Filter I) ℝ) := rfl

/-- The internal Bochner set-expectation of the zero family vanishes identically. -/
@[simp, grind =] lemma internalSetIntegral_zero (S : I → Set α) :
    internalSetIntegral U ν (fun _ _ ↦ 0) S = 0 := by
  rw [internalSetIntegral_def]
  simp only [integral_zero]
  rfl

/-- Over the empty set, `PaperLib.Ultrafilter.internalSetIntegral` vanishes identically. -/
@[simp, grind =] theorem internalSetIntegral_empty (X : I → α → ℝ) :
    internalSetIntegral U ν X (fun _ ↦ ∅) = 0 := by
  rw [internalSetIntegral_def]
  simp only [Measure.restrict_empty, integral_zero_measure]
  rfl

/-- Over any $\nu$-null set $N \subseteq \alpha$, `PaperLib.Ultrafilter.internalSetIntegral`
vanishes identically. -/
theorem internalSetIntegral_of_measure_zero (X : I → α → ℝ) {N : Set α} (hN : ν N = 0) :
    internalSetIntegral U ν X (fun _ ↦ N) = 0 := by
  rw [internalSetIntegral_def]
  simp only [Measure.restrict_eq_zero.mpr hN, integral_zero_measure]
  rfl

/-- Nonnegativity of `PaperLib.Ultrafilter.internalSetIntegral` for internally nonnegative
families. -/
theorem internalSetIntegral_nonneg {X : I → α → ℝ}
    (hX : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (S : I → Set α) :
    0 ≤ internalSetIntegral U ν X S :=
  Germ.coe_le.mpr (hX.mono fun _ hi ↦ setIntegral_nonneg_of_ae (ae_of_all ν hi))

/-- Monotonicity of `PaperLib.Ultrafilter.internalSetIntegral` in the domain set for internally
nonnegative and Bochner-integrable families. -/
theorem internalSetIntegral_mono_set {X : I → α → ℝ}
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω)
    (hX_int : ∀ᶠ i in (U : Filter I), Integrable (X i) ν)
    {S T : I → Set α} (hST : ∀ᶠ i in (U : Filter I), S i ⊆ T i) :
    internalSetIntegral U ν X S ≤ internalSetIntegral U ν X T :=
  Germ.coe_le.mpr (((hX_nn.and hX_int).and hST).mono fun _ ⟨⟨hnn, hint⟩, hsub⟩ ↦
    setIntegral_mono_set hint.integrableOn (ae_of_all _ hnn) (ae_of_all _ fun _ h ↦ hsub h))

/-- Finite additivity of `PaperLib.Ultrafilter.internalSetIntegral` over internally disjoint
families when the second family is measurable $\mathcal{U}$-almost everywhere. -/
theorem internalSetIntegral_union {X : I → α → ℝ}
    (hX_int : ∀ᶠ i in (U : Filter I), Integrable (X i) ν)
    {S T : I → Set α} (hdisj : ∀ᶠ i in (U : Filter I), Disjoint (S i) (T i))
    (hT : ∀ᶠ i in (U : Filter I), MeasurableSet (T i)) :
    internalSetIntegral U ν X (fun i ↦ S i ∪ T i) =
      internalSetIntegral U ν X S + internalSetIntegral U ν X T := by
  rw [internalSetIntegral_def, internalSetIntegral_def, internalSetIntegral_def, ← Germ.coe_add]
  exact Germ.coe_eq.mpr (((hX_int.and hdisj).and hT).mono fun _ ⟨⟨hint, hd⟩, hTm⟩ ↦
    setIntegral_union hd hTm hint.integrableOn hint.integrableOn)

/-- A family $X = (X_i)_{i \in I}$ is S-integrable with respect to a general measure $\nu$ along
$\mathcal{U}$ if it has bounded total internal $L^1$ norm, vanishing upper tails, and vanishing
lower tails in ${}^*[0, \infty]$. Over a finite measure space, the upper-tail condition alone is
equivalent (`PaperLib.Ultrafilter.isSIntegrable_iff_of_isFiniteMeasure`). -/
structure IsSIntegrable (X : I → α → ℝ) : Prop where
  /-- There exists a standard real $C \in \mathbb{R}$ bounding the total internal lower Lebesgue
  integral of $|X|$ over $\alpha$. -/
  exists_internalSetLIntegral_univ_le :
    ∃ C : ℝ, internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun _ ↦ Set.univ) ≤
      (ENNReal.ofReal C : Germ (U : Filter I) ℝ≥0∞)
  /-- Upper-tail vanishing: for every standard $\varepsilon > 0$ there exists $k \in \mathbb{R}$
  such that the internal lower Lebesgue integral of $|X|$ over $\{|X_i| \ge k\}$ is strictly less
  than ${}^*\varepsilon$. -/
  upper_tail_lt : ∀ ε : ℝ, 0 < ε → ∃ k : ℝ,
    internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun i ↦ {ω | k ≤ |X i ω|}) <
      (ENNReal.ofReal ε : Germ (U : Filter I) ℝ≥0∞)
  /-- Lower-tail vanishing: for every standard $\varepsilon > 0$ there exists $\delta > 0$ such
  that the internal lower Lebesgue integral of $|X|$ over $\{|X_i| \le \delta\}$ is strictly less
  than ${}^*\varepsilon$. -/
  lower_tail_lt : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun i ↦ {ω | |X i ω| ≤ δ}) <
      (ENNReal.ofReal ε : Germ (U : Filter I) ℝ≥0∞)

/-- Unfolding characterization of `PaperLib.Ultrafilter.IsSIntegrable`. -/
@[grind =] lemma isSIntegrable_iff {ν : Measure α} {X : I → α → ℝ} :
    IsSIntegrable U ν X ↔
      (∃ C : ℝ, internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun _ ↦ Set.univ) ≤
        (ENNReal.ofReal C : Germ (U : Filter I) ℝ≥0∞)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ k : ℝ,
        internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun i ↦ {ω | k ≤ |X i ω|}) <
          (ENNReal.ofReal ε : Germ (U : Filter I) ℝ≥0∞)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun i ↦ {ω | |X i ω| ≤ δ}) <
          (ENNReal.ofReal ε : Germ (U : Filter I) ℝ≥0∞)) :=
  ⟨fun h ↦ ⟨h.exists_internalSetLIntegral_univ_le, h.upper_tail_lt, h.lower_tail_lt⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Direct lower Lebesgue characterization of `PaperLib.Ultrafilter.IsSIntegrable` when
$X \ge 0$ holds $\mathcal{U}$-almost everywhere. -/
theorem isSIntegrable_iff_of_eventually_nonneg {ν : Measure α} {X : I → α → ℝ}
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) :
    IsSIntegrable U ν X ↔
      (∃ C : ℝ, internalSetLIntegral U ν X (fun _ ↦ Set.univ) ≤
        (ENNReal.ofReal C : Germ (U : Filter I) ℝ≥0∞)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ k : ℝ,
        internalSetLIntegral U ν X (fun i ↦ {ω | k ≤ X i ω}) <
          (ENNReal.ofReal ε : Germ (U : Filter I) ℝ≥0∞)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        internalSetLIntegral U ν X (fun i ↦ {ω | X i ω ≤ δ}) <
          (ENNReal.ofReal ε : Germ (U : Filter I) ℝ≥0∞)) := by
  have heq_univ :
      internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun _ ↦ Set.univ) =
        internalSetLIntegral U ν X (fun _ ↦ Set.univ) :=
    Germ.coe_eq.mpr (hX_nn.mono fun i hi ↦ by
      simp_rw [show ∀ ω, |X i ω| = X i ω from fun ω ↦ abs_of_nonneg (hi ω)])
  have heq_up : ∀ k : ℝ,
      internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun i ↦ {ω | k ≤ |X i ω|}) =
        internalSetLIntegral U ν X (fun i ↦ {ω | k ≤ X i ω}) := fun k ↦
    Germ.coe_eq.mpr (hX_nn.mono fun i hi ↦ by
      simp_rw [show ∀ ω, |X i ω| = X i ω from fun ω ↦ abs_of_nonneg (hi ω)])
  have heq_lo : ∀ δ : ℝ,
      internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun i ↦ {ω | |X i ω| ≤ δ}) =
        internalSetLIntegral U ν X (fun i ↦ {ω | X i ω ≤ δ}) := fun δ ↦
    Germ.coe_eq.mpr (hX_nn.mono fun i hi ↦ by
      simp_rw [show ∀ ω, |X i ω| = X i ω from fun ω ↦ abs_of_nonneg (hi ω)])
  simp_rw [isSIntegrable_iff, heq_univ, heq_up, heq_lo]

private lemma setLIntegral_le_mul_measure_of_forall_le {ν : Measure α} {s : Set α}
    {f : α → ℝ≥0∞} {c : ℝ≥0∞} (hf : ∀ ω ∈ s, f ω ≤ c) :
    ∫⁻ ω in s, f ω ∂ν ≤ c * ν s := by
  rw [lintegral_eq_nnreal]
  refine iSup₂_le fun φ hφ ↦ ?_
  let ψ : SimpleFunc α ℝ≥0∞ := φ.map ENNReal.ofNNReal
  change ψ.lintegral (ν.restrict s) ≤ c * ν s
  have hsum : ψ.lintegral (ν.restrict s) ≤ ∑ x ∈ ψ.range, c * (ν.restrict s) (ψ ⁻¹' {x}) := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hne : (ψ ⁻¹' {x} ∩ s).Nonempty
    · obtain ⟨ω, hx, hωs⟩ := hne
      have hx_eq : ψ ω = x := hx
      have hxc : x ≤ c := hx_eq ▸ (le_trans (hφ ω) (hf ω hωs))
      exact by gcongr
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : (ν.restrict s) (ψ ⁻¹' {x}) = 0 := by
        rw [Measure.restrict_apply (ψ.measurableSet_fiber x), hne, measure_empty]
      simp [h0]
  have hsum_meas : (∑ x ∈ ψ.range, (ν.restrict s) (ψ ⁻¹' {x})) =
      (ν.restrict s) (⋃ x ∈ ψ.range, ψ ⁻¹' {x}) := by
    rw [measure_biUnion_finset]
    · intro x _ y _ hxy
      refine Set.disjoint_left.mpr fun ω hωx hωy ↦ hxy ?_
      exact (Set.mem_singleton_iff.mp hωx).symm.trans (Set.mem_singleton_iff.mp hωy)
    · intro x _
      exact ψ.measurableSet_fiber x
  have huniv : (⋃ x ∈ ψ.range, ψ ⁻¹' {x}) = Set.univ := Set.eq_univ_of_forall fun ω ↦
    Set.mem_biUnion (ψ.mem_range_self ω) rfl
  refine hsum.trans ?_
  rw [← Finset.mul_sum, hsum_meas, huniv, Measure.restrict_apply_univ]

private lemma measure_le_restrict_compl_add_restrict (ν : Measure α) (t : Set α) :
    ν ≤ ν.restrict tᶜ + ν.restrict t := Measure.le_iff.mpr fun A hA ↦ by
  rw [add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA]
  have hsub : A ⊆ (A ∩ tᶜ) ∪ (A ∩ t) := fun ω hωA ↦ by
    by_cases hωt : ω ∈ t
    · exact Or.inr ⟨hωA, hωt⟩
    · exact Or.inl ⟨hωA, hωt⟩
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma measure_restrict_le_inter_add (ν : Measure α) (s t : Set α) :
    ν.restrict s ≤ ν.restrict (s ∩ t) + ν.restrict (s ∩ tᶜ) := by
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  rw [add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA,
    Measure.restrict_apply hA]
  have hsub : A ∩ s ⊆ (A ∩ (s ∩ t)) ∪ (A ∩ (s ∩ tᶜ)) := fun ω ⟨hAω, hsω⟩ ↦ by
    by_cases htω : ω ∈ t
    · exact Or.inl ⟨hAω, hsω, htω⟩
    · exact Or.inr ⟨hAω, hsω, htω⟩
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Over a finite measure space `[IsFiniteMeasure ν]`, `PaperLib.Ultrafilter.IsSIntegrable` is
equivalent to the upper-tail condition alone. -/
theorem isSIntegrable_iff_of_isFiniteMeasure {ν : Measure α} [IsFiniteMeasure ν]
    {X : I → α → ℝ} :
    IsSIntegrable U ν X ↔ ∀ ε : ℝ, 0 < ε → ∃ k : ℝ,
      internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun i ↦ {ω | k ≤ |X i ω|}) <
        (ENNReal.ofReal ε : Germ (U : Filter I) ℝ≥0∞) := by
  refine ⟨fun h ↦ h.upper_tail_lt, fun hup ↦ ⟨?_, hup, ?_⟩⟩
  · obtain ⟨k, hk⟩ := hup 1 zero_lt_one
    refine ⟨max k 0 * ν.real Set.univ + 1, Germ.coe_le.mpr ((Germ.coe_lt.mp hk).mono fun i hi ↦ ?_)⟩
    dsimp only at hi ⊢
    let T : Set α := {ω | k ≤ |X i ω|}
    calc
      ∫⁻ ω in Set.univ, ENNReal.ofReal |X i ω| ∂ν
        = ∫⁻ ω, ENNReal.ofReal |X i ω| ∂ν := by rw [Measure.restrict_univ]
      _ ≤ ∫⁻ ω, ENNReal.ofReal |X i ω| ∂(ν.restrict Tᶜ + ν.restrict T) :=
          lintegral_mono' (measure_le_restrict_compl_add_restrict ν T) le_rfl
      _ = ∫⁻ ω in Tᶜ, ENNReal.ofReal |X i ω| ∂ν + ∫⁻ ω in T, ENNReal.ofReal |X i ω| ∂ν :=
          lintegral_add_measure _ _ _
      _ ≤ ENNReal.ofReal (max k 0) * ν Tᶜ + ENNReal.ofReal 1 := by
          refine add_le_add ?_ hi.le
          exact setLIntegral_le_mul_measure_of_forall_le fun ω hω ↦
            ENNReal.ofReal_le_ofReal ((lt_of_not_ge hω).le.trans (le_max_left k 0))
      _ ≤ ENNReal.ofReal (max k 0) * ν Set.univ + ENNReal.ofReal 1 := by
          gcongr
          exact Set.subset_univ _
      _ = ENNReal.ofReal (max k 0 * ν.real Set.univ + 1) := by
          have hν_univ : ν Set.univ = ENNReal.ofReal (ν.real Set.univ) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)]
          rw [hν_univ, ← ENNReal.ofReal_mul (le_max_right k 0),
            ← ENNReal.ofReal_add (mul_nonneg (le_max_right k 0) measureReal_nonneg) zero_le_one]
  · intro ε hε
    let δ : ℝ := ε / (2 * (ν.real Set.univ + 1))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, Germ.coe_lt.mpr (Eventually.of_forall fun i ↦ ?_)⟩
    calc
      ∫⁻ ω in {ω | |X i ω| ≤ δ}, ENNReal.ofReal |X i ω| ∂ν
        ≤ ENNReal.ofReal δ * ν {ω | |X i ω| ≤ δ} :=
          setLIntegral_le_mul_measure_of_forall_le fun _ hω ↦ ENNReal.ofReal_le_ofReal hω
      _ ≤ ENNReal.ofReal δ * ν Set.univ := by
          gcongr
          exact Set.subset_univ _
      _ = ENNReal.ofReal (δ * ν.real Set.univ) := by
          have hν_univ : ν Set.univ = ENNReal.ofReal (ν.real Set.univ) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)]
          rw [hν_univ, ← ENNReal.ofReal_mul hδ.le]
      _ < ENNReal.ofReal ε := by
          refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
          have h1 : ν.real Set.univ < ν.real Set.univ + 1 := lt_add_one _
          have h2 : δ * ν.real Set.univ ≤ ε / 2 := by
            have hle : ν.real Set.univ / (ν.real Set.univ + 1) ≤ 1 :=
              (div_le_one (by positivity)).mpr h1.le
            calc
              δ * ν.real Set.univ = (ε / 2) * (ν.real Set.univ / (ν.real Set.univ + 1)) := by
                have hpos : 0 < ν.real Set.univ + 1 := by positivity
                dsimp [δ]
                field_simp
              _ ≤ (ε / 2) * 1 := by gcongr
              _ = ε / 2 := mul_one _
          linarith

/-- Any S-integrable family over a general measure $\nu$ whose stages are measurable
$\mathcal{U}$-almost everywhere is Bochner $\nu$-integrable $\mathcal{U}$-almost everywhere. -/
theorem IsSIntegrable.eventually_integrable {ν : Measure α} {U : Ultrafilter I}
    {X : I → α → ℝ} (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_sint : IsSIntegrable U ν X) : ∀ᶠ i in (U : Filter I), Integrable (X i) ν := by
  obtain ⟨C, hC⟩ := hX_sint.exists_internalSetLIntegral_univ_le
  refine (hX_meas.and (Germ.coe_le.mp hC)).mono fun i ⟨hmeas, hbdd⟩ ↦
    ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have heq : (∫⁻ ω, ‖X i ω‖ₑ ∂ν) = ∫⁻ ω in Set.univ, ENNReal.ofReal |X i ω| ∂ν := by
    rw [Measure.restrict_univ]
    exact lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal_abs _
  rw [heq]
  exact hbdd.trans_lt ENNReal.ofReal_lt_top

/-- Bochner tail characterization of `PaperLib.Ultrafilter.IsSIntegrable` over a finite measure
space for families that are nonnegative and Bochner $\nu$-integrable $\mathcal{U}$-almost
everywhere. -/
theorem isSIntegrable_iff_internalSetIntegral_lt {ν : Measure α} [IsFiniteMeasure ν]
    {X : I → α → ℝ} (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω)
    (hX_int : ∀ᶠ i in (U : Filter I), Integrable (X i) ν) :
    IsSIntegrable U ν X ↔ ∀ ε : ℝ, 0 < ε → ∃ k : ℝ,
      internalSetIntegral U ν X (fun i ↦ {ω | k ≤ X i ω}) < (ε : Germ (U : Filter I) ℝ) := by
  rw [isSIntegrable_iff_of_isFiniteMeasure]
  have heq : ∀ k : ℝ,
      internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun i ↦ {ω | k ≤ |X i ω|}) =
        internalSetLIntegral U ν X (fun i ↦ {ω | k ≤ X i ω}) := fun k ↦
    Germ.coe_eq.mpr (hX_nn.mono fun i hi ↦ by
      simp_rw [show ∀ ω, |X i ω| = X i ω from fun ω ↦ abs_of_nonneg (hi ω)])
  simp_rw [heq]
  have hbridge : ∀ k : ℝ, ∀ᶠ i in (U : Filter I),
      ∫⁻ ω in {ω | k ≤ X i ω}, ENNReal.ofReal (X i ω) ∂ν =
        ENNReal.ofReal (∫ ω in {ω | k ≤ X i ω}, X i ω ∂ν) := fun k ↦
    (hX_nn.and hX_int).mono fun _ ⟨hnn, hint⟩ ↦
      (ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ hnn)).symm
  exact ⟨fun h ε hε ↦ let ⟨k, hk⟩ := h ε hε; ⟨k, Germ.coe_lt.mpr
      (((Germ.coe_lt.mp hk).and (hbridge k)).mono fun _ ⟨hki, hbi⟩ ↦
        (ENNReal.ofReal_lt_ofReal_iff hε).mp (hbi ▸ hki))⟩,
    fun h ε hε ↦ let ⟨k, hk⟩ := h ε hε; ⟨k, Germ.coe_lt.mpr
      (((Germ.coe_lt.mp hk).and (hbridge k)).mono fun _ ⟨hki, hbi⟩ ↦
        hbi.symm ▸ (ENNReal.ofReal_lt_ofReal_iff hε).mpr hki)⟩⟩

/-- Uniform standard bound on internal Bochner set-expectations for S-integrable families over a
general measure $\nu$. -/
theorem IsSIntegrable.exists_abs_internalSetIntegral_le {ν : Measure α}
    {U : Ultrafilter I} {X : I → α → ℝ} (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_sint : IsSIntegrable U ν X) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : I → Set α, |internalSetIntegral U ν X S| ≤ (C : Germ (U : Filter I) ℝ) := by
  obtain ⟨C₀, hC₀⟩ := hX_sint.exists_internalSetLIntegral_univ_le
  have hX_int := hX_sint.eventually_integrable hX_meas
  refine ⟨max C₀ 0, le_max_right C₀ 0, fun S ↦ ?_⟩
  rw [internalSetIntegral_def, Germ.abs_def, Germ.map_coe]
  refine Germ.coe_le.mpr ((hX_int.and (Germ.coe_le.mp hC₀)).mono fun i ⟨hint, hbdd⟩ ↦ ?_)
  dsimp only [Function.comp_apply] at hbdd ⊢
  have h1 : |∫ ω in S i, X i ω ∂ν| ≤ ∫ ω in S i, |X i ω| ∂ν := abs_integral_le_integral_abs
  have h2 : ∫ ω in S i, |X i ω| ∂ν ≤ ∫ ω, |X i ω| ∂ν :=
    setIntegral_le_integral hint.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  have h3 : ∫ ω, |X i ω| ∂ν ≤ max C₀ 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      hint.abs.aestronglyMeasurable]
    calc
      (∫⁻ ω, ENNReal.ofReal |X i ω| ∂ν).toReal
        ≤ (ENNReal.ofReal (max C₀ 0)).toReal := by
            refine ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne ?_
            rw [← Measure.restrict_univ (μ := ν)]
            exact hbdd.trans (ENNReal.ofReal_le_ofReal (le_max_left C₀ 0))
      _ = max C₀ 0 := ENNReal.toReal_ofReal (le_max_right C₀ 0)
  exact h1.trans (h2.trans h3)

/-- Nearstandardness of internal Bochner set-expectations for S-integrable families over a general
measure $\nu$. -/
theorem IsSIntegrable.mem_nearstandard_internalSetIntegral {ν : Measure α}
    {U : Ultrafilter I} {X : I → α → ℝ} (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_sint : IsSIntegrable U ν X) (S : I → Set α) :
    internalSetIntegral U ν X S ∈ U.nearstandard ℝ := by
  obtain ⟨_, -, hC⟩ := hX_sint.exists_abs_internalSetIntegral_le hX_meas
  exact mem_nearstandard_real_of_abs_le U (hC S)

/-- S-integrability is preserved under taking pointwise absolute values. -/
theorem IsSIntegrable.abs {ν : Measure α} {U : Ultrafilter I} {X : I → α → ℝ}
    (hX : IsSIntegrable U ν X) : IsSIntegrable U ν (fun i ω ↦ |X i ω|) := by
  simpa [isSIntegrable_iff, abs_abs] using hX

/-- S-integrability is preserved under negation. -/
theorem IsSIntegrable.neg {ν : Measure α} {U : Ultrafilter I} {X : I → α → ℝ}
    (hX : IsSIntegrable U ν X) : IsSIntegrable U ν (fun i ω ↦ -X i ω) := by
  simpa [isSIntegrable_iff, abs_neg] using hX

/-- S-integrability is preserved under scaling by a standard real constant $c \in \mathbb{R}$. -/
theorem IsSIntegrable.const_mul {ν : Measure α} {U : Ultrafilter I} {X : I → α → ℝ}
    (hX : IsSIntegrable U ν X) (c : ℝ) : IsSIntegrable U ν (fun i ω ↦ c * X i ω) := by
  by_cases hc : c = 0
  · subst hc
    refine ⟨⟨0, Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ by simp)⟩, ?_, ?_⟩
    · intro ε hε
      refine ⟨1, Germ.coe_lt.mpr (Eventually.of_forall fun _ ↦ ?_)⟩
      simp [ENNReal.ofReal_pos.mpr hε]
    · intro ε hε
      refine ⟨1, zero_lt_one, Germ.coe_lt.mpr (Eventually.of_forall fun _ ↦ ?_)⟩
      simp [ENNReal.ofReal_pos.mpr hε]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hX.exists_internalSetLIntegral_univ_le
      refine ⟨|c| * max C 0, Germ.coe_le.mpr ((Germ.coe_le.mp hC).mono fun i hi ↦ ?_)⟩
      dsimp only at hi ⊢
      have hmul : ∀ ω, ENNReal.ofReal |c * X i ω| = ENNReal.ofReal |c| * ENNReal.ofReal |X i ω| :=
        fun ω ↦ by rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
      simp_rw [hmul, lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
      rw [ENNReal.ofReal_mul (abs_nonneg c)]
      exact mul_le_mul_right (hi.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))) _
    · intro ε hε
      obtain ⟨k, hk⟩ := hX.upper_tail_lt (ε / |c|) (div_pos hε hc_pos)
      refine ⟨|c| * k, Germ.coe_lt.mpr ((Germ.coe_lt.mp hk).mono fun i hi ↦ ?_)⟩
      dsimp only at hi ⊢
      have hset : {ω | |c| * k ≤ |c * X i ω|} = {ω | k ≤ |X i ω|} := by
        ext ω
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, abs_mul, mul_le_mul_iff_right₀ hc_pos]
      have hmul : ∀ ω, ENNReal.ofReal |c * X i ω| = ENNReal.ofReal |c| * ENNReal.ofReal |X i ω| :=
        fun ω ↦ by rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
      simp_rw [hset, hmul, lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
      have hne : ENNReal.ofReal |c| ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
      calc
        ENNReal.ofReal |c| * ∫⁻ ω in {ω | k ≤ |X i ω|}, ENNReal.ofReal |X i ω| ∂ν
          < ENNReal.ofReal |c| * ENNReal.ofReal (ε / |c|) :=
            ENNReal.mul_lt_mul_right hne ENNReal.ofReal_lt_top.ne hi
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_mul hc_pos.le, mul_div_cancel₀ _ hc_pos.ne']
    · intro ε hε
      obtain ⟨δ, hδ, hlo⟩ := hX.lower_tail_lt (ε / |c|) (div_pos hε hc_pos)
      refine ⟨|c| * δ, mul_pos hc_pos hδ,
        Germ.coe_lt.mpr ((Germ.coe_lt.mp hlo).mono fun i hi ↦ ?_)⟩
      dsimp only at hi ⊢
      have hset : {ω | |c * X i ω| ≤ |c| * δ} = {ω | |X i ω| ≤ δ} := by
        ext ω
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, abs_mul, mul_le_mul_iff_right₀ hc_pos]
      have hmul : ∀ ω, ENNReal.ofReal |c * X i ω| = ENNReal.ofReal |c| * ENNReal.ofReal |X i ω| :=
        fun ω ↦ by rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
      simp_rw [hset, hmul, lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
      have hne : ENNReal.ofReal |c| ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
      calc
        ENNReal.ofReal |c| * ∫⁻ ω in {ω | |X i ω| ≤ δ}, ENNReal.ofReal |X i ω| ∂ν
          < ENNReal.ofReal |c| * ENNReal.ofReal (ε / |c|) :=
            ENNReal.mul_lt_mul_right hne ENNReal.ofReal_lt_top.ne hi
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_mul hc_pos.le, mul_div_cancel₀ _ hc_pos.ne']

/-- Monotonicity of `PaperLib.Ultrafilter.IsSIntegrable`: if $Y$ is S-integrable and
$\mathcal{U}$-almost everywhere measurable, and $|X_i| \le |Y_i|$ holds pointwise
$\mathcal{U}$-almost everywhere, then $X$ is S-integrable. -/
theorem IsSIntegrable.mono {ν : Measure α} {U : Ultrafilter I} {X Y : I → α → ℝ}
    (hY_meas : ∀ᶠ i in (U : Filter I), Measurable (Y i))
    (hle : ∀ᶠ i in (U : Filter I), ∀ ω, |X i ω| ≤ |Y i ω|)
    (hY : IsSIntegrable U ν Y) : IsSIntegrable U ν X := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hY.exists_internalSetLIntegral_univ_le
    refine ⟨C, Germ.coe_le.mpr ((hle.and (Germ.coe_le.mp hC)).mono fun i ⟨hxy, hy⟩ ↦ ?_)⟩
    exact (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hxy ω)).trans hy
  · intro ε hε
    obtain ⟨k, hk⟩ := hY.upper_tail_lt ε hε
    refine ⟨k, Germ.coe_lt.mpr ((hle.and (Germ.coe_lt.mp hk)).mono fun i ⟨hxy, hy⟩ ↦ ?_)⟩
    have hsub : {ω | k ≤ |X i ω|} ⊆ {ω | k ≤ |Y i ω|} := fun ω hω ↦ hω.trans (hxy ω)
    exact (lintegral_mono' (Measure.restrict_mono_set ν hsub)
      fun ω ↦ ENNReal.ofReal_le_ofReal (hxy ω)).trans_lt hy
  · intro ε hε
    obtain ⟨C, hC⟩ := hY.exists_internalSetLIntegral_univ_le
    obtain ⟨δ₀, hδ₀, hlo⟩ := hY.lower_tail_lt (ε / 2) (half_pos hε)
    let C₀ : ℝ := max C 0
    have hC₀_nn : 0 ≤ C₀ := le_max_right C 0
    let δ : ℝ := min δ₀ (ε * δ₀ / (4 * (C₀ + 1)))
    have hδ : 0 < δ := lt_min hδ₀ (by positivity)
    refine ⟨δ, hδ, Germ.coe_lt.mpr
      ((((hY_meas.and hle).and (Germ.coe_le.mp hC)).and (Germ.coe_lt.mp hlo)).mono
        fun i ⟨⟨⟨hm, hxy⟩, hC_i⟩, hlo_i⟩ ↦ ?_)⟩
    let S : Set α := {ω | |X i ω| ≤ δ}
    let A : Set α := {ω | |Y i ω| ≤ δ₀}
    have hA_meas : MeasurableSet A :=
      measurableSet_le (continuous_abs.measurable.comp hm) measurable_const
    have hmarkov : ν Aᶜ ≤ ENNReal.ofReal C₀ / ENNReal.ofReal δ₀ := by
      have hAc : Aᶜ = {ω | δ₀ < |Y i ω|} := by ext ω; simp [A]
      have hsub : {ω | δ₀ < |Y i ω|} ⊆ {ω | ENNReal.ofReal δ₀ ≤ ENNReal.ofReal |Y i ω|} :=
        fun ω hω ↦ ENNReal.ofReal_le_ofReal hω.le
      have hmul : ENNReal.ofReal δ₀ * ν Aᶜ ≤ ∫⁻ ω, ENNReal.ofReal |Y i ω| ∂ν := by
        calc
          ENNReal.ofReal δ₀ * ν Aᶜ
            ≤ ENNReal.ofReal δ₀ * ν {ω | ENNReal.ofReal δ₀ ≤ ENNReal.ofReal |Y i ω|} := by
                gcongr; exact hAc ▸ hsub
          _ ≤ ∫⁻ ω, ENNReal.ofReal |Y i ω| ∂ν :=
                mul_meas_ge_le_lintegral₀
                  (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm)).aemeasurable
                  _
      have hle_C₀ : ∫⁻ ω, ENNReal.ofReal |Y i ω| ∂ν ≤ ENNReal.ofReal C₀ := by
        rw [← Measure.restrict_univ (μ := ν)]
        exact hC_i.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
      refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hδ₀).ne')
        (Or.inl ENNReal.ofReal_lt_top.ne)).mpr ?_
      rw [mul_comm]
      exact hmul.trans hle_C₀
    have hpart1 : ∫⁻ ω in S ∩ A, ENNReal.ofReal |X i ω| ∂ν < ENNReal.ofReal (ε / 2) := by
      have hle1 : ∫⁻ ω in S ∩ A, ENNReal.ofReal |X i ω| ∂ν ≤
          ∫⁻ ω in A, ENNReal.ofReal |Y i ω| ∂ν :=
        lintegral_mono' (Measure.restrict_mono_set ν Set.inter_subset_right)
          fun ω ↦ ENNReal.ofReal_le_ofReal (hxy ω)
      exact hle1.trans_lt hlo_i
    have hpart2 : ∫⁻ ω in S ∩ Aᶜ, ENNReal.ofReal |X i ω| ∂ν ≤ ENNReal.ofReal (ε / 4) := by
      calc
        ∫⁻ ω in S ∩ Aᶜ, ENNReal.ofReal |X i ω| ∂ν
          ≤ ENNReal.ofReal δ * ν (S ∩ Aᶜ) :=
            setLIntegral_le_mul_measure_of_forall_le fun ω hω ↦ ENNReal.ofReal_le_ofReal hω.1
        _ ≤ ENNReal.ofReal δ * ν Aᶜ := by gcongr; exact Set.inter_subset_right
        _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal C₀ / ENNReal.ofReal δ₀) := by gcongr
        _ = ENNReal.ofReal (δ * (C₀ / δ₀)) := by
            rw [← ENNReal.ofReal_div_of_pos hδ₀, ← ENNReal.ofReal_mul hδ.le]
        _ ≤ ENNReal.ofReal (ε / 4) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hle_d : δ ≤ ε * δ₀ / (4 * (C₀ + 1)) := min_le_right _ _
            have hC01 : 0 ≤ C₀ / δ₀ := div_nonneg hC₀_nn hδ₀.le
            calc
              δ * (C₀ / δ₀) ≤ (ε * δ₀ / (4 * (C₀ + 1))) * (C₀ / δ₀) := by gcongr
              _ = (ε / 4) * (C₀ / (C₀ + 1)) := by field_simp [hδ₀.ne']
              _ ≤ (ε / 4) * 1 := by
                  gcongr
                  exact (div_le_one (by positivity)).mpr (lt_add_one C₀).le
              _ = ε / 4 := mul_one _
    calc
      ∫⁻ ω in S, ENNReal.ofReal |X i ω| ∂ν
        ≤ ∫⁻ ω, ENNReal.ofReal |X i ω| ∂(ν.restrict (S ∩ A) + ν.restrict (S ∩ Aᶜ)) :=
            lintegral_mono' (measure_restrict_le_inter_add ν S A) le_rfl
      _ = ∫⁻ ω in S ∩ A, ENNReal.ofReal |X i ω| ∂ν +
            ∫⁻ ω in S ∩ Aᶜ, ENNReal.ofReal |X i ω| ∂ν := lintegral_add_measure _ _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) :=
            ENNReal.add_lt_add_of_lt_of_le (hpart2.trans_lt ENNReal.ofReal_lt_top).ne hpart1 hpart2
      _ < ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (by positivity)]
            exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

/-- S-integrability is preserved under addition of $\mathcal{U}$-almost everywhere measurable
families. -/
theorem IsSIntegrable.add {ν : Measure α} {U : Ultrafilter I} {X Y : I → α → ℝ}
    (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hY_meas : ∀ᶠ i in (U : Filter I), Measurable (Y i))
    (hX : IsSIntegrable U ν X) (hY : IsSIntegrable U ν Y) :
    IsSIntegrable U ν (fun i ω ↦ X i ω + Y i ω) := by
  let Z : I → α → ℝ := fun i ω ↦ |X i ω| + |Y i ω|
  have hZ_meas : ∀ᶠ i in (U : Filter I), Measurable (Z i) :=
    (hX_meas.and hY_meas).mono fun _ ⟨hx, hy⟩ ↦
      (continuous_abs.measurable.comp hx).add (continuous_abs.measurable.comp hy)
  have hZ_sint : IsSIntegrable U ν Z := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨CX, hCX⟩ := hX.exists_internalSetLIntegral_univ_le
      obtain ⟨CY, hCY⟩ := hY.exists_internalSetLIntegral_univ_le
      refine ⟨max CX 0 + max CY 0, Germ.coe_le.mpr
        (((hX_meas.and (Germ.coe_le.mp hCX)).and (Germ.coe_le.mp hCY)).mono
          fun i ⟨⟨hmX, hx_i⟩, hy_i⟩ ↦ ?_)⟩
      dsimp only [Z] at hx_i hy_i ⊢
      have hadd : ∀ ω, ENNReal.ofReal |(|X i ω| + |Y i ω|)| =
          ENNReal.ofReal |X i ω| + ENNReal.ofReal |Y i ω| := fun ω ↦ by
        rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      simp_rw [hadd]
      rw [lintegral_add_left (f := fun ω ↦ ENNReal.ofReal |X i ω|)
          (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hmX)),
        ENNReal.ofReal_add (le_max_right CX 0) (le_max_right CY 0)]
      exact add_le_add (hx_i.trans (ENNReal.ofReal_le_ofReal (le_max_left CX 0)))
        (hy_i.trans (ENNReal.ofReal_le_ofReal (le_max_left CY 0)))
    · intro ε hε
      obtain ⟨kX, hkX⟩ := hX.upper_tail_lt (ε / 4) (by positivity)
      obtain ⟨kY, hkY⟩ := hY.upper_tail_lt (ε / 4) (by positivity)
      let K : ℝ := max (max kX 0) (max kY 0)
      have hK_nn : 0 ≤ K := le_trans (le_max_right kX 0) (le_max_left _ _)
      refine ⟨2 * K, Germ.coe_lt.mpr
        ((((hX_meas.and hY_meas).and (Germ.coe_lt.mp hkX)).and (Germ.coe_lt.mp hkY)).mono
          fun i ⟨⟨⟨hmX, hmY⟩, hx_i⟩, hy_i⟩ ↦ ?_)⟩
      dsimp only [Z] at hx_i hy_i ⊢
      let SZ : Set α := {ω | 2 * K ≤ |(|X i ω| + |Y i ω|)|}
      let SX : Set α := {ω | K ≤ |X i ω|}
      let SY : Set α := {ω | K ≤ |Y i ω|}
      have hSZ_meas : MeasurableSet SZ := measurableSet_le measurable_const
        (continuous_abs.measurable.comp
          ((continuous_abs.measurable.comp hmX).add (continuous_abs.measurable.comp hmY)))
      have hSX_meas : MeasurableSet SX :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp hmX)
      have hSY_meas : MeasurableSet SY :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp hmY)
      have hpt : ∀ ω, SZ.indicator (fun ω ↦ ENNReal.ofReal |(|X i ω| + |Y i ω|)|) ω ≤
          2 * SX.indicator (fun ω ↦ ENNReal.ofReal |X i ω|) ω +
            2 * SY.indicator (fun ω ↦ ENNReal.ofReal |Y i ω|) ω := fun ω ↦ by
        by_cases hω : ω ∈ SZ
        · rw [Set.indicator_of_mem hω]
          have hle2 : 2 * K ≤ |X i ω| + |Y i ω| := by
            rwa [Set.mem_ofPred_eq, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hω
          have hcases : K ≤ |X i ω| ∨ K ≤ |Y i ω| := by
            by_contra hnot
            push Not at hnot
            linarith
          have hreal : |(|X i ω| + |Y i ω|)| ≤
              2 * SX.indicator (fun ω ↦ |X i ω|) ω + 2 * SY.indicator (fun ω ↦ |Y i ω|) ω := by
            rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
            rcases hcases with hxK | hyK
            · by_cases hyK' : ω ∈ SY
              · rw [Set.indicator_of_mem (show ω ∈ SX from hxK), Set.indicator_of_mem hyK']
                linarith [abs_nonneg (X i ω), abs_nonneg (Y i ω)]
              · have hy_lt : |Y i ω| < K := lt_of_not_ge hyK'
                rw [Set.indicator_of_mem (show ω ∈ SX from hxK), Set.indicator_of_notMem hyK']
                linarith [show K ≤ |X i ω| from hxK]
            · by_cases hxK' : ω ∈ SX
              · rw [Set.indicator_of_mem hxK', Set.indicator_of_mem (show ω ∈ SY from hyK)]
                linarith [abs_nonneg (X i ω), abs_nonneg (Y i ω)]
              · have hx_lt : |X i ω| < K := lt_of_not_ge hxK'
                rw [Set.indicator_of_notMem hxK', Set.indicator_of_mem (show ω ∈ SY from hyK)]
                linarith [show K ≤ |Y i ω| from hyK]
          calc
            ENNReal.ofReal |(|X i ω| + |Y i ω|)|
              ≤ ENNReal.ofReal (2 * SX.indicator (fun ω ↦ |X i ω|) ω +
                  2 * SY.indicator (fun ω ↦ |Y i ω|) ω) := ENNReal.ofReal_le_ofReal hreal
            _ = 2 * SX.indicator (fun ω ↦ ENNReal.ofReal |X i ω|) ω +
                  2 * SY.indicator (fun ω ↦ ENNReal.ofReal |Y i ω|) ω := by
                rw [ENNReal.ofReal_add
                    (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω))
                    (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω)),
                  ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                  ENNReal.ofReal_ofNat]
                by_cases h1 : ω ∈ SX <;> by_cases h2 : ω ∈ SY <;>
                  simp [h1, h2]
        · rw [Set.indicator_of_notMem hω]
          exact bot_le
      have hint_mono : ∫⁻ ω in SZ, ENNReal.ofReal |(|X i ω| + |Y i ω|)| ∂ν ≤
          2 * ∫⁻ ω in SX, ENNReal.ofReal |X i ω| ∂ν +
            2 * ∫⁻ ω in SY, ENNReal.ofReal |Y i ω| ∂ν := by
        rw [← lintegral_indicator hSZ_meas, ← lintegral_indicator hSX_meas,
          ← lintegral_indicator hSY_meas]
        have hm1 : Measurable (fun ω ↦ 2 * SX.indicator (fun ω ↦ ENNReal.ofReal |X i ω|) ω) :=
          measurable_const.mul
            ((ENNReal.measurable_ofReal.comp
              (continuous_abs.measurable.comp hmX)).indicator hSX_meas)
        calc
          ∫⁻ ω, SZ.indicator (fun ω ↦ ENNReal.ofReal |(|X i ω| + |Y i ω|)|) ω ∂ν
            ≤ ∫⁻ ω, (2 * SX.indicator (fun ω ↦ ENNReal.ofReal |X i ω|) ω +
                2 * SY.indicator (fun ω ↦ ENNReal.ofReal |Y i ω|) ω) ∂ν := lintegral_mono hpt
          _ = ∫⁻ ω, 2 * SX.indicator (fun ω ↦ ENNReal.ofReal |X i ω|) ω ∂ν +
                ∫⁻ ω, 2 * SY.indicator (fun ω ↦ ENNReal.ofReal |Y i ω|) ω ∂ν :=
              lintegral_add_left hm1 _
          _ = 2 * ∫⁻ ω, SX.indicator (fun ω ↦ ENNReal.ofReal |X i ω|) ω ∂ν +
                2 * ∫⁻ ω, SY.indicator (fun ω ↦ ENNReal.ofReal |Y i ω|) ω ∂ν := by
              rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
                lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      have hX_sub : ∫⁻ ω in SX, ENNReal.ofReal |X i ω| ∂ν < ENNReal.ofReal (ε / 4) := by
        have hsub : SX ⊆ {ω | kX ≤ |X i ω|} := fun ω hω ↦
          ((le_max_left kX 0).trans (le_max_left _ _)).trans hω
        exact (lintegral_mono' (Measure.restrict_mono_set ν hsub) le_rfl).trans_lt hx_i
      have hY_sub : ∫⁻ ω in SY, ENNReal.ofReal |Y i ω| ∂ν < ENNReal.ofReal (ε / 4) := by
        have hsub : SY ⊆ {ω | kY ≤ |Y i ω|} := fun ω hω ↦
          ((le_max_left kY 0).trans (le_max_right _ _)).trans hω
        exact (lintegral_mono' (Measure.restrict_mono_set ν hsub) le_rfl).trans_lt hy_i
      have hmulX : 2 * ∫⁻ ω in SX, ENNReal.ofReal |X i ω| ∂ν < ENNReal.ofReal (ε / 2) := by
        calc
          2 * ∫⁻ ω in SX, ENNReal.ofReal |X i ω| ∂ν
            < 2 * ENNReal.ofReal (ε / 4) :=
                ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hX_sub
          _ = ENNReal.ofReal (ε / 2) := by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
      have hmulY : 2 * ∫⁻ ω in SY, ENNReal.ofReal |Y i ω| ∂ν < ENNReal.ofReal (ε / 2) := by
        calc
          2 * ∫⁻ ω in SY, ENNReal.ofReal |Y i ω| ∂ν
            < 2 * ENNReal.ofReal (ε / 4) :=
                ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hY_sub
          _ = ENNReal.ofReal (ε / 2) := by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
      calc
        ∫⁻ ω in SZ, ENNReal.ofReal |(|X i ω| + |Y i ω|)| ∂ν
          ≤ 2 * ∫⁻ ω in SX, ENNReal.ofReal |X i ω| ∂ν +
              2 * ∫⁻ ω in SY, ENNReal.ofReal |Y i ω| ∂ν := hint_mono
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            ENNReal.add_lt_add hmulX hmulY
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    · intro ε hε
      obtain ⟨δX, hδX, hloX⟩ := hX.lower_tail_lt (ε / 2) (half_pos hε)
      obtain ⟨δY, hδY, hloY⟩ := hY.lower_tail_lt (ε / 2) (half_pos hε)
      refine ⟨min δX δY, lt_min hδX hδY, Germ.coe_lt.mpr
        (((hX_meas.and (Germ.coe_lt.mp hloX)).and (Germ.coe_lt.mp hloY)).mono
          fun i ⟨⟨hmX, hx_i⟩, hy_i⟩ ↦ ?_)⟩
      dsimp only [Z] at hx_i hy_i ⊢
      let S : Set α := {ω | |(|X i ω| + |Y i ω|)| ≤ min δX δY}
      have hadd : ∀ ω, ENNReal.ofReal |(|X i ω| + |Y i ω|)| =
          ENNReal.ofReal |X i ω| + ENNReal.ofReal |Y i ω| := fun ω ↦ by
        rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      have hSX : S ⊆ {ω | |X i ω| ≤ δX} := fun ω hω ↦ by
        rw [Set.mem_ofPred_eq, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hω
        exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hω.trans (min_le_left _ _))
      have hSY : S ⊆ {ω | |Y i ω| ≤ δY} := fun ω hω ↦ by
        rw [Set.mem_ofPred_eq, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hω
        exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hω.trans (min_le_right _ _))
      simp_rw [hadd]
      rw [lintegral_add_left (f := fun ω ↦ ENNReal.ofReal |X i ω|)
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hmX))]
      have h1 : ∫⁻ ω in S, ENNReal.ofReal |X i ω| ∂ν < ENNReal.ofReal (ε / 2) :=
        (lintegral_mono' (Measure.restrict_mono_set ν hSX) le_rfl).trans_lt hx_i
      have h2 : ∫⁻ ω in S, ENNReal.ofReal |Y i ω| ∂ν < ENNReal.ofReal (ε / 2) :=
        (lintegral_mono' (Measure.restrict_mono_set ν hSY) le_rfl).trans_lt hy_i
      exact (ENNReal.add_lt_add h1 h2).trans_eq <| by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  refine hZ_sint.mono hZ_meas (Eventually.of_forall fun i ω ↦ ?_)
  dsimp only [Z]
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (X i ω)) (abs_nonneg (Y i ω)))]
  exact abs_add_le _ _


private lemma setLIntegral_mono_on_measurable {ν : Measure α} {T : Set α} {f G : α → ℝ≥0∞}
    (hG : Measurable G) (hfG : ∀ ω ∈ T, f ω ≤ G ω) :
    ∫⁻ ω in T, f ω ∂ν ≤ ∫⁻ ω in T, G ω ∂ν := by
  rw [lintegral_eq_nnreal]
  refine iSup₂_le fun φ hφ ↦ ?_
  let Φ : SimpleFunc α ℝ≥0∞ := φ.map ENNReal.ofNNReal
  let A : Set α := {ω | Φ ω ≤ G ω}
  have hA : MeasurableSet A := measurableSet_le Φ.measurable hG
  let ψ : SimpleFunc α ℝ≥0∞ := SimpleFunc.piecewise A hA Φ (SimpleFunc.const α 0)
  have hψ_le : ∀ ω, ψ ω ≤ G ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · have hmem : Φ ω ≤ G ω := hω
      simpa [ψ, SimpleFunc.coe_piecewise, Set.indicator_of_mem hω] using hmem
    · simp [ψ, SimpleFunc.coe_piecewise, Set.indicator_of_notMem hω]
  have hΦ_le_ψ : Φ.lintegral (ν.restrict T) ≤ ψ.lintegral (ν.restrict T) := by
    change ∑ x ∈ Φ.range, x * (ν.restrict T) (Φ ⁻¹' {x}) ≤
      ∑ x ∈ ψ.range, x * (ν.restrict T) (ψ ⁻¹' {x})
    calc
      ∑ x ∈ Φ.range, x * (ν.restrict T) (Φ ⁻¹' {x})
        = ∑ x ∈ Φ.range ∩ ψ.range, x * (ν.restrict T) (Φ ⁻¹' {x}) := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun x hx hx' ↦ ?_
            have hx_not : x ∉ ψ.range := fun h ↦ hx' (Finset.mem_inter.mpr ⟨hx, h⟩)
            by_cases hx0 : x = 0
            · simp [hx0]
            · have hemp : Φ ⁻¹' {x} ∩ T = ∅ :=
                  Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨h1, h2⟩ ↦ by
                have hωA : ω ∈ A := (hφ ω).trans (hfG ω h2)
                have hψω : ψ ω = x := by
                  simpa [ψ, SimpleFunc.coe_piecewise, Set.indicator_of_mem hωA] using h1
                exact hx_not (hψω ▸ ψ.mem_range_self ω)
              rw [Measure.restrict_apply (Φ.measurableSet_fiber x), hemp, measure_empty, mul_zero]
      _ ≤ ∑ x ∈ Φ.range ∩ ψ.range, x * (ν.restrict T) (ψ ⁻¹' {x}) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            by_cases hx0 : x = 0
            · simp [hx0]
            · have heq : Φ ⁻¹' {x} ∩ T = ψ ⁻¹' {x} ∩ T := by
                ext ω
                refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
                · have hωA : ω ∈ A := (hφ ω).trans (hfG ω h2)
                  exact ⟨by simpa [ψ, SimpleFunc.coe_piecewise,
                    Set.indicator_of_mem hωA] using h1, h2⟩
                · have hωA : ω ∈ A := (hφ ω).trans (hfG ω h2)
                  exact ⟨by simpa [ψ, SimpleFunc.coe_piecewise,
                    Set.indicator_of_mem hωA] using h1, h2⟩
              rw [Measure.restrict_apply (Φ.measurableSet_fiber x),
                Measure.restrict_apply (ψ.measurableSet_fiber x), heq]
      _ ≤ ∑ x ∈ ψ.range, x * (ν.restrict T) (ψ ⁻¹' {x}) :=
            Finset.sum_le_sum_of_subset Finset.inter_subset_right
  calc
    Φ.lintegral (ν.restrict T) ≤ ψ.lintegral (ν.restrict T) := hΦ_le_ψ
    _ = ∫⁻ ω in T, ψ ω ∂ν := (SimpleFunc.lintegral_eq_lintegral ψ (ν.restrict T)).symm
    _ ≤ ∫⁻ ω in T, G ω ∂ν := lintegral_mono hψ_le

/-- Any family dominated pointwise $\mathcal{U}$-almost everywhere by a fixed $\nu$-integrable
function $g : \alpha \to \mathbb{R}$ is S-integrable over any general measure $\nu$. -/
theorem isSIntegrable_of_le_integrable {ν : Measure α} {U : Ultrafilter I} {X : I → α → ℝ}
    {g : α → ℝ} (hg : Integrable g ν)
    (hle : ∀ᶠ i in (U : Filter I), ∀ ω, |X i ω| ≤ g ω) :
    IsSIntegrable U ν X := by
  let g' : α → ℝ := hg.aestronglyMeasurable.mk g
  have hg'_meas : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[ν] g' := hg.aestronglyMeasurable.ae_eq_mk
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hg_ae
  have hg'_int : Integrable g' ν := hg.congr hg_ae
  have hfin : ∫⁻ ω, ENNReal.ofReal |g' ω| ∂ν ≠ ⊤ := hg'_int.abs.lintegral_lt_top.ne
  have hg'_enn_meas : Measurable (fun ω ↦ ENNReal.ofReal |g' ω|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hg'_meas)
  have hle_N : ∀ᶠ i in (U : Filter I), ∀ ω ∉ N, |X i ω| ≤ |g' ω| :=
    hle.mono fun i hi ω hωN ↦ by
      have heq : g ω = g' ω := by
        by_contra hne
        exact hωN (hN_sub hne)
      exact (hi ω).trans (heq ▸ le_abs_self (g' ω))
  have hrestrict_set : ∀ S : Set α, ν.restrict S ≤ ν.restrict (S ∩ Nᶜ) := fun S ↦ by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    have hsub : A ∩ S ⊆ (A ∩ (S ∩ Nᶜ)) ∪ N := fun ω ⟨hAω, hSω⟩ ↦ by
      by_cases hωN : ω ∈ N
      · exact Or.inr hωN
      · exact Or.inl ⟨hAω, hSω, hωN⟩
    have h0 : ν ((A ∩ (S ∩ Nᶜ)) ∪ N) ≤ ν (A ∩ (S ∩ Nᶜ)) + ν N := measure_union_le _ _
    rw [hN_null, add_zero] at h0
    exact (measure_mono hsub).trans h0
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(∫⁻ ω, ENNReal.ofReal |g' ω| ∂ν).toReal, Germ.coe_le.mpr (hle_N.mono fun i hi ↦ ?_)⟩
    calc
      ∫⁻ ω in Set.univ, ENNReal.ofReal |X i ω| ∂ν
        ≤ ∫⁻ ω in Set.univ ∩ Nᶜ, ENNReal.ofReal |X i ω| ∂ν :=
            lintegral_mono' (hrestrict_set Set.univ) le_rfl
      _ ≤ ∫⁻ ω in Set.univ ∩ Nᶜ, ENNReal.ofReal |g' ω| ∂ν :=
            setLIntegral_mono_ae' (MeasurableSet.univ.inter hN_meas.compl)
              (Eventually.of_forall fun ω hω ↦ ENNReal.ofReal_le_ofReal (hi ω hω.2))
      _ ≤ ∫⁻ ω, ENNReal.ofReal |g' ω| ∂ν := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫⁻ ω, ENNReal.ofReal |g' ω| ∂ν).toReal :=
            (ENNReal.ofReal_toReal hfin).symm
  · intro ε hε
    let F : ℕ → α → ℝ≥0∞ := fun k ω ↦
      ({ω | (k : ℝ) ≤ |g' ω|}).indicator (fun ω ↦ ENNReal.ofReal |g' ω|) ω
    have hF_meas : ∀ k, Measurable (F k) := fun k ↦
      hg'_enn_meas.indicator
        (measurableSet_le measurable_const (continuous_abs.measurable.comp hg'_meas))
    have hF_bound : ∀ k, F k ≤ᵐ[ν] fun ω ↦ ENNReal.ofReal |g' ω| := fun k ↦
      Eventually.of_forall fun ω ↦ Set.indicator_le_self _ _ ω
    have hF_lim : ∀ᵐ ω ∂ν, Tendsto (fun k ↦ F k ω) atTop (𝓝 0) := Eventually.of_forall fun ω ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |g' ω|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun k hk ↦ ?_⟩)
      have hlt : |g' ω| < (k : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hk)
      exact (Set.indicator_of_notMem (not_le.mpr hlt) _).symm
    have hlim := tendsto_lintegral_of_dominated_convergence (fun ω ↦ ENNReal.ofReal |g' ω|)
      hF_meas hF_bound hfin hF_lim
    rw [lintegral_zero] at hlim
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
    refine ⟨(k : ℝ), Germ.coe_lt.mpr (hle_N.mono fun i hi ↦ ?_)⟩
    have hsub : {ω | (k : ℝ) ≤ |X i ω|} ∩ Nᶜ ⊆ {ω | (k : ℝ) ≤ |g' ω|} :=
      fun ω ⟨hωk, hωN⟩ ↦ hωk.trans (hi ω hωN)
    have hgk_meas : MeasurableSet {ω | (k : ℝ) ≤ |g' ω|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp hg'_meas)
    calc
      ∫⁻ ω in {ω | (k : ℝ) ≤ |X i ω|}, ENNReal.ofReal |X i ω| ∂ν
        ≤ ∫⁻ ω in {ω | (k : ℝ) ≤ |X i ω|} ∩ Nᶜ, ENNReal.ofReal |X i ω| ∂ν :=
            lintegral_mono' (hrestrict_set _) le_rfl
      _ ≤ ∫⁻ ω in {ω | (k : ℝ) ≤ |X i ω|} ∩ Nᶜ, ENNReal.ofReal |g' ω| ∂ν :=
            setLIntegral_mono_on_measurable hg'_enn_meas fun ω hω ↦
              ENNReal.ofReal_le_ofReal (hi ω hω.2)
      _ ≤ ∫⁻ ω in {ω | (k : ℝ) ≤ |g' ω|}, ENNReal.ofReal |g' ω| ∂ν :=
            lintegral_mono' (Measure.restrict_mono_set ν hsub) le_rfl
      _ = ∫⁻ ω, F k ω ∂ν := (lintegral_indicator hgk_meas _).symm
      _ < ENNReal.ofReal ε := hk
  · intro ε hε
    let L : ℕ → α → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (min (1 / ((n : ℝ) + 1)) |g' ω|)
    have hL_meas : ∀ n, Measurable (L n) := fun n ↦
      ENNReal.measurable_ofReal.comp
        (measurable_const.min (continuous_abs.measurable.comp hg'_meas))
    have hL_bound : ∀ n, L n ≤ᵐ[ν] fun ω ↦ ENNReal.ofReal |g' ω| := fun n ↦
      Eventually.of_forall fun ω ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)
    have hL_lim : ∀ᵐ ω ∂ν, Tendsto (fun n ↦ L n ω) atTop (𝓝 0) := Eventually.of_forall fun ω ↦ by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
      · exact fun _ ↦ le_min (by positivity) (abs_nonneg _)
      · exact fun _ ↦ min_le_left _ _
    have hlim := tendsto_lintegral_of_dominated_convergence (fun ω ↦ ENNReal.ofReal |g' ω|)
      hL_meas hL_bound hfin hL_lim
    rw [lintegral_zero] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, Germ.coe_lt.mpr (hle_N.mono fun i hi ↦ ?_)⟩
    calc
      ∫⁻ ω in {ω | |X i ω| ≤ δ}, ENNReal.ofReal |X i ω| ∂ν
        ≤ ∫⁻ ω in {ω | |X i ω| ≤ δ} ∩ Nᶜ, ENNReal.ofReal |X i ω| ∂ν :=
            lintegral_mono' (hrestrict_set _) le_rfl
      _ ≤ ∫⁻ ω in {ω | |X i ω| ≤ δ} ∩ Nᶜ, L n ω ∂ν :=
            setLIntegral_mono_on_measurable (hL_meas n) fun ω hω ↦
              ENNReal.ofReal_le_ofReal (le_min hω.1 (hi ω hω.2))
      _ ≤ ∫⁻ ω, L n ω ∂ν := setLIntegral_le_lintegral _ _
      _ < ENNReal.ofReal ε := hn

/-- Any constant family given by a $\nu$-integrable function $f : \alpha \to \mathbb{R}$ is
S-integrable over any general measure $\nu$. -/
theorem isSIntegrable_const_of_integrable {ν : Measure α} {U : Ultrafilter I} {f : α → ℝ}
    (hf : Integrable f ν) : IsSIntegrable U ν (fun _ ↦ f) :=
  isSIntegrable_of_le_integrable hf.abs (Eventually.of_forall fun _ _ ↦ le_rfl)

/-- Any uniformly bounded family over a finite measure space `[IsFiniteMeasure ν]` is
S-integrable. -/
theorem isSIntegrable_of_abs_le_const {ν : Measure α} [IsFiniteMeasure ν] {U : Ultrafilter I}
    {X : I → α → ℝ} {C : ℝ} (hC : ∀ᶠ i in (U : Filter I), ∀ ω, |X i ω| ≤ C) :
    IsSIntegrable U ν X :=
  isSIntegrable_of_le_integrable (integrable_const C) hC

/-- A nonzero constant family on an infinite measure space (`ν Set.univ = ⊤`) is never
S-integrable. -/
theorem not_isSIntegrable_const_of_measure_univ_eq_top {ν : Measure α} {U : Ultrafilter I}
    (hν : ν Set.univ = ⊤) {c : ℝ} (hc : c ≠ 0) :
    ¬ IsSIntegrable U ν (fun _ _ ↦ c) := by
  intro h
  obtain ⟨C, hC⟩ := h.exists_internalSetLIntegral_univ_le
  obtain ⟨_, hi⟩ := (Germ.coe_le.mp hC).exists
  dsimp only at hi
  rw [Measure.restrict_univ, lintegral_const, hν] at hi
  have hne : ENNReal.ofReal |c| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'
  rw [ENNReal.mul_top hne] at hi
  exact not_le_of_gt ENNReal.ofReal_lt_top hi

/-- Obstruction criterion: if the upper tail over $\{|X_i| \ge k\}$ remains bounded below by a
fixed positive standard constant ${}^*c$ for every $k \in \mathbb{R}$, then $X$ is not
S-integrable. -/
theorem not_isSIntegrable_of_forall_tail_ge {ν : Measure α} {U : Ultrafilter I}
    {X : I → α → ℝ} (h : ∃ c : ℝ, 0 < c ∧ ∀ k : ℝ,
      (ENNReal.ofReal c : Germ (U : Filter I) ℝ≥0∞) ≤
        internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun i ↦ {ω | k ≤ |X i ω|})) :
    ¬ IsSIntegrable U ν X := by
  intro hX
  obtain ⟨c, hc, htail⟩ := h
  obtain ⟨k, hk⟩ := hX.upper_tail_lt c hc
  exact not_lt_of_ge (htail k) hk

/-- Obstruction criterion: if the lower tail over $\{|X_i| \le \delta\}$ remains bounded below by
a fixed positive standard constant ${}^*c$ for every $\delta > 0$, then $X$ is not
S-integrable. -/
theorem not_isSIntegrable_of_forall_lower_tail_ge {ν : Measure α} {U : Ultrafilter I}
    {X : I → α → ℝ} (h : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ →
      (ENNReal.ofReal c : Germ (U : Filter I) ℝ≥0∞) ≤
        internalSetLIntegral U ν (fun i ω ↦ |X i ω|) (fun i ↦ {ω | |X i ω| ≤ δ})) :
    ¬ IsSIntegrable U ν X := by
  intro hX
  obtain ⟨c, hc, htail⟩ := h
  obtain ⟨δ, hδ, hk⟩ := hX.lower_tail_lt c hc
  exact not_lt_of_ge (htail δ hδ) hk

private theorem not_isSIntegrable_one_lebesgue :
    ¬ IsSIntegrable (hyperfilter ℕ) (volume : Measure ℝ) (fun _ _ ↦ 1) :=
  not_isSIntegrable_const_of_measure_univ_eq_top Real.volume_univ one_ne_zero

private theorem not_isSIntegrable_vanishing_spreading_lebesgue :
    let X : ℕ → ℝ → ℝ := fun n ω ↦
      (1 / ((n : ℝ) + 1)) * (Set.Icc (0 : ℝ) ((n : ℝ) + 1)).indicator (fun _ ↦ 1) ω
    (∀ n, Integrable (X n) (volume : Measure ℝ)) ∧
    ¬ IsSIntegrable (hyperfilter ℕ) (volume : Measure ℝ) X := by
  intro X
  refine ⟨fun n ↦ ?_, ?_⟩
  · have hXeq : X n = (Set.Icc (0 : ℝ) ((n : ℝ) + 1)).indicator (fun _ ↦ 1 / ((n : ℝ) + 1)) := by
      ext ω
      simp [X, Set.indicator_apply]
    rw [hXeq, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (C := 1 / ((n : ℝ) + 1)) (hs := by rw [Real.volume_Icc]; simp)
  refine not_isSIntegrable_of_forall_lower_tail_ge ⟨1 / 2, by norm_num, fun δ hδ ↦ ?_⟩
  have hlarge : ∀ᶠ n : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / δ ≤ (n : ℝ) + 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    exact (eventually_atTop.mpr ⟨N, fun n hn ↦
      hN.le.trans (by exact_mod_cast (Nat.le_succ_of_le hn))⟩).filter_mono
      (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)
  refine Germ.coe_le.mpr (hlarge.mono fun n hn ↦ ?_)
  dsimp only
  have hleδ : ∀ ω, |X n ω| ≤ δ := fun ω ↦ by
    by_cases hω : ω ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1)
    · rw [show X n ω = 1 / ((n : ℝ) + 1) by simp [X, hω], abs_of_pos (by positivity)]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
        (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hn)
    · simp [X, hω, hδ.le]
  have huniv : {ω | |X n ω| ≤ δ} = Set.univ := Set.eq_univ_of_forall hleδ
  rw [huniv, Measure.restrict_univ]
  calc
    ENNReal.ofReal (1 / 2)
      ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = ∫⁻ ω in Set.Icc (0 : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∂volume := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero,
            ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity),
            ENNReal.ofReal_one]
    _ ≤ ∫⁻ ω in Set.Icc (0 : ℝ) ((n : ℝ) + 1), ENNReal.ofReal |X n ω| ∂volume :=
          setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun ω hω ↦ by
            simp only [X, Set.indicator_of_mem hω, mul_one,
              abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)), le_rfl])
    _ ≤ ∫⁻ ω, ENNReal.ofReal |X n ω| ∂volume := setLIntegral_le_lintegral _ _

private theorem isSIntegrable_indicator_unit_interval :
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    IsSIntegrable (hyperfilter ℕ) ν (fun _ x ↦ (Set.Icc (0 : ℝ) 1).indicator id x) := by
  intro ν
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  refine isSIntegrable_of_abs_le_const (C := 1) (Eventually.of_forall fun _ ω ↦ ?_)
  by_cases hω : ω ∈ Set.Icc (0 : ℝ) 1
  · simp [hω, abs_of_nonneg hω.1, hω.2]
  · simp [hω]

private theorem not_isSIntegrable_natCast_unit_interval :
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    (∀ n : ℕ, Measurable (fun _ : ℝ ↦ (n : ℝ))) ∧
    (∀ n : ℕ, Integrable (fun _ : ℝ ↦ (n : ℝ)) ν) ∧
    ¬ IsSIntegrable (hyperfilter ℕ) ν (fun n _ ↦ (n : ℝ)) := by
  intro ν
  have hν_univ : ν Set.univ = 1 := by simp [ν, Real.volume_Icc]
  have : IsFiniteMeasure ν := ⟨hν_univ ▸ ENNReal.one_lt_top⟩
  refine ⟨fun _ ↦ measurable_const, fun n ↦ integrable_const (n : ℝ), ?_⟩
  refine not_isSIntegrable_of_forall_tail_ge ⟨1 / 2, by norm_num, fun k ↦ ?_⟩
  have hlarge : ∀ᶠ n : ℕ in (hyperfilter ℕ : Filter ℕ), max 1 ⌈k⌉₊ ≤ n :=
    (eventually_atTop.mpr ⟨max 1 ⌈k⌉₊, fun _ h ↦ h⟩).filter_mono
      (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)
  refine Germ.coe_le.mpr (hlarge.mono fun n hnk ↦ ?_)
  dsimp only
  have hkn : k ≤ |(n : ℝ)| := by
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    exact (Nat.le_ceil k).trans (Nat.cast_le.mpr ((le_max_right 1 ⌈k⌉₊).trans hnk))
  have huniv : {ω : ℝ | k ≤ |(n : ℝ)|} = Set.univ := Set.eq_univ_of_forall fun _ ↦ hkn
  rw [huniv, Measure.restrict_univ, lintegral_const, hν_univ,
    mul_one, abs_of_nonneg (Nat.cast_nonneg n)]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr ((le_max_left 1 ⌈k⌉₊).trans hnk)
  exact ENNReal.ofReal_le_ofReal (by linarith)

end PaperLib.Ultrafilter

end InternalSetExpectations

section InternalCondExp

open Filter MeasureTheory

namespace PaperLib.MeasureTheory

/- Explicit universe variables `u` and `v` decouple the index type `I` from the sample space `α`. -/
universe u v

variable {I : Type u} {α : Type v}

/-- The internal conditional expectation $i \mapsto \nu[X_i \mid m_B]$ of an $I$-indexed family $X$
with respect to a sub-$\sigma$-algebra $m_B$ and measure $\nu$. -/
@[expose] noncomputable def internalCondExp (mB : MeasurableSpace α)
    {mα : MeasurableSpace α} (ν : Measure α) (X : I → α → ℝ) : I → α → ℝ :=
  fun i ↦ ν[X i | mB]

/-- Definitional equality for `PaperLib.MeasureTheory.internalCondExp`. -/
lemma internalCondExp_def (mB : MeasurableSpace α) {mα : MeasurableSpace α}
    (ν : Measure α) (X : I → α → ℝ) :
    internalCondExp mB ν X = fun i ↦ ν[X i | mB] := rfl

/-- Stagewise evaluation of `PaperLib.MeasureTheory.internalCondExp`. -/
@[simp, grind =] lemma internalCondExp_apply (mB : MeasurableSpace α)
    {mα : MeasurableSpace α} (ν : Measure α) (X : I → α → ℝ) (i : I) :
    internalCondExp mB ν X i = ν[X i | mB] := rfl

/-- Each coordinate of `PaperLib.MeasureTheory.internalCondExp` is $m_B$-measurable. -/
theorem measurable_internalCondExp (mB : MeasurableSpace α) {mα : MeasurableSpace α}
    (ν : Measure α) (X : I → α → ℝ) (i : I) :
    Measurable[mB] (internalCondExp mB ν X i) :=
  stronglyMeasurable_condExp.measurable

/-- Each coordinate of `PaperLib.MeasureTheory.internalCondExp` is $\nu$-integrable. -/
theorem integrable_internalCondExp (mB : MeasurableSpace α) {mα : MeasurableSpace α}
    (ν : Measure α) (X : I → α → ℝ) (i : I) :
    Integrable (internalCondExp mB ν X i) ν :=
  integrable_condExp

end PaperLib.MeasureTheory

namespace PaperLib.Ultrafilter

open _root_.Ultrafilter

universe u v

variable {I : Type u} {α : Type v}

/-- Set-expectation identity for `PaperLib.MeasureTheory.internalCondExp` over any
$m_B$-measurable set $A$ for a finite measure $\nu$ and an internally $\nu$-integrable family
$X$. -/
theorem internalSetIntegral_internalCondExp_eq (U : Ultrafilter I) {mB : MeasurableSpace α}
    {mα : MeasurableSpace α} (hmB : mB ≤ mα) (ν : Measure α) [IsFiniteMeasure ν] {X : I → α → ℝ}
    (hX_int : ∀ᶠ i in (U : Filter I), Integrable (X i) ν) {A : Set α} (hA : MeasurableSet[mB] A) :
    internalSetIntegral U ν (PaperLib.MeasureTheory.internalCondExp mB ν X) (fun _ ↦ A) =
      internalSetIntegral U ν X (fun _ ↦ A) :=
  Germ.coe_eq.mpr (hX_int.mono fun _ hi ↦ setIntegral_condExp hmB hi hA)

end PaperLib.Ultrafilter

end InternalCondExp
