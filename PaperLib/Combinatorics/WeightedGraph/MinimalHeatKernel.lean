/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.DirichletHeatKernel
public import PaperLib.Combinatorics.WeightedGraph.IntrinsicMetricExt

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Minimal Dirichlet Heat Kernels, Exhaustion Semigroups, and Pointwise Heat Equations on Graphs

This module constructs the minimal (Dirichlet) heat kernel $p_t(x, y)$ and minimal heat semigroup
$P_t$ on universe-polymorphic locally summable weighted graphs $(X, b, m)$ with positive vertex
measure $m : X \to (0, \infty)$ via monotone exhaustion over the directed family of finite subsets
$U \in \mathcal{P}_{\mathrm{fin}}(X)$, without requiring countability or local finiteness for the
kernel construction, sub-Markov bound, Chapman–Kolmogorov semigroup identity, or spectral-bottom
$\ell^2(X, m)$ contraction. Under local finiteness of $b$, an elementary uniform second-derivative
estimate on finite exhaustions establishes the pointwise heat equation on $[0, \infty)$ and
$(0, \infty)$ for both $P_t f$ ($f \in \ell^2(X, m)$) and $p_t(x, y)$, together with closed-form
and strict-exhaustion benchmarks on $K_2$.

## Main declarations

- **Minimal (Dirichlet) heat kernel and exhaustion limit**:
  `WeightedGraph.minimalHeatKernel`, `WeightedGraph.bddAbove_range_dirichletHeatKernel`,
  `WeightedGraph.dirichletHeatKernel_le_minimalHeatKernel`,
  `WeightedGraph.minimalHeatKernel_le_of_forall_finset`, `WeightedGraph.minimalHeatKernel_nonneg`,
  `WeightedGraph.minimalHeatKernel_le_inv_sqrt`, `WeightedGraph.minimalHeatKernel_diag_le_inv`,
  `WeightedGraph.minimalHeatKernel_symm`, `WeightedGraph.tendsto_dirichletHeatKernel_atTop`,
  `WeightedGraph.minimalHeatKernel_zero_self`, `WeightedGraph.minimalHeatKernel_zero_of_ne`,
  `WeightedGraph.minimalHeatKernel_zero`,
  `WeightedGraph.minimalHeatKernel_eq_dirichletHeatKernel_univ`.
- **Sub-Markov property and Chapman–Kolmogorov semigroup law**:
  `WeightedGraph.summable_mul_minimalHeatKernel`,
  `WeightedGraph.tsum_mul_minimalHeatKernel_le_one`,
  `WeightedGraph.summable_minimalHeatKernel_mul`, `WeightedGraph.minimalHeatKernel_add`,
  `WeightedGraph.summable_mul_minimalHeatKernel_sq`,
  `WeightedGraph.tsum_mul_minimalHeatKernel_sq_eq`,
  `WeightedGraph.tsum_mul_minimalHeatKernel_sq_le`.
- **Minimal heat semigroup on $\ell^2(X, m)$ and spectral-bottom contraction**:
  `WeightedGraph.minimalHeatApply`, `WeightedGraph.summable_minimalHeatKernel_mul_abs`,
  `WeightedGraph.summable_minimalHeatKernel_mul_fun`, `WeightedGraph.abs_minimalHeatApply_le`,
  `WeightedGraph.minimalHeatApply_zero`, `WeightedGraph.minimalHeatApply_nonneg`,
  `WeightedGraph.minimalHeatApply_mono`, `WeightedGraph.minimalHeatApply_add`,
  `WeightedGraph.minimalHeatApply_smul`, `WeightedGraph.minimalHeatApply_neg`,
  `WeightedGraph.minimalHeatApply_sub`, `WeightedGraph.minimalHeatApply_finsupp_single`,
  `WeightedGraph.minimalHeatApply_eq_dirichletHeatApply_univ`,
  `WeightedGraph.tendsto_dirichletHeatApply_atTop`,
  `WeightedGraph.summable_mul_minimalHeatApply_sq`,
  `WeightedGraph.tsum_mul_minimalHeatApply_sq_le`.
- **Pointwise heat equation and concrete benchmarks**:
  `WeightedGraph.hasDerivWithinAt_minimalHeatApply_Ici`,
  `WeightedGraph.hasDerivAt_minimalHeatApply`, `WeightedGraph.continuousOn_minimalHeatApply`,
  `WeightedGraph.hasDerivWithinAt_minimalHeatKernel_Ici`,
  `WeightedGraph.hasDerivAt_minimalHeatKernel`, `WeightedGraph.continuousOn_minimalHeatKernel`,
  `WeightedGraph.exists_minimalHeatKernel_fin2`,
  `WeightedGraph.minimalHeatKernel_gt_dirichletHeatKernel_fin2`.

## References

- J. Dodziuk, *Difference equations, isoperimetric inequality and transience of certain random
  walks*, Trans. Amer. Math. Soc. 284 (1984), 787–794.
- J. Dodziuk and V. Mathai, *Kato's inequality and asymptotic spectral properties for discrete
  magnetic Laplacians*, in *The Ubiquitous Heat Kernel*, Contemp. Math. 398, Amer. Math. Soc.,
  2006, 69–81.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021, Chapters 1 and 7.
* Christian Rose, *Gaussian upper heat kernel bounds and Faber-Krahn inequalities on graphs*,
  arXiv:2410.11715 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace WeightedGraph

/-! ### Domain Exhaustion and the Minimal (Dirichlet) Heat Kernel -/

section MinimalKernel

variable {X : Type*}

/-- The minimal (Dirichlet) heat kernel
$p_t(x, y) = \sup_{U \in \mathcal{P}_{\mathrm{fin}}(X)} p_t^U(x, y)$ on $(X, b, m)$, defined as
the supremum of the finite-domain Dirichlet heat kernels over all finite subsets $U \subseteq X$. -/
@[expose] noncomputable def minimalHeatKernel (b : X → X → ℝ) (m : X → ℝ) (t : ℝ) (x y : X) : ℝ :=
  sSup (Set.range fun U : Finset X ↦ dirichletHeatKernel b m U t x y)

lemma minimalHeatKernel_def (b : X → X → ℝ) (m : X → ℝ) (t : ℝ) (x y : X) :
    minimalHeatKernel b m t x y =
      sSup (Set.range fun U : Finset X ↦ dirichletHeatKernel b m U t x y) := rfl

/-- Uniform boundedness above of $\{p_t^U(x, y) : U \in \mathcal{P}_{\mathrm{fin}}(X)\}$ for
$t \ge 0$, witnessed by $(m(x) m(y))^{-1/2}$. -/
theorem bddAbove_range_dirichletHeatKernel {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    BddAbove (Set.range fun U : Finset X ↦ dirichletHeatKernel b m U t x y) :=
  ⟨(Real.sqrt (m x * m y))⁻¹, by
    rintro _ ⟨U, rfl⟩; exact dirichletHeatKernel_le_inv_sqrt hb hm U ht x y⟩

/-- Every finite-domain Dirichlet heat kernel $p_t^U(x, y)$ bounds the minimal heat kernel
$p_t(x, y)$ from below for $t \ge 0$. -/
theorem dirichletHeatKernel_le_minimalHeatKernel {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (U : Finset X) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    dirichletHeatKernel b m U t x y ≤ minimalHeatKernel b m t x y :=
  le_csSup (bddAbove_range_dirichletHeatKernel hb hm ht x y) ⟨U, rfl⟩

/-- Least-upper-bound property of `minimalHeatKernel`: if $p_t^U(x, y) \le C$ for every finite
subset $U \subseteq X$, then $p_t(x, y) \le C$. -/
theorem minimalHeatKernel_le_of_forall_finset {b : X → X → ℝ} {m : X → ℝ} {t : ℝ} {x y : X}
    {C : ℝ} (hC : ∀ U : Finset X, dirichletHeatKernel b m U t x y ≤ C) :
    minimalHeatKernel b m t x y ≤ C :=
  csSup_le ⟨_, ⟨∅, rfl⟩⟩ fun _ ⟨U, hU⟩ ↦ hU ▸ hC U

/-- Nonnegativity of the minimal heat kernel $p_t(x, y) \ge 0$ for $t \ge 0$. -/
theorem minimalHeatKernel_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    0 ≤ minimalHeatKernel b m t x y :=
  (dirichletHeatKernel_nonneg hb hm ∅ ht x y).trans
    (dirichletHeatKernel_le_minimalHeatKernel hb hm ∅ ht x y)

/-- Pointwise upper bound $p_t(x, y) \le (m(x) m(y))^{-1/2}$ for $t \ge 0$. -/
theorem minimalHeatKernel_le_inv_sqrt {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    minimalHeatKernel b m t x y ≤ (Real.sqrt (m x * m y))⁻¹ :=
  minimalHeatKernel_le_of_forall_finset fun U ↦ dirichletHeatKernel_le_inv_sqrt hb hm U ht x y

/-- On-diagonal upper bound $p_t(x, x) \le m(x)^{-1}$ for $t \ge 0$. -/
theorem minimalHeatKernel_diag_le_inv {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    minimalHeatKernel b m t x x ≤ (m x)⁻¹ := by
  simpa [Real.sqrt_mul_self (le_of_lt (hm x))] using minimalHeatKernel_le_inv_sqrt hb hm ht x x

/-- Symmetry of the minimal heat kernel: $p_t(x, y) = p_t(y, x)$ for all $t \in \mathbb{R}$ and
$x, y \in X$. -/
theorem minimalHeatKernel_symm {b : X → X → ℝ} (hb : IsGraphWeight b) (m : X → ℝ) (t : ℝ)
    (x y : X) :
    minimalHeatKernel b m t x y = minimalHeatKernel b m t y x := by
  rw [minimalHeatKernel_def, minimalHeatKernel_def]
  congr 1; ext r; simp only [Set.mem_range]
  exact exists_congr fun U ↦ by rw [dirichletHeatKernel_symm hb m U t x y]

/-- **Monotone net convergence of finite-domain Dirichlet heat kernels**: for $t \ge 0$ and
$x, y \in X$, $p_t^U(x, y) \to p_t(x, y)$ along the directed filter `Filter.atTop` on
$\mathcal{P}_{\mathrm{fin}}(X)$, without any countability restriction on $X$. -/
theorem tendsto_dirichletHeatKernel_atTop {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    Filter.Tendsto (fun U : Finset X ↦ dirichletHeatKernel b m U t x y)
      Filter.atTop (nhds (minimalHeatKernel b m t x y)) := by
  rw [minimalHeatKernel_def, sSup_range]
  exact tendsto_atTop_ciSup
    (fun U V hUV ↦ dirichletHeatKernel_mono hb hm hUV ht x y)
    (bddAbove_range_dirichletHeatKernel hb hm ht x y)

/-- On-diagonal initial value $p_0(x, x) = m(x)^{-1}$. -/
@[simp, grind =] theorem minimalHeatKernel_zero_self (b : X → X → ℝ) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (x : X) :
    minimalHeatKernel b m 0 x x = (m x)⁻¹ := by
  classical
  have hle : ∀ U : Finset X, dirichletHeatKernel b m U 0 x x ≤ (m x)⁻¹ := fun U ↦ by
    by_cases hx : x ∈ U
    · exact (dirichletHeatKernel_zero_self b hm hx).le
    · rw [dirichletHeatKernel_of_notMem_left b m 0 hx x]
      exact inv_nonneg.mpr (le_of_lt (hm x))
  refine le_antisymm (minimalHeatKernel_le_of_forall_finset hle) ?_
  have hmem : dirichletHeatKernel b m ({x} : Finset X) 0 x x = (m x)⁻¹ :=
    dirichletHeatKernel_zero_self b hm (Finset.mem_singleton_self x)
  exact hmem ▸ le_csSup ⟨(m x)⁻¹, fun _ ⟨U, hU⟩ ↦ hU ▸ hle U⟩ ⟨{x}, rfl⟩

/-- Off-diagonal initial value $p_0(x, y) = 0$ for $x \ne y$. -/
@[simp, grind =] theorem minimalHeatKernel_zero_of_ne (b : X → X → ℝ) (m : X → ℝ) {x y : X}
    (hxy : x ≠ y) :
    minimalHeatKernel b m 0 x y = 0 := by
  rw [minimalHeatKernel_def]
  have hrange : (Set.range fun U : Finset X ↦ dirichletHeatKernel b m U 0 x y) = {0} := by
    ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨U, hU⟩ ↦ by rw [← hU, dirichletHeatKernel_zero_of_ne b m U hxy],
      fun hr ↦ ⟨∅, by rw [hr, dirichletHeatKernel_empty]⟩⟩
  rw [hrange, csSup_singleton]

/-- Full initial-value formula $p_0(x, y) = \mathbf{1}_{x = y}\, m(x)^{-1}$. -/
theorem minimalHeatKernel_zero [DecidableEq X] (b : X → X → ℝ) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (x y : X) :
    minimalHeatKernel b m 0 x y = if x = y then (m x)⁻¹ else 0 := by
  split_ifs with hxy
  · subst hxy; exact minimalHeatKernel_zero_self b hm x
  · exact minimalHeatKernel_zero_of_ne b m hxy

/-- On a finite vertex set $X$, the minimal heat kernel coincides with the full-graph Dirichlet
heat kernel $p_t^{X}(x, y)$ for $t \ge 0$. -/
theorem minimalHeatKernel_eq_dirichletHeatKernel_univ [Fintype X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    minimalHeatKernel b m t x y = dirichletHeatKernel b m Finset.univ t x y :=
  le_antisymm
    (minimalHeatKernel_le_of_forall_finset fun U ↦
      dirichletHeatKernel_mono hb hm (Finset.subset_univ U) ht x y)
    (dirichletHeatKernel_le_minimalHeatKernel hb hm Finset.univ ht x y)

end MinimalKernel

/-! ### Sub-Markov Property and Chapman–Kolmogorov Semigroup Identity -/

section SubMarkovAndSemigroup

variable {X : Type*}

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_mul_minimalHeatKernel_le_one {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x : X) (F : Finset X) :
    ∑ z ∈ F, m z * minimalHeatKernel b m t x z ≤ 1 := by
  have hlim : Filter.Tendsto
      (fun U : Finset X ↦ ∑ z ∈ F, m z * dirichletHeatKernel b m U t x z)
      Filter.atTop (nhds (∑ z ∈ F, m z * minimalHeatKernel b m t x z)) :=
    tendsto_sum_finset F fun z _ ↦
      (tendsto_dirichletHeatKernel_atTop hb hm ht x z).const_mul (m z)
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop F] with U hFU
  exact (Finset.sum_le_sum_of_subset_of_nonneg hFU fun z _ _ ↦
    mul_nonneg (le_of_lt (hm z)) (dirichletHeatKernel_nonneg hb hm U ht x z)).trans
    (sum_dirichletHeatKernel_le_one hb hm U ht x)

/-- Summability of $z \mapsto m(z)\,p_t(x, z)$ for $t \ge 0$. -/
theorem summable_mul_minimalHeatKernel {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    Summable (fun z ↦ m z * minimalHeatKernel b m t x z) :=
  summable_of_sum_le
    (fun z ↦ mul_nonneg (le_of_lt (hm z)) (minimalHeatKernel_nonneg hb hm ht x z))
    (sum_mul_minimalHeatKernel_le_one hb hm ht x)

/-- **Sub-Markov property of the minimal heat kernel**: for $t \ge 0$ and $x \in X$,
$\sum_{z \in X} m(z)\,p_t(x, z) \le 1$. -/
theorem tsum_mul_minimalHeatKernel_le_one {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ∑' z, m z * minimalHeatKernel b m t x z ≤ 1 :=
  Real.tsum_le_of_sum_le
    (fun z ↦ mul_nonneg (le_of_lt (hm z)) (minimalHeatKernel_nonneg hb hm ht x z))
    (sum_mul_minimalHeatKernel_le_one hb hm ht x)

private lemma sum_minimalHeatKernel_mul_le {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : X) (F : Finset X) :
    ∑ z ∈ F, m z * minimalHeatKernel b m s x z * minimalHeatKernel b m t z y ≤
      minimalHeatKernel b m (s + t) x y := by
  have hlim : Filter.Tendsto
      (fun U : Finset X ↦
        ∑ z ∈ F, m z * dirichletHeatKernel b m U s x z * dirichletHeatKernel b m U t z y)
      Filter.atTop
      (nhds (∑ z ∈ F, m z * minimalHeatKernel b m s x z * minimalHeatKernel b m t z y)) :=
    tendsto_sum_finset F fun z _ ↦
      ((tendsto_dirichletHeatKernel_atTop hb hm hs x z).const_mul (m z)).mul
        (tendsto_dirichletHeatKernel_atTop hb hm ht z y)
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop F] with U hFU
  calc ∑ z ∈ F, m z * dirichletHeatKernel b m U s x z * dirichletHeatKernel b m U t z y
      ≤ ∑ z ∈ U, m z * dirichletHeatKernel b m U s x z * dirichletHeatKernel b m U t z y :=
        Finset.sum_le_sum_of_subset_of_nonneg hFU fun z _ _ ↦
          mul_nonneg
            (mul_nonneg (le_of_lt (hm z)) (dirichletHeatKernel_nonneg hb hm U hs x z))
            (dirichletHeatKernel_nonneg hb hm U ht z y)
    _ = dirichletHeatKernel b m U (s + t) x y := (dirichletHeatKernel_add hb hm U s t x y).symm
    _ ≤ minimalHeatKernel b m (s + t) x y :=
        dirichletHeatKernel_le_minimalHeatKernel hb hm U (add_nonneg hs ht) x y

/-- Summability of the Chapman–Kolmogorov convolution integrand
$z \mapsto m(z)\,p_s(x, z)\,p_t(z, y)$ for $s, t \ge 0$. -/
theorem summable_minimalHeatKernel_mul {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : X) :
    Summable (fun z ↦ m z * minimalHeatKernel b m s x z * minimalHeatKernel b m t z y) :=
  summable_of_sum_le
    (fun z ↦ mul_nonneg
      (mul_nonneg (le_of_lt (hm z)) (minimalHeatKernel_nonneg hb hm hs x z))
      (minimalHeatKernel_nonneg hb hm ht z y))
    (sum_minimalHeatKernel_mul_le hb hm hs ht x y)

/-- **Chapman–Kolmogorov semigroup identity** for the minimal heat kernel: for $s, t \ge 0$ and
$x, y \in X$, $p_{s + t}(x, y) = \sum_{z \in X} m(z)\,p_s(x, z)\,p_t(z, y)$. -/
theorem minimalHeatKernel_add {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : X) :
    minimalHeatKernel b m (s + t) x y =
      ∑' z, m z * minimalHeatKernel b m s x z * minimalHeatKernel b m t z y := by
  refine le_antisymm ?_
    (Real.tsum_le_of_sum_le
      (fun z ↦ mul_nonneg
        (mul_nonneg (le_of_lt (hm z)) (minimalHeatKernel_nonneg hb hm hs x z))
        (minimalHeatKernel_nonneg hb hm ht z y))
      (sum_minimalHeatKernel_mul_le hb hm hs ht x y))
  refine minimalHeatKernel_le_of_forall_finset fun U ↦ ?_
  rw [dirichletHeatKernel_add hb hm U s t x y]
  calc ∑ z ∈ U, m z * dirichletHeatKernel b m U s x z * dirichletHeatKernel b m U t z y
      ≤ ∑ z ∈ U, m z * minimalHeatKernel b m s x z * minimalHeatKernel b m t z y := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (dirichletHeatKernel_le_minimalHeatKernel hb hm U hs x z)
            (le_of_lt (hm z)))
          (dirichletHeatKernel_le_minimalHeatKernel hb hm U ht z y)
          (dirichletHeatKernel_nonneg hb hm U ht z y)
          (mul_nonneg (le_of_lt (hm z)) (minimalHeatKernel_nonneg hb hm hs x z))
    _ ≤ ∑' z, m z * minimalHeatKernel b m s x z * minimalHeatKernel b m t z y :=
        (summable_minimalHeatKernel_mul hb hm hs ht x y).sum_le_tsum U fun z _ ↦
          mul_nonneg
            (mul_nonneg (le_of_lt (hm z)) (minimalHeatKernel_nonneg hb hm hs x z))
            (minimalHeatKernel_nonneg hb hm ht z y)

/-- Summability of $z \mapsto m(z)\,p_t(x, z)^2$ for $t \ge 0$. -/
theorem summable_mul_minimalHeatKernel_sq {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    Summable (fun z ↦ m z * (minimalHeatKernel b m t x z) ^ 2) :=
  (summable_minimalHeatKernel_mul hb hm ht ht x x).congr fun z ↦ by
    rw [minimalHeatKernel_symm hb m t z x, sq, mul_assoc]

/-- Exact $L^2$-norm identity $\sum_{z \in X} m(z)\,p_t(x, z)^2 = p_{2 t}(x, x)$ for $t \ge 0$. -/
theorem tsum_mul_minimalHeatKernel_sq_eq {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ∑' z, m z * (minimalHeatKernel b m t x z) ^ 2 = minimalHeatKernel b m (2 * t) x x := by
  rw [two_mul, minimalHeatKernel_add hb hm ht ht x x]
  exact tsum_congr fun z ↦ by rw [minimalHeatKernel_symm hb m t z x, sq, mul_assoc]

/-- Uniform weighted $L^2$-bound $\sum_{z \in X} m(z)\,p_t(x, z)^2 \le m(x)^{-1}$ for $t \ge 0$. -/
theorem tsum_mul_minimalHeatKernel_sq_le {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ∑' z, m z * (minimalHeatKernel b m t x z) ^ 2 ≤ (m x)⁻¹ :=
  (tsum_mul_minimalHeatKernel_sq_eq hb hm ht x).trans_le
    (minimalHeatKernel_diag_le_inv hb hm (mul_nonneg zero_le_two ht) x)

end SubMarkovAndSemigroup

/-! ### Minimal Heat Semigroup on $\ell^2(X, m)$ and Spectral-Bottom Contraction -/

section MinimalSemigroup

variable {X : Type*}

/-- The minimal heat semigroup $(P_t f)(x) = \sum_{y \in X} m(y)\,p_t(x, y)\,f(y)$ acting on
functions $f : X \to \mathbb{R}$. -/
@[expose] noncomputable def minimalHeatApply
    (b : X → X → ℝ) (m : X → ℝ) (t : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑' y, m y * minimalHeatKernel b m t x y * f y

lemma minimalHeatApply_def (b : X → X → ℝ) (m : X → ℝ) (t : ℝ) (f : X → ℝ) (x : X) :
    minimalHeatApply b m t f x = ∑' y, m y * minimalHeatKernel b m t x y * f y := rfl

private lemma sum_minimalHeatKernel_mul_abs_le {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ}
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (x : X) (F : Finset X) :
    ∑ y ∈ F, m y * minimalHeatKernel b m t x y * |f y| ≤
      Real.sqrt ((m x)⁻¹ * ∑' y, m y * (f y) ^ 2) := by
  have hrew : ∑ y ∈ F, m y * minimalHeatKernel b m t x y * |f y| =
      ∑ y ∈ F, (Real.sqrt (m y) * minimalHeatKernel b m t x y) * (Real.sqrt (m y) * |f y|) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsq : Real.sqrt (m y) * Real.sqrt (m y) = m y := Real.mul_self_sqrt (le_of_lt (hm y))
    calc m y * minimalHeatKernel b m t x y * |f y|
        = (Real.sqrt (m y) * Real.sqrt (m y)) * minimalHeatKernel b m t x y * |f y| := by rw [hsq]
      _ = (Real.sqrt (m y) * minimalHeatKernel b m t x y) * (Real.sqrt (m y) * |f y|) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun y ↦ Real.sqrt (m y) * minimalHeatKernel b m t x y)
    (fun y ↦ Real.sqrt (m y) * |f y|)
  rw [← hrew] at hcs
  have h1 : ∑ y ∈ F, (Real.sqrt (m y) * minimalHeatKernel b m t x y) ^ 2 ≤ (m x)⁻¹ := by
    calc ∑ y ∈ F, (Real.sqrt (m y) * minimalHeatKernel b m t x y) ^ 2
        = ∑ y ∈ F, m y * (minimalHeatKernel b m t x y) ^ 2 :=
          Finset.sum_congr rfl fun y _ ↦ by rw [mul_pow, Real.sq_sqrt (le_of_lt (hm y))]
      _ ≤ ∑' y, m y * (minimalHeatKernel b m t x y) ^ 2 :=
          (summable_mul_minimalHeatKernel_sq hb hm ht x).sum_le_tsum F fun y _ ↦
            mul_nonneg (le_of_lt (hm y)) (sq_nonneg _)
      _ ≤ (m x)⁻¹ := tsum_mul_minimalHeatKernel_sq_le hb hm ht x
  have h2 : ∑ y ∈ F, (Real.sqrt (m y) * |f y|) ^ 2 ≤ ∑' y, m y * (f y) ^ 2 := by
    calc ∑ y ∈ F, (Real.sqrt (m y) * |f y|) ^ 2
        = ∑ y ∈ F, m y * (f y) ^ 2 :=
          Finset.sum_congr rfl fun y _ ↦ by rw [mul_pow, Real.sq_sqrt (le_of_lt (hm y)), sq_abs]
      _ ≤ ∑' y, m y * (f y) ^ 2 :=
          hf.sum_le_tsum F fun y _ ↦ mul_nonneg (le_of_lt (hm y)) (sq_nonneg _)
  have hprod : (∑ y ∈ F, m y * minimalHeatKernel b m t x y * |f y|) ^ 2 ≤
      (m x)⁻¹ * ∑' y, m y * (f y) ^ 2 :=
    hcs.trans (mul_le_mul h1 h2
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (inv_nonneg.mpr (le_of_lt (hm x))))
  exact Real.le_sqrt_of_sq_le hprod

/-- Absolute summability of $y \mapsto m(y)\,p_t(x, y)\,|f(y)|$ for $t \ge 0$ and
$f \in \ell^2(X, m)$. -/
theorem summable_minimalHeatKernel_mul_abs {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ}
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (x : X) :
    Summable (fun y ↦ m y * minimalHeatKernel b m t x y * |f y|) :=
  summable_of_sum_le
    (fun y ↦ mul_nonneg
      (mul_nonneg (le_of_lt (hm y)) (minimalHeatKernel_nonneg hb hm ht x y)) (abs_nonneg _))
    (sum_minimalHeatKernel_mul_abs_le hb hm ht hf x)

/-- Summability of $y \mapsto m(y)\,p_t(x, y)\,f(y)$ for $t \ge 0$ and $f \in \ell^2(X, m)$. -/
theorem summable_minimalHeatKernel_mul_fun {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ}
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (x : X) :
    Summable (fun y ↦ m y * minimalHeatKernel b m t x y * f y) := by
  refine Summable.of_norm ?_
  refine (summable_minimalHeatKernel_mul_abs hb hm ht hf x).congr fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (mul_nonneg (le_of_lt (hm y)) (minimalHeatKernel_nonneg hb hm ht x y))]

/-- Pointwise Cauchy–Schwarz upper bound $|(P_t f)(x)| \le m(x)^{-1/2}\,\|f\|_{\ell^2(m)}$ for
$t \ge 0$ and $f \in \ell^2(X, m)$. -/
theorem abs_minimalHeatApply_le {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ}
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (x : X) :
    |minimalHeatApply b m t f x| ≤ Real.sqrt ((m x)⁻¹ * ∑' y, m y * (f y) ^ 2) := by
  rw [minimalHeatApply_def, ← Real.norm_eq_abs]
  calc ‖∑' y, m y * minimalHeatKernel b m t x y * f y‖
      ≤ ∑' y, ‖m y * minimalHeatKernel b m t x y * f y‖ :=
        norm_tsum_le_tsum_norm
          (summable_minimalHeatKernel_mul_fun hb hm ht hf x).norm
    _ = ∑' y, m y * minimalHeatKernel b m t x y * |f y| := by
        refine tsum_congr fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
          (mul_nonneg (le_of_lt (hm y)) (minimalHeatKernel_nonneg hb hm ht x y))]
    _ ≤ Real.sqrt ((m x)⁻¹ * ∑' y, m y * (f y) ^ 2) :=
        Real.tsum_le_of_sum_le
          (fun y ↦ mul_nonneg
            (mul_nonneg (le_of_lt (hm y)) (minimalHeatKernel_nonneg hb hm ht x y)) (abs_nonneg _))
          (sum_minimalHeatKernel_mul_abs_le hb hm ht hf x)

/-- Initial-time identity $(P_0 f)(x) = f(x)$ for every $f : X \to \mathbb{R}$. -/
@[simp, grind =] theorem minimalHeatApply_zero (b : X → X → ℝ) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (f : X → ℝ) (x : X) :
    minimalHeatApply b m 0 f x = f x := by
  rw [minimalHeatApply_def, tsum_eq_single x]
  · rw [minimalHeatKernel_zero_self b hm x, mul_inv_cancel₀ (hm x).ne', one_mul]
  · intro y hyx
    rw [minimalHeatKernel_zero_of_ne b m hyx.symm, mul_zero, zero_mul]

/-- Positivity preservation of the minimal heat semigroup: if $f \ge 0$ and $t \ge 0$, then
$P_t f \ge 0$. -/
theorem minimalHeatApply_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ} (hf : ∀ y, 0 ≤ f y) (x : X) :
    0 ≤ minimalHeatApply b m t f x :=
  tsum_nonneg fun y ↦
    mul_nonneg (mul_nonneg (le_of_lt (hm y)) (minimalHeatKernel_nonneg hb hm ht x y)) (hf y)

/-- Action of $P_t$ on a finitely supported point mass `Finsupp.single y c`:
$(P_t(c\,\mathbf{1}_{\{y\}}))(x) = m(y)\,c\,p_t(x, y)$. -/
theorem minimalHeatApply_finsupp_single (b : X → X → ℝ) (m : X → ℝ) (t : ℝ) (y : X) (c : ℝ)
    (x : X) :
    minimalHeatApply b m t (Finsupp.single y c) x = m y * c * minimalHeatKernel b m t x y := by
  rw [minimalHeatApply_def, tsum_eq_single y]
  · rw [Finsupp.single_eq_same]; ring
  · intro z hzy; rw [Finsupp.single_eq_of_ne hzy, mul_zero]

/-- Scalar homogeneity of `minimalHeatApply`. -/
theorem minimalHeatApply_smul (b : X → X → ℝ) (m : X → ℝ) (t : ℝ) (c : ℝ) (f : X → ℝ) (x : X) :
    minimalHeatApply b m t (c • f) x = c * minimalHeatApply b m t f x := by
  rw [minimalHeatApply_def, minimalHeatApply_def, ← tsum_mul_left]
  exact tsum_congr fun y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Negation equivariance of `minimalHeatApply`. -/
theorem minimalHeatApply_neg (b : X → X → ℝ) (m : X → ℝ) (t : ℝ) (f : X → ℝ) (x : X) :
    minimalHeatApply b m t (-f) x = -minimalHeatApply b m t f x := by
  simpa using minimalHeatApply_smul b m t (-1 : ℝ) f x

/-- Additivity of `minimalHeatApply` on $\ell^2(X, m)$ for $t \ge 0$. -/
theorem minimalHeatApply_add {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {f g : X → ℝ}
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (hg : Summable (fun y ↦ m y * (g y) ^ 2)) (x : X) :
    minimalHeatApply b m t (f + g) x =
      minimalHeatApply b m t f x + minimalHeatApply b m t g x := by
  rw [minimalHeatApply_def, minimalHeatApply_def, minimalHeatApply_def,
    ← (summable_minimalHeatKernel_mul_fun hb hm ht hf x).tsum_add
      (summable_minimalHeatKernel_mul_fun hb hm ht hg x)]
  exact tsum_congr fun y ↦ by simp only [Pi.add_apply]; ring

/-- Subtraction linearity of `minimalHeatApply` on $\ell^2(X, m)$ for $t \ge 0$. -/
theorem minimalHeatApply_sub {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {f g : X → ℝ}
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (hg : Summable (fun y ↦ m y * (g y) ^ 2)) (x : X) :
    minimalHeatApply b m t (f - g) x =
      minimalHeatApply b m t f x - minimalHeatApply b m t g x := by
  have hgn : Summable (fun y ↦ m y * ((-g) y) ^ 2) := hg.congr fun _ ↦ by simp
  rw [sub_eq_add_neg, minimalHeatApply_add hb hm ht hf hgn x, minimalHeatApply_neg, sub_eq_add_neg]

/-- Order monotonicity of `minimalHeatApply` on $\ell^2(X, m)$ for $t \ge 0$. -/
theorem minimalHeatApply_mono {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {f g : X → ℝ}
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (hg : Summable (fun y ↦ m y * (g y) ^ 2))
    (hfg : ∀ y, f y ≤ g y) (x : X) :
    minimalHeatApply b m t f x ≤ minimalHeatApply b m t g x := by
  have hdiff := minimalHeatApply_nonneg hb hm ht (f := g - f)
    (fun y ↦ sub_nonneg.mpr (hfg y)) x
  rw [minimalHeatApply_sub hb hm ht hg hf x] at hdiff
  linarith

/-- On a finite vertex set $X$, `minimalHeatApply` coincides with `dirichletHeatApply` on
`Finset.univ` for $t \ge 0$. -/
theorem minimalHeatApply_eq_dirichletHeatApply_univ [Fintype X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) (f : X → ℝ)
    (x : X) :
    minimalHeatApply b m t f x = dirichletHeatApply b m Finset.univ t f x := by
  rw [minimalHeatApply_def, dirichletHeatApply_def, tsum_fintype]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [minimalHeatKernel_eq_dirichletHeatKernel_univ hb hm ht x y]

private lemma tendsto_dirichletHeatApply_atTop_of_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {g : X → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hg : Summable (fun y ↦ m y * (g y) ^ 2)) (x : X) :
    Filter.Tendsto (fun U : Finset X ↦ dirichletHeatApply b m U t g x)
      Filter.atTop (nhds (minimalHeatApply b m t g x)) := by
  have hmono : Monotone (fun U : Finset X ↦ dirichletHeatApply b m U t g x) := by
    intro U V hUV
    dsimp only
    rw [dirichletHeatApply_def, dirichletHeatApply_def]
    calc ∑ y ∈ U, m y * dirichletHeatKernel b m U t x y * g y
        ≤ ∑ y ∈ U, m y * dirichletHeatKernel b m V t x y * g y :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (dirichletHeatKernel_mono hb hm hUV ht x y)
              (le_of_lt (hm y))) (hg0 y)
      _ ≤ ∑ y ∈ V, m y * dirichletHeatKernel b m V t x y * g y :=
          Finset.sum_le_sum_of_subset_of_nonneg hUV fun y _ _ ↦
            mul_nonneg (mul_nonneg (le_of_lt (hm y))
              (dirichletHeatKernel_nonneg hb hm V ht x y)) (hg0 y)
  have hub : ∀ U : Finset X, dirichletHeatApply b m U t g x ≤ minimalHeatApply b m t g x := by
    intro U
    rw [dirichletHeatApply_def, minimalHeatApply_def]
    calc ∑ y ∈ U, m y * dirichletHeatKernel b m U t x y * g y
        ≤ ∑ y ∈ U, m y * minimalHeatKernel b m t x y * g y :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (dirichletHeatKernel_le_minimalHeatKernel hb hm U ht x y)
              (le_of_lt (hm y))) (hg0 y)
      _ ≤ ∑' y, m y * minimalHeatKernel b m t x y * g y :=
          (summable_minimalHeatKernel_mul_fun hb hm ht hg x).sum_le_tsum U fun y _ ↦
            mul_nonneg (mul_nonneg (le_of_lt (hm y))
              (minimalHeatKernel_nonneg hb hm ht x y)) (hg0 y)
  have hbdd : BddAbove (Set.range fun U : Finset X ↦ dirichletHeatApply b m U t g x) :=
    ⟨minimalHeatApply b m t g x, fun _ ⟨U, hU⟩ ↦ hU ▸ hub U⟩
  have hsup_eq : (⨆ U : Finset X, dirichletHeatApply b m U t g x) =
      minimalHeatApply b m t g x := by
    refine le_antisymm (ciSup_le hub) ?_
    rw [minimalHeatApply_def]
    refine Real.tsum_le_of_sum_le
      (fun y ↦ mul_nonneg (mul_nonneg (le_of_lt (hm y))
        (minimalHeatKernel_nonneg hb hm ht x y)) (hg0 y))
      fun F ↦ ?_
    have hlim : Filter.Tendsto
        (fun U : Finset X ↦ ∑ y ∈ F, m y * dirichletHeatKernel b m U t x y * g y)
        Filter.atTop (nhds (∑ y ∈ F, m y * minimalHeatKernel b m t x y * g y)) :=
      tendsto_sum_finset F fun y _ ↦
        (((tendsto_dirichletHeatKernel_atTop hb hm ht x y).const_mul (m y)).mul_const (g y))
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop F] with U hFU
    calc ∑ y ∈ F, m y * dirichletHeatKernel b m U t x y * g y
        ≤ ∑ y ∈ U, m y * dirichletHeatKernel b m U t x y * g y :=
          Finset.sum_le_sum_of_subset_of_nonneg hFU fun y _ _ ↦
            mul_nonneg (mul_nonneg (le_of_lt (hm y))
              (dirichletHeatKernel_nonneg hb hm U ht x y)) (hg0 y)
      _ = dirichletHeatApply b m U t g x := (dirichletHeatApply_def b m U t g x).symm
      _ ≤ ⨆ V : Finset X, dirichletHeatApply b m V t g x := le_ciSup hbdd U
  rw [← hsup_eq]
  exact tendsto_atTop_ciSup hmono hbdd

/-- **Exhaustion convergence of finite-domain Dirichlet heat semigroups**: for $t \ge 0$,
$f \in \ell^2(X, m)$, and $x \in X$, $(P_t^U f)(x) \to (P_t f)(x)$ along `Filter.atTop` on
$\mathcal{P}_{\mathrm{fin}}(X)$. -/
theorem tendsto_dirichletHeatApply_atTop {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ}
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (x : X) :
    Filter.Tendsto (fun U : Finset X ↦ dirichletHeatApply b m U t f x)
      Filter.atTop (nhds (minimalHeatApply b m t f x)) := by
  let fPos : X → ℝ := fun y ↦ max (f y) 0
  let fNeg : X → ℝ := fun y ↦ max (-f y) 0
  have hfPos_sq : ∀ y, (fPos y) ^ 2 ≤ (f y) ^ 2 := fun y ↦ by
    dsimp only [fPos]
    by_cases hy : 0 ≤ f y
    · rw [max_eq_left hy]
    · rw [max_eq_right (le_of_not_ge hy), zero_pow two_ne_zero]; exact sq_nonneg _
  have hfNeg_sq : ∀ y, (fNeg y) ^ 2 ≤ (f y) ^ 2 := fun y ↦ by
    dsimp only [fNeg]
    by_cases hy : 0 ≤ -f y
    · rw [max_eq_left hy]; exact le_of_eq (by ring)
    · rw [max_eq_right (le_of_not_ge hy), zero_pow two_ne_zero]; exact sq_nonneg _
  have hsumPos : Summable (fun y ↦ m y * (fPos y) ^ 2) :=
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (le_of_lt (hm y)) (sq_nonneg _))
      (fun y ↦ mul_le_mul_of_nonneg_left (hfPos_sq y) (le_of_lt (hm y))) hf
  have hsumNeg : Summable (fun y ↦ m y * (fNeg y) ^ 2) :=
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (le_of_lt (hm y)) (sq_nonneg _))
      (fun y ↦ mul_le_mul_of_nonneg_left (hfNeg_sq y) (le_of_lt (hm y))) hf
  have hdecomp : f = fPos - fNeg := by
    ext y; dsimp only [Pi.sub_apply, fPos, fNeg]
    by_cases hy : 0 ≤ f y
    · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]
    · push Not at hy
      rw [max_eq_right hy.le, max_eq_left (neg_nonneg.mpr hy.le), zero_sub, neg_neg]
  have hdir_sub : ∀ U : Finset X,
      dirichletHeatApply b m U t f x =
        dirichletHeatApply b m U t fPos x - dirichletHeatApply b m U t fNeg x := fun U ↦ by
    rw [hdecomp, dirichletHeatApply_def, dirichletHeatApply_def, dirichletHeatApply_def,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by simp only [Pi.sub_apply]; ring
  rw [show (fun U : Finset X ↦ dirichletHeatApply b m U t f x) =
      fun U : Finset X ↦ dirichletHeatApply b m U t fPos x - dirichletHeatApply b m U t fNeg x
      from funext hdir_sub,
    hdecomp, minimalHeatApply_sub hb hm ht hsumPos hsumNeg x]
  exact (tendsto_dirichletHeatApply_atTop_of_nonneg hb hm ht (fun _ ↦ le_max_right _ _)
    hsumPos x).sub
    (tendsto_dirichletHeatApply_atTop_of_nonneg hb hm ht (fun _ ↦ le_max_right _ _) hsumNeg x)

private lemma sum_mul_minimalHeatApply_sq_le_aux {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ}
    (hf : Summable (fun x ↦ m x * (f x) ^ 2)) (F : Finset X) :
    ∑ x ∈ F, m x * (minimalHeatApply b m t f x) ^ 2 ≤
      Real.exp (-(2 * spectralBottom b m * t)) * ∑' x, m x * (f x) ^ 2 := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · rw [Finset.sum_empty]
    exact mul_nonneg (Real.exp_nonneg _)
      (tsum_nonneg fun x ↦ mul_nonneg (le_of_lt (hm x)) (sq_nonneg _))
  · have hlim : Filter.Tendsto
        (fun U : Finset X ↦ ∑ x ∈ F, m x * (dirichletHeatApply b m U t f x) ^ 2)
        Filter.atTop (nhds (∑ x ∈ F, m x * (minimalHeatApply b m t f x) ^ 2)) :=
      tendsto_sum_finset F fun x _ ↦
        ((tendsto_dirichletHeatApply_atTop hb hm ht hf x).pow 2).const_mul (m x)
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop F] with U hFU
    have hU : U.Nonempty := hF.mono hFU
    have hspec := spectralBottom_le_dirichletEigenvalue_finset hb hm hU
    have hexp : Real.exp (-(2 * dirichletEigenvalue b m (U : Set X) * t)) ≤
        Real.exp (-(2 * spectralBottom b m * t)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ∑ x ∈ F, m x * (dirichletHeatApply b m U t f x) ^ 2
        ≤ ∑ x ∈ U, m x * (dirichletHeatApply b m U t f x) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hFU fun x _ _ ↦
            mul_nonneg (le_of_lt (hm x)) (sq_nonneg _)
      _ ≤ Real.exp (-(2 * dirichletEigenvalue b m (U : Set X) * t)) *
            ∑ x ∈ U, m x * (f x) ^ 2 :=
          sum_mul_dirichletHeatApply_sq_le hb hm U ht f
      _ ≤ Real.exp (-(2 * spectralBottom b m * t)) * ∑ x ∈ U, m x * (f x) ^ 2 :=
          mul_le_mul_of_nonneg_right hexp
            (Finset.sum_nonneg fun x _ ↦ mul_nonneg (le_of_lt (hm x)) (sq_nonneg _))
      _ ≤ Real.exp (-(2 * spectralBottom b m * t)) * ∑' x, m x * (f x) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (hf.sum_le_tsum U fun x _ ↦ mul_nonneg (le_of_lt (hm x)) (sq_nonneg _))
            (Real.exp_nonneg _)

/-- Weighted $\ell^2(X, m)$ summability of $P_t f$ for $t \ge 0$ and $f \in \ell^2(X, m)$. -/
theorem summable_mul_minimalHeatApply_sq {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ}
    (hf : Summable (fun x ↦ m x * (f x) ^ 2)) :
    Summable (fun x ↦ m x * (minimalHeatApply b m t f x) ^ 2) :=
  summable_of_sum_le
    (fun x ↦ mul_nonneg (le_of_lt (hm x)) (sq_nonneg _))
    (sum_mul_minimalHeatApply_sq_le_aux hb hm ht hf)

/-- **Spectral-bottom $\ell^2(X, m)$ contraction** of the minimal heat semigroup: for $t \ge 0$ and
$f \in \ell^2(X, m)$,
$\sum_{x \in X} m(x)\,(P_t f)(x)^2 \le e^{-2 \Lambda(b, m) t} \sum_{x \in X} m(x)\,f(x)^2$. -/
theorem tsum_mul_minimalHeatApply_sq_le {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ}
    (hf : Summable (fun x ↦ m x * (f x) ^ 2)) :
    ∑' x, m x * (minimalHeatApply b m t f x) ^ 2 ≤
      Real.exp (-(2 * spectralBottom b m * t)) * ∑' x, m x * (f x) ^ 2 :=
  Real.tsum_le_of_sum_le
    (fun x ↦ mul_nonneg (le_of_lt (hm x)) (sq_nonneg _))
    (sum_mul_minimalHeatApply_sq_le_aux hb hm ht hf)

end MinimalSemigroup

/-! ### Pointwise Heat Equation on Locally Finite Weighted Graphs -/

section PointwiseHeatEquation

variable {X : Type*}

private lemma abs_dirichletHeatApply_le {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) {r : ℝ} (hr : 0 ≤ r) {f : X → ℝ}
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (v : X) :
    |dirichletHeatApply b m U r f v| ≤ Real.sqrt ((m v)⁻¹ * ∑' y, m y * (f y) ^ 2) := by
  rw [dirichletHeatApply_def]
  have h1 : |∑ y ∈ U, m y * dirichletHeatKernel b m U r v y * f y| ≤
      ∑ y ∈ U, m y * dirichletHeatKernel b m U r v y * |f y| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg
      (mul_nonneg (le_of_lt (hm y)) (dirichletHeatKernel_nonneg hb hm U hr v y))]
  have h2 : ∑ y ∈ U, m y * dirichletHeatKernel b m U r v y * |f y| ≤
      ∑ y ∈ U, m y * minimalHeatKernel b m r v y * |f y| :=
    Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dirichletHeatKernel_le_minimalHeatKernel hb hm U hr v y)
        (le_of_lt (hm y))) (abs_nonneg _)
  exact (h1.trans h2).trans (sum_minimalHeatKernel_mul_abs_le hb hm hr hf v U)

private lemma abs_weightedFormalLaplacian_le_of_bdd {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {g C : X → ℝ}
    (hg : ∀ z, |g z| ≤ C z) (v : X) :
    |weightedFormalLaplacian b m g v| ≤
      (m v)⁻¹ * ∑ z ∈ (hfin v).toFinset, b v z * (C v + C z) := by
  rw [weightedFormalLaplacian_eq_sum_toFinset hfin, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (le_of_lt (hm v)))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    (inv_nonneg.mpr (le_of_lt (hm v)))
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (hb.nonneg v z)]
  refine mul_le_mul_of_nonneg_left ?_ (hb.nonneg v z)
  calc |g v - g z| ≤ |g v| + |g z| := abs_sub _ _
    _ ≤ C v + C z := add_le_add (hg v) (hg z)

private lemma norm_sub_le_of_mem_segment_real {t t' s : ℝ} (hs : s ∈ segment ℝ t t') :
    ‖s - t‖ ≤ ‖t' - t‖ := by
  rcases hs with ⟨a, b, ha, hb, hab, rfl⟩
  have heq : a • t + b • t' - t = b * (t' - t) := by
    simp only [smul_eq_mul]
    calc a * t + b * t' - t = a * t + b * t' - (a + b) * t := by rw [hab, one_mul]
      _ = b * (t' - t) := by ring
  rw [heq, norm_mul, Real.norm_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- **Right-sided pointwise heat equation on $[0, \infty)$** for the minimal heat semigroup:
on a locally finite weighted graph $(X, b, m)$, for every $f \in \ell^2(X, m)$, $x \in X$, and
$t \ge 0$, $\partial_t^+ (P_t f)(x) = -(\mathcal{L}_{b, m} P_t f)(x)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_minimalHeatApply_Ici {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {f : X → ℝ}
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ minimalHeatApply b m s f x)
      (-weightedFormalLaplacian b m (minimalHeatApply b m t f) x) (Set.Ici 0) t := by
  classical
  let K : ℝ := ∑' y, m y * (f y) ^ 2
  let C : X → ℝ := fun z ↦ Real.sqrt ((m z)⁻¹ * K)
  let L : X → ℝ := fun v ↦ (m v)⁻¹ * ∑ z ∈ (hfin v).toFinset, b v z * (C v + C z)
  let M₂ : ℝ := (m x)⁻¹ * ∑ w ∈ (hfin x).toFinset, b x w * (L x + L w)
  have hC_nonneg : ∀ z, 0 ≤ C z := fun _ ↦ Real.sqrt_nonneg _
  have hL_nonneg : ∀ v, 0 ≤ L v := fun v ↦ mul_nonneg (inv_nonneg.mpr (le_of_lt (hm v)))
    (Finset.sum_nonneg fun z _ ↦ mul_nonneg (hb.nonneg v z)
      (add_nonneg (hC_nonneg v) (hC_nonneg z)))
  have hM₂_nonneg : 0 ≤ M₂ := mul_nonneg (inv_nonneg.mpr (le_of_lt (hm x)))
    (Finset.sum_nonneg fun w _ ↦ mul_nonneg (hb.nonneg x w)
      (add_nonneg (hL_nonneg x) (hL_nonneg w)))
  let B₁ : Finset X := insert x (hfin x).toFinset
  let F : ℝ → ℝ := fun s ↦ minimalHeatApply b m s f x
  let D : ℝ → ℝ := fun s ↦ -weightedFormalLaplacian b m (minimalHeatApply b m s f) x
  have hquad_U : ∀ (U : Finset X), B₁ ⊆ U → ∀ t' : ℝ, 0 ≤ t' →
      ‖dirichletHeatApply b m U t' f x - dirichletHeatApply b m U t f x -
        (t' - t) * (-weightedFormalLaplacian b m (dirichletHeatApply b m U t f) x)‖ ≤
        M₂ * ‖t' - t‖ ^ 2 := by
    intro U hBU t' ht'
    have hxU : x ∈ U := hBU (Finset.mem_insert_self x _)
    let FU : ℝ → ℝ := fun s ↦ dirichletHeatApply b m U s f x
    let DU : ℝ → ℝ := fun s ↦ -weightedFormalLaplacian b m (dirichletHeatApply b m U s f) x
    let D2U : ℝ → ℝ := fun s ↦
      -((m x)⁻¹ * ∑ w ∈ (hfin x).toFinset, b x w *
        ((-weightedFormalLaplacian b m (dirichletHeatApply b m U s f) x) -
          (-weightedFormalLaplacian b m (dirichletHeatApply b m U s f) w)))
    have hFU_deriv : ∀ s : ℝ, HasDerivAt FU (DU s) s := fun s ↦ by
      simpa only [FU, DU, weightedFormalLaplacian_apply] using
        hasDerivAt_dirichletHeatApply hb hm f hxU s
    have hDU_eq : ∀ s : ℝ, DU s =
        -((m x)⁻¹ * ∑ w ∈ (hfin x).toFinset, b x w *
          (dirichletHeatApply b m U s f x - dirichletHeatApply b m U s f w)) := fun s ↦ by
      dsimp only [DU]; rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
    have hDU_deriv : ∀ s : ℝ, HasDerivAt DU (D2U s) s := by
      intro s
      rw [funext hDU_eq]
      have hsum : HasDerivAt
          (fun r ↦ ∑ w ∈ (hfin x).toFinset, b x w *
            (dirichletHeatApply b m U r f x - dirichletHeatApply b m U r f w))
          (∑ w ∈ (hfin x).toFinset, b x w *
            ((-weightedFormalLaplacian b m (dirichletHeatApply b m U s f) x) -
              (-weightedFormalLaplacian b m (dirichletHeatApply b m U s f) w))) s := by
        refine HasDerivAt.fun_sum fun w hw ↦ ?_
        have hwU : w ∈ U := hBU (Finset.mem_insert_of_mem hw)
        have hdx : HasDerivAt (fun r ↦ dirichletHeatApply b m U r f x)
            (-weightedFormalLaplacian b m (dirichletHeatApply b m U s f) x) s := hFU_deriv s
        have hdw : HasDerivAt (fun r ↦ dirichletHeatApply b m U r f w)
            (-weightedFormalLaplacian b m (dirichletHeatApply b m U s f) w) s := by
          simpa only [weightedFormalLaplacian_apply] using
            hasDerivAt_dirichletHeatApply hb hm f hwU s
        exact (hdx.sub hdw).const_mul (b x w)
      exact (hsum.const_mul (m x)⁻¹).neg
    have hD2U_bdd : ∀ r ∈ Set.Ici (0 : ℝ), ‖D2U r‖ ≤ M₂ := by
      intro r hr
      have hlap_le : ∀ v : X,
          |weightedFormalLaplacian b m (dirichletHeatApply b m U r f) v| ≤ L v :=
        fun v ↦ abs_weightedFormalLaplacian_le_of_bdd hb hfin hm
          (abs_dirichletHeatApply_le hb hm U hr hf) v
      rw [Real.norm_eq_abs]; dsimp only [D2U, M₂]
      rw [abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt (hm x)))]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        (inv_nonneg.mpr (le_of_lt (hm x)))
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hb.nonneg x w)]
      refine mul_le_mul_of_nonneg_left ?_ (hb.nonneg x w)
      calc |-weightedFormalLaplacian b m (dirichletHeatApply b m U r f) x -
            -weightedFormalLaplacian b m (dirichletHeatApply b m U r f) w|
          ≤ |-weightedFormalLaplacian b m (dirichletHeatApply b m U r f) x| +
              |-weightedFormalLaplacian b m (dirichletHeatApply b m U r f) w| := abs_sub _ _
        _ = |weightedFormalLaplacian b m (dirichletHeatApply b m U r f) x| +
              |weightedFormalLaplacian b m (dirichletHeatApply b m U r f) w| := by
            rw [abs_neg, abs_neg]
        _ ≤ L x + L w := add_le_add (hlap_le x) (hlap_le w)
    have hDU_lip : ∀ s ∈ Set.Ici (0 : ℝ), ‖DU s - DU t‖ ≤ M₂ * ‖s - t‖ := fun s hs ↦
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ (hDU_deriv r).hasDerivWithinAt) hD2U_bdd ht hs
    let GU : ℝ → ℝ := fun s ↦ FU s - s * DU t
    have hGU_deriv : ∀ s ∈ segment ℝ t t',
        HasDerivWithinAt GU (DU s - DU t) (segment ℝ t t') s := fun s _ ↦
      (((hFU_deriv s).sub ((hasDerivAt_id s).mul_const (DU t))).congr_deriv
        (by ring)).hasDerivWithinAt
    have hseg_Ici : segment ℝ t t' ⊆ Set.Ici 0 := (convex_Ici 0).segment_subset ht ht'
    have hGU_bdd : ∀ s ∈ segment ℝ t t', ‖DU s - DU t‖ ≤ M₂ * ‖t' - t‖ := fun s hs ↦
      (hDU_lip s (hseg_Ici hs)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment_real hs) hM₂_nonneg)
    have hmvt := (convex_segment t t').norm_image_sub_le_of_norm_hasDerivWithin_le
      hGU_deriv hGU_bdd (left_mem_segment ℝ t t') (right_mem_segment ℝ t t')
    have hGU_diff : GU t' - GU t = FU t' - FU t - (t' - t) * DU t := by
      dsimp only [GU]; ring
    rw [hGU_diff] at hmvt
    calc ‖FU t' - FU t - (t' - t) * DU t‖
        ≤ (M₂ * ‖t' - t‖) * ‖t' - t‖ := hmvt
      _ = M₂ * ‖t' - t‖ ^ 2 := by ring
  have hquad : ∀ t' : ℝ, 0 ≤ t' → ‖F t' - F t - (t' - t) * D t‖ ≤ M₂ * ‖t' - t‖ ^ 2 := by
    intro t' ht'
    have hDU_lim : Filter.Tendsto
        (fun U : Finset X ↦ -weightedFormalLaplacian b m (dirichletHeatApply b m U t f) x)
        Filter.atTop (nhds (D t)) := by
      have hlap_eq : ∀ g : X → ℝ,
          -weightedFormalLaplacian b m g x =
            -((m x)⁻¹ * ∑ w ∈ (hfin x).toFinset, b x w * (g x - g w)) :=
        fun g ↦ by rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
      simp_rw [hlap_eq]
      dsimp only [D]
      rw [hlap_eq]
      refine ((tendsto_sum_finset (hfin x).toFinset fun w _ ↦ ?_).const_mul (m x)⁻¹).neg
      exact ((tendsto_dirichletHeatApply_atTop hb hm ht hf x).sub
        (tendsto_dirichletHeatApply_atTop hb hm ht hf w)).const_mul (b x w)
    have hlim : Filter.Tendsto
        (fun U : Finset X ↦
          ‖dirichletHeatApply b m U t' f x - dirichletHeatApply b m U t f x -
            (t' - t) * (-weightedFormalLaplacian b m (dirichletHeatApply b m U t f) x)‖)
        Filter.atTop (nhds ‖F t' - F t - (t' - t) * D t‖) :=
      (((tendsto_dirichletHeatApply_atTop hb hm ht' hf x).sub
        (tendsto_dirichletHeatApply_atTop hb hm ht hf x)).sub
        (hDU_lim.const_mul (t' - t))).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop B₁] with U hBU
    exact hquad_U U hBU t' ht'
  rw [hasDerivWithinAt_iff_tendsto]
  have hupper : Filter.Tendsto (fun t' : ℝ ↦ M₂ * ‖t' - t‖)
      (nhdsWithin t (Set.Ici 0)) (nhds 0) := by
    have hc : Continuous (fun t' : ℝ ↦ M₂ * ‖t' - t‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    simpa using (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ hupper
  filter_upwards [self_mem_nhdsWithin] with t' ht'
  change ‖t' - t‖⁻¹ * ‖F t' - F t - (t' - t) * D t‖ ≤ M₂ * ‖t' - t‖
  by_cases htt : ‖t' - t‖ = 0
  · rw [htt, inv_zero, zero_mul, mul_zero]
  · have hpos : 0 < ‖t' - t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm htt)
    calc ‖t' - t‖⁻¹ * ‖F t' - F t - (t' - t) * D t‖
        ≤ ‖t' - t‖⁻¹ * (M₂ * ‖t' - t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hquad t' ht') (inv_nonneg.mpr hpos.le)
      _ = M₂ * ‖t' - t‖ := by rw [sq]; field_simp [hpos.ne']

/-- **Two-sided pointwise heat equation on $(0, \infty)$** for the minimal heat semigroup:
on a locally finite weighted graph $(X, b, m)$, for every $f \in \ell^2(X, m)$, $x \in X$, and
$t > 0$, $\partial_t (P_t f)(x) = -(\mathcal{L}_{b, m} P_t f)(x)$. -/
theorem hasDerivAt_minimalHeatApply {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {f : X → ℝ}
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (x : X) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ minimalHeatApply b m s f x)
      (-weightedFormalLaplacian b m (minimalHeatApply b m t f) x) t :=
  (hasDerivWithinAt_minimalHeatApply_Ici hb hfin hm hf x ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Time continuity of $s \mapsto (P_s f)(x)$ on $[0, \infty)$ for $f \in \ell^2(X, m)$ on a
locally finite weighted graph. -/
theorem continuousOn_minimalHeatApply {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {f : X → ℝ}
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (x : X) :
    ContinuousOn (fun s ↦ minimalHeatApply b m s f x) (Set.Ici 0) :=
  fun _ ht ↦ (hasDerivWithinAt_minimalHeatApply_Ici hb hfin hm hf x ht).continuousWithinAt

/-- **Right-sided pointwise heat equation on $[0, \infty)$** for the minimal heat kernel:
on a locally finite weighted graph $(X, b, m)$, for all $x, y \in X$ and $t \ge 0$,
$\partial_t^+ p_t(x, y) = -(\mathcal{L}_{b, m} (p_t(x, \cdot)))(y)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_minimalHeatKernel_Ici {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) (x y : X) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ minimalHeatKernel b m s x y)
      (-weightedFormalLaplacian b m (minimalHeatKernel b m t x) y) (Set.Ici 0) t := by
  let fx : X →₀ ℝ := Finsupp.single x (m x)⁻¹
  have hfx_sq : Summable (fun z ↦ m z * (fx z) ^ 2) :=
    summable_of_ne_finset_zero (s := fx.support) fun z hz ↦ by
      rw [Finsupp.notMem_support_iff.mp hz, sq, mul_zero, mul_zero]
  have happ : ∀ s : ℝ, minimalHeatApply b m s fx = minimalHeatKernel b m s x := fun s ↦ by
    ext z
    rw [minimalHeatApply_finsupp_single, mul_inv_cancel₀ (hm x).ne', one_mul,
      minimalHeatKernel_symm hb m s z x]
  simpa only [happ] using hasDerivWithinAt_minimalHeatApply_Ici hb hfin hm hfx_sq y ht

/-- **Two-sided pointwise heat equation on $(0, \infty)$** for the minimal heat kernel:
on a locally finite weighted graph $(X, b, m)$, for all $x, y \in X$ and $t > 0$,
$\partial_t p_t(x, y) = -(\mathcal{L}_{b, m} (p_t(x, \cdot)))(y)$. -/
theorem hasDerivAt_minimalHeatKernel {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) (x y : X) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s ↦ minimalHeatKernel b m s x y)
      (-weightedFormalLaplacian b m (minimalHeatKernel b m t x) y) t :=
  (hasDerivWithinAt_minimalHeatKernel_Ici hb hfin hm x y ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Time continuity of $s \mapsto p_s(x, y)$ on $[0, \infty)$ on a locally finite weighted graph. -/
theorem continuousOn_minimalHeatKernel {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) (x y : X) :
    ContinuousOn (fun s ↦ minimalHeatKernel b m s x y) (Set.Ici 0) :=
  fun _ ht ↦ (hasDerivWithinAt_minimalHeatKernel_Ici hb hfin hm x y ht).continuousWithinAt

end PointwiseHeatEquation

/-! ### Concrete Two-Vertex Closed-Form and Strict-Exhaustion Benchmarks -/

section ConcreteBenchmarks

private lemma isLocallyFiniteWeight_finite {X : Type*} [Finite X] (b : X → X → ℝ) :
    IsLocallyFiniteWeight b :=
  fun _ ↦ Set.toFinite _

private lemma eq_const_on_Ici_of_hasDerivWithinAt_zero {g : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s) {t : ℝ} (ht : 0 ≤ t) :
    g t = g 0 := by
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg (C := 0) (fun _ _ ↦ by simp) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  exact hmvt

private lemma minimalHeatKernel_fin2_closed_form {t : ℝ} (ht : 0 ≤ t) :
    let b := simpleGraphWeight (⊤ : SimpleGraph (Fin 2))
    let m : Fin 2 → ℝ := fun _ ↦ 1
    minimalHeatKernel b m t 0 0 = (1 + Real.exp (-2 * t)) / 2 ∧
      minimalHeatKernel b m t 0 1 = (1 - Real.exp (-2 * t)) / 2 := by
  let b := simpleGraphWeight (⊤ : SimpleGraph (Fin 2))
  let m : Fin 2 → ℝ := fun _ ↦ 1
  have hb : IsGraphWeight b := isGraphWeight_simpleGraphWeight _
  have hfin : IsLocallyFiniteWeight b := isLocallyFiniteWeight_finite b
  have hm : ∀ x : Fin 2, 0 < m x := fun _ ↦ zero_lt_one
  have hb01 : b 0 1 = 1 := simpleGraphWeight_of_adj (G := (⊤ : SimpleGraph (Fin 2))) (by decide)
  have hb10 : b 1 0 = 1 := simpleGraphWeight_of_adj (G := (⊤ : SimpleGraph (Fin 2))) (by decide)
  have hlap0 : ∀ f : Fin 2 → ℝ, weightedFormalLaplacian b m f 0 = f 0 - f 1 := fun f ↦ by
    rw [weightedFormalLaplacian_apply, formalLaplacian_def, tsum_fintype, Fin.sum_univ_two,
      hb.diag 0, hb01]
    simp [m]
  have hlap1 : ∀ f : Fin 2 → ℝ, weightedFormalLaplacian b m f 1 = f 1 - f 0 := fun f ↦ by
    rw [weightedFormalLaplacian_apply, formalLaplacian_def, tsum_fintype, Fin.sum_univ_two,
      hb10, hb.diag 1]
    simp [m]
  let u : ℝ → ℝ := fun s ↦ minimalHeatKernel b m s 0 0
  let v : ℝ → ℝ := fun s ↦ minimalHeatKernel b m s 0 1
  have hu_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (-(u s - v s)) (Set.Ici 0) s :=
    fun s hs ↦ by
      simpa only [u, v, hlap0] using hasDerivWithinAt_minimalHeatKernel_Ici hb hfin hm 0 0 hs
  have hv_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v (-(v s - u s)) (Set.Ici 0) s :=
    fun s hs ↦ by
      simpa only [u, v, hlap1] using hasDerivWithinAt_minimalHeatKernel_Ici hb hfin hm 0 1 hs
  have hsum_eq : u t + v t = 1 := by
    have hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ u r + v r) 0 (Set.Ici 0) s :=
      fun s hs ↦ ((hu_deriv s hs).add (hv_deriv s hs)).congr_deriv (by ring)
    have h0 := eq_const_on_Ici_of_hasDerivWithinAt_zero hd ht
    have hu0 : u 0 = 1 := by simp [u, m, minimalHeatKernel_zero_self b hm]
    have hv0 : v 0 = 0 := minimalHeatKernel_zero_of_ne b m (by decide)
    linarith
  have hdiff_eq : u t - v t = Real.exp (-2 * t) := by
    have hd : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ Real.exp (2 * r) * (u r - v r)) 0 (Set.Ici 0) s := by
      intro s hs
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (2 * r)) (Real.exp (2 * s) * 2)
          (Set.Ici 0) s := hlin.exp.hasDerivWithinAt
      exact (hexp.mul ((hu_deriv s hs).sub (hv_deriv s hs))).congr_deriv
        (by simp only [Pi.sub_apply]; ring)
    have h0 := eq_const_on_Ici_of_hasDerivWithinAt_zero hd ht
    have hu0 : u 0 = 1 := by simp [u, m, minimalHeatKernel_zero_self b hm]
    have hv0 : v 0 = 0 := minimalHeatKernel_zero_of_ne b m (by decide)
    have hprod : Real.exp (2 * t) * (u t - v t) = 1 := by
      simpa [hu0, hv0] using h0
    calc u t - v t = (Real.exp (2 * t))⁻¹ * (Real.exp (2 * t) * (u t - v t)) := by
          field_simp [(Real.exp_pos (2 * t)).ne']
      _ = Real.exp (-2 * t) := by rw [hprod, mul_one, ← Real.exp_neg]; ring_nf
  exact ⟨by linarith, by linarith⟩

/-- Concrete closed-form witness on $K_2 = \mathrm{Fin}\,2$ with unit edge weight and unit vertex
measure: for all $t \ge 0$, $p_t(0, 0) = (1 + e^{-2 t}) / 2$ and
$p_t(0, 1) = (1 - e^{-2 t}) / 2$. -/
theorem exists_minimalHeatKernel_fin2 :
    ∃ (b : Fin 2 → Fin 2 → ℝ) (m : Fin 2 → ℝ),
      IsGraphWeight b ∧ IsLocallyFiniteWeight b ∧ (∀ x, 0 < m x) ∧
      ∀ t : ℝ, 0 ≤ t →
        minimalHeatKernel b m t 0 0 = (1 + Real.exp (-2 * t)) / 2 ∧
        minimalHeatKernel b m t 0 1 = (1 - Real.exp (-2 * t)) / 2 :=
  ⟨simpleGraphWeight (⊤ : SimpleGraph (Fin 2)), fun _ ↦ 1,
    isGraphWeight_simpleGraphWeight _, isLocallyFiniteWeight_finite _, fun _ ↦ zero_lt_one,
    fun _ ht ↦ minimalHeatKernel_fin2_closed_form ht⟩

/-- Strict domain-exhaustion inequality on $K_2 = \mathrm{Fin}\,2$: for every $t > 0$, the
singleton Dirichlet heat kernel $p_t^{\{0\}}$ is strictly smaller than the minimal heat kernel
$p_t$ both on-diagonal ($e^{-t} < (1 + e^{-2 t}) / 2$) and off-diagonal
($0 < (1 - e^{-2 t}) / 2$). -/
theorem minimalHeatKernel_gt_dirichletHeatKernel_fin2 {t : ℝ} (ht : 0 < t) :
    let b := simpleGraphWeight (⊤ : SimpleGraph (Fin 2))
    let m : Fin 2 → ℝ := fun _ ↦ 1
    dirichletHeatKernel b m ({0} : Finset (Fin 2)) t 0 0 < minimalHeatKernel b m t 0 0 ∧
      dirichletHeatKernel b m ({0} : Finset (Fin 2)) t 0 1 < minimalHeatKernel b m t 0 1 := by
  let b := simpleGraphWeight (⊤ : SimpleGraph (Fin 2))
  let m : Fin 2 → ℝ := fun _ ↦ 1
  have hb : IsGraphWeight b := isGraphWeight_simpleGraphWeight _
  have hm : ∀ x : Fin 2, 0 < m x := fun _ ↦ zero_lt_one
  obtain ⟨h00, h01⟩ := minimalHeatKernel_fin2_closed_form ht.le
  have hsingle01 : dirichletHeatKernel b m ({0} : Finset (Fin 2)) t 0 1 = 0 :=
    dirichletHeatKernel_of_notMem_right b m t 0 (by decide)
  have hb01 : b 0 1 = 1 := simpleGraphWeight_of_adj (G := (⊤ : SimpleGraph (Fin 2))) (by decide)
  have hsingle00 : dirichletHeatKernel b m ({0} : Finset (Fin 2)) t 0 0 = Real.exp (-t) := by
    obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_dirichletEigenvalue hb hm
      (Finset.singleton_nonempty (0 : Fin 2))
    have htr := sum_mul_dirichletHeatKernel_diag_eq hb hm ({0} : Finset (Fin 2)) t
    have hcard : ({0} : Finset (Fin 2)).card = 1 := rfl
    have huniv : (Finset.univ : Finset (Fin ({0} : Finset (Fin 2)).card)) = {i₀} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by omega)
    rw [Finset.sum_singleton, show m 0 = 1 from rfl, one_mul, huniv, Finset.sum_singleton,
      hi₀] at htr
    have hcoe : (({0} : Finset (Fin 2)) : Set (Fin 2)) = {0} := by simp
    have heig : dirichletEigenvalue b m (({0} : Finset (Fin 2)) : Set (Fin 2)) = 1 := by
      rw [hcoe, dirichletEigenvalue_singleton hb hm 0, weightedDegree_def, tsum_fintype,
        Fin.sum_univ_two, hb.diag 0, hb01]
      simp [m]
    rw [htr, heig, mul_one]
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp2_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_sq : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  refine ⟨?_, ?_⟩
  · change dirichletHeatKernel b m ({0} : Finset (Fin 2)) t 0 0 < minimalHeatKernel b m t 0 0
    rw [hsingle00, h00, hexp_sq]
    have hpos : 0 < (1 - Real.exp (-t)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_lt.ne')
    nlinarith
  · change dirichletHeatKernel b m ({0} : Finset (Fin 2)) t 0 1 < minimalHeatKernel b m t 0 1
    rw [hsingle01, h01]
    linarith

end ConcreteBenchmarks

end WeightedGraph
