/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GeneratingFunction.KleeneFixedPoint
public import PaperLib.Probability.GeneratingFunction.Multivariate

/-!
# Multitype Offspring Generating Operators and Extinction Fixed Points

This module specializes the coordinatewise unit-cube Kleene fixed-point theory
(`PaperLib.Probability.GeneratingFunction.KleeneFixedPoint`) to multitype Galton--Watson
offspring probability generating operators built from
`PaperLib.Probability.GeneratingFunction.Multivariate`:

1. For a finite type set `ι` and an indexed family `p : ι → PMF (ι → ℕ)` of discrete offspring
   distributions, the multitype offspring generating operator
   `PaperLib.ProbabilityTheory.offspringPGFMap p : (ι → ℝ) → (ι → ℝ)` is defined coordinatewise by
   `offspringPGFMap p x i = multivariatePGF (p i) x`, and the multitype extinction probability
   vector `PaperLib.ProbabilityTheory.extinctionFixedPt p : ι → ℝ` is defined as the forward Kleene
   fixed-point candidate `kleeneMinFixedPt (offspringPGFMap p)`.
2. We establish self-mapping of `[-1, 1]^ι` and `[0, 1]^ι`, exact evaluations at `1` and `0`,
   coordinatewise monotonicity on `[0, 1]^ι`, and product-topology continuity on `[-1, 1]^ι` and
   `[0, 1]^ι` for `offspringPGFMap p`.
3. Applying the Kleene fixed-point theorem on `[0, 1]^ι`, we prove that `extinctionFixedPt p` is
   the least fixed point of `offspringPGFMap p` in `[0, 1]^ι` (`IsLeast`), that forward iterates
   `(offspringPGFMap p)^[n] 0` converge monotonically to `extinctionFixedPt p`, that the backward
   Kleene fixed point `kleeneMaxFixedPt (offspringPGFMap p)` equals `1` and is the greatest fixed
   point in `[0, 1]^ι` (`IsGreatest`), and that `extinctionFixedPt` is monotone with respect to
   pointwise dominance of offspring generating functions on `[0, 1]^ι`.
4. We evaluate pure-death (`PMF.pure 0`) and pure-persistence (`PMF.pure (Pi.single i 1)`)
   benchmarks, yielding `extinctionFixedPt = 1` and `extinctionFixedPt = 0`, together with
   nontrivial separation on nonempty finite types.

## Main definitions

* `PaperLib.ProbabilityTheory.offspringPGFMap`: multitype offspring generating operator
  `x ↦ fun i ↦ multivariatePGF (p i) x` for `p : ι → PMF (ι → ℕ)`.
* `PaperLib.ProbabilityTheory.extinctionFixedPt`: multitype extinction probability vector
  `kleeneMinFixedPt (offspringPGFMap p)`.

## Main results

* `PaperLib.ProbabilityTheory.mapsTo_offspringPGFMap_Icc_neg_one_one`,
  `PaperLib.ProbabilityTheory.mapsTo_offspringPGFMap_unitCube`,
  `PaperLib.ProbabilityTheory.monotoneOn_offspringPGFMap_unitCube`,
  `PaperLib.ProbabilityTheory.continuousOn_offspringPGFMap_Icc_neg_one_one`,
  `PaperLib.ProbabilityTheory.continuousOn_offspringPGFMap_unitCube`: self-mapping, monotonicity,
  and continuity of `offspringPGFMap p`.
* `PaperLib.ProbabilityTheory.isLeast_fixedPoints_unitCube_extinctionFixedPt`,
  `PaperLib.ProbabilityTheory.kleeneMaxFixedPt_offspringPGFMap`,
  `PaperLib.ProbabilityTheory.isGreatest_fixedPoints_unitCube_offspringPGFMap_one`: least and
  greatest fixed-point characterizations of `extinctionFixedPt p` and `1` on `[0, 1]^ι`.
* `PaperLib.ProbabilityTheory.extinctionFixedPt_mono`: monotonicity of `extinctionFixedPt` under
  pointwise dominance of offspring generating functions on `[0, 1]^ι`.
* `PaperLib.ProbabilityTheory.offspringPGFMap_pure_zero`,
  `PaperLib.ProbabilityTheory.extinctionFixedPt_pure_zero`,
  `PaperLib.ProbabilityTheory.offspringPGFMap_pure_single`,
  `PaperLib.ProbabilityTheory.extinctionFixedPt_pure_single`: pure-death and pure-persistence
  benchmarks.

## References

* [K. B. Athreya and P. E. Ney, *Branching Processes*][athreya-ney-1972] (1972), Springer,
  doi:10.1007/978-3-642-65371-1.
* [T. E. Harris, *The Theory of Branching Processes*][harris-1963] (1963), Springer,
  doi:10.1007/978-3-642-51866-9.
* [S. Janson, *Functional limit theorems for multitype branching processes and generalized Pólya
  urns*][janson-2004], Stochastic Processes and their Applications (2004),
  doi:10.1016/j.spa.2003.12.002.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer
  Nature Switzerland, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* Clotilde Djuikem, Julien Arino, *Transmission of multiple pathogens across species*,
  arXiv:2405.20264 (2025) (source licensed under CC BY 4.0).

## Tags

branching process, multitype Galton-Watson, probability generating function, extinction probability,
Kleene fixed point
-/

public section

open Set Filter
open scoped Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section Definitions

variable {ι : Type*} [Fintype ι]

/-- The multitype offspring probability generating operator
$F_p : \mathbb{R}^\iota \to \mathbb{R}^\iota$ associated with an indexed family
$p : \iota \to \mathrm{PMF}(\mathbb{N}^\iota)$ on a finite type $\iota$, defined coordinatewise by
$(F_p(x))_i = G_{p_i}(x)$. -/
noncomputable def offspringPGFMap (p : ι → PMF (ι → ℕ)) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ multivariatePGF (p i) x

/-- Coordinatewise evaluation of `PaperLib.ProbabilityTheory.offspringPGFMap`. -/
@[simp, grind =]
lemma offspringPGFMap_apply (p : ι → PMF (ι → ℕ)) (x : ι → ℝ) (i : ι) :
    offspringPGFMap p x i = multivariatePGF (p i) x := by
  rfl

/-- The multitype extinction probability vector $q^*(p) = x_*^{F_p} \in [0, 1]^\iota$ associated
with an offspring distribution family $p : \iota \to \mathrm{PMF}(\mathbb{N}^\iota)$ on a finite
type $\iota$, defined as the forward Kleene fixed-point candidate of `offspringPGFMap p`. -/
noncomputable def extinctionFixedPt (p : ι → PMF (ι → ℕ)) : ι → ℝ :=
  kleeneMinFixedPt (offspringPGFMap p)

/-- Operator-level characterization of `PaperLib.ProbabilityTheory.extinctionFixedPt` as
`kleeneMinFixedPt (offspringPGFMap p)`. -/
lemma extinctionFixedPt_eq_kleeneMinFixedPt (p : ι → PMF (ι → ℕ)) :
    extinctionFixedPt p = kleeneMinFixedPt (offspringPGFMap p) := by
  rfl

/-- Coordinatewise supremum formula for `PaperLib.ProbabilityTheory.extinctionFixedPt`. -/
lemma extinctionFixedPt_apply (p : ι → PMF (ι → ℕ)) (i : ι) :
    extinctionFixedPt p i = sSup (Set.range fun n : ℕ ↦ (offspringPGFMap p)^[n] 0 i) := by
  rw [extinctionFixedPt_eq_kleeneMinFixedPt, kleeneMinFixedPt_apply]

end Definitions

section RegularityAndEvaluations

variable {ι : Type*} [Fintype ι]

/-- For any family $p : \iota \to \mathrm{PMF}(\mathbb{N}^\iota)$ on a finite type $\iota$,
`offspringPGFMap p` maps the cube $[-1, 1]^\iota$ into itself. -/
theorem mapsTo_offspringPGFMap_Icc_neg_one_one (p : ι → PMF (ι → ℕ)) :
    Set.MapsTo (offspringPGFMap p) (Set.Icc (-1 : ι → ℝ) 1) (Set.Icc (-1 : ι → ℝ) 1) := by
  intro x hx
  have habs : ∀ j : ι, |x j| ≤ 1 := fun j ↦ abs_le.mpr ⟨hx.1 j, hx.2 j⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Pi.neg_apply, Pi.one_apply, offspringPGFMap_apply]
    exact (abs_le.mp (abs_multivariatePGF_le_one (p i) habs)).1
  · rw [Pi.one_apply, offspringPGFMap_apply]
    exact (abs_le.mp (abs_multivariatePGF_le_one (p i) habs)).2

/-- For any family $p : \iota \to \mathrm{PMF}(\mathbb{N}^\iota)$ on a finite type $\iota$,
`offspringPGFMap p` maps the unit cube $[0, 1]^\iota$ into itself. -/
theorem mapsTo_offspringPGFMap_unitCube (p : ι → PMF (ι → ℕ)) :
    Set.MapsTo (offspringPGFMap p) (Set.Icc (0 : ι → ℝ) 1) (Set.Icc (0 : ι → ℝ) 1) := by
  intro x hx
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Pi.zero_apply, offspringPGFMap_apply]
    exact (multivariatePGF_mem_Icc (p i) hx).1
  · rw [Pi.one_apply, offspringPGFMap_apply]
    exact (multivariatePGF_mem_Icc (p i) hx).2

/-- Evaluating `offspringPGFMap p` at the all-ones vector yields $1$. -/
@[simp, grind =]
theorem offspringPGFMap_one (p : ι → PMF (ι → ℕ)) : offspringPGFMap p 1 = 1 := by
  ext i
  rw [offspringPGFMap_apply, multivariatePGF_one, Pi.one_apply]

/-- Evaluating `offspringPGFMap p` at the zero vector yields $i \mapsto p_i(0)$. -/
@[simp, grind =]
theorem offspringPGFMap_zero (p : ι → PMF (ι → ℕ)) :
    offspringPGFMap p 0 = fun i ↦ (p i 0).toReal := by
  ext i
  rw [offspringPGFMap_apply, multivariatePGF_zero]

/-- Coordinatewise monotonicity of `offspringPGFMap p` on the unit cube $[0, 1]^\iota$. -/
theorem monotoneOn_offspringPGFMap_unitCube (p : ι → PMF (ι → ℕ)) :
    MonotoneOn (offspringPGFMap p) (Set.Icc (0 : ι → ℝ) 1) :=
  fun x hx y hy hxy i ↦ by
    rw [offspringPGFMap_apply, offspringPGFMap_apply]
    exact multivariatePGF_mono (p i) hx.1 hxy hy.2

/-- Continuity of `offspringPGFMap p` on $[-1, 1]^\iota$ in the product topology. -/
theorem continuousOn_offspringPGFMap_Icc_neg_one_one (p : ι → PMF (ι → ℕ)) :
    ContinuousOn (offspringPGFMap p) (Set.Icc (-1 : ι → ℝ) 1) :=
  continuousOn_pi.mpr fun i ↦ by
    simpa only [offspringPGFMap_apply] using continuousOn_multivariatePGF_Icc_neg_one_one (p i)

/-- Continuity of `offspringPGFMap p` on $[0, 1]^\iota$ in the product topology. -/
theorem continuousOn_offspringPGFMap_unitCube (p : ι → PMF (ι → ℕ)) :
    ContinuousOn (offspringPGFMap p) (Set.Icc (0 : ι → ℝ) 1) :=
  continuousOn_pi.mpr fun i ↦ by
    simpa only [offspringPGFMap_apply] using continuousOn_multivariatePGF (p i)

end RegularityAndEvaluations

section ExtinctionFixedPoint

variable {ι : Type*} [Fintype ι]

/-- The extinction probability vector `extinctionFixedPt p` lies in the unit cube $[0, 1]^\iota$. -/
theorem extinctionFixedPt_mem_Icc (p : ι → PMF (ι → ℕ)) :
    extinctionFixedPt p ∈ Set.Icc (0 : ι → ℝ) 1 := by
  rw [extinctionFixedPt_eq_kleeneMinFixedPt]
  exact kleeneMinFixedPt_mem_Icc (mapsTo_offspringPGFMap_unitCube p)

/-- Nonnegativity `0 ≤ extinctionFixedPt p` on a finite type $\iota$. -/
theorem extinctionFixedPt_nonneg (p : ι → PMF (ι → ℕ)) : 0 ≤ extinctionFixedPt p :=
  (extinctionFixedPt_mem_Icc p).1

/-- Coordinatewise upper bound `extinctionFixedPt p ≤ 1` on a finite type $\iota$. -/
theorem extinctionFixedPt_le_one (p : ι → PMF (ι → ℕ)) : extinctionFixedPt p ≤ 1 :=
  (extinctionFixedPt_mem_Icc p).2

/-- The extinction probability vector `extinctionFixedPt p` is a fixed point of
`offspringPGFMap p`. -/
theorem extinctionFixedPt_fixed (p : ι → PMF (ι → ℕ)) :
    offspringPGFMap p (extinctionFixedPt p) = extinctionFixedPt p := by
  rw [extinctionFixedPt_eq_kleeneMinFixedPt]
  exact kleeneMinFixedPt_fixed (mapsTo_offspringPGFMap_unitCube p)
    (monotoneOn_offspringPGFMap_unitCube p) (continuousOn_offspringPGFMap_unitCube p)

/-- The forward Kleene iterates $n \mapsto F_p^{[n]}(0)$ of `offspringPGFMap p` form a monotone
sequence in $\mathbb{R}^\iota$. -/
theorem monotone_iterate_zero_offspringPGFMap (p : ι → PMF (ι → ℕ)) :
    Monotone (fun n : ℕ ↦ (offspringPGFMap p)^[n] 0) :=
  monotone_iterate_zero_of_monotoneOn_unitCube (mapsTo_offspringPGFMap_unitCube p)
    (monotoneOn_offspringPGFMap_unitCube p)

/-- Every forward iterate $(F_p)^{[n]}(0)$ is bounded above coordinatewise by
`extinctionFixedPt p`. -/
theorem iterate_zero_le_extinctionFixedPt (p : ι → PMF (ι → ℕ)) (n : ℕ) :
    (offspringPGFMap p)^[n] 0 ≤ extinctionFixedPt p := by
  rw [extinctionFixedPt_eq_kleeneMinFixedPt]
  exact iterate_zero_le_kleeneMinFixedPt (mapsTo_offspringPGFMap_unitCube p) n

/-- The forward iterates $(F_p)^{[n]}(0)$ converge to `extinctionFixedPt p` in the product topology
as $n \to \infty$. -/
theorem tendsto_iterate_zero_extinctionFixedPt (p : ι → PMF (ι → ℕ)) :
    Tendsto (fun n : ℕ ↦ (offspringPGFMap p)^[n] 0) atTop (𝓝 (extinctionFixedPt p)) := by
  rw [extinctionFixedPt_eq_kleeneMinFixedPt]
  exact tendsto_iterate_zero_kleeneMinFixedPt (mapsTo_offspringPGFMap_unitCube p)
    (monotoneOn_offspringPGFMap_unitCube p)

/-- Every pre-fixed point $x \in [0, 1]^\iota$ satisfying $F_p(x) \le x$ dominates
`extinctionFixedPt p`. -/
theorem extinctionFixedPt_le_of_map_le {p : ι → PMF (ι → ℕ)}
    {x : ι → ℝ} (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) (hfx : offspringPGFMap p x ≤ x) :
    extinctionFixedPt p ≤ x := by
  rw [extinctionFixedPt_eq_kleeneMinFixedPt]
  exact kleeneMinFixedPt_le_of_map_le (mapsTo_offspringPGFMap_unitCube p)
    (monotoneOn_offspringPGFMap_unitCube p) hx hfx

/-- The extinction probability vector `extinctionFixedPt p` is the least fixed point of
`offspringPGFMap p` in $[0, 1]^\iota$. -/
theorem isLeast_fixedPoints_unitCube_extinctionFixedPt (p : ι → PMF (ι → ℕ)) :
    IsLeast {x : ι → ℝ | x ∈ Set.Icc (0 : ι → ℝ) 1 ∧ offspringPGFMap p x = x}
      (extinctionFixedPt p) := by
  rw [extinctionFixedPt_eq_kleeneMinFixedPt]
  exact isLeast_fixedPoints_unitCube_kleeneMinFixedPt (mapsTo_offspringPGFMap_unitCube p)
    (monotoneOn_offspringPGFMap_unitCube p) (continuousOn_offspringPGFMap_unitCube p)

/-- The backward Kleene fixed-point candidate of `offspringPGFMap p` equals the all-ones vector
$1$. -/
@[simp, grind =]
theorem kleeneMaxFixedPt_offspringPGFMap (p : ι → PMF (ι → ℕ)) :
    kleeneMaxFixedPt (offspringPGFMap p) = 1 :=
  kleeneMaxFixedPt_eq_one_of_map_one (offspringPGFMap_one p)

/-- The all-ones vector $1$ is the greatest fixed point of `offspringPGFMap p` in $[0, 1]^\iota$. -/
theorem isGreatest_fixedPoints_unitCube_offspringPGFMap_one (p : ι → PMF (ι → ℕ)) :
    IsGreatest {x : ι → ℝ | x ∈ Set.Icc (0 : ι → ℝ) 1 ∧ offspringPGFMap p x = x} 1 := by
  simpa only [kleeneMaxFixedPt_offspringPGFMap] using
    isGreatest_fixedPoints_unitCube_kleeneMaxFixedPt (mapsTo_offspringPGFMap_unitCube p)
      (monotoneOn_offspringPGFMap_unitCube p) (continuousOn_offspringPGFMap_unitCube p)

/-- Monotonicity of `extinctionFixedPt` in the offspring generating operator: if
$G_{p_i}(x) \le G_{r_i}(x)$ for all $x \in [0, 1]^\iota$ and $i \in \iota$, then
`extinctionFixedPt p ≤ extinctionFixedPt r`. -/
theorem extinctionFixedPt_mono {p r : ι → PMF (ι → ℕ)}
    (hpr : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ∀ i : ι,
      multivariatePGF (p i) x ≤ multivariatePGF (r i) x) :
    extinctionFixedPt p ≤ extinctionFixedPt r := by
  rw [extinctionFixedPt_eq_kleeneMinFixedPt, extinctionFixedPt_eq_kleeneMinFixedPt]
  exact kleeneMinFixedPt_mono (mapsTo_offspringPGFMap_unitCube p)
    (mapsTo_offspringPGFMap_unitCube r) (monotoneOn_offspringPGFMap_unitCube p) fun x hx i ↦ by
      rw [offspringPGFMap_apply, offspringPGFMap_apply]
      exact hpr x hx i

end ExtinctionFixedPoint

section Benchmarks

variable {ι : Type*} [Fintype ι]

/-- Under pure death ($p_i = \delta_0$ for all $i \in \iota$), `offspringPGFMap` is the constant
all-ones operator $x \mapsto 1$. -/
@[simp, grind =]
theorem offspringPGFMap_pure_zero :
    offspringPGFMap (fun _ : ι ↦ PMF.pure (0 : ι → ℕ)) = fun _ ↦ 1 := by
  ext x i
  simp [multivariatePGF_pure]

/-- Under pure death ($p_i = \delta_0$ for all $i \in \iota$), the extinction probability vector
equals $1$. -/
@[simp, grind =]
theorem extinctionFixedPt_pure_zero :
    extinctionFixedPt (fun _ : ι ↦ PMF.pure (0 : ι → ℕ)) = 1 := by
  have hfix := extinctionFixedPt_fixed (fun _ : ι ↦ PMF.pure (0 : ι → ℕ))
  rwa [offspringPGFMap_pure_zero, eq_comm] at hfix

/-- Under pure persistence ($p_i = \delta_{e_i}$ for all $i \in \iota$), `offspringPGFMap` is the
identity map on $\mathbb{R}^\iota$. -/
@[simp, grind =]
theorem offspringPGFMap_pure_single [DecidableEq ι] :
    offspringPGFMap (fun i : ι ↦ PMF.pure (Pi.single i 1)) = id := by
  ext x i
  rw [offspringPGFMap_apply, multivariatePGF_pure, id_eq, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, pow_one]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, pow_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Under pure persistence ($p_i = \delta_{e_i}$ for all $i \in \iota$), the extinction probability
vector equals $0$. -/
@[simp, grind =]
theorem extinctionFixedPt_pure_single [DecidableEq ι] :
    extinctionFixedPt (fun i : ι ↦ PMF.pure (Pi.single i 1)) = 0 := by
  rw [extinctionFixedPt_eq_kleeneMinFixedPt, offspringPGFMap_pure_single, kleeneMinFixedPt_id]

/-- On any nonempty finite type $\iota$, the pure-persistence and pure-death offspring families have
distinct extinction probability vectors ($0 \ne 1$). -/
theorem extinctionFixedPt_pure_single_ne_pure_zero [DecidableEq ι] [Nonempty ι] :
    extinctionFixedPt (fun i : ι ↦ PMF.pure (Pi.single i 1)) ≠
      extinctionFixedPt (fun _ : ι ↦ PMF.pure (0 : ι → ℕ)) := by
  rw [extinctionFixedPt_pure_single, extinctionFixedPt_pure_zero]
  exact zero_ne_one

end Benchmarks

section Witnesses

-- Non-vacuity witness on `Fin 2` realizing extremal extinction vectors `0 < 1`.
example :
    ∃ p₀ p₁ : Fin 2 → PMF (Fin 2 → ℕ),
      extinctionFixedPt p₀ = 0 ∧
      extinctionFixedPt p₁ = 1 ∧
      extinctionFixedPt p₀ < extinctionFixedPt p₁ := by
  refine ⟨fun i ↦ PMF.pure (Pi.single i 1), fun _ ↦ PMF.pure 0,
    extinctionFixedPt_pure_single, extinctionFixedPt_pure_zero, ?_⟩
  rw [extinctionFixedPt_pure_single, extinctionFixedPt_pure_zero]
  exact Pi.lt_def.mpr ⟨fun _ ↦ zero_le_one, 0, zero_lt_one⟩

end Witnesses

end PaperLib.ProbabilityTheory
