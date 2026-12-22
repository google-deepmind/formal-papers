module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Classical Exterior Penalty Methods

Classical exterior penalty theory for constrained minimization of an objective $f : X \to
\mathbb{R}$
over a feasible set $S_h = \{z \in S \mid h(z) = 0\}$ defined by a nonnegative penalty function
$h : X \to \mathbb{R}$ on an ambient constraint domain $S \subseteq X$, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Penalized objectives and penalty-feasible set**: `PaperLib.Optimization.penalizedObj`,
   `PaperLib.Optimization.exteriorPenalty`, and `PaperLib.Optimization.penaltyFeasibleSet`,
   definitional/evaluation/monotonicity-in-parameter APIs, continuity and `ContinuousOn`
   preservation, closedness and compactness of `penaltyFeasibleSet`, and Weierstrass attainment on
   compact nonempty sets.
2. **Pairwise, parametric, and sequential monotonicity**: for global minimizers on $S$, increasing
   the penalty parameter $\tau_1 < \tau_2$ yields $h(z_2) \le h(z_1)$, $f(z_1) \le f(z_2)$ (when
   $0 \le \tau_1$), and $f(z_1) + \tau_1 h(z_1) \le f(z_2) + \tau_2 h(z_2)$ (when $0 \le h(z_2)$),
   together with `Antitone` / `Monotone` sequence and `AntitoneOn` / `MonotoneOn` parameter-family
   corollaries on arbitrary sets $X$.
3. **Value sandwich and $O(\gamma^{-1})$ violation inequalities**: for $0 \le \tau$, $0 \le h(z)$,
   and a global minimizer $z$ of the penalized objective on $S$, every feasible $w \in S_h$
   satisfies
   $f(z) \le f(z) + \tau h(z) \le f(w)$, and for $\gamma > 0$ with lower bound $m \le f(z)$,
   $h(z) \le (f(w) - m) / \gamma$.
4. **Cluster-point, subsequential, and full-sequence convergence**:
   - **Bounded-penalty convergence**: if $h(z_k) \to 0$ (without assuming $\tau_k \to \infty$),
     then every cluster point (or subsequential limit) $z^*$ of $(z_k)$ lies in $S_h$ and globally
     minimizes $f$ on $S_h$.
   - **Divergent-penalty convergence**: if $\tau_k \to \infty$ and $S_h$ is nonempty, then every
     cluster point (or subsequential limit) $z^*$ of $(z_k)$ lies in $S_h$ and globally minimizes
     $f$ on $S_h$.
   - **Full-sequence penalty and value convergence**: under strictly increasing $\tau_k \to \infty$
     with $\tau_k > 0$, $h(z_k) \to 0$ along the entire sequence, and whenever a global minimizer
     (or cluster point) $z^*$ exists, $f(z_k) \to f(z^*)$ and
     $f(z_k) + \tau_k h(z_k) \to f(z^*)$.
   - **Compact-domain existence**: if $S$ is compact and closed and $S_h$ is nonempty, $(z_k)$
     admits a cluster point $z^* \in S_h$ that globally minimizes $f$ on $S_h$.
5. **Concrete one-dimensional examples and sharpness counterexample**: explicit convergence example
   with $f(x) = (x - 1)^2$, $h(x) = x^2$, $\tau_k = k + 1$, bounded-parameter exactness example with
   $f(x) = -x / 2$, $h(x) = |x|$ on $[-1, 1]$, and the sharpness counterexample
   `PaperLib.Optimization.exists_exteriorPenalty_bounded_param_infeasible_counterexample` with
   bounded $\tau_k = 1 - 1 / (k + 2)$ yielding $z_k \to 1 / 2$ and $h(1 / 2) = 1 / 4 \neq 0$.

## Main definitions

- `PaperLib.Optimization.penalizedObj`: exterior penalized objective $z \mapsto f(z) + \tau\, h(z)$.
- `PaperLib.Optimization.penaltyFeasibleSet`: zero-penalty feasible subset
  $\{z \in S \mid h(z) = 0\}$.
- `PaperLib.Optimization.exteriorPenalty`: Luenberger's exterior penalty functional
  $x \mapsto f(x) + \gamma\, P(x)$.

## Main results

- **Definitions and topological API**: `PaperLib.Optimization.penalizedObj_def`,
  `PaperLib.Optimization.penalizedObj_zero_param`,
  `PaperLib.Optimization.penalizedObj_of_penalty_eq_zero`,
  `PaperLib.Optimization.penaltyFeasibleSet_def`,
  `PaperLib.Optimization.mem_penaltyFeasibleSet_iff`,
  `PaperLib.Optimization.penaltyFeasibleSet_subset`, `PaperLib.Optimization.exteriorPenalty_def`,
  `PaperLib.Optimization.exteriorPenalty_apply`, `PaperLib.Optimization.exteriorPenalty_zero`,
  `PaperLib.Optimization.exteriorPenalty_of_penalty_eq_zero`,
  `PaperLib.Optimization.exteriorPenalty_mono_gamma`,
  `PaperLib.Optimization.continuousOn_penalizedObj`,
  `PaperLib.Optimization.continuous_penalizedObj`,
  `PaperLib.Optimization.continuous_exteriorPenalty`,
  `PaperLib.Optimization.continuousOn_exteriorPenalty`,
  `PaperLib.Optimization.isClosed_penaltyFeasibleSet`,
  `PaperLib.Optimization.isCompact_penaltyFeasibleSet`,
  `PaperLib.Optimization.exists_isMinOn_penalizedObj_of_isCompact`,
  `PaperLib.Optimization.exists_isMinOn_penaltyFeasibleSet_of_isCompact`.
- **Pairwise, parametric, and sequential monotonicity and bounds**:
  `PaperLib.Optimization.penalty_le_of_isMinOn_penalizedObj`,
  `PaperLib.Optimization.obj_le_of_isMinOn_penalizedObj`,
  `PaperLib.Optimization.penalizedObj_le_of_isMinOn_penalizedObj`,
  `PaperLib.Optimization.antitone_penalty_of_isMinOn_penalizedObj`,
  `PaperLib.Optimization.monotone_obj_of_isMinOn_penalizedObj`,
  `PaperLib.Optimization.monotone_penalizedObj_of_isMinOn_penalizedObj`,
  `PaperLib.Optimization.obj_le_penalizedObj_le_of_mem_penaltyFeasibleSet`,
  `PaperLib.Optimization.exteriorPenalty_min_mono`,
  `PaperLib.Optimization.penalty_anti_of_isMinOn_exteriorPenalty`,
  `PaperLib.Optimization.antitoneOn_penalty_of_isMinOn_exteriorPenalty`,
  `PaperLib.Optimization.obj_mono_of_isMinOn_exteriorPenalty`,
  `PaperLib.Optimization.monotoneOn_obj_of_isMinOn_exteriorPenalty`,
  `PaperLib.Optimization.exteriorPenalty_le_obj_of_feasible`,
  `PaperLib.Optimization.obj_le_of_isMinOn_exteriorPenalty`,
  `PaperLib.Optimization.penalty_le_div_of_isMinOn_exteriorPenalty`.
- **Cluster-point, subsequential, and full-sequence convergence**:
  `PaperLib.Optimization.tendsto_penalty_zero_of_strictMono_tendsto_atTop`,
  `PaperLib.Optimization.isMinOn_of_mapClusterPt_of_tendsto_penalty_zero`,
  `PaperLib.Optimization.isMinOn_of_mapClusterPt_of_tendsto_atTop`,
  `PaperLib.Optimization.isMinOn_of_subseq_tendsto_of_tendsto_penalty_zero`,
  `PaperLib.Optimization.isMinOn_of_subseq_tendsto_of_tendsto_atTop`,
  `PaperLib.Optimization.tendsto_obj_and_penalizedObj_of_mapClusterPt_of_strictMono_tendsto_atTop`,
  `PaperLib.Optimization.tendsto_obj_and_penalizedObj_of_strictMono_tendsto_atTop`,
  `PaperLib.Optimization.exists_mapClusterPt_isMinOn_of_isCompact`.
- **Sharpness counterexample**:
  `PaperLib.Optimization.exists_exteriorPenalty_bounded_param_infeasible_counterexample`.

## References

- A. V. Fiacco and G. P. McCormick, *Nonlinear Programming: Sequential Unconstrained Minimization
  Techniques*, John Wiley & Sons, 1968, repr. SIAM, 1990, doi:10.1137/1.9781611971316.
- D. G. Luenberger, *Optimization by Vector Space Methods*, John Wiley & Sons, 1969, Section 10.11.
- M. S. Bazaraa, H. D. Sherali, and C. M. Shetty, *Nonlinear Programming: Theory and Algorithms*,
  3rd ed., John Wiley & Sons, 2006, doi:10.1002/0471787779.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  doi:10.1007/978-0-387-40065-5.
- D. G. Luenberger and Y. Ye, *Linear and Nonlinear Programming*, 3rd ed., Springer, 2008,
  doi:10.1007/978-0-387-74503-9.
* Nataša Krejić, Evelin H. M. Krulikovski, Marcos Raydan, *A low-cost alternating projection
  approach for a continuous formulation of convex and cardinality constrained optimization*,
  arXiv:2209.02756 (2022) (source licensed under CC BY 4.0).

## Tags

nonlinear programming, exterior penalty, penalty method, constrained optimization, convergence
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

section Definitions

variable {X : Type*}

/-- The classical exterior penalized objective $z \mapsto f(z) + \tau\, h(z)$ formed from an
objective function `f`, a penalty function `h`, and a penalty parameter `τ`. -/
@[expose] def penalizedObj (f h : X → ℝ) (τ : ℝ) (z : X) : ℝ :=
  f z + τ * h z

/-- Definitional unfolding of `penalizedObj`. -/
theorem penalizedObj_def (f h : X → ℝ) (τ : ℝ) (z : X) :
    penalizedObj f h τ z = f z + τ * h z :=
  rfl

/-- At zero penalty parameter `τ = 0`, `PaperLib.Optimization.penalizedObj` reduces to the
unpenalized objective `f`. -/
@[simp, grind =]
theorem penalizedObj_zero_param (f h : X → ℝ) (z : X) :
    penalizedObj f h 0 z = f z := by
  simp [penalizedObj]

/-- At any point where the penalty vanishes, `penalizedObj f h τ z` agrees with `f z`. -/
theorem penalizedObj_of_penalty_eq_zero {f h : X → ℝ} {τ : ℝ} {z : X} (hz : h z = 0) :
    penalizedObj f h τ z = f z := by
  simp [penalizedObj, hz]

/-- The penalty-feasible subset $\{z \in S \mid h(z) = 0\}$ of a base domain `S`. -/
@[expose] def penaltyFeasibleSet (S : Set X) (h : X → ℝ) : Set X :=
  {z ∈ S | h z = 0}

/-- Definitional unfolding of `penaltyFeasibleSet`. -/
theorem penaltyFeasibleSet_def (S : Set X) (h : X → ℝ) :
    penaltyFeasibleSet S h = {z ∈ S | h z = 0} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.penaltyFeasibleSet`. -/
@[grind =]
theorem mem_penaltyFeasibleSet_iff {S : Set X} {h : X → ℝ} {z : X} :
    z ∈ penaltyFeasibleSet S h ↔ z ∈ S ∧ h z = 0 :=
  Iff.rfl

/-- The penalty-feasible set `penaltyFeasibleSet S h` is contained in `S`. -/
theorem penaltyFeasibleSet_subset (S : Set X) (h : X → ℝ) :
    penaltyFeasibleSet S h ⊆ S :=
  fun _ hz ↦ hz.1

/-- The exterior penalty functional `Q_γ(x) = f(x) + γ P(x)` associated with an objective
`f : X → ℝ`, a penalty functional `P : X → ℝ`, and a real penalty parameter `γ : ℝ`. -/
@[expose] def exteriorPenalty (f P : X → ℝ) (γ : ℝ) (x : X) : ℝ :=
  f x + γ * P x

/-- Function-level unfolding of `PaperLib.Optimization.exteriorPenalty`. -/
lemma exteriorPenalty_def (f P : X → ℝ) (γ : ℝ) :
    exteriorPenalty f P γ = fun x ↦ f x + γ * P x :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.Optimization.exteriorPenalty`. -/
@[grind =]
lemma exteriorPenalty_apply (f P : X → ℝ) (γ : ℝ) (x : X) :
    exteriorPenalty f P γ x = f x + γ * P x :=
  rfl

/-- At zero penalty parameter `γ = 0`, `PaperLib.Optimization.exteriorPenalty` reduces to the
unpenalized objective `f`. -/
@[simp]
lemma exteriorPenalty_zero (f P : X → ℝ) :
    exteriorPenalty f P 0 = f := by
  ext x
  simp [exteriorPenalty_apply]

/-- At any point `x` where `P x = 0`, `PaperLib.Optimization.exteriorPenalty f P γ x` equals `f x`
for all `γ : ℝ`. -/
lemma exteriorPenalty_of_penalty_eq_zero (f P : X → ℝ) (γ : ℝ) {x : X} (hx : P x = 0) :
    exteriorPenalty f P γ x = f x := by
  simp [exteriorPenalty_apply, hx]

/-- At any point `x` with nonnegative penalty `0 ≤ P x`, `γ ↦ exteriorPenalty f P γ x` is
monotone (nondecreasing) on `ℝ`. -/
lemma exteriorPenalty_mono_gamma {f P : X → ℝ} {x : X} (hPx : 0 ≤ P x) :
    Monotone (fun γ ↦ exteriorPenalty f P γ x) := by
  intro γ₁ γ₂ hγ
  simp only [exteriorPenalty_apply]
  linarith [mul_le_mul_of_nonneg_right hγ hPx]

end Definitions

section TopologicalBasic

variable {X : Type*} [TopologicalSpace X]

/-- Continuity of `penalizedObj f h τ` on `S` from continuity of `f` and `h` on `S`. -/
@[fun_prop]
theorem continuousOn_penalizedObj {S : Set X} {f h : X → ℝ} (τ : ℝ)
    (hf : ContinuousOn f S) (hh : ContinuousOn h S) :
    ContinuousOn (penalizedObj f h τ) S :=
  hf.add (continuousOn_const.mul hh)

/-- Global continuity of `penalizedObj f h τ` from global continuity of `f` and `h`. -/
@[fun_prop]
theorem continuous_penalizedObj {f h : X → ℝ} (τ : ℝ)
    (hf : Continuous f) (hh : Continuous h) :
    Continuous (penalizedObj f h τ) :=
  hf.add (continuous_const.mul hh)

/-- If `f` and `P` are continuous on `X`, then `PaperLib.Optimization.exteriorPenalty f P γ` is
continuous on `X`. -/
@[fun_prop]
lemma continuous_exteriorPenalty {f P : X → ℝ} (hf : Continuous f) (hP : Continuous P) (γ : ℝ) :
    Continuous (exteriorPenalty f P γ) :=
  hf.add (continuous_const.mul hP)

/-- If `f` and `P` are continuous on `S ⊆ X`, then `PaperLib.Optimization.exteriorPenalty f P γ` is
continuous on `S`. -/
@[fun_prop]
lemma continuousOn_exteriorPenalty {f P : X → ℝ} {S : Set X} (hf : ContinuousOn f S)
    (hP : ContinuousOn P S) (γ : ℝ) :
    ContinuousOn (exteriorPenalty f P γ) S :=
  hf.add (continuousOn_const.mul hP)

/-- If `S` is closed and `h` is continuous on `S`, then `penaltyFeasibleSet S h` is closed. -/
theorem isClosed_penaltyFeasibleSet {S : Set X} {h : X → ℝ}
    (hS : IsClosed S) (hh : ContinuousOn h S) :
    IsClosed (penaltyFeasibleSet S h) := by
  have hEq : penaltyFeasibleSet S h = S ∩ h ⁻¹' {0} := rfl
  rw [hEq]
  exact hh.preimage_isClosed_of_isClosed hS isClosed_singleton

/-- If `S` is compact and `h` is continuous on `S`, then `penaltyFeasibleSet S h` is compact. -/
theorem isCompact_penaltyFeasibleSet {S : Set X} {h : X → ℝ}
    (hS : IsCompact S) (hh : ContinuousOn h S) :
    IsCompact (penaltyFeasibleSet S h) := by
  have hClosedSub : IsClosed {x : S | h x = 0} :=
    isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hh)
  have hCompSub : IsCompact {x : S | h x = 0} :=
    (isCompact_iff_compactSpace.mp hS).isCompact_univ.of_isClosed_subset hClosedSub (subset_univ _)
  have hImg : (Subtype.val '' {x : S | h x = 0}) = penaltyFeasibleSet S h := by
    ext z
    simp [penaltyFeasibleSet, and_comm]
  rw [← hImg]
  exact hCompSub.image continuous_subtypeVal

/-- Weierstrass existence of a global minimizer of `penalizedObj f h τ` on a compact nonempty
domain `S`. -/
theorem exists_isMinOn_penalizedObj_of_isCompact {S : Set X} {f h : X → ℝ} (τ : ℝ)
    (hS : IsCompact S) (hSne : S.Nonempty)
    (hf : ContinuousOn f S) (hh : ContinuousOn h S) :
    ∃ z ∈ S, IsMinOn (penalizedObj f h τ) S z :=
  hS.exists_isMinOn hSne (continuousOn_penalizedObj τ hf hh)

/-- Weierstrass existence of a global minimizer of `f` on `penaltyFeasibleSet S h` when `S` is
compact and `penaltyFeasibleSet S h` is nonempty. -/
theorem exists_isMinOn_penaltyFeasibleSet_of_isCompact {S : Set X} {f h : X → ℝ}
    (hS : IsCompact S) (hFne : (penaltyFeasibleSet S h).Nonempty)
    (hf : ContinuousOn f S) (hh : ContinuousOn h S) :
    ∃ z ∈ penaltyFeasibleSet S h, IsMinOn f (penaltyFeasibleSet S h) z :=
  (isCompact_penaltyFeasibleSet hS hh).exists_isMinOn hFne
    (hf.mono (penaltyFeasibleSet_subset S h))

end TopologicalBasic

section MonotonicityAndSandwich

variable {X : Type*}

/-- **Penalty antitonicity**: if `τ₁ < τ₂` and `z₁, z₂ ∈ S` globally minimize `penalizedObj f h τ₁`
and `penalizedObj f h τ₂` on `S`, respectively, then `h z₂ ≤ h z₁`. -/
theorem penalty_le_of_isMinOn_penalizedObj {S : Set X} {f h : X → ℝ}
    {τ₁ τ₂ : ℝ} {z₁ z₂ : X} (hτ : τ₁ < τ₂)
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hmin₁ : IsMinOn (penalizedObj f h τ₁) S z₁)
    (hmin₂ : IsMinOn (penalizedObj f h τ₂) S z₂) :
    h z₂ ≤ h z₁ := by
  have h1 : f z₁ + τ₁ * h z₁ ≤ f z₂ + τ₁ * h z₂ := hmin₁ hz₂
  have h2 : f z₂ + τ₂ * h z₂ ≤ f z₁ + τ₂ * h z₁ := hmin₂ hz₁
  have hmul : (τ₂ - τ₁) * h z₂ ≤ (τ₂ - τ₁) * h z₁ := by linarith
  exact le_of_mul_le_mul_left hmul (sub_pos.mpr hτ)

/-- **Objective monotonicity**: if `0 ≤ τ₁ < τ₂` and `z₁, z₂ ∈ S` globally minimize
`penalizedObj f h τ₁` and `penalizedObj f h τ₂` on `S`, respectively, then `f z₁ ≤ f z₂`. -/
theorem obj_le_of_isMinOn_penalizedObj {S : Set X} {f h : X → ℝ}
    {τ₁ τ₂ : ℝ} {z₁ z₂ : X} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂)
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hmin₁ : IsMinOn (penalizedObj f h τ₁) S z₁)
    (hmin₂ : IsMinOn (penalizedObj f h τ₂) S z₂) :
    f z₁ ≤ f z₂ := by
  have hpen : h z₂ ≤ h z₁ := penalty_le_of_isMinOn_penalizedObj hτ hz₁ hz₂ hmin₁ hmin₂
  have h1 : f z₁ + τ₁ * h z₁ ≤ f z₂ + τ₁ * h z₂ := hmin₁ hz₂
  have hτmul : τ₁ * h z₂ ≤ τ₁ * h z₁ := mul_le_mul_of_nonneg_left hpen hτ₁
  linarith

/-- **Penalized-objective monotonicity**: if `τ₁ ≤ τ₂`, `0 ≤ h z₂`, `z₂ ∈ S`, and `z₁` globally
minimizes `penalizedObj f h τ₁` on `S`, then `penalizedObj f h τ₁ z₁ ≤ penalizedObj f h τ₂ z₂`. -/
theorem penalizedObj_le_of_isMinOn_penalizedObj {S : Set X} {f h : X → ℝ}
    {τ₁ τ₂ : ℝ} {z₁ z₂ : X} (hτ : τ₁ ≤ τ₂) (hh₂ : 0 ≤ h z₂)
    (hz₂ : z₂ ∈ S) (hmin₁ : IsMinOn (penalizedObj f h τ₁) S z₁) :
    penalizedObj f h τ₁ z₁ ≤ penalizedObj f h τ₂ z₂ := by
  have h1 : f z₁ + τ₁ * h z₁ ≤ f z₂ + τ₁ * h z₂ := hmin₁ hz₂
  have h2 : τ₁ * h z₂ ≤ τ₂ * h z₂ := mul_le_mul_of_nonneg_right hτ hh₂
  change f z₁ + τ₁ * h z₁ ≤ f z₂ + τ₂ * h z₂
  linarith

/-- **Sequential penalty antitonicity**: for a strictly increasing schedule `τ : ℕ → ℝ` and
corresponding global minimizers `z k ∈ S` of `penalizedObj f h (τ k)` on `S`, the penalty sequence
`k ↦ h (z k)` is antitone. -/
theorem antitone_penalty_of_isMinOn_penalizedObj {S : Set X} {f h : X → ℝ}
    {τ : ℕ → ℝ} {z : ℕ → X} (hτ : StrictMono τ)
    (hz : ∀ k, z k ∈ S) (hmin : ∀ k, IsMinOn (penalizedObj f h (τ k)) S (z k)) :
    Antitone (fun k ↦ h (z k)) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact penalty_le_of_isMinOn_penalizedObj (hτ hlt) (hz i) (hz j) (hmin i) (hmin j)

/-- **Sequential objective monotonicity**: for a strictly increasing nonnegative schedule
`τ : ℕ → ℝ` and corresponding global minimizers `z k ∈ S` of `penalizedObj f h (τ k)` on `S`, the
objective sequence `k ↦ f (z k)` is monotone. -/
theorem monotone_obj_of_isMinOn_penalizedObj {S : Set X} {f h : X → ℝ}
    {τ : ℕ → ℝ} {z : ℕ → X} (hτ : StrictMono τ) (hτ0 : ∀ k, 0 ≤ τ k)
    (hz : ∀ k, z k ∈ S) (hmin : ∀ k, IsMinOn (penalizedObj f h (τ k)) S (z k)) :
    Monotone (fun k ↦ f (z k)) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact obj_le_of_isMinOn_penalizedObj (hτ0 i) (hτ hlt) (hz i) (hz j) (hmin i) (hmin j)

/-- **Sequential penalized-objective monotonicity**: for a monotone schedule `τ : ℕ → ℝ` and
global minimizers `z k ∈ S` of `penalizedObj f h (τ k)` on `S` with `0 ≤ h (z k)`, the penalized
value sequence `k ↦ penalizedObj f h (τ k) (z k)` is monotone. -/
theorem monotone_penalizedObj_of_isMinOn_penalizedObj {S : Set X} {f h : X → ℝ}
    {τ : ℕ → ℝ} {z : ℕ → X} (hτ : Monotone τ) (hh : ∀ k, 0 ≤ h (z k))
    (hz : ∀ k, z k ∈ S) (hmin : ∀ k, IsMinOn (penalizedObj f h (τ k)) S (z k)) :
    Monotone (fun k ↦ penalizedObj f h (τ k) (z k)) :=
  fun i j hij ↦ penalizedObj_le_of_isMinOn_penalizedObj (hτ hij) (hh j) (hz j) (hmin i)

/-- **Value sandwich inequality**: for `0 ≤ τ`, `0 ≤ h z`, a global minimizer `z` of
`penalizedObj f h τ` on `S`, and any penalty-feasible point `w ∈ penaltyFeasibleSet S h`,
`f z ≤ penalizedObj f h τ z ≤ f w`. -/
theorem obj_le_penalizedObj_le_of_mem_penaltyFeasibleSet {S : Set X} {f h : X → ℝ}
    {τ : ℝ} {z w : X} (hτ : 0 ≤ τ) (hhz : 0 ≤ h z)
    (hmin : IsMinOn (penalizedObj f h τ) S z) (hw : w ∈ penaltyFeasibleSet S h) :
    f z ≤ penalizedObj f h τ z ∧ penalizedObj f h τ z ≤ f w := by
  refine ⟨?_, ?_⟩
  · rw [penalizedObj_def]
    linarith [mul_nonneg hτ hhz]
  · calc
      penalizedObj f h τ z ≤ penalizedObj f h τ w := hmin hw.1
      _ = f w := penalizedObj_of_penalty_eq_zero hw.2

/-- **Full-sequence penalty convergence**: under a strictly increasing positive schedule
`τ k → ∞`, the penalty sequence `k ↦ h (z k)` converges to `0` along the entire sequence
(without requiring any topology on `X` or continuity of `f, h`). -/
theorem tendsto_penalty_zero_of_strictMono_tendsto_atTop {S : Set X} {f h : X → ℝ}
    {τ : ℕ → ℝ} {z : ℕ → X}
    (hh_nonneg : ∀ x ∈ S, 0 ≤ h x)
    (hFne : (penaltyFeasibleSet S h).Nonempty)
    (hz : ∀ k, z k ∈ S) (hτ : StrictMono τ) (hτ_pos : ∀ k, 0 < τ k)
    (hτ_top : Tendsto τ atTop atTop)
    (hmin : ∀ k, IsMinOn (penalizedObj f h (τ k)) S (z k)) :
    Tendsto (fun k ↦ h (z k)) atTop (𝓝 0) := by
  obtain ⟨w, hw⟩ := hFne
  have hmono_f : Monotone (fun k ↦ f (z k)) :=
    monotone_obj_of_isMinOn_penalizedObj hτ (fun k ↦ le_of_lt (hτ_pos k)) hz hmin
  have hupper : Tendsto (fun k ↦ (f w - f (z 0)) / τ k) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ (τ k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hτ_top
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := f w - f (z 0))).mul hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun k ↦ hh_nonneg (z k) (hz k)) ?_
  intro k
  have hf0 : f (z 0) ≤ f (z k) := hmono_f (Nat.zero_le k)
  have hsand : f (z k) + τ k * h (z k) ≤ f w :=
    (obj_le_penalizedObj_le_of_mem_penaltyFeasibleSet (le_of_lt (hτ_pos k))
      (hh_nonneg (z k) (hz k)) (hmin k) hw).2
  rw [le_div_iff₀ (hτ_pos k)]
  linarith

/-- **Luenberger's monotonicity of penalized minimum values**: if `γ₁ ≤ γ₂`, `x₁` minimizes
`exteriorPenalty f P γ₁` on `S`, and `x₂ ∈ S` satisfies `0 ≤ P x₂`, then
`exteriorPenalty f P γ₁ x₁ ≤ exteriorPenalty f P γ₂ x₂`. -/
theorem exteriorPenalty_min_mono {f P : X → ℝ} {S : Set X} {γ₁ γ₂ : ℝ} {x₁ x₂ : X}
    (hγ : γ₁ ≤ γ₂) (hmin₁ : IsMinOn (exteriorPenalty f P γ₁) S x₁)
    (hx₂ : x₂ ∈ S) (hPx₂ : 0 ≤ P x₂) :
    exteriorPenalty f P γ₁ x₁ ≤ exteriorPenalty f P γ₂ x₂ :=
  (hmin₁ hx₂).trans (exteriorPenalty_mono_gamma hPx₂ hγ)

/-- **Luenberger's antitonicity of penalty violations**: if `γ₁ < γ₂` and `x₁, x₂ ∈ S` minimize
`exteriorPenalty f P γ₁` and `exteriorPenalty f P γ₂` on `S` respectively, then `P x₂ ≤ P x₁`. -/
theorem penalty_anti_of_isMinOn_exteriorPenalty {f P : X → ℝ} {S : Set X}
    {γ₁ γ₂ : ℝ} {x₁ x₂ : X} (hγ : γ₁ < γ₂)
    (hx₁ : x₁ ∈ S) (hmin₁ : IsMinOn (exteriorPenalty f P γ₁) S x₁)
    (hx₂ : x₂ ∈ S) (hmin₂ : IsMinOn (exteriorPenalty f P γ₂) S x₂) :
    P x₂ ≤ P x₁ := by
  have h1 : f x₁ + γ₁ * P x₁ ≤ f x₂ + γ₁ * P x₂ := hmin₁ hx₂
  have h2 : f x₂ + γ₂ * P x₂ ≤ f x₁ + γ₂ * P x₁ := hmin₂ hx₁
  have hdiff : (γ₂ - γ₁) * P x₂ ≤ (γ₂ - γ₁) * P x₁ := by linarith
  exact le_of_mul_le_mul_left hdiff (sub_pos.mpr hγ)

/-- For any family `γ ↦ x γ` on `I ⊆ ℝ` such that `x γ ∈ S` minimizes `exteriorPenalty f P γ` on
`S` for every `γ ∈ I`, the penalty violation `γ ↦ P (x γ)` is antitone on `I`. -/
theorem antitoneOn_penalty_of_isMinOn_exteriorPenalty {f P : X → ℝ} {S : Set X}
    {I : Set ℝ} {x : ℝ → X}
    (hx : ∀ γ ∈ I, x γ ∈ S ∧ IsMinOn (exteriorPenalty f P γ) S (x γ)) :
    AntitoneOn (fun γ ↦ P (x γ)) I := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact penalty_anti_of_isMinOn_exteriorPenalty hlt (hx γ₁ hγ₁).1 (hx γ₁ hγ₁).2
      (hx γ₂ hγ₂).1 (hx γ₂ hγ₂).2

/-- **Luenberger's monotonicity of objective values**: if `0 ≤ γ₁ < γ₂` and `x₁, x₂ ∈ S` minimize
`exteriorPenalty f P γ₁` and `exteriorPenalty f P γ₂` on `S` respectively, then `f x₁ ≤ f x₂`. -/
theorem obj_mono_of_isMinOn_exteriorPenalty {f P : X → ℝ} {S : Set X}
    {γ₁ γ₂ : ℝ} {x₁ x₂ : X} (hγ₀ : 0 ≤ γ₁) (hγ : γ₁ < γ₂)
    (hx₁ : x₁ ∈ S) (hmin₁ : IsMinOn (exteriorPenalty f P γ₁) S x₁)
    (hx₂ : x₂ ∈ S) (hmin₂ : IsMinOn (exteriorPenalty f P γ₂) S x₂) :
    f x₁ ≤ f x₂ := by
  have hP : P x₂ ≤ P x₁ := penalty_anti_of_isMinOn_exteriorPenalty hγ hx₁ hmin₁ hx₂ hmin₂
  have hmul : γ₁ * P x₂ ≤ γ₁ * P x₁ := mul_le_mul_of_nonneg_left hP hγ₀
  have h1 : f x₁ + γ₁ * P x₁ ≤ f x₂ + γ₁ * P x₂ := hmin₁ hx₂
  linarith

/-- For any family `γ ↦ x γ` on `I ⊆ [0, ∞)` such that `x γ ∈ S` minimizes `exteriorPenalty f P γ`
on `S` for every `γ ∈ I`, the objective value `γ ↦ f (x γ)` is monotone on `I`. -/
theorem monotoneOn_obj_of_isMinOn_exteriorPenalty {f P : X → ℝ} {S : Set X}
    {I : Set ℝ} {x : ℝ → X} (hI : ∀ γ ∈ I, 0 ≤ γ)
    (hx : ∀ γ ∈ I, x γ ∈ S ∧ IsMinOn (exteriorPenalty f P γ) S (x γ)) :
    MonotoneOn (fun γ ↦ f (x γ)) I := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact obj_mono_of_isMinOn_exteriorPenalty (hI γ₁ hγ₁) hlt (hx γ₁ hγ₁).1 (hx γ₁ hγ₁).2
      (hx γ₂ hγ₂).1 (hx γ₂ hγ₂).2

/-- **Feasible upper bound on the penalized minimum value**: if `xγ` minimizes
`exteriorPenalty f P γ` on `S` and `x₀ ∈ S` satisfies `P x₀ = 0`, then
`exteriorPenalty f P γ xγ ≤ f x₀`. -/
theorem exteriorPenalty_le_obj_of_feasible {f P : X → ℝ} {S : Set X}
    {γ : ℝ} {xγ x₀ : X}
    (hmin : IsMinOn (exteriorPenalty f P γ) S xγ) (hx₀ : x₀ ∈ S) (hPx₀ : P x₀ = 0) :
    exteriorPenalty f P γ xγ ≤ f x₀ := by
  have h : exteriorPenalty f P γ xγ ≤ exteriorPenalty f P γ x₀ := hmin hx₀
  rwa [exteriorPenalty_of_penalty_eq_zero f P γ hPx₀] at h

/-- **Feasible upper bound on the objective at a penalized minimizer**: if `0 ≤ γ`, `xγ` minimizes
`exteriorPenalty f P γ` on `S` with `0 ≤ P xγ`, and `x₀ ∈ S` satisfies `P x₀ = 0`, then
`f xγ ≤ f x₀`. -/
theorem obj_le_of_isMinOn_exteriorPenalty {f P : X → ℝ} {S : Set X}
    {γ : ℝ} {xγ x₀ : X} (hγ : 0 ≤ γ)
    (hmin : IsMinOn (exteriorPenalty f P γ) S xγ) (hPxγ : 0 ≤ P xγ)
    (hx₀ : x₀ ∈ S) (hPx₀ : P x₀ = 0) :
    f xγ ≤ f x₀ := by
  have hpen : exteriorPenalty f P γ xγ ≤ f x₀ :=
    exteriorPenalty_le_obj_of_feasible hmin hx₀ hPx₀
  have hnonneg : 0 ≤ γ * P xγ := mul_nonneg hγ hPxγ
  simp only [exteriorPenalty_apply] at hpen
  linarith

/-- **Quantitative `O(γ⁻¹)` penalty violation bound**: if `0 < γ`, `xγ` minimizes
`exteriorPenalty f P γ` on `S` with lower bound `m ≤ f xγ`, and `x₀ ∈ S` satisfies `P x₀ = 0`, then
`P xγ ≤ (f x₀ - m) / γ`. -/
theorem penalty_le_div_of_isMinOn_exteriorPenalty {f P : X → ℝ} {S : Set X}
    {γ m : ℝ} {xγ x₀ : X} (hγ : 0 < γ)
    (hmin : IsMinOn (exteriorPenalty f P γ) S xγ) (hm : m ≤ f xγ)
    (hx₀ : x₀ ∈ S) (hPx₀ : P x₀ = 0) :
    P xγ ≤ (f x₀ - m) / γ := by
  have hpen : f xγ + γ * P xγ ≤ f x₀ := exteriorPenalty_le_obj_of_feasible hmin hx₀ hPx₀
  rw [le_div_iff₀' hγ]
  linarith

end MonotonicityAndSandwich

section Convergence

variable {X : Type*} [TopologicalSpace X]

private lemma mapClusterPt_comp_of_continuousOn {S : Set X} {g : X → ℝ} {z : ℕ → X}
    {z_star : X} (hg : ContinuousOn g S) (hz : ∀ k, z k ∈ S) (hz_star : z_star ∈ S)
    (hclust : MapClusterPt z_star atTop z) :
    MapClusterPt (g z_star) atTop (fun k ↦ g (z k)) := by
  rw [mapClusterPt_iff_frequently] at hclust ⊢
  intro U hU
  have hmem : g ⁻¹' U ∈ 𝓝[S] z_star := hg z_star hz_star hU
  rw [mem_nhdsWithin] at hmem
  obtain ⟨V, hVopen, hzV, hVU⟩ := hmem
  exact (hclust V (hVopen.mem_nhds hzV)).mono fun k hk ↦ hVU ⟨hk, hz k⟩

private lemma eq_of_mapClusterPt_of_tendsto {u : ℕ → ℝ} {a b : ℝ}
    (hclust : MapClusterPt a atTop u) (htend : Tendsto u atTop (𝓝 b)) :
    a = b := by
  have hne : (𝓝 a ⊓ map u atTop).NeBot := hclust
  exact tendsto_nhds_unique (f := id) (l := 𝓝 a ⊓ map u atTop)
    (tendsto_id.mono_left inf_le_left)
    (tendsto_id.mono_left (inf_le_right.trans htend))

private lemma mapClusterPt_of_subseq_tendsto {z : ℕ → X} {φ : ℕ → ℕ} {z_star : X}
    (hφ : StrictMono φ) (hlim : Tendsto (z ∘ φ) atTop (𝓝 z_star)) :
    MapClusterPt z_star atTop z := by
  rw [MapClusterPt]
  have hle : map (z ∘ φ) atTop ≤ map z atTop := by
    rw [← map_map]
    exact map_mono hφ.tendsto_atTop
  have hne : (𝓝 z_star ⊓ map (z ∘ φ) atTop).NeBot := by
    rw [inf_of_le_right hlim]
    infer_instance
  exact hne.mono (inf_le_inf_left (𝓝 z_star) hle)

/-- **Bounded-penalty cluster-point optimality**: if `h (z k) → 0` (without requiring `τ k → ∞`),
then every cluster point `z_star` of `z` belongs to `penaltyFeasibleSet S h` and globally minimizes
`f` on `penaltyFeasibleSet S h`. -/
theorem isMinOn_of_mapClusterPt_of_tendsto_penalty_zero {S : Set X} {f h : X → ℝ}
    {τ : ℕ → ℝ} {z : ℕ → X} {z_star : X}
    (hS : IsClosed S) (hf : ContinuousOn f S) (hh : ContinuousOn h S)
    (hh_nonneg : ∀ x ∈ S, 0 ≤ h x)
    (hz : ∀ k, z k ∈ S) (hτ0 : ∀ k, 0 ≤ τ k)
    (hmin : ∀ k, IsMinOn (penalizedObj f h (τ k)) S (z k))
    (hh_zero : Tendsto (fun k ↦ h (z k)) atTop (𝓝 0))
    (hclust : MapClusterPt z_star atTop z) :
    z_star ∈ penaltyFeasibleSet S h ∧ IsMinOn f (penaltyFeasibleSet S h) z_star := by
  have hz_mem_S : z_star ∈ S :=
    hS.mem_of_mapClusterPt hclust (Eventually.of_forall hz)
  have hh_clust : MapClusterPt (h z_star) atTop (fun k ↦ h (z k)) :=
    mapClusterPt_comp_of_continuousOn hh hz hz_mem_S hclust
  have hh_star : h z_star = 0 := eq_of_mapClusterPt_of_tendsto hh_clust hh_zero
  refine ⟨⟨hz_mem_S, hh_star⟩, ?_⟩
  intro w hw
  have hf_clust : MapClusterPt (f z_star) atTop (fun k ↦ f (z k)) :=
    mapClusterPt_comp_of_continuousOn hf hz hz_mem_S hclust
  have hle_ev : ∀ᶠ k in atTop, f (z k) ≤ f w :=
    Eventually.of_forall fun k ↦
      have hsand := obj_le_penalizedObj_le_of_mem_penaltyFeasibleSet (hτ0 k)
        (hh_nonneg (z k) (hz k)) (hmin k) hw
      hsand.1.trans hsand.2
  exact isClosed_Iic.mem_of_mapClusterPt hf_clust hle_ev

/-- **Divergent-penalty cluster-point optimality**: if `τ k → ∞` and `penaltyFeasibleSet S h` is
nonempty, then every cluster point `z_star` of `z` belongs to `penaltyFeasibleSet S h` and globally
minimizes `f` on `penaltyFeasibleSet S h`. -/
theorem isMinOn_of_mapClusterPt_of_tendsto_atTop {S : Set X} {f h : X → ℝ}
    {τ : ℕ → ℝ} {z : ℕ → X} {z_star : X}
    (hS : IsClosed S) (hf : ContinuousOn f S) (hh : ContinuousOn h S)
    (hh_nonneg : ∀ x ∈ S, 0 ≤ h x)
    (hFne : (penaltyFeasibleSet S h).Nonempty)
    (hz : ∀ k, z k ∈ S) (hτ0 : ∀ k, 0 ≤ τ k)
    (hτ_top : Tendsto τ atTop atTop)
    (hmin : ∀ k, IsMinOn (penalizedObj f h (τ k)) S (z k))
    (hclust : MapClusterPt z_star atTop z) :
    z_star ∈ penaltyFeasibleSet S h ∧ IsMinOn f (penaltyFeasibleSet S h) z_star := by
  have hz_mem_S : z_star ∈ S :=
    hS.mem_of_mapClusterPt hclust (Eventually.of_forall hz)
  have hh_star_nonneg : 0 ≤ h z_star := hh_nonneg z_star hz_mem_S
  have hh_star : h z_star = 0 := by
    by_contra hne
    have hpos : 0 < h z_star := lt_of_le_of_ne hh_star_nonneg (Ne.symm hne)
    obtain ⟨w, hw⟩ := hFne
    have hU_f : {x ∈ S | f z_star - 1 < f x} ∈ 𝓝[S] z_star :=
      inter_mem self_mem_nhdsWithin
        ((hf z_star hz_mem_S).preimage_mem_nhdsWithin (Ioi_mem_nhds (sub_one_lt (f z_star))))
    have hU_h : {x ∈ S | h z_star / 2 < h x} ∈ 𝓝[S] z_star :=
      inter_mem self_mem_nhdsWithin
        ((hh z_star hz_mem_S).preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self hpos)))
    have hU : {x ∈ S | f z_star - 1 < f x ∧ h z_star / 2 < h x} ∈ 𝓝[S] z_star := by
      filter_upwards [hU_f, hU_h] with x hx1 hx2
      exact ⟨hx1.1, hx1.2, hx2.2⟩
    have hfreq : ∃ᶠ k in atTop, f z_star - 1 < f (z k) ∧ h z_star / 2 < h (z k) := by
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVopen, hzV, hVU⟩ := hU
      rw [mapClusterPt_iff_frequently] at hclust
      exact (hclust V (hVopen.mem_nhds hzV)).mono fun k hk ↦ (hVU ⟨hk, hz k⟩).2
    have hM_ev : ∀ᶠ k in atTop, (f w - (f z_star - 1)) / (h z_star / 2) < τ k :=
      hτ_top.eventually_gt_atTop _
    obtain ⟨k, ⟨hfk, hhk⟩, hτk⟩ := (hfreq.and_eventually hM_ev).exists
    have hhalf_pos : 0 < h z_star / 2 := half_pos hpos
    have hmul : f w - (f z_star - 1) < τ k * (h z_star / 2) := by
      have h1 := (div_lt_iff₀ hhalf_pos).mp hτk
      linarith
    have hle_fw : f (z k) + τ k * h (z k) ≤ f w :=
      (obj_le_penalizedObj_le_of_mem_penaltyFeasibleSet (hτ0 k) (hh_nonneg (z k) (hz k))
        (hmin k) hw).2
    have hτ_mul : τ k * (h z_star / 2) ≤ τ k * h (z k) :=
      mul_le_mul_of_nonneg_left (le_of_lt hhk) (hτ0 k)
    linarith
  refine ⟨⟨hz_mem_S, hh_star⟩, ?_⟩
  intro w hw
  have hf_clust : MapClusterPt (f z_star) atTop (fun k ↦ f (z k)) :=
    mapClusterPt_comp_of_continuousOn hf hz hz_mem_S hclust
  have hle_ev : ∀ᶠ k in atTop, f (z k) ≤ f w :=
    Eventually.of_forall fun k ↦
      have hsand := obj_le_penalizedObj_le_of_mem_penaltyFeasibleSet (hτ0 k)
        (hh_nonneg (z k) (hz k)) (hmin k) hw
      hsand.1.trans hsand.2
  exact isClosed_Iic.mem_of_mapClusterPt hf_clust hle_ev

/-- **Subsequential limit corollary (bounded-penalty)**: if `h (z k) → 0` and a subsequence
`z ∘ φ` (with `StrictMono φ`) converges to `z_star`, then `z_star ∈ penaltyFeasibleSet S h` and
`IsMinOn f (penaltyFeasibleSet S h) z_star`. -/
theorem isMinOn_of_subseq_tendsto_of_tendsto_penalty_zero {S : Set X} {f h : X → ℝ}
    {τ : ℕ → ℝ} {z : ℕ → X} {φ : ℕ → ℕ} {z_star : X}
    (hS : IsClosed S) (hf : ContinuousOn f S) (hh : ContinuousOn h S)
    (hh_nonneg : ∀ x ∈ S, 0 ≤ h x)
    (hz : ∀ k, z k ∈ S) (hτ0 : ∀ k, 0 ≤ τ k)
    (hmin : ∀ k, IsMinOn (penalizedObj f h (τ k)) S (z k))
    (hh_zero : Tendsto (fun k ↦ h (z k)) atTop (𝓝 0))
    (hφ : StrictMono φ) (hlim : Tendsto (z ∘ φ) atTop (𝓝 z_star)) :
    z_star ∈ penaltyFeasibleSet S h ∧ IsMinOn f (penaltyFeasibleSet S h) z_star :=
  isMinOn_of_mapClusterPt_of_tendsto_penalty_zero hS hf hh hh_nonneg hz hτ0 hmin hh_zero
    (mapClusterPt_of_subseq_tendsto hφ hlim)

/-- **Subsequential limit corollary (divergent-penalty)**: if `τ k → ∞`, `penaltyFeasibleSet S h`
is nonempty, and a subsequence `z ∘ φ` (with `StrictMono φ`) converges to `z_star`, then
`z_star ∈ penaltyFeasibleSet S h` and `IsMinOn f (penaltyFeasibleSet S h) z_star`. -/
theorem isMinOn_of_subseq_tendsto_of_tendsto_atTop {S : Set X} {f h : X → ℝ}
    {τ : ℕ → ℝ} {z : ℕ → X} {φ : ℕ → ℕ} {z_star : X}
    (hS : IsClosed S) (hf : ContinuousOn f S) (hh : ContinuousOn h S)
    (hh_nonneg : ∀ x ∈ S, 0 ≤ h x)
    (hFne : (penaltyFeasibleSet S h).Nonempty)
    (hz : ∀ k, z k ∈ S) (hτ0 : ∀ k, 0 ≤ τ k)
    (hτ_top : Tendsto τ atTop atTop)
    (hmin : ∀ k, IsMinOn (penalizedObj f h (τ k)) S (z k))
    (hφ : StrictMono φ) (hlim : Tendsto (z ∘ φ) atTop (𝓝 z_star)) :
    z_star ∈ penaltyFeasibleSet S h ∧ IsMinOn f (penaltyFeasibleSet S h) z_star :=
  isMinOn_of_mapClusterPt_of_tendsto_atTop hS hf hh hh_nonneg hFne hz hτ0 hτ_top hmin
    (mapClusterPt_of_subseq_tendsto hφ hlim)

/-- **Full-sequence objective and penalized-value convergence (from a cluster point)**: under a
strictly increasing positive schedule `τ k → ∞`, if `z_star` is any cluster point of `z`, then
`f (z k) → f z_star` and `penalizedObj f h (τ k) (z k) → f z_star` along the entire sequence. -/
theorem tendsto_obj_and_penalizedObj_of_mapClusterPt_of_strictMono_tendsto_atTop
    {S : Set X} {f h : X → ℝ} {τ : ℕ → ℝ} {z : ℕ → X} {z_star : X}
    (hS : IsClosed S) (hf : ContinuousOn f S) (hh : ContinuousOn h S)
    (hh_nonneg : ∀ x ∈ S, 0 ≤ h x)
    (hFne : (penaltyFeasibleSet S h).Nonempty)
    (hz : ∀ k, z k ∈ S) (hτ : StrictMono τ) (hτ_pos : ∀ k, 0 < τ k)
    (hτ_top : Tendsto τ atTop atTop)
    (hmin : ∀ k, IsMinOn (penalizedObj f h (τ k)) S (z k))
    (hclust : MapClusterPt z_star atTop z) :
    Tendsto (fun k ↦ f (z k)) atTop (𝓝 (f z_star)) ∧
      Tendsto (fun k ↦ penalizedObj f h (τ k) (z k)) atTop (𝓝 (f z_star)) := by
  have hopt := isMinOn_of_mapClusterPt_of_tendsto_atTop hS hf hh hh_nonneg hFne hz
    (fun k ↦ le_of_lt (hτ_pos k)) hτ_top hmin hclust
  have hmono_f : Monotone (fun k ↦ f (z k)) :=
    monotone_obj_of_isMinOn_penalizedObj hτ (fun k ↦ le_of_lt (hτ_pos k)) hz hmin
  have hbdd_f : BddAbove (range (fun k ↦ f (z k))) := by
    refine ⟨f z_star, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hsand := obj_le_penalizedObj_le_of_mem_penaltyFeasibleSet (le_of_lt (hτ_pos k))
      (hh_nonneg (z k) (hz k)) (hmin k) hopt.1
    exact hsand.1.trans hsand.2
  have hf_tendsto_L : Tendsto (fun k ↦ f (z k)) atTop (𝓝 (⨆ k, f (z k))) :=
    tendsto_atTop_ciSup hmono_f hbdd_f
  have hf_clust : MapClusterPt (f z_star) atTop (fun k ↦ f (z k)) :=
    mapClusterPt_comp_of_continuousOn hf hz hopt.1.1 hclust
  have hL_eq : f z_star = ⨆ k, f (z k) := eq_of_mapClusterPt_of_tendsto hf_clust hf_tendsto_L
  have hf_tendsto : Tendsto (fun k ↦ f (z k)) atTop (𝓝 (f z_star)) := by
    rwa [hL_eq]
  have hp_tendsto : Tendsto (fun k ↦ penalizedObj f h (τ k) (z k)) atTop (𝓝 (f z_star)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hf_tendsto tendsto_const_nhds ?_ ?_
    · intro k
      exact (obj_le_penalizedObj_le_of_mem_penaltyFeasibleSet (le_of_lt (hτ_pos k))
        (hh_nonneg (z k) (hz k)) (hmin k) hopt.1).1
    · intro k
      exact (obj_le_penalizedObj_le_of_mem_penaltyFeasibleSet (le_of_lt (hτ_pos k))
        (hh_nonneg (z k) (hz k)) (hmin k) hopt.1).2
  exact ⟨hf_tendsto, hp_tendsto⟩

/-- **Full-sequence value convergence on a compact domain**: on a compact closed domain `S` with
nonempty `penaltyFeasibleSet S h` and a strictly increasing positive schedule `τ k → ∞`, for any
global minimizer `z_bar` of `f` on `penaltyFeasibleSet S h`, both `f (z k)` and
`penalizedObj f h (τ k) (z k)` converge to `f z_bar`. -/
theorem tendsto_obj_and_penalizedObj_of_strictMono_tendsto_atTop
    {S : Set X} {f h : X → ℝ} {τ : ℕ → ℝ} {z : ℕ → X} {z_bar : X}
    (hS : IsCompact S) (hS_closed : IsClosed S)
    (hf : ContinuousOn f S) (hh : ContinuousOn h S)
    (hh_nonneg : ∀ x ∈ S, 0 ≤ h x)
    (hz : ∀ k, z k ∈ S) (hτ : StrictMono τ) (hτ_pos : ∀ k, 0 < τ k)
    (hτ_top : Tendsto τ atTop atTop)
    (hmin : ∀ k, IsMinOn (penalizedObj f h (τ k)) S (z k))
    (hzbar : z_bar ∈ penaltyFeasibleSet S h)
    (hopt_bar : IsMinOn f (penaltyFeasibleSet S h) z_bar) :
    Tendsto (fun k ↦ f (z k)) atTop (𝓝 (f z_bar)) ∧
      Tendsto (fun k ↦ penalizedObj f h (τ k) (z k)) atTop (𝓝 (f z_bar)) := by
  have hz_le : map z atTop ≤ 𝓟 S := by
    rw [le_principal_iff, mem_map]
    exact Eventually.of_forall hz
  obtain ⟨z_star, _, hclust⟩ := hS.exists_mapClusterPt hz_le
  have hopt_star := isMinOn_of_mapClusterPt_of_tendsto_atTop hS_closed hf hh hh_nonneg
    ⟨z_bar, hzbar⟩ hz (fun k ↦ le_of_lt (hτ_pos k)) hτ_top hmin hclust
  have hval_eq : f z_star = f z_bar :=
    le_antisymm (hopt_star.2 hzbar) (hopt_bar hopt_star.1)
  have hconv := tendsto_obj_and_penalizedObj_of_mapClusterPt_of_strictMono_tendsto_atTop
    hS_closed hf hh hh_nonneg ⟨z_bar, hzbar⟩ hz hτ hτ_pos hτ_top hmin hclust
  rwa [hval_eq] at hconv

/-- **Compact-domain existence of an optimal cluster point**: if `S` is compact and closed,
`penaltyFeasibleSet S h` is nonempty, `f` and `h` are continuous on `S` with `h ≥ 0` on `S`, and
`τ k → ∞` with `τ k ≥ 0`, then `z` admits a cluster point `z_star ∈ penaltyFeasibleSet S h` that
globally minimizes `f` on `penaltyFeasibleSet S h`. -/
theorem exists_mapClusterPt_isMinOn_of_isCompact {S : Set X} {f h : X → ℝ}
    {τ : ℕ → ℝ} {z : ℕ → X}
    (hS : IsCompact S) (hS_closed : IsClosed S)
    (hf : ContinuousOn f S) (hh : ContinuousOn h S)
    (hh_nonneg : ∀ x ∈ S, 0 ≤ h x)
    (hFne : (penaltyFeasibleSet S h).Nonempty)
    (hz : ∀ k, z k ∈ S) (hτ0 : ∀ k, 0 ≤ τ k)
    (hτ_top : Tendsto τ atTop atTop)
    (hmin : ∀ k, IsMinOn (penalizedObj f h (τ k)) S (z k)) :
    ∃ z_star ∈ penaltyFeasibleSet S h,
      MapClusterPt z_star atTop z ∧ IsMinOn f (penaltyFeasibleSet S h) z_star := by
  have hz_le : map z atTop ≤ 𝓟 S := by
    rw [le_principal_iff, mem_map]
    exact Eventually.of_forall hz
  obtain ⟨z_star, _, hclust⟩ := hS.exists_mapClusterPt hz_le
  obtain ⟨hmem, hopt⟩ := isMinOn_of_mapClusterPt_of_tendsto_atTop hS_closed hf hh hh_nonneg
    hFne hz hτ0 hτ_top hmin hclust
  exact ⟨z_star, hmem, hclust, hopt⟩

end Convergence

section Witnesses

-- Concrete convergence example on `ℝ`: `f(x) = (x - 1)^2`, `h(x) = x^2`, `τ_k = k + 1`,
-- `z_k = 1 / (k + 2) → 0`.
example :
    ∃ (f h : ℝ → ℝ) (τ : ℕ → ℝ) (z : ℕ → ℝ),
      (∀ x, 0 ≤ h x) ∧
      StrictMono τ ∧ (∀ k, 0 < τ k) ∧ Tendsto τ atTop atTop ∧
      (∀ k, IsMinOn (penalizedObj f h (τ k)) Set.univ (z k)) ∧
      StrictMono (fun k ↦ f (z k)) ∧
      StrictAnti (fun k ↦ h (z k)) ∧
      Tendsto (fun k ↦ h (z k)) atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 0) ∧
      penaltyFeasibleSet Set.univ h = {0} ∧
      (0 : ℝ) ∈ penaltyFeasibleSet Set.univ h ∧
      IsMinOn f (penaltyFeasibleSet Set.univ h) 0 := by
  let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
  let h : ℝ → ℝ := fun x ↦ x ^ 2
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let z : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hz_lim : Tendsto z atTop (𝓝 0) := by
    have hcast : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hcast
    simpa [z, one_div] using hinv
  refine ⟨f, h, τ, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hz_lim, ?_, ?_, ?_⟩
  · intro x
    exact sq_nonneg x
  · intro i j hij
    dsimp [τ]
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  · intro k
    dsimp [τ]
    positivity
  · exact tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  · intro k x _
    dsimp [penalizedObj, f, h, τ, z]
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiff :
        (x - 1) ^ 2 + ((k : ℝ) + 1) * x ^ 2 -
          ((1 / ((k : ℝ) + 2) - 1) ^ 2 + ((k : ℝ) + 1) * (1 / ((k : ℝ) + 2)) ^ 2) =
        ((k : ℝ) + 2) * (x - 1 / ((k : ℝ) + 2)) ^ 2 := by
      field_simp [hpos.ne']
      ring
    have hnn : 0 ≤ ((k : ℝ) + 2) * (x - 1 / ((k : ℝ) + 2)) ^ 2 := by positivity
    linarith
  · intro i j hij
    dsimp [f, z]
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hi_pos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hdiv : 1 / ((j : ℝ) + 2) < 1 / ((i : ℝ) + 2) :=
      one_div_lt_one_div_of_lt hi_pos (by linarith)
    have hlt1 : 1 / ((i : ℝ) + 2) < 1 := by
      rw [div_lt_one hi_pos]
      linarith
    have h1 : 1 - 1 / ((i : ℝ) + 2) < 1 - 1 / ((j : ℝ) + 2) := by linarith
    have hsq : (1 - 1 / ((i : ℝ) + 2)) ^ 2 < (1 - 1 / ((j : ℝ) + 2)) ^ 2 :=
      sq_lt_sq' (by linarith) h1
    linarith [show (1 / ((i : ℝ) + 2) - 1) ^ 2 = (1 - 1 / ((i : ℝ) + 2)) ^ 2 by ring,
      show (1 / ((j : ℝ) + 2) - 1) ^ 2 = (1 - 1 / ((j : ℝ) + 2)) ^ 2 by ring]
  · intro i j hij
    dsimp [h, z]
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hi_pos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hdiv : 1 / ((j : ℝ) + 2) < 1 / ((i : ℝ) + 2) :=
      one_div_lt_one_div_of_lt hi_pos (by linarith)
    have hnonneg : 0 ≤ 1 / ((j : ℝ) + 2) := by positivity
    exact sq_lt_sq' (by linarith) hdiv
  · simpa [h] using hz_lim.pow 2
  · ext x
    simp [penaltyFeasibleSet, h]
  · simp [penaltyFeasibleSet, h]
  · intro x hx
    have hx0 : x = 0 := by simpa [penaltyFeasibleSet, h] using hx
    simp [hx0]

/-- **Sharpness counterexample with bounded `τ_k`**: for $f(x) = (x - 1)^2$, $h(x) = x^2$,
$S = \mathbb{R}$, and the strictly increasing bounded schedule $\tau_k = 1 - 1 / (k + 2) < 1$, the
exact global minimizers $z_k = 1 / (1 + \tau_k)$ converge to $1 / 2 \notin \{0\}$ with
$h(1 / 2) = 1 / 4 \neq 0$, demonstrating that neither $\tau_k \to \infty$ nor $h(z_k) \to 0$ can be
dropped from the convergence theorem. -/
theorem exists_exteriorPenalty_bounded_param_infeasible_counterexample :
    ∃ (f h : ℝ → ℝ) (τ : ℕ → ℝ) (z : ℕ → ℝ),
      (∀ x, 0 ≤ h x) ∧
      StrictMono τ ∧ (∀ k, 0 < τ k) ∧ (∀ k, τ k < 1) ∧
      (∀ k, IsMinOn (penalizedObj f h (τ k)) Set.univ (z k)) ∧
      Tendsto z atTop (𝓝 (1 / 2 : ℝ)) ∧
      h (1 / 2 : ℝ) = 1 / 4 ∧
      (1 / 2 : ℝ) ∉ penaltyFeasibleSet Set.univ h := by
  let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
  let h : ℝ → ℝ := fun x ↦ x ^ 2
  let τ : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  let z : ℕ → ℝ := fun k ↦ 1 / (1 + τ k)
  refine ⟨f, h, τ, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact sq_nonneg x
  · intro i j hij
    dsimp [τ]
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hi_pos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hdiv : 1 / ((j : ℝ) + 2) < 1 / ((i : ℝ) + 2) :=
      one_div_lt_one_div_of_lt hi_pos (by linarith)
    linarith
  · intro k
    dsimp [τ]
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlt : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one hpos]
      linarith
    linarith
  · intro k
    dsimp [τ]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  · intro k x _
    dsimp [penalizedObj, f, h, z]
    have hτpos : 0 < 1 + τ k := by
      dsimp [τ]
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hlt : 1 / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one hpos]
        linarith
      linarith
    have hdiff :
        (x - 1) ^ 2 + τ k * x ^ 2 -
          ((1 / (1 + τ k) - 1) ^ 2 + τ k * (1 / (1 + τ k)) ^ 2) =
        (1 + τ k) * (x - 1 / (1 + τ k)) ^ 2 := by
      field_simp [hτpos.ne']
      ring
    have hnn : 0 ≤ (1 + τ k) * (x - 1 / (1 + τ k)) ^ 2 := by positivity
    linarith
  · have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have hcast : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
      have hinv' : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hcast
      simpa [one_div] using hinv'
    have hτlim : Tendsto τ atTop (𝓝 1) := by
      simpa [τ] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hden : Tendsto (fun k ↦ 1 + τ k) atTop (𝓝 (2 : ℝ)) := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
        (tendsto_const_nhds (x := (1 : ℝ))).add hτlim
    simpa [z, one_div] using hden.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
  · dsimp [h]
    norm_num
  · simp [penaltyFeasibleSet, h]

-- Bounded-penalty exactness example: `f(x) = -x / 2`, `h(x) = |x|` on `[-1, 1]`,
-- `τ_k = 1 - 1 / (k + 2) ∈ [1 / 2, 1)`, `z_k = 0`.
example :
    ∃ (S : Set ℝ) (f h : ℝ → ℝ) (τ : ℕ → ℝ) (z : ℕ → ℝ),
      IsCompact S ∧ (∀ x ∈ S, 0 ≤ h x) ∧
      StrictMono τ ∧ (∀ k, 0 < τ k) ∧ (∀ k, τ k < 1) ∧
      (∀ k, z k ∈ S) ∧
      (∀ k, IsMinOn (penalizedObj f h (τ k)) S (z k)) ∧
      Tendsto (fun k ↦ h (z k)) atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 0) ∧
      (0 : ℝ) ∈ penaltyFeasibleSet S h ∧
      IsMinOn f (penaltyFeasibleSet S h) 0 := by
  let S : Set ℝ := Set.Icc (-1 : ℝ) 1
  let f : ℝ → ℝ := fun x ↦ -x / 2
  let h : ℝ → ℝ := fun x ↦ |x|
  let τ : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  let z : ℕ → ℝ := fun _ ↦ 0
  refine ⟨S, f, h, τ, z, isCompact_Icc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    exact abs_nonneg x
  · intro i j hij
    dsimp [τ]
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hi_pos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hdiv : 1 / ((j : ℝ) + 2) < 1 / ((i : ℝ) + 2) :=
      one_div_lt_one_div_of_lt hi_pos (by linarith)
    linarith
  · intro k
    dsimp [τ]
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlt : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one hpos]
      linarith
    linarith
  · intro k
    dsimp [τ]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  · intro _
    simp [S, z]
  · intro k x _
    dsimp [penalizedObj, f, h, τ, z]
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / ((k : ℝ) + 2) := by
      have hle : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hle
      linarith
    have hx_le : x ≤ |x| := le_abs_self x
    have hmul : (1 / 2 : ℝ) * |x| ≤ (1 - 1 / ((k : ℝ) + 2)) * |x| :=
      mul_le_mul_of_nonneg_right hhalf (abs_nonneg x)
    simp only [neg_zero, zero_div, abs_zero, mul_zero, add_zero]
    linarith
  · simp [h, z]
  · simp [z]
  · simp [penaltyFeasibleSet, S, h]
  · intro x hx
    have hx0 : x = 0 := by simpa [penaltyFeasibleSet, h] using hx.2
    simp [hx0]

end Witnesses

end PaperLib.Optimization
