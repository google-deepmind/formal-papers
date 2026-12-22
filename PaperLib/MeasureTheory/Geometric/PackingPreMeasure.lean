module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.MetricSpace.MetricSeparated

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Closed-Ball Packings and the Tricot–Sullivan Packing Pre-Measure

This module formalizes finite $\delta$-closed-ball packings and the Tricot–Sullivan packing
pre-measure on arbitrary pseudometric spaces. Given $E \subseteq X$, $\delta > 0$, and
$s \in \mathbb{R}$, the $\delta$-approximating pre-measure $P^s_\delta(E) \in [0, \infty]$ takes
the supremum of $\sum_i (2 r_i)^s$ over finite pairwise disjoint families of closed balls
$\overline{B}(x_i, r_i)$ centered in $E$ with $0 < r_i \le \delta$, and the packing pre-measure
$P^s_0(E) := \inf_{\delta > 0} P^s_\delta(E)$ passes to the small-scale limit.

We establish monotonicity, binary and finite subadditivity, closure invariance
$P^s_0(\overline{E}) = P^s_0(E)$, vanishing on zero-diameter sets and singletons for $s > 0$,
critical exponent decay $P^t_0(E) = 0$ when $s < t$ and $P^s_0(E) < \infty$, superadditivity across
metrically separated intersections, and failure of countable subadditivity on
$\mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$.

## Main declarations

- `Metric.IsClosedBallPacking`, `Metric.isClosedBallPacking_def`,
  `Metric.isClosedBallPacking_iff`: finite $\delta$-closed-ball packings of $E \subseteq X$.
- `Metric.exists_isClosedBallPacking_real`, `Metric.exists_not_isClosedBallPacking_real`:
  nontrivial positive and negative witnesses on $[0, 1] \subseteq \mathbb{R}$.
- `MeasureTheory.packingPreMeasureAux`, `MeasureTheory.packingPreMeasure`: the $\delta$-scale
  approximating pre-measure $P^s_\delta(E)$ and the packing pre-measure $P^s_0(E)$.
- `MeasureTheory.packingPreMeasureAux_union_le`, `MeasureTheory.packingPreMeasure_union_le`,
  `MeasureTheory.packingPreMeasure_biUnion_finset_le`: binary and finite subadditivity.
- `MeasureTheory.packingPreMeasureAux_closure`, `MeasureTheory.packingPreMeasure_closure`:
  closure invariance $P^s_\delta(\overline{E}) = P^s_\delta(E)$ and
  $P^s_0(\overline{E}) = P^s_0(E)$.
- `MeasureTheory.packingPreMeasure_singleton`, `MeasureTheory.packingPreMeasure_eq_zero_of_lt`,
  `MeasureTheory.packingPreMeasure_zero_or_top`: singleton vanishing and scale-exponent comparison.
- `MeasureTheory.packingPreMeasure_inter_add_inter_le_of_areSeparated`: superadditivity across
  metrically separated intersections.
- `MeasureTheory.closure_rat_Icc_zero_one`, `MeasureTheory.one_le_packingPreMeasure_Icc_zero_one`,
  `MeasureTheory.one_le_packingPreMeasure_rat_Icc_zero_one`,
  `MeasureTheory.tsum_packingPreMeasure_singleton_lt_rat_Icc_zero_one`: failure of countable
  subadditivity of $P^1_0$ on $\mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$.
-/

@[expose] public section

open Filter Function Metric Set
open scoped ENNReal NNReal Topology

/-! ### Finite Closed-Ball Packings -/

namespace Metric

section ClosedBallPackings

variable {X : Type*} [PseudoMetricSpace X]

/-- A finite $\delta$-closed-ball packing of $E \subseteq X$ consists of centers
$x : \mathrm{Fin}\,n \to X$ in $E$ and radii $r : \mathrm{Fin}\,n \to \mathbb{R}$ satisfying
$0 < r_i \le \delta$ whose closed balls $\overline{B}(x_i, r_i)$ are pairwise disjoint. -/
def IsClosedBallPacking (δ : ℝ) (E : Set X) {n : ℕ} (x : Fin n → X) (r : Fin n → ℝ) : Prop :=
  (∀ i, x i ∈ E) ∧ (∀ i, 0 < r i ∧ r i ≤ δ) ∧
    Pairwise (Function.onFun Disjoint fun i ↦ closedBall (x i) (r i))

/-- Definitional unfolding of `Metric.IsClosedBallPacking`. -/
theorem isClosedBallPacking_def (δ : ℝ) (E : Set X) {n : ℕ} (x : Fin n → X) (r : Fin n → ℝ) :
    IsClosedBallPacking δ E x r =
      ((∀ i, x i ∈ E) ∧ (∀ i, 0 < r i ∧ r i ≤ δ) ∧
        Pairwise (Function.onFun Disjoint fun i ↦ closedBall (x i) (r i))) := rfl

/-- Characterization of `Metric.IsClosedBallPacking` by centers in $E$, radii in $(0, \delta]$,
and pairwise disjoint closed balls. -/
@[simp, grind =]
theorem isClosedBallPacking_iff {δ : ℝ} {E : Set X} {n : ℕ} {x : Fin n → X} {r : Fin n → ℝ} :
    IsClosedBallPacking δ E x r ↔
      (∀ i, x i ∈ E) ∧ (∀ i, 0 < r i ∧ r i ≤ δ) ∧
        Pairwise (Function.onFun Disjoint fun i ↦ closedBall (x i) (r i)) := Iff.rfl

/-- The empty family ($n = 0$) is a $\delta$-closed-ball packing of any $E \subseteq X$. -/
theorem isClosedBallPacking_zero (δ : ℝ) (E : Set X) (x : Fin 0 → X) (r : Fin 0 → ℝ) :
    IsClosedBallPacking δ E x r := by simp

/-- Every center of a closed-ball packing of $E$ belongs to $E$. -/
theorem IsClosedBallPacking.center_mem {δ : ℝ} {E : Set X} {n : ℕ} {x : Fin n → X}
    {r : Fin n → ℝ} (h : IsClosedBallPacking δ E x r) (i : Fin n) : x i ∈ E := h.1 i

/-- Every radius in a closed-ball packing is strictly positive. -/
theorem IsClosedBallPacking.radius_pos {δ : ℝ} {E : Set X} {n : ℕ} {x : Fin n → X}
    {r : Fin n → ℝ} (h : IsClosedBallPacking δ E x r) (i : Fin n) : 0 < r i := (h.2.1 i).1

/-- Every radius in a $\delta$-closed-ball packing is at most $\delta$. -/
theorem IsClosedBallPacking.radius_le {δ : ℝ} {E : Set X} {n : ℕ} {x : Fin n → X}
    {r : Fin n → ℝ} (h : IsClosedBallPacking δ E x r) (i : Fin n) : r i ≤ δ := (h.2.1 i).2

/-- The closed balls of a closed-ball packing are pairwise disjoint. -/
theorem IsClosedBallPacking.pairwise_disjoint {δ : ℝ} {E : Set X} {n : ℕ} {x : Fin n → X}
    {r : Fin n → ℝ} (h : IsClosedBallPacking δ E x r) :
    Pairwise (Function.onFun Disjoint fun i ↦ closedBall (x i) (r i)) := h.2.2

/-- Distinct centers in a closed-ball packing lie at distance strictly greater than each radius. -/
theorem IsClosedBallPacking.max_radius_lt_dist {δ : ℝ} {E : Set X} {n : ℕ} {x : Fin n → X}
    {r : Fin n → ℝ} (h : IsClosedBallPacking δ E x r) {i j : Fin n} (hij : i ≠ j) :
    max (r i) (r j) < dist (x i) (x j) := by
  have hnot_j : x j ∉ closedBall (x i) (r i) :=
    disjoint_left.mp (h.pairwise_disjoint hij).symm (mem_closedBall_self (h.radius_pos j).le)
  have hnot_i : x i ∉ closedBall (x j) (r j) :=
    disjoint_left.mp (h.pairwise_disjoint hij) (mem_closedBall_self (h.radius_pos i).le)
  rw [mem_closedBall, not_le, dist_comm] at hnot_j
  rw [mem_closedBall, not_le] at hnot_i
  exact max_lt hnot_j hnot_i

/-- Monotonicity of `Metric.IsClosedBallPacking` in both the scale bound and the target set. -/
theorem IsClosedBallPacking.mono {δ₁ δ₂ : ℝ} {E F : Set X} {n : ℕ} {x : Fin n → X}
    {r : Fin n → ℝ} (h : IsClosedBallPacking δ₁ E x r) (hδ : δ₁ ≤ δ₂) (hEF : E ⊆ F) :
    IsClosedBallPacking δ₂ F x r :=
  ⟨fun i ↦ hEF (h.center_mem i), fun i ↦ ⟨h.radius_pos i, (h.radius_le i).trans hδ⟩,
    h.pairwise_disjoint⟩

/-- Reindexing a $\delta$-closed-ball packing along an injection whose selected centers lie in $A$
yields a $\delta$-closed-ball packing of $A$. -/
theorem IsClosedBallPacking.comp_injective {δ : ℝ} {E A : Set X} {m n : ℕ} {x : Fin n → X}
    {r : Fin n → ℝ} (h : IsClosedBallPacking δ E x r) {e : Fin m → Fin n} (he : Injective e)
    (hA : ∀ k, x (e k) ∈ A) :
    IsClosedBallPacking δ A (x ∘ e) (r ∘ e) :=
  ⟨hA, fun k ↦ ⟨h.radius_pos (e k), h.radius_le (e k)⟩,
    fun _ _ hne ↦ h.pairwise_disjoint (he.ne hne)⟩

end ClosedBallPackings

section ClosedBallPackingWitnesses

/-- Positive witness for `Metric.IsClosedBallPacking` on $[0, 1] \subseteq \mathbb{R}$. -/
theorem exists_isClosedBallPacking_real :
    ∃ (x : Fin 2 → ℝ) (r : Fin 2 → ℝ), IsClosedBallPacking (1 / 4) (Icc (0 : ℝ) 1) x r := by
  refine ⟨fun i ↦ ((i : ℕ) : ℝ), fun _ ↦ 1 / 4, fun i ↦ by fin_cases i <;> norm_num,
    fun _ ↦ by norm_num, fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
  rw [mem_closedBall] at hzi hzj
  have htri := dist_triangle ((i : ℕ) : ℝ) z ((j : ℕ) : ℝ)
  rw [dist_comm ((i : ℕ) : ℝ) z] at htri
  have hle : dist ((i : ℕ) : ℝ) ((j : ℕ) : ℝ) ≤ 1 / 2 := by linarith
  fin_cases i <;> fin_cases j <;> first | exact hij rfl | norm_num [Real.dist_eq] at hle

/-- Negative witness for `Metric.IsClosedBallPacking` on $[0, 1] \subseteq \mathbb{R}$. -/
theorem exists_not_isClosedBallPacking_real :
    ∃ (x : Fin 2 → ℝ) (r : Fin 2 → ℝ),
      (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, 0 < r i ∧ r i ≤ 1) ∧
        ¬ IsClosedBallPacking 1 (Icc (0 : ℝ) 1) x r := by
  refine ⟨fun i ↦ ((i : ℕ) : ℝ), fun _ ↦ 1, fun i ↦ by fin_cases i <;> norm_num,
    fun _ ↦ by norm_num, fun h ↦ ?_⟩
  have hlt := h.max_radius_lt_dist (i := 0) (j := 1) (by decide)
  simp [Real.dist_eq] at hlt

end ClosedBallPackingWitnesses

end Metric

/-! ### Packing Pre-Measure and Its Foundational Properties -/

namespace MeasureTheory

section PackingPreMeasure

variable {X : Type*} [PseudoMetricSpace X]

/-- The $\delta$-approximating $s$-dimensional packing pre-measure $P^s_\delta(E) \in [0, \infty]$
of $E \subseteq X$, defined as the supremum of $\sum_{i=0}^{n-1} (2 r_i)^s$ over all finite
$\delta$-closed-ball packings of $E$. -/
noncomputable def packingPreMeasureAux (s δ : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → X) (r : Fin n → ℝ) (_ : Metric.IsClosedBallPacking δ E x r),
    ∑ i : Fin n, ENNReal.ofReal (2 * r i) ^ s

/-- The $s$-dimensional Tricot–Sullivan packing pre-measure
$P^s_0(E) := \inf_{\delta > 0} P^s_\delta(E) \in [0, \infty]$ of $E \subseteq X$. -/
noncomputable def packingPreMeasure (s : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 < δ), packingPreMeasureAux s δ E

/-- Definitional unfolding of `MeasureTheory.packingPreMeasureAux`. -/
theorem packingPreMeasureAux_def (s δ : ℝ) (E : Set X) :
    packingPreMeasureAux s δ E =
      ⨆ (n : ℕ) (x : Fin n → X) (r : Fin n → ℝ) (_ : Metric.IsClosedBallPacking δ E x r),
        ∑ i : Fin n, ENNReal.ofReal (2 * r i) ^ s := rfl

/-- Definitional unfolding of `MeasureTheory.packingPreMeasure`. -/
theorem packingPreMeasure_def (s : ℝ) (E : Set X) :
    packingPreMeasure s E = ⨅ δ > 0, packingPreMeasureAux s δ E := rfl

/-- Any $\delta$-closed-ball packing of $E$ gives $\sum_i (2 r_i)^s \le P^s_\delta(E)$. -/
theorem le_packingPreMeasureAux_of_isClosedBallPacking {s δ : ℝ} {E : Set X} {n : ℕ}
    {x : Fin n → X} {r : Fin n → ℝ} (hp : Metric.IsClosedBallPacking δ E x r) :
    (∑ i : Fin n, ENNReal.ofReal (2 * r i) ^ s) ≤ packingPreMeasureAux s δ E :=
  le_iSup₂_of_le n x <| le_iSup₂_of_le r hp le_rfl

/-- Characterization of upper bounds on `MeasureTheory.packingPreMeasureAux` via all finite
$\delta$-closed-ball packings of $E$. -/
theorem packingPreMeasureAux_le_iff {s δ : ℝ} {E : Set X} {B : ℝ≥0∞} :
    packingPreMeasureAux s δ E ≤ B ↔
      ∀ (n : ℕ) (x : Fin n → X) (r : Fin n → ℝ),
        Metric.IsClosedBallPacking δ E x r →
          (∑ i : Fin n, ENNReal.ofReal (2 * r i) ^ s) ≤ B := by
  simp only [packingPreMeasureAux_def, iSup_le_iff]

/-- Upper bound criterion for `MeasureTheory.packingPreMeasureAux` from uniform bounds over all
finite $\delta$-closed-ball packings of $E$. -/
theorem packingPreMeasureAux_le {s δ : ℝ} {E : Set X} {B : ℝ≥0∞}
    (h : ∀ (n : ℕ) (x : Fin n → X) (r : Fin n → ℝ),
      Metric.IsClosedBallPacking δ E x r → (∑ i : Fin n, ENNReal.ofReal (2 * r i) ^ s) ≤ B) :
    packingPreMeasureAux s δ E ≤ B := packingPreMeasureAux_le_iff.mpr h

/-- For every scale $\delta > 0$, $P^s_0(E) \le P^s_\delta(E)$. -/
theorem packingPreMeasure_le_packingPreMeasureAux {s δ : ℝ} (hδ : 0 < δ) (E : Set X) :
    packingPreMeasure s E ≤ packingPreMeasureAux s δ E := iInf₂_le δ hδ

/-- Characterization of lower bounds on `MeasureTheory.packingPreMeasure` across all scales
$\delta > 0$. -/
theorem le_packingPreMeasure_iff {s : ℝ} {E : Set X} {B : ℝ≥0∞} :
    B ≤ packingPreMeasure s E ↔ ∀ δ > 0, B ≤ packingPreMeasureAux s δ E := by
  simp only [packingPreMeasure_def, le_iInf_iff]

/-- Strict upper bound characterization for `MeasureTheory.packingPreMeasure`:
$P^s_0(E) < B$ if and only if $P^s_\delta(E) < B$ for some $\delta > 0$. -/
theorem packingPreMeasure_lt_iff {s : ℝ} {E : Set X} {B : ℝ≥0∞} :
    packingPreMeasure s E < B ↔ ∃ δ > 0, packingPreMeasureAux s δ E < B := by
  simp only [packingPreMeasure_def, iInf_lt_iff, exists_prop]

private lemma sum_finset_le_packingPreMeasureAux {s δ : ℝ} {E A : Set X} {n : ℕ}
    {x : Fin n → X} {r : Fin n → ℝ} (hp : Metric.IsClosedBallPacking δ E x r)
    (S : Finset (Fin n)) (hSA : ∀ i ∈ S, x i ∈ A) :
    (∑ i ∈ S, ENNReal.ofReal (2 * r i) ^ s) ≤ packingPreMeasureAux s δ A := by
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  have hp' : Metric.IsClosedBallPacking δ A (x ∘ Subtype.val ∘ e) (r ∘ Subtype.val ∘ e) :=
    hp.comp_injective (Subtype.val_injective.comp e.injective) fun k ↦ hSA (e k).val (e k).property
  have hsum : (∑ i ∈ S, ENNReal.ofReal (2 * r i) ^ s) =
      ∑ k : Fin S.card, ENNReal.ofReal (2 * r (e k).val) ^ s := by
    rw [← Finset.sum_coe_sort S]
    exact (e.sum_comp fun i : S ↦ ENNReal.ofReal (2 * r i.val) ^ s).symm
  exact hsum ▸ le_packingPreMeasureAux_of_isClosedBallPacking hp'

/-- The $\delta$-approximating packing pre-measure of the empty set is $0$. -/
@[simp, grind =]
theorem packingPreMeasureAux_empty (s δ : ℝ) : packingPreMeasureAux s δ (∅ : Set X) = 0 := by
  refine le_antisymm (packingPreMeasureAux_le fun n _ _ hp ↦ ?_) zero_le
  cases n with
  | zero => simp
  | succ _ => exact (notMem_empty _ (hp.center_mem 0)).elim

/-- The packing pre-measure of the empty set is $0$. -/
@[simp, grind =]
theorem packingPreMeasure_empty (s : ℝ) : packingPreMeasure s (∅ : Set X) = 0 :=
  le_antisymm ((packingPreMeasure_le_packingPreMeasureAux zero_lt_one _).trans_eq
    (packingPreMeasureAux_empty s 1)) zero_le

/-- For any nonpositive scale $\delta \le 0$, $P^s_\delta(E) = 0$. -/
theorem packingPreMeasureAux_of_nonpos {s δ : ℝ} (hδ : δ ≤ 0) (E : Set X) :
    packingPreMeasureAux s δ E = 0 := by
  refine le_antisymm (packingPreMeasureAux_le fun n _ _ hp ↦ ?_) zero_le
  cases n with
  | zero => simp
  | succ _ => exact ((hp.radius_pos 0).not_ge ((hp.radius_le 0).trans hδ)).elim

/-- Set monotonicity of $P^s_\delta$: $E \subseteq F$ implies $P^s_\delta(E) \le P^s_\delta(F)$. -/
@[gcongr] theorem packingPreMeasureAux_mono_set {s δ : ℝ} {E F : Set X} (hEF : E ⊆ F) :
    packingPreMeasureAux s δ E ≤ packingPreMeasureAux s δ F :=
  iSup₂_mono fun _ _ ↦ iSup_mono fun _ ↦ iSup_mono' fun hp ↦ ⟨hp.mono le_rfl hEF, le_rfl⟩

/-- Set monotonicity of $P^s_0$: $E \subseteq F$ implies $P^s_0(E) \le P^s_0(F)$. -/
@[gcongr] theorem packingPreMeasure_mono {s : ℝ} {E F : Set X} (hEF : E ⊆ F) :
    packingPreMeasure s E ≤ packingPreMeasure s F :=
  iInf₂_mono fun _ _ ↦ packingPreMeasureAux_mono_set hEF

/-- Scale monotonicity of $P^s_\delta$: $\delta_1 \le \delta_2$ implies
$P^s_{\delta_1}(E) \le P^s_{\delta_2}(E)$. -/
@[gcongr] theorem packingPreMeasureAux_mono_scale {s δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (E : Set X) :
    packingPreMeasureAux s δ₁ E ≤ packingPreMeasureAux s δ₂ E :=
  iSup₂_mono fun _ _ ↦ iSup_mono fun _ ↦ iSup_mono' fun hp ↦ ⟨hp.mono hδ Subset.rfl, le_rfl⟩

/-- Binary subadditivity of `MeasureTheory.packingPreMeasureAux`:
$P^s_\delta(E \cup F) \le P^s_\delta(E) + P^s_\delta(F)$. -/
theorem packingPreMeasureAux_union_le (s δ : ℝ) (E F : Set X) :
    packingPreMeasureAux s δ (E ∪ F) ≤ packingPreMeasureAux s δ E + packingPreMeasureAux s δ F := by
  classical
  refine packingPreMeasureAux_le fun n x r hp ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ x i ∈ E)]
  exact add_le_add
    (sum_finset_le_packingPreMeasureAux hp _ fun _ hi ↦ (Finset.mem_filter.mp hi).2)
    (sum_finset_le_packingPreMeasureAux hp _ fun i hi ↦
      (hp.center_mem i).resolve_left (Finset.mem_filter.mp hi).2)

/-- Binary subadditivity of `MeasureTheory.packingPreMeasure`:
$P^s_0(E \cup F) \le P^s_0(E) + P^s_0(F)$. -/
theorem packingPreMeasure_union_le (s : ℝ) (E F : Set X) :
    packingPreMeasure s (E ∪ F) ≤ packingPreMeasure s E + packingPreMeasure s F := by
  have : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, zero_lt_one⟩⟩
  rw [packingPreMeasure_def s E, packingPreMeasure_def s F, iInf_subtype', iInf_subtype',
    ENNReal.iInf_add]
  refine le_iInf fun ⟨δ₁, hδ₁⟩ ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun ⟨δ₂, hδ₂⟩ ↦
    ((packingPreMeasure_le_packingPreMeasureAux (lt_min hδ₁ hδ₂) _).trans
      (packingPreMeasureAux_union_le s _ E F)).trans
      (add_le_add (packingPreMeasureAux_mono_scale (min_le_left _ _) E)
        (packingPreMeasureAux_mono_scale (min_le_right _ _) F))

/-- Finite subadditivity of `MeasureTheory.packingPreMeasure` over `Finset`-indexed unions. -/
theorem packingPreMeasure_biUnion_finset_le {ι : Type*} (s : ℝ) (I : Finset ι) (E : ι → Set X) :
    packingPreMeasure s (⋃ i ∈ I, E i) ≤ ∑ i ∈ I, packingPreMeasure s (E i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    exact (packingPreMeasure_union_le s _ _).trans (add_le_add le_rfl ih)

private lemma tendsto_finset_sum_ennreal {α ι : Type*} (S : Finset ι) {f : ι → α → ℝ≥0∞}
    {l : Filter α} {g : ι → ℝ≥0∞} (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ S, f i a) l (𝓝 (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j T hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j T)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closure invariance of the $\delta$-approximating packing pre-measure:
$P^s_\delta(\overline{E}) = P^s_\delta(E)$. -/
@[simp]
theorem packingPreMeasureAux_closure (s δ : ℝ) (E : Set X) :
    packingPreMeasureAux s δ (closure E) = packingPreMeasureAux s δ E := by
  refine le_antisymm (packingPreMeasureAux_le fun n x r hp ↦ ?_)
    (packingPreMeasureAux_mono_set subset_closure)
  cases n with
  | zero => simp
  | succ m =>
    let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
    have hrMin_pos : 0 < rMin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hp.radius_pos i
    have hstep : ∀ η ∈ Ioo (0 : ℝ) rMin,
        (∑ i : Fin (m + 1), ENNReal.ofReal ((2 * (r i - η)) ^ s)) ≤
          packingPreMeasureAux s δ E := by
      intro η hη
      choose y hyE hy_dist using fun i : Fin (m + 1) ↦
        show ∃ y ∈ E, dist y (x i) < η by
          simpa only [dist_comm] using Metric.mem_closure_iff.mp (hp.center_mem i) η hη.1
      have hsub : ∀ i : Fin (m + 1), closedBall (y i) (r i - η) ⊆ closedBall (x i) (r i) := by
        intro i z hz; rw [mem_closedBall] at hz ⊢; linarith [dist_triangle z (y i) (x i), hy_dist i]
      have hpE : Metric.IsClosedBallPacking δ E y (fun i ↦ r i - η) :=
        ⟨hyE, fun i ↦ ⟨by linarith [Finset.inf'_le r (Finset.mem_univ i), hη.2],
          by linarith [hp.radius_le i, hη.1]⟩,
          fun i j hij ↦ (hp.pairwise_disjoint hij).mono (hsub i) (hsub j)⟩
      have hsum_eq : (∑ i : Fin (m + 1), ENNReal.ofReal ((2 * (r i - η)) ^ s)) =
          ∑ i : Fin (m + 1), ENNReal.ofReal (2 * (r i - η)) ^ s :=
        Finset.sum_congr rfl fun i _ ↦
          (ENNReal.ofReal_rpow_of_pos (by linarith [hpE.radius_pos i])).symm
      exact hsum_eq.trans_le (le_packingPreMeasureAux_of_isClosedBallPacking hpE)
    have htend : Tendsto
        (fun η : ℝ ↦ ∑ i : Fin (m + 1), ENNReal.ofReal ((2 * (r i - η)) ^ s))
        (𝓝[>] 0) (𝓝 (∑ i : Fin (m + 1), ENNReal.ofReal (2 * r i) ^ s)) := by
      refine tendsto_finset_sum_ennreal Finset.univ fun i _ ↦ ?_
      have hpos_i : 0 < 2 * r i := by linarith [hp.radius_pos i]
      have hlin : ContinuousAt (fun η : ℝ ↦ 2 * (r i - η)) 0 := by fun_prop
      have hcont : ContinuousAt (fun η : ℝ ↦ ENNReal.ofReal ((2 * (r i - η)) ^ s)) 0 :=
        ENNReal.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_rpow_const _ _ (Or.inl (by simpa using hpos_i.ne'))).comp hlin)
      rw [ENNReal.ofReal_rpow_of_pos hpos_i]
      simpa only [sub_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
    exact le_of_tendsto htend (Filter.mem_of_superset (Ioo_mem_nhdsGT hrMin_pos) hstep)

/-- Closure invariance of the packing pre-measure: $P^s_0(\overline{E}) = P^s_0(E)$. -/
@[simp, grind =]
theorem packingPreMeasure_closure (s : ℝ) (E : Set X) :
    packingPreMeasure s (closure E) = packingPreMeasure s E := by
  simp only [packingPreMeasure_def, packingPreMeasureAux_closure]

private lemma le_one_of_isClosedBallPacking_of_forall_dist_eq_zero {δ : ℝ} {E : Set X}
    (h0 : ∀ u ∈ E, ∀ v ∈ E, dist u v = 0) {n : ℕ} {x : Fin n → X} {r : Fin n → ℝ}
    (hp : Metric.IsClosedBallPacking δ E x r) : n ≤ 1 := by
  by_contra! hgt
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hlt := hp.max_radius_lt_dist (i := i0) (j := i1) (by simp [i0, i1])
  rw [h0 (x i0) (hp.center_mem i0) (x i1) (hp.center_mem i1)] at hlt
  linarith [hp.radius_pos i0, le_max_left (r i0) (r i1)]

/-- For $s > 0$, any subset $E \subseteq X$ on which pairwise distances vanish satisfies
$P^s_0(E) = 0$. -/
theorem packingPreMeasure_eq_zero_of_forall_dist_eq_zero {s : ℝ} (hs : 0 < s) {E : Set X}
    (h0 : ∀ u ∈ E, ∀ v ∈ E, dist u v = 0) : packingPreMeasure s E = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  have hε_pos : (0 : ℝ) < ε := hε
  let δ : ℝ := (ε : ℝ) ^ s⁻¹ / 2
  have hδ_pos : 0 < δ := div_pos (Real.rpow_pos_of_pos hε_pos s⁻¹) zero_lt_two
  have hbound : packingPreMeasureAux s δ E ≤ ENNReal.ofReal (2 * δ) ^ s := by
    refine packingPreMeasureAux_le fun n _ r hp ↦ ?_
    have hn : n ≤ 1 := le_one_of_isClosedBallPacking_of_forall_dist_eq_zero h0 hp
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · simp
    · rw [Fin.sum_univ_one]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith [hp.radius_le 0])) hs.le
  refine (packingPreMeasure_le_packingPreMeasureAux hδ_pos E).trans (hbound.trans_eq ?_)
  have h2δ : 2 * δ = (ε : ℝ) ^ s⁻¹ := by dsimp [δ]; ring
  rw [h2δ, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hε_pos s⁻¹),
    ← Real.rpow_mul hε_pos.le, inv_mul_cancel₀ hs.ne', Real.rpow_one, ENNReal.ofReal_coe_nnreal]

/-- For every $s > 0$ and $x \in X$, $P^s_0(\{x\}) = 0$. -/
theorem packingPreMeasure_singleton {s : ℝ} (hs : 0 < s) (x : X) :
    packingPreMeasure s ({x} : Set X) = 0 :=
  packingPreMeasure_eq_zero_of_forall_dist_eq_zero hs fun _ hu _ hv ↦ by
    rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv, dist_self]

/-- At exponent $s = 0$, every nonempty subset $E \subseteq X$ satisfies $1 \le P^0_0(E)$. -/
theorem one_le_packingPreMeasure_zero_of_nonempty {E : Set X} (hE : E.Nonempty) :
    1 ≤ packingPreMeasure 0 E := by
  obtain ⟨x₀, hx₀⟩ := hE
  refine le_packingPreMeasure_iff.mpr fun δ hδ ↦ ?_
  have hp : Metric.IsClosedBallPacking δ E (fun _ : Fin 1 ↦ x₀) (fun _ : Fin 1 ↦ δ) :=
    ⟨fun _ ↦ hx₀, fun _ ↦ ⟨hδ, le_rfl⟩, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  simpa using le_packingPreMeasureAux_of_isClosedBallPacking (s := 0) hp

/-- At exponent $s = 0$, any nonempty subset $E \subseteq X$ on which pairwise distances vanish
satisfies $P^0_0(E) = 1$. -/
theorem packingPreMeasure_zero_eq_one_of_forall_dist_eq_zero {E : Set X} (hE : E.Nonempty)
    (h0 : ∀ u ∈ E, ∀ v ∈ E, dist u v = 0) : packingPreMeasure 0 E = 1 := by
  refine le_antisymm ((packingPreMeasure_le_packingPreMeasureAux zero_lt_one E).trans ?_)
    (one_le_packingPreMeasure_zero_of_nonempty hE)
  refine packingPreMeasureAux_le fun n _ _ hp ↦ ?_
  have hn : n ≤ 1 := le_one_of_isClosedBallPacking_of_forall_dist_eq_zero h0 hp
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> simp

/-- At exponent $s = 0$, every singleton $\{x\} \subseteq X$ has $P^0_0(\{x\}) = 1$. -/
@[simp]
theorem packingPreMeasure_zero_singleton (x : X) : packingPreMeasure 0 ({x} : Set X) = 1 :=
  packingPreMeasure_zero_eq_one_of_forall_dist_eq_zero (singleton_nonempty x) fun _ hu _ hv ↦ by
    rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv, dist_self]

/-- Antitonicity of $P^s_\delta(E)$ in the exponent $s$ at small scales $\delta \le 1 / 2$:
$s_1 \le s_2$ implies $P^{s_2}_\delta(E) \le P^{s_1}_\delta(E)$. -/
theorem packingPreMeasureAux_anti_exp {s₁ s₂ δ : ℝ} (hs : s₁ ≤ s₂) (hδ : δ ≤ 1 / 2) (E : Set X) :
    packingPreMeasureAux s₂ δ E ≤ packingPreMeasureAux s₁ δ E := by
  refine iSup₂_mono fun _ _ ↦ iSup_mono fun r ↦ iSup_mono fun hp ↦ Finset.sum_le_sum fun i _ ↦ ?_
  have hpos : 0 < 2 * r i := by linarith [hp.radius_pos i]
  rw [ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge hpos (by linarith [hp.radius_le i]) hs)

/-- Antitonicity of `MeasureTheory.packingPreMeasure` in the exponent: $s_1 \le s_2$ implies
$P^{s_2}_0(E) \le P^{s_1}_0(E)$. -/
theorem packingPreMeasure_anti_exp {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (E : Set X) :
    packingPreMeasure s₂ E ≤ packingPreMeasure s₁ E :=
  le_packingPreMeasure_iff.mpr fun δ hδ ↦
    ((packingPreMeasure_le_packingPreMeasureAux (lt_min hδ (by norm_num)) E).trans
      (packingPreMeasureAux_anti_exp hs (min_le_right _ _) E)).trans
      (packingPreMeasureAux_mono_scale (min_le_left _ _) E)

/-- Critical-exponent vanishing for `MeasureTheory.packingPreMeasure`: if $s < t$ and
$P^s_0(E) < \infty$, then $P^t_0(E) = 0$. -/
theorem packingPreMeasure_eq_zero_of_lt {s t : ℝ} (hst : s < t) {E : Set X}
    (h : packingPreMeasure s E ≠ ⊤) : packingPreMeasure t E = 0 := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ := packingPreMeasure_lt_iff.mp (lt_top_iff_ne_top.mpr h)
  set M := packingPreMeasureAux s δ₀ E
  have hMp1_ne_top : M + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hδ₀_lt.ne, ENNReal.one_ne_top⟩
  let M_real : ℝ := (M + 1).toReal
  have hMp1_pos : 0 < M_real := ENNReal.toReal_pos (by simp) hMp1_ne_top
  have hM_eq : M + 1 = ENNReal.ofReal M_real := (ENNReal.ofReal_toReal hMp1_ne_top).symm
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  let c : ℝ := ((ε : ℝ) / M_real) ^ (t - s)⁻¹ / 2
  let δ : ℝ := min δ₀ c
  have hδ_pos : 0 < δ :=
    lt_min hδ₀_pos (div_pos (Real.rpow_pos_of_pos (div_pos hε hMp1_pos) _) zero_lt_two)
  have hstep : packingPreMeasureAux t δ E ≤ ENNReal.ofReal (2 * δ) ^ (t - s) * M := by
    refine packingPreMeasureAux_le fun n x r hp ↦ ?_
    have hp₀ : Metric.IsClosedBallPacking δ₀ E x r := hp.mono (min_le_left _ _) Subset.rfl
    have hsum_le : (∑ i : Fin n, ENNReal.ofReal (2 * r i) ^ t) ≤
        ENNReal.ofReal (2 * δ) ^ (t - s) * ∑ i : Fin n, ENNReal.ofReal (2 * r i) ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpos : 0 < 2 * r i := by linarith [hp.radius_pos i]
      conv_lhs =>
        rw [show t = (t - s) + s from (sub_add_cancel t s).symm,
          ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
      exact mul_left_mono
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith [hp.radius_le i])) hts_pos.le)
    exact hsum_le.trans (mul_right_mono (le_packingPreMeasureAux_of_isClosedBallPacking hp₀))
  refine ((packingPreMeasure_le_packingPreMeasureAux hδ_pos E).trans hstep).trans ?_
  have h2δ_le : 2 * δ ≤ 2 * c := by linarith [min_le_right δ₀ c]
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h2δ_le) hts_pos.le)
    (le_self_add (b := 1))).trans_eq ?_
  have h2c : 2 * c = ((ε : ℝ) / M_real) ^ (t - s)⁻¹ := by dsimp [c]; ring
  have hdiv_pos : 0 < (ε : ℝ) / M_real := div_pos hε hMp1_pos
  rw [h2c, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hdiv_pos _),
    ← Real.rpow_mul hdiv_pos.le, inv_mul_cancel₀ hts_pos.ne', Real.rpow_one,
    hM_eq, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hMp1_pos.ne',
    ENNReal.ofReal_coe_nnreal]

/-- Zero-or-infinity dichotomy across exponents for `MeasureTheory.packingPreMeasure`: for $s < t$,
either $P^t_0(E) = 0$ or $P^s_0(E) = \infty$. -/
theorem packingPreMeasure_zero_or_top {s t : ℝ} (hst : s < t) (E : Set X) :
    packingPreMeasure t E = 0 ∨ packingPreMeasure s E = ⊤ :=
  or_iff_not_imp_right.mpr (packingPreMeasure_eq_zero_of_lt hst)

private lemma add_iSup_le_of_le {ι : Sort*} {c M : ℝ≥0∞} {g : ι → ℝ≥0∞}
    (hc : c ≤ M) (h : ∀ i, c + g i ≤ M) : c + (⨆ i, g i) ≤ M := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa using hc
  · rw [ENNReal.add_iSup]; exact iSup_le h

private lemma iSup_add_le_of_le {ι : Sort*} {c M : ℝ≥0∞} {f : ι → ℝ≥0∞}
    (hc : c ≤ M) (h : ∀ i, f i + c ≤ M) : (⨆ i, f i) + c ≤ M := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa using hc
  · rw [ENNReal.iSup_add]; exact iSup_le h

/-- Superadditivity of `MeasureTheory.packingPreMeasure` across metrically separated intersections:
whenever $A$ and $B$ are metrically separated,
$P^s_0(S \cap A) + P^s_0(S \cap B) \le P^s_0(S)$. -/
theorem packingPreMeasure_inter_add_inter_le_of_areSeparated (s : ℝ) {A B : Set X}
    (hAB : Metric.AreSeparated A B) (S : Set X) :
    packingPreMeasure s (S ∩ A) + packingPreMeasure s (S ∩ B) ≤ packingPreMeasure s S := by
  rcases hAB with ⟨r₀, hr₀_ne, hr₀⟩
  have hmin_pos : 0 < min r₀ 1 := lt_min (pos_iff_ne_zero.mpr hr₀_ne) zero_lt_one
  have hmin_ne_top : min r₀ 1 ≠ ⊤ := ((min_le_right r₀ 1).trans_lt ENNReal.one_lt_top).ne
  let η : ℝ := (min r₀ 1).toReal
  have hη_pos : 0 < η := ENNReal.toReal_pos hmin_pos.ne' hmin_ne_top
  have hsep : ∀ a ∈ A, ∀ b ∈ B, η ≤ dist a b := fun a ha b hb ↦
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((min_le_left r₀ 1).trans ((hr₀ a ha b hb).trans_eq (edist_dist a b)))).trans_eq
      (ENNReal.toReal_ofReal dist_nonneg)
  have haux : ∀ δ > 0, 2 * δ < η →
      packingPreMeasureAux s δ (S ∩ A) + packingPreMeasureAux s δ (S ∩ B) ≤
        packingPreMeasureAux s δ S := by
    intro δ _ h2δ
    have hA_le : packingPreMeasureAux s δ (S ∩ A) ≤ packingPreMeasureAux s δ S :=
      packingPreMeasureAux_mono_set inter_subset_left
    have hB_le : packingPreMeasureAux s δ (S ∩ B) ≤ packingPreMeasureAux s δ S :=
      packingPreMeasureAux_mono_set inter_subset_left
    refine iSup_add_le_of_le hB_le fun n ↦ iSup_add_le_of_le hB_le fun x ↦
      iSup_add_le_of_le hB_le fun r ↦ iSup_add_le_of_le hB_le fun hp₁ ↦ ?_
    have hsum₁_le := (le_packingPreMeasureAux_of_isClosedBallPacking hp₁).trans hA_le
    refine add_iSup_le_of_le hsum₁_le fun m ↦ add_iSup_le_of_le hsum₁_le fun y ↦
      add_iSup_le_of_le hsum₁_le fun ρ ↦ add_iSup_le_of_le hsum₁_le fun hp₂ ↦ ?_
    let e : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
    let x' : Fin (n + m) → X := Sum.elim x y ∘ e
    let r' : Fin (n + m) → ℝ := Sum.elim r ρ ∘ e
    have hcross : ∀ (i : Fin n) (j : Fin m),
        Disjoint (closedBall (x i) (r i)) (closedBall (y j) (ρ j)) := fun i j ↦
      disjoint_left.mpr fun z hzi hzj ↦ by
        rw [mem_closedBall] at hzi hzj
        have htri := dist_triangle (x i) z (y j); rw [dist_comm (x i) z] at htri
        linarith [hsep (x i) (hp₁.center_mem i).2 (y j) (hp₂.center_mem j).2,
          hp₁.radius_le i, hp₂.radius_le j]
    have hp : Metric.IsClosedBallPacking δ S x' r' := by
      refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
      · dsimp [x']; rcases e k with i | j
        · exact (hp₁.center_mem i).1
        · exact (hp₂.center_mem j).1
      · dsimp [r']; rcases e k with i | j
        · exact ⟨hp₁.radius_pos i, hp₁.radius_le i⟩
        · exact ⟨hp₂.radius_pos j, hp₂.radius_le j⟩
      · have hek : e k₁ ≠ e k₂ := e.injective.ne hk
        dsimp [Function.onFun, x', r']
        cases h1 : e k₁ <;> cases h2 : e k₂
        · rw [h1, h2] at hek; exact hp₁.pairwise_disjoint (mt (congrArg Sum.inl) hek)
        · exact hcross _ _
        · exact (hcross _ _).symm
        · rw [h1, h2] at hek; exact hp₂.pairwise_disjoint (mt (congrArg Sum.inr) hek)
    have hsum_eq : (∑ i : Fin n, ENNReal.ofReal (2 * r i) ^ s) +
        (∑ j : Fin m, ENNReal.ofReal (2 * ρ j) ^ s) =
        ∑ k : Fin (n + m), ENNReal.ofReal (2 * r' k) ^ s := by
      rw [← e.symm.sum_comp (fun k : Fin (n + m) ↦ ENNReal.ofReal (2 * r' k) ^ s)]
      dsimp [r']
      simp only [Equiv.apply_symm_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact hsum_eq ▸ le_packingPreMeasureAux_of_isClosedBallPacking hp
  refine le_packingPreMeasure_iff.mpr fun δ' hδ' ↦ ?_
  let δ : ℝ := min δ' (η / 4)
  have hδ_pos : 0 < δ := lt_min hδ' (by linarith)
  exact ((add_le_add (packingPreMeasure_le_packingPreMeasureAux hδ_pos _)
      (packingPreMeasure_le_packingPreMeasureAux hδ_pos _)).trans
    (haux δ hδ_pos (by linarith [min_le_right δ' (η / 4)]))).trans
    (packingPreMeasureAux_mono_scale (min_le_left _ _) S)

end PackingPreMeasure

/-! ### Failure of Countable Subadditivity on $\mathbb{Q} \cap [0, 1]$ -/

section RealNonSubadditivity

/-- The topological closure of $\mathbb{Q} \cap [0, 1]$ in $\mathbb{R}$ is $[0, 1]$. -/
theorem closure_rat_Icc_zero_one :
    closure {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x} = Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (closure_minimal (fun _ hx ↦ hx.1) isClosed_Icc) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hab : max 0 (x - ε / 2) < min 1 (x + ε / 2) := by
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  refine ⟨(q : ℝ), ⟨⟨(le_max_left 0 _).trans hqa.le, hqb.le.trans (min_le_left 1 _)⟩, q, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hqb.trans_le (min_le_right 1 (x + ε / 2))],
    by linarith [(le_max_right 0 (x - ε / 2)).trans_lt hqa]⟩

/-- Closure invariance yields $P^s_0(\mathbb{Q} \cap [0, 1]) = P^s_0([0, 1])$ for every
$s \in \mathbb{R}$. -/
theorem packingPreMeasure_rat_Icc_zero_one_eq (s : ℝ) :
    packingPreMeasure s {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x} =
      packingPreMeasure s (Icc (0 : ℝ) 1) := by
  rw [← packingPreMeasure_closure, closure_rat_Icc_zero_one]

/-- On $\mathbb{R}$, the $1$-dimensional packing pre-measure of $[0, 1]$ is at least $1$. -/
theorem one_le_packingPreMeasure_Icc_zero_one : 1 ≤ packingPreMeasure 1 (Icc (0 : ℝ) 1) := by
  refine le_packingPreMeasure_iff.mpr fun δ hδ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  let N : ℕ := k + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have h2N_le : (1 : ℝ) / (2 * N) ≤ δ :=
    (one_div_le_one_div_of_le (by positivity) (by dsimp [N]; push_cast; linarith)).trans hk.le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hε1 : (1 : ℝ) ≤ ε
  · exact (ENNReal.coe_le_coe.mpr (by exact_mod_cast hε1)).trans le_add_self
  · push Not at hε1
    let c : ℝ := 1 - ε
    have hc_pos : 0 < c := by linarith
    have hc_lt : c < 1 := by linarith [show (0 : ℝ) < ε from hε]
    let r : ℝ := c / (2 * N)
    let x : Fin N → ℝ := fun i ↦ (2 * (i : ℝ) + 1) / (2 * N)
    have hp : Metric.IsClosedBallPacking δ (Icc (0 : ℝ) 1) x (fun _ ↦ r) := by
      refine ⟨fun i ↦ ?_, fun _ ↦ ⟨div_pos hc_pos (by positivity),
        (div_le_div_of_nonneg_right hc_lt.le (by positivity)).trans h2N_le⟩, fun i j hij ↦ ?_⟩
      · have hi_lt : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
        exact ⟨div_nonneg (by positivity) (by positivity),
          (div_le_one (by positivity)).mpr (by linarith)⟩
      · refine disjoint_left.mpr fun z hzi hzj ↦ ?_
        rw [mem_closedBall] at hzi hzj
        have hdiff_ge : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          · have h1 : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            rw [abs_of_nonneg (by linarith)]; linarith
        have hdist_ge : (1 : ℝ) / N ≤ dist (x i) (x j) := by
          have hsub : x i - x j = (((i : ℕ) : ℝ) - (j : ℕ)) / N := by dsimp [x]; field_simp; ring
          rw [Real.dist_eq, hsub, abs_div, abs_of_pos hN_pos]
          exact div_le_div_of_nonneg_right hdiff_ge hN_pos.le
        have htri := dist_triangle (x i) z (x j); rw [dist_comm (x i) z] at htri
        have h2r_lt : 2 * r < 1 / (N : ℝ) := by
          have h2r_eq : 2 * r = c / N := by dsimp [r]; field_simp
          exact h2r_eq ▸ div_lt_div_of_pos_right hc_lt hN_pos
        linarith
    have hsum : (∑ _ : Fin N, ENNReal.ofReal (2 * r) ^ (1 : ℝ)) = ENNReal.ofReal c := by
      simp only [ENNReal.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h2r : 2 * r = c / N := by dsimp [r]; field_simp
      rw [h2r, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
        mul_div_cancel₀ _ hN_pos.ne']
    have h1_eq : (1 : ℝ≥0∞) = ENNReal.ofReal c + ε := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hc_pos.le ε.coe_nonneg]; dsimp [c]; simp
    exact h1_eq ▸ add_le_add (hsum ▸ le_packingPreMeasureAux_of_isClosedBallPacking hp) le_rfl

/-- Failure of countable subadditivity of packing pre-measure on $\mathbb{Q} \cap [0, 1]$:
$1 \le P^1_0(\mathbb{Q} \cap [0, 1])$. -/
theorem one_le_packingPreMeasure_rat_Icc_zero_one :
    1 ≤ packingPreMeasure 1 {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x} := by
  rw [packingPreMeasure_rat_Icc_zero_one_eq]
  exact one_le_packingPreMeasure_Icc_zero_one

/-- Explicit strict failure of countable subadditivity of $P^1_0$ on
$Q := \mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$: the countable sum of singleton pre-measures is
$0$, strictly less than $P^1_0(Q) \ge 1$. -/
theorem tsum_packingPreMeasure_singleton_lt_rat_Icc_zero_one :
    (∑' x : {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x},
      packingPreMeasure 1 ({(x : ℝ)} : Set ℝ)) = 0 ∧
    (∑' x : {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x},
      packingPreMeasure 1 ({(x : ℝ)} : Set ℝ)) <
      packingPreMeasure 1 {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x} := by
  have h0 : (∑' x : {x : ℝ | x ∈ Icc 0 1 ∧ ∃ q : ℚ, (q : ℝ) = x},
      packingPreMeasure 1 ({(x : ℝ)} : Set ℝ)) = 0 := by
    simp [packingPreMeasure_singleton zero_lt_one]
  exact ⟨h0, h0.trans_lt (zero_lt_one.trans_le one_le_packingPreMeasure_rat_Icc_zero_one)⟩

end RealNonSubadditivity

end MeasureTheory

end
