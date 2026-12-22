module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.MetricGirth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Finset.Sort

/-!
# Extremal Out-Neighbor Cycles, Girth Helpers, and Cycle Geometric Means

This module develops Brualdi's extremal out-neighbor cycle lemma, finite digirth and cycle-length
utilities, cycle geometric means, and sorted girth truncation inequalities for directed graphs
(`Digraph V`) on finite and arbitrary vertex types:

1. **Brualdi's extremal out-neighbor cycle lemma**:
   on a finite nonempty digraph `D` where every vertex has nonempty out-neighborhood, for any
   linearly ordered vertex weight `f : V → α`, there exists an `IndexedCycle` of positive length
   whose consecutive vertices attain the maximum (respectively minimum, via `OrderDual α`) of `f`
   on each vertex's out-neighborhood (`Digraph.exists_indexedCycle_isMaxOn_outNeighborSet`,
   `Digraph.exists_indexedCycle_forall_adj_le`,
   `Digraph.exists_indexedCycle_isMinOn_outNeighborSet`,
   `Digraph.exists_indexedCycle_forall_le_of_adj`).
2. **Digraph cycle and digirth helpers**:
   nonempty out-neighborhoods for nontrivial strongly connected digraphs, the cardinality bound
   `t ≤ Fintype.card V` for `IndexedCycle t`, finiteness of `D.egirth` under universal nonempty
   out-neighborhoods or strong connectivity, realization of finite `D.egirth` by an `IndexedCycle`,
   and exact evaluations `D.egirth = 1` (self-loop) and `D.egirth = 2` (loopless symmetric with an
   arc).
3. **Cycle geometric means and sorted girth truncation inequalities**:
   `Digraph.cycleGeomMean` and `Digraph.cycleGeomMeanSet` with evaluation, constant, nonnegativity,
   positivity, finiteness, boundedness, nonemptiness, and `sInf`/`sSup` bounds; together with
   monotone prefix/suffix product inequalities and girth-truncated cycle geometric mean sandwiches
   on `Fin n`.
4. **Non-vacuity and sharpness witnesses on `Fin 3`**:
   explicit calculations on the complete loopless digraph `K₃` and directed 3-cycle `C₃`
   demonstrating attainment of the prefix/suffix bounds, strict interior cycle means, distinctness
   of max/min out-neighbor cycles, and sharpness of every hypothesis (`outNeighborSet.Nonempty`,
   `IsLoopless`, `IsSymmetric`, `Monotone w`, and `0 ≤ w`).

## Main declarations

- `Digraph.exists_indexedCycle_isMaxOn_outNeighborSet`,
  `Digraph.exists_indexedCycle_forall_adj_le`,
  `Digraph.exists_indexedCycle_isMinOn_outNeighborSet`,
  `Digraph.exists_indexedCycle_forall_le_of_adj`
- `Digraph.IsStronglyConnected.outNeighborSet_nonempty`, `Digraph.IndexedCycle.length_le_card`,
  `Digraph.IndexedCycle.egirth_le_length`,
  `Digraph.egirth_ne_top_of_forall_outNeighborSet_nonempty`,
  `Digraph.IsStronglyConnected.egirth_ne_top`, `Digraph.exists_indexedCycle_length_eq_egirth`,
  `Digraph.egirth_le_card_of_ne_top`, `Digraph.egirth_eq_one_of_exists_adj_self`,
  `Digraph.egirth_eq_two_of_isLoopless_of_isSymmetric`
- `Digraph.cycleGeomMean`, `Digraph.cycleGeomMean_def`, `Digraph.cycleGeomMean_apply`,
  `Digraph.cycleGeomMean_const`, `Digraph.cycleGeomMean_nonneg`, `Digraph.cycleGeomMean_pos`,
  `Digraph.cycleGeomMeanSet`, `Digraph.cycleGeomMeanSet_def`, `Digraph.mem_cycleGeomMeanSet_iff`,
  `Digraph.finite_cycleGeomMeanSet`, `Digraph.bddBelow_cycleGeomMeanSet`,
  `Digraph.bddAbove_cycleGeomMeanSet`, `Digraph.nonempty_cycleGeomMeanSet_of_egirth_ne_top`,
  `Digraph.sInf_le_cycleGeomMean`, `Digraph.cycleGeomMean_le_sSup`
- `Digraph.prod_prefix_le_prod_of_monotone`, `Digraph.prod_le_prod_suffix_of_monotone`,
  `Digraph.prefix_le_cycleGeomMean_of_monotone`, `Digraph.cycleGeomMean_le_suffix_of_monotone`,
  `Digraph.prefix_le_sInf_cycleGeomMeanSet_of_monotone`,
  `Digraph.sSup_cycleGeomMeanSet_le_suffix_of_monotone`
- `Digraph.exists_fin_three_cycleExtremal_witnesses`,
  `Digraph.exists_fin_three_cycleExtremal_sharpness`

## References

* Lizhu Sun, Baodong Zheng, Yimin Wei, Changjiang Bu, *Characterizations of the spectral radius
  of nonnegative weakly irreducible tensors via digraph*, arXiv:1507.07460 (2015) (source
  licensed under CC0 1.0).
-/

@[expose] public section

open Function Relation

namespace Digraph

section BrualdiCycleLemma
variable {V : Type*}

/-- **Brualdi's extremal out-neighbor cycle lemma (maximum form)**: on a finite nonempty vertex
type `V`, if every vertex of `D` has nonempty out-neighborhood, then for every linearly ordered
function `f : V → α` there exists an `IndexedCycle` of positive length whose each vertex steps
to an out-neighbor maximizing `f` on `D.outNeighborSet`. -/
theorem exists_indexedCycle_isMaxOn_outNeighborSet [Finite V] [Nonempty V] {α : Type*}
    [LinearOrder α] {D : Digraph V} (hD : ∀ v : V, (D.outNeighborSet v).Nonempty)
    (f : V → α) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (γ : D.IndexedCycle t),
      ∀ i : Fin t, IsMaxOn f (D.outNeighborSet (γ.vertex i))
        (γ.vertex ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hstep : ∀ v : V, ∃ w ∈ D.outNeighborSet v, ∀ u ∈ D.outNeighborSet v, f u ≤ f w := by
    intro v
    have hfin : (D.outNeighborSet v).toFinset.Nonempty := by
      obtain ⟨w, hw⟩ := hD v
      exact ⟨w, Set.mem_toFinset.mpr hw⟩
    obtain ⟨w, hw, hmax⟩ := (D.outNeighborSet v).toFinset.exists_max_image f hfin
    exact ⟨w, Set.mem_toFinset.mp hw, fun u hu ↦ hmax u (Set.mem_toFinset.mpr hu)⟩
  choose step hmem_step hmax_step using hstep
  let v₀ : V := Classical.arbitrary V
  let u : ℕ → V := fun k ↦ step^[k] v₀
  have hrep : ∃ b : ℕ, ∃ a < b, u a = u b := by
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card V + 1) ↦ u k.val) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact ⟨j.val, i.val, hlt, heq⟩
    · exact ⟨i.val, j.val, hlt, heq.symm⟩
  let b : ℕ := Nat.find hrep
  obtain ⟨a, hab, huab⟩ := Nat.find_spec hrep
  let t : ℕ := b - a
  have hstep_next : ∀ i : Fin t, step (u (a + i.val)) =
      u (a + (i.val + 1) % t) := fun i ↦ by
    have hsucc : step (u (a + i.val)) = u (a + i.val + 1) :=
      (Function.iterate_succ_apply' step (a + i.val) v₀).symm
    rw [hsucc]
    by_cases hlast : i.val + 1 < t
    · rw [Nat.mod_eq_of_lt hlast, Nat.add_assoc]
    · have hit : i.val + 1 = t := by omega
      rw [hit, Nat.mod_self, add_zero, show a + i.val + 1 = b by omega, huab]
  refine ⟨t, by omega, ⟨fun i ↦ u (a + i.val), ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact Nat.find_min hrep (show a + j.val < b by omega) ⟨a + i.val, by omega, hij⟩
    · exact Nat.find_min hrep (show a + i.val < b by omega) ⟨a + j.val, by omega, hij.symm⟩
  · dsimp only
    rw [← hstep_next i]
    exact (mem_outNeighborSet_iff).mp (hmem_step (u (a + i.val)))
  · dsimp only
    rw [← hstep_next i]
    exact hmax_step (u (a + i.val))

/-- Convenience form of `exists_indexedCycle_isMaxOn_outNeighborSet` stated directly in terms of
directed adjacency `D.Adj`. -/
theorem exists_indexedCycle_forall_adj_le [Finite V] [Nonempty V] {α : Type*} [LinearOrder α]
    {D : Digraph V} (hD : ∀ v : V, (D.outNeighborSet v).Nonempty) (f : V → α) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (γ : D.IndexedCycle t),
      ∀ i : Fin t, ∀ w : V, D.Adj (γ.vertex i) w →
        f w ≤ f (γ.vertex ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  obtain ⟨t, ht, γ, hmax⟩ := exists_indexedCycle_isMaxOn_outNeighborSet hD f
  exact ⟨t, ht, γ, fun i w hw ↦ hmax i ((mem_outNeighborSet_iff).mpr hw)⟩

/-- **Brualdi's extremal out-neighbor cycle lemma (minimum form)**: on a finite nonempty vertex
type `V`, if every vertex of `D` has nonempty out-neighborhood, then for every linearly ordered
function `f : V → α` there exists an `IndexedCycle` of positive length whose each vertex steps
to an out-neighbor minimizing `f` on `D.outNeighborSet`. -/
theorem exists_indexedCycle_isMinOn_outNeighborSet [Finite V] [Nonempty V] {α : Type*}
    [LinearOrder α] {D : Digraph V} (hD : ∀ v : V, (D.outNeighborSet v).Nonempty)
    (f : V → α) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (γ : D.IndexedCycle t),
      ∀ i : Fin t, IsMinOn f (D.outNeighborSet (γ.vertex i))
        (γ.vertex ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  obtain ⟨t, ht, γ, hmax⟩ :=
    exists_indexedCycle_isMaxOn_outNeighborSet hD (OrderDual.toDual ∘ f)
  exact ⟨t, ht, γ, fun i ↦ (hmax i).undual⟩

/-- Convenience form of `exists_indexedCycle_isMinOn_outNeighborSet` stated directly in terms of
directed adjacency `D.Adj`. -/
theorem exists_indexedCycle_forall_le_of_adj [Finite V] [Nonempty V] {α : Type*} [LinearOrder α]
    {D : Digraph V} (hD : ∀ v : V, (D.outNeighborSet v).Nonempty) (f : V → α) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (γ : D.IndexedCycle t),
      ∀ i : Fin t, ∀ w : V, D.Adj (γ.vertex i) w →
        f (γ.vertex ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ≤ f w := by
  obtain ⟨t, ht, γ, hmin⟩ := exists_indexedCycle_isMinOn_outNeighborSet hD f
  exact ⟨t, ht, γ, fun i w hw ↦ hmin i ((mem_outNeighborSet_iff).mpr hw)⟩

end BrualdiCycleLemma

section CycleAndGirthHelpers
variable {V : Type*}

/-- Every vertex of a strongly connected digraph on a `[Nontrivial]` vertex type has at least one
out-neighbor. -/
theorem IsStronglyConnected.outNeighborSet_nonempty [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (v : V) : (D.outNeighborSet v).Nonempty := by
  obtain ⟨w, hne⟩ := exists_ne v
  rcases ReflTransGen.cases_head (hD.reflTransGen v w) with rfl | ⟨u, huv, -⟩
  · exact (hne rfl).elim
  · exact ⟨u, (mem_outNeighborSet_iff).mpr huv⟩

/-- The length of an `IndexedCycle` in a finite digraph is at most `Fintype.card V`. -/
theorem IndexedCycle.length_le_card [Fintype V] {D : Digraph V} {t : ℕ}
    (γ : D.IndexedCycle t) : t ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective γ.vertex γ.injective

/-- The extended digirth of `D` is at most the length of any positive-length `IndexedCycle` in
`D`. -/
theorem IndexedCycle.egirth_le_length {D : Digraph V} {t : ℕ} (ht : 1 ≤ t)
    (γ : D.IndexedCycle t) : D.egirth ≤ t := by
  obtain ⟨_, c, hc, hlen⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle ht).mpr ⟨γ⟩
  exact hlen ▸ egirth_le_length_of_isCycle hc

/-- Any finite nonempty digraph in which every vertex has an out-neighbor has finite extended
digirth (`D.egirth ≠ ⊤`). -/
theorem egirth_ne_top_of_forall_outNeighborSet_nonempty [Finite V] [Nonempty V]
    {D : Digraph V} (hD : ∀ v : V, (D.outNeighborSet v).Nonempty) : D.egirth ≠ ⊤ := by
  obtain ⟨t, ht, γ, -⟩ := exists_indexedCycle_isMaxOn_outNeighborSet hD (fun _ : V ↦ (0 : ℕ))
  exact egirth_ne_top_iff_not_isAcyclic.mpr (γ.not_isAcyclic ht)

/-- Every strongly connected digraph on a finite nontrivial vertex type has finite extended
digirth (`D.egirth ≠ ⊤`). -/
theorem IsStronglyConnected.egirth_ne_top [Finite V] [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : D.egirth ≠ ⊤ :=
  egirth_ne_top_of_forall_outNeighborSet_nonempty hD.outNeighborSet_nonempty

/-- Whenever `D.egirth ≠ ⊤`, there exists an `IndexedCycle` of positive length equal to
`D.egirth`. -/
theorem exists_indexedCycle_length_eq_egirth {D : Digraph V} (h : D.egirth ≠ ⊤) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (_ : D.IndexedCycle t), (t : ℕ∞) = D.egirth := by
  obtain ⟨v, c, hc, hlen⟩ := exists_isCycle_length_eq_egirth_of_ne_top h
  have hpos : 1 ≤ c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  obtain ⟨γ⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle hpos).mp ⟨v, c, hc, rfl⟩
  exact ⟨c.length, hpos, γ, hlen⟩

/-- In a finite digraph with `D.egirth ≠ ⊤`, the extended digirth is at most `Fintype.card V`. -/
theorem egirth_le_card_of_ne_top [Fintype V] {D : Digraph V} (h : D.egirth ≠ ⊤) :
    D.egirth ≤ Fintype.card V := by
  obtain ⟨t, -, γ, hlen⟩ := exists_indexedCycle_length_eq_egirth h
  rw [← hlen]
  exact_mod_cast γ.length_le_card

/-- If `D` contains a self-loop, then `D.egirth = 1`. -/
theorem egirth_eq_one_of_exists_adj_self {D : Digraph V} (h : ∃ v : V, D.Adj v v) :
    D.egirth = 1 := by
  obtain ⟨v, hv⟩ := h
  refine le_antisymm ?_ (one_le_egirth D)
  let γ : D.IndexedCycle 1 := ⟨fun _ ↦ v, fun i j _ ↦ Subsingleton.elim i j, fun _ ↦ hv⟩
  exact γ.egirth_le_length le_rfl

/-- Every loopless symmetric digraph containing at least one arc has extended digirth `2`. -/
theorem egirth_eq_two_of_isLoopless_of_isSymmetric {D : Digraph V} (hloop : D.IsLoopless)
    (hsym : D.IsSymmetric) (hedge : ∃ u v : V, D.Adj u v) : D.egirth = 2 := by
  obtain ⟨u, v, huv⟩ := hedge
  have hvu : D.Adj v u := hsym huv
  have hne : u ≠ v := hloop.ne_of_adj huv
  refine le_antisymm ?_ hloop.two_le_egirth
  let γ : D.IndexedCycle 2 :=
    ⟨fun i ↦ if i.val = 0 then u else v,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ by fin_cases i <;> simpa using ‹_›⟩
  exact γ.egirth_le_length (by decide)

end CycleAndGirthHelpers

section CycleGeomMean
variable {V : Type*}

/-- The geometric mean `(∏ i : Fin t, w (γ.vertex i)) ^ (1 / t)` of a real vertex weight `w`
along an indexed directed cycle `γ : D.IndexedCycle t`. -/
noncomputable def cycleGeomMean {D : Digraph V} {t : ℕ} (γ : D.IndexedCycle t)
    (w : V → ℝ) : ℝ :=
  (∏ i : Fin t, w (γ.vertex i)) ^ ((1 : ℝ) / (t : ℝ))

/-- Definitional unfolding of `Digraph.cycleGeomMean`. -/
lemma cycleGeomMean_def {D : Digraph V} {t : ℕ} (γ : D.IndexedCycle t) (w : V → ℝ) :
    cycleGeomMean γ w = (∏ i : Fin t, w (γ.vertex i)) ^ ((1 : ℝ) / (t : ℝ)) := rfl

/-- Evaluation formula for `Digraph.cycleGeomMean`. -/
@[simp, grind =] theorem cycleGeomMean_apply {D : Digraph V} {t : ℕ} (γ : D.IndexedCycle t)
    (w : V → ℝ) :
    cycleGeomMean γ w = (∏ i : Fin t, w (γ.vertex i)) ^ ((1 : ℝ) / (t : ℝ)) := rfl

/-- On a positive-length cycle, the geometric mean of a nonnegative constant weight `c` equals `c`.
-/
theorem cycleGeomMean_const {D : Digraph V} {t : ℕ} (ht : 1 ≤ t) (γ : D.IndexedCycle t)
    {c : ℝ} (hc : 0 ≤ c) : cycleGeomMean γ (fun _ ↦ c) = c := by
  rw [cycleGeomMean_apply, Finset.prod_const, Finset.card_fin]
  have ht0 : t ≠ 0 := by omega
  have htr : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht0
  rw [← Real.rpow_natCast c t, ← Real.rpow_mul hc]
  simp [htr]

/-- The geometric mean of nonnegative vertex weights along any indexed cycle is nonnegative. -/
theorem cycleGeomMean_nonneg {D : Digraph V} {t : ℕ} (γ : D.IndexedCycle t) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) : 0 ≤ cycleGeomMean γ w := by
  rw [cycleGeomMean_apply]
  exact Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hw (γ.vertex i)) _

/-- The geometric mean of strictly positive vertex weights along any indexed cycle is strictly
positive. -/
theorem cycleGeomMean_pos {D : Digraph V} {t : ℕ} (γ : D.IndexedCycle t) {w : V → ℝ}
    (hw : ∀ v : V, 0 < w v) : 0 < cycleGeomMean γ w := by
  rw [cycleGeomMean_apply]
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hw (γ.vertex i)) _

/-- The set of all geometric means of `w` over positive-length indexed directed cycles in `D`. -/
def cycleGeomMeanSet (D : Digraph V) (w : V → ℝ) : Set ℝ :=
  { r : ℝ | ∃ (t : ℕ) (_ : 1 ≤ t) (γ : D.IndexedCycle t), r = cycleGeomMean γ w }

/-- Definitional unfolding of `Digraph.cycleGeomMeanSet`. -/
lemma cycleGeomMeanSet_def (D : Digraph V) (w : V → ℝ) :
    D.cycleGeomMeanSet w =
      { r : ℝ | ∃ (t : ℕ) (_ : 1 ≤ t) (γ : D.IndexedCycle t), r = cycleGeomMean γ w } := rfl

/-- Membership characterization for `Digraph.cycleGeomMeanSet`. -/
@[simp, grind =] theorem mem_cycleGeomMeanSet_iff {D : Digraph V} {w : V → ℝ} {r : ℝ} :
    r ∈ D.cycleGeomMeanSet w ↔
      ∃ (t : ℕ) (_ : 1 ≤ t) (γ : D.IndexedCycle t), r = cycleGeomMean γ w := .rfl

/-- On a finite vertex type, `D.cycleGeomMeanSet w` is finite. -/
theorem finite_cycleGeomMeanSet [Finite V] (D : Digraph V) (w : V → ℝ) :
    (D.cycleGeomMeanSet w).Finite := by
  let _ : Fintype V := Fintype.ofFinite V
  have heq : D.cycleGeomMeanSet w =
      ⋃ t ∈ Set.Icc 1 (Fintype.card V),
        Set.range (fun γ : D.IndexedCycle t ↦ cycleGeomMean γ w) := by
    ext r
    simp only [mem_cycleGeomMeanSet_iff, Set.mem_iUnion, Set.mem_Icc, Set.mem_range, exists_prop]
    constructor
    · rintro ⟨t, ht, γ, rfl⟩
      exact ⟨t, ⟨ht, γ.length_le_card⟩, γ, rfl⟩
    · rintro ⟨t, ⟨ht, _⟩, γ, rfl⟩
      exact ⟨t, ht, γ, rfl⟩
  rw [heq]
  refine (Set.finite_Icc 1 (Fintype.card V)).biUnion fun t _ ↦ ?_
  have : Finite (D.IndexedCycle t) :=
    Finite.of_injective (fun γ : D.IndexedCycle t ↦ γ.vertex) (fun _ _ h ↦ IndexedCycle.ext h)
  exact Set.finite_range _

/-- On a finite vertex type, `D.cycleGeomMeanSet w` is bounded below. -/
theorem bddBelow_cycleGeomMeanSet [Finite V] (D : Digraph V) (w : V → ℝ) :
    BddBelow (D.cycleGeomMeanSet w) :=
  (finite_cycleGeomMeanSet D w).bddBelow

/-- On a finite vertex type, `D.cycleGeomMeanSet w` is bounded above. -/
theorem bddAbove_cycleGeomMeanSet [Finite V] (D : Digraph V) (w : V → ℝ) :
    BddAbove (D.cycleGeomMeanSet w) :=
  (finite_cycleGeomMeanSet D w).bddAbove

/-- Whenever `D.egirth ≠ ⊤`, `D.cycleGeomMeanSet w` is nonempty. -/
theorem nonempty_cycleGeomMeanSet_of_egirth_ne_top {D : Digraph V} (w : V → ℝ)
    (h : D.egirth ≠ ⊤) : (D.cycleGeomMeanSet w).Nonempty := by
  obtain ⟨t, ht, γ, -⟩ := exists_indexedCycle_length_eq_egirth h
  exact ⟨cycleGeomMean γ w, t, ht, γ, rfl⟩

/-- On a finite vertex type, the infimum of `D.cycleGeomMeanSet w` is at most the geometric mean
of any positive-length cycle. -/
theorem sInf_le_cycleGeomMean [Finite V] {D : Digraph V} {w : V → ℝ} {t : ℕ}
    (ht : 1 ≤ t) (γ : D.IndexedCycle t) :
    sInf (D.cycleGeomMeanSet w) ≤ cycleGeomMean γ w :=
  csInf_le (bddBelow_cycleGeomMeanSet D w) ⟨t, ht, γ, rfl⟩

/-- On a finite vertex type, the geometric mean of any positive-length cycle is at most the
supremum of `D.cycleGeomMeanSet w`. -/
theorem cycleGeomMean_le_sSup [Finite V] {D : Digraph V} {w : V → ℝ} {t : ℕ}
    (ht : 1 ≤ t) (γ : D.IndexedCycle t) :
    cycleGeomMean γ w ≤ sSup (D.cycleGeomMeanSet w) :=
  le_csSup (bddAbove_cycleGeomMeanSet D w) ⟨t, ht, γ, rfl⟩

end CycleGeomMean

section SortedGirthTruncation

private lemma val_le_of_strictMono {t n : ℕ} {f : Fin t → Fin n} (hf : StrictMono f)
    (i : Fin t) : i.val ≤ (f i).val := by
  have h : ∀ k : ℕ, ∀ j : Fin t, j.val = k → k ≤ (f j).val := by
    intro k
    induction k with
    | zero => intro _ _; exact Nat.zero_le _
    | succ m ih =>
      intro j hj
      let prev : Fin t := ⟨m, by omega⟩
      have hlt : prev < j := Fin.mk_lt_mk.mpr (by omega)
      have hflt : (f prev).val < (f j).val := hf hlt
      have hm := ih prev rfl
      omega
  exact h i.val i rfl

private lemma val_le_sub_add_of_strictMono {t n : ℕ} {f : Fin t → Fin n} (hf : StrictMono f)
    (i : Fin t) : (f i).val ≤ n - t + i.val := by
  have htn : t ≤ n := by
    let last : Fin t := ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.zero_lt_one⟩
    have hlast := val_le_of_strictMono hf last
    have hlt := (f last).isLt
    change t - 1 ≤ (f last).val at hlast
    omega
  have h : ∀ m : ℕ, ∀ j : Fin t, t - 1 - j.val = m → (f j).val ≤ n - t + j.val := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hjv : j.val = t - 1 := by have := j.isLt; omega
      have hfj : (f j).val < n := (f j).isLt
      omega
    | succ k ih =>
      intro j hj
      let next : Fin t := ⟨j.val + 1, by omega⟩
      have hlt : j < next := Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val)
      have hflt : (f j).val < (f next).val := hf hlt
      have hk := ih next (by change t - 1 - (j.val + 1) = k; omega)
      change (f next).val ≤ n - t + (j.val + 1) at hk
      omega
  exact h (t - 1 - i.val) i rfl

private lemma pow_le_pow_via_mid {A B c : ℝ} {a b : ℕ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hAc : A ≤ c ^ a) (hcB : c ^ b ≤ B) : A ^ b ≤ B ^ a :=
  calc
    A ^ b ≤ (c ^ a) ^ b := pow_le_pow_left₀ hA hAc b
    _ = (c ^ b) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ B ^ a := pow_le_pow_left₀ (pow_nonneg hc b) hcB a

private lemma rpow_inv_le_rpow_inv_of_pow_le_pow {X Y : ℝ} {g t : ℕ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hg : 1 ≤ g) (ht : 1 ≤ t) (h : X ^ t ≤ Y ^ g) :
    X ^ ((1 : ℝ) / (g : ℝ)) ≤ Y ^ ((1 : ℝ) / (t : ℝ)) := by
  have hgpos : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hexp : 0 ≤ (1 : ℝ) / ((g : ℝ) * (t : ℝ)) := by positivity
  have hrpow := Real.rpow_le_rpow (pow_nonneg hX t) h hexp
  rw [← Real.rpow_natCast X t, ← Real.rpow_mul hX,
    ← Real.rpow_natCast Y g, ← Real.rpow_mul hY] at hrpow
  have h1 : (t : ℝ) * (1 / ((g : ℝ) * (t : ℝ))) = 1 / (g : ℝ) := by field_simp
  have h2 : (g : ℝ) * (1 / ((g : ℝ) * (t : ℝ))) = 1 / (t : ℝ) := by field_simp
  rwa [h1, h2] at hrpow

private lemma prod_prefix_pow_le_prod_pow {t g : ℕ} (hg : 1 ≤ g) (hgt : g ≤ t)
    {u : Fin t → ℝ} (hu : Monotone u) (hnn : ∀ i : Fin t, 0 ≤ u i) :
    (∏ i : Fin g, u ⟨i.val, by omega⟩) ^ t ≤ (∏ i : Fin t, u i) ^ g := by
  have hcast : g + (t - g) = t := Nat.add_sub_cancel' hgt
  let u' : Fin (g + (t - g)) → ℝ := u ∘ Fin.cast hcast
  have hprod_t : ∏ i : Fin t, u i =
      (∏ i : Fin g, u ⟨i.val, by omega⟩) * ∏ j : Fin (t - g), u ⟨g + j.val, by omega⟩ := by
    have h1 : ∏ i : Fin t, u i = ∏ k : Fin (g + (t - g)), u' k := by
      refine Finset.prod_bij (fun i _ ↦ Fin.cast hcast.symm i) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.cast_injective hcast.symm h)
        (fun k _ ↦ ⟨Fin.cast hcast k, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ by simp [u'])
    rw [h1, Fin.prod_univ_add]
    rfl
  let mid : Fin t := ⟨g - 1, by omega⟩
  let A : ℝ := ∏ i : Fin g, u ⟨i.val, by omega⟩
  let B : ℝ := ∏ j : Fin (t - g), u ⟨g + j.val, by omega⟩
  have hA : 0 ≤ A := Finset.prod_nonneg fun i _ ↦ hnn _
  have hmid : 0 ≤ u mid := hnn mid
  have hAc : A ≤ (u mid) ^ g := by
    calc
      A ≤ ∏ _i : Fin g, u mid := Finset.prod_le_prod₀ (fun i _ ↦ hnn _)
        fun i _ ↦ hu (Fin.mk_le_mk.mpr (by omega))
      _ = (u mid) ^ g := by rw [Finset.prod_const, Finset.card_fin]
  have hcB : (u mid) ^ (t - g) ≤ B := by
    calc
      (u mid) ^ (t - g) = ∏ _j : Fin (t - g), u mid := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ B := Finset.prod_le_prod₀ (fun _ _ ↦ hmid)
        fun j _ ↦ hu (Fin.mk_le_mk.mpr (by omega))
  have hpow := pow_le_pow_via_mid hA hmid hAc hcB
  have hpow_lhs : A ^ t = A ^ g * A ^ (t - g) := by rw [← pow_add, hcast]
  change A ^ t ≤ (∏ i : Fin t, u i) ^ g
  rw [hpow_lhs, hprod_t, mul_pow]
  exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hA g)

private lemma prod_pow_le_prod_suffix_pow {t g : ℕ} (hg : 1 ≤ g) (hgt : g ≤ t)
    {u : Fin t → ℝ} (hu : Monotone u) (hnn : ∀ i : Fin t, 0 ≤ u i) :
    (∏ i : Fin t, u i) ^ g ≤ (∏ i : Fin g, u ⟨t - g + i.val, by omega⟩) ^ t := by
  have hcast : (t - g) + g = t := Nat.sub_add_cancel hgt
  let u' : Fin ((t - g) + g) → ℝ := u ∘ Fin.cast hcast
  have hprod_t : ∏ i : Fin t, u i =
      (∏ i : Fin (t - g), u ⟨i.val, by omega⟩) *
        ∏ j : Fin g, u ⟨t - g + j.val, by omega⟩ := by
    have h1 : ∏ i : Fin t, u i = ∏ k : Fin ((t - g) + g), u' k := by
      refine Finset.prod_bij (fun i _ ↦ Fin.cast hcast.symm i) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.cast_injective hcast.symm h)
        (fun k _ ↦ ⟨Fin.cast hcast k, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ by simp [u'])
    rw [h1, Fin.prod_univ_add]
    rfl
  let mid : Fin t := ⟨t - g, by omega⟩
  let A : ℝ := ∏ i : Fin (t - g), u ⟨i.val, by omega⟩
  let B : ℝ := ∏ j : Fin g, u ⟨t - g + j.val, by omega⟩
  have hA : 0 ≤ A := Finset.prod_nonneg fun i _ ↦ hnn _
  have hB : 0 ≤ B := Finset.prod_nonneg fun j _ ↦ hnn _
  have hmid : 0 ≤ u mid := hnn mid
  have hAc : A ≤ (u mid) ^ (t - g) := by
    calc
      A ≤ ∏ _i : Fin (t - g), u mid := Finset.prod_le_prod₀ (fun i _ ↦ hnn _)
        fun i _ ↦ hu (Fin.mk_le_mk.mpr (by omega))
      _ = (u mid) ^ (t - g) := by rw [Finset.prod_const, Finset.card_fin]
  have hcB : (u mid) ^ g ≤ B := by
    calc
      (u mid) ^ g = ∏ _j : Fin g, u mid := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ B := Finset.prod_le_prod₀ (fun _ _ ↦ hmid)
        fun j _ ↦ hu (Fin.mk_le_mk.mpr (by omega))
  have hpow := pow_le_pow_via_mid hA hmid hAc hcB
  have hpow_rhs : B ^ t = B ^ (t - g) * B ^ g := by rw [← pow_add, hcast]
  change (∏ i : Fin t, u i) ^ g ≤ B ^ t
  rw [hpow_rhs, hprod_t, mul_pow]
  exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hB g)

private lemma prod_indexedCycle_eq_orderEmb {n t : ℕ} {D : Digraph (Fin n)} (w : Fin n → ℝ)
    (γ : D.IndexedCycle t) (s : Finset (Fin n)) (hs_eq : s = Finset.univ.image γ.vertex)
    (hs_card : s.card = t) :
    ∏ i : Fin t, w (γ.vertex i) = ∏ i : Fin t, w (s.orderEmbOfFin hs_card i) := by
  let e : Fin t ↪o Fin n := s.orderEmbOfFin hs_card
  have h1 : ∏ i : Fin t, w (γ.vertex i) = ∏ x ∈ s, w x := by
    rw [hs_eq, Finset.prod_image (fun x _ y _ h ↦ γ.injective h)]
  have h2 : ∏ i : Fin t, w (e i) = ∏ x ∈ s, w x := by
    rw [← Finset.image_orderEmbOfFin_univ s hs_card,
      Finset.prod_image (fun x _ y _ h ↦ e.injective h)]
  exact h1.trans h2.symm

/-- For monotone nonnegative vertex weights `w : Fin n → ℝ`, the product of `w` along any
`IndexedCycle` of length `t` is at least the product of the `t` smallest weights
`w 0, ..., w (t - 1)`. -/
theorem prod_prefix_le_prod_of_monotone {n t : ℕ} {D : Digraph (Fin n)}
    {w : Fin n → ℝ} (hw : Monotone w) (hnn : ∀ i : Fin n, 0 ≤ w i) (_ : 1 ≤ t)
    (γ : D.IndexedCycle t) :
    ∏ i : Fin t, w ⟨i.val, (Fin.isLt i).trans_le
        (γ.length_le_card.trans_eq (Fintype.card_fin n))⟩ ≤
      ∏ i : Fin t, w (γ.vertex i) := by
  let s : Finset (Fin n) := Finset.univ.image γ.vertex
  have hs : s.card = t := by
    rw [Finset.card_image_of_injective _ γ.injective, Finset.card_fin]
  rw [prod_indexedCycle_eq_orderEmb w γ s rfl hs]
  exact Finset.prod_le_prod₀ (fun i _ ↦ hnn _) fun i _ ↦
    hw (Fin.mk_le_mk.mpr (val_le_of_strictMono (s.orderEmbOfFin hs).strictMono i))

/-- For monotone nonnegative vertex weights `w : Fin n → ℝ`, the product of `w` along any
`IndexedCycle` of length `t` is at most the product of the `t` largest weights
`w (n - t), ..., w (n - 1)`. -/
theorem prod_le_prod_suffix_of_monotone {n t : ℕ} {D : Digraph (Fin n)}
    {w : Fin n → ℝ} (hw : Monotone w) (hnn : ∀ i : Fin n, 0 ≤ w i) (_ : 1 ≤ t)
    (γ : D.IndexedCycle t) :
    ∏ i : Fin t, w (γ.vertex i) ≤
      ∏ i : Fin t, w ⟨n - t + i.val, by
        have htn := γ.length_le_card
        rw [Fintype.card_fin] at htn
        omega⟩ := by
  let s : Finset (Fin n) := Finset.univ.image γ.vertex
  have hs : s.card = t := by
    rw [Finset.card_image_of_injective _ γ.injective, Finset.card_fin]
  rw [prod_indexedCycle_eq_orderEmb w γ s rfl hs]
  exact Finset.prod_le_prod₀ (fun i _ ↦ hnn _) fun i _ ↦
    hw (Fin.mk_le_mk.mpr (val_le_sub_add_of_strictMono (s.orderEmbOfFin hs).strictMono i))

/-- **Prefix girth truncation lower bound**: for monotone nonnegative weights `w : Fin n → ℝ` and
`1 ≤ g ≤ t`, the geometric mean of the `g` smallest weights `w 0, ..., w (g - 1)` is at most
`cycleGeomMean γ w` for every `γ : D.IndexedCycle t`. -/
theorem prefix_le_cycleGeomMean_of_monotone {n g t : ℕ} {D : Digraph (Fin n)}
    (hg : 1 ≤ g) (hgt : g ≤ t) {w : Fin n → ℝ} (hw : Monotone w) (hnn : ∀ i : Fin n, 0 ≤ w i)
    (γ : D.IndexedCycle t) :
    (∏ i : Fin g, w ⟨i.val, by
        have htn := γ.length_le_card
        rw [Fintype.card_fin] at htn
        omega⟩) ^ ((1 : ℝ) / (g : ℝ)) ≤ cycleGeomMean γ w := by
  have ht : 1 ≤ t := hg.trans hgt
  have htn : t ≤ n := γ.length_le_card.trans_eq (Fintype.card_fin n)
  let u : Fin t → ℝ := fun i ↦ w ⟨i.val, (Fin.isLt i).trans_le htn⟩
  have hu : Monotone u := fun i j hij ↦ hw (Fin.mk_le_mk.mpr hij)
  have hunn : ∀ i : Fin t, 0 ≤ u i := fun i ↦ hnn _
  have hpow := prod_prefix_pow_le_prod_pow hg hgt hu hunn
  have hprod_pref : ∏ i : Fin g, w ⟨i.val, by omega⟩ = ∏ i : Fin g, u ⟨i.val, by omega⟩ := rfl
  rw [hprod_pref]
  have hgm1 := rpow_inv_le_rpow_inv_of_pow_le_pow
    (Finset.prod_nonneg fun _ _ ↦ hunn _) (Finset.prod_nonneg fun _ _ ↦ hunn _) hg ht hpow
  have hgm2 : (∏ i : Fin t, u i) ^ ((1 : ℝ) / (t : ℝ)) ≤ cycleGeomMean γ w := by
    rw [cycleGeomMean_apply]
    refine Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ hunn _) ?_ (by positivity)
    exact prod_prefix_le_prod_of_monotone hw hnn ht γ
  exact hgm1.trans hgm2

/-- **Suffix girth truncation upper bound**: for monotone nonnegative weights `w : Fin n → ℝ` and
`1 ≤ g ≤ t`, `cycleGeomMean γ w` is at most the geometric mean of the `g` largest weights
`w (n - g), ..., w (n - 1)` for every `γ : D.IndexedCycle t`. -/
theorem cycleGeomMean_le_suffix_of_monotone {n g t : ℕ} {D : Digraph (Fin n)}
    (hg : 1 ≤ g) (hgt : g ≤ t) {w : Fin n → ℝ} (hw : Monotone w) (hnn : ∀ i : Fin n, 0 ≤ w i)
    (γ : D.IndexedCycle t) :
    cycleGeomMean γ w ≤
      (∏ i : Fin g, w ⟨n - g + i.val, by
        have htn := γ.length_le_card
        rw [Fintype.card_fin] at htn
        omega⟩) ^ ((1 : ℝ) / (g : ℝ)) := by
  have ht : 1 ≤ t := hg.trans hgt
  have htn : t ≤ n := γ.length_le_card.trans_eq (Fintype.card_fin n)
  let u : Fin t → ℝ := fun i ↦ w ⟨n - t + i.val, by omega⟩
  have hu : Monotone u := fun i j hij ↦ hw (Fin.mk_le_mk.mpr (Nat.add_le_add_left hij _))
  have hunn : ∀ i : Fin t, 0 ≤ u i := fun i ↦ hnn _
  have hpow := prod_pow_le_prod_suffix_pow hg hgt hu hunn
  have hprod_suff : ∏ i : Fin g, w ⟨n - g + i.val, by omega⟩ =
      ∏ i : Fin g, u ⟨t - g + i.val, by omega⟩ := by
    refine Finset.prod_congr rfl fun i _ ↦ congrArg w (Fin.ext (by dsimp [u]; omega))
  rw [hprod_suff]
  have hgm1 : cycleGeomMean γ w ≤ (∏ i : Fin t, u i) ^ ((1 : ℝ) / (t : ℝ)) := by
    rw [cycleGeomMean_apply]
    refine Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ hnn _) ?_ (by positivity)
    exact prod_le_prod_suffix_of_monotone hw hnn ht γ
  have hgm2 := rpow_inv_le_rpow_inv_of_pow_le_pow
    (Finset.prod_nonneg fun _ _ ↦ hunn _) (Finset.prod_nonneg fun _ _ ↦ hunn _) ht hg hpow
  exact hgm1.trans hgm2

/-- Girth-indexed prefix lower bound on `sInf (D.cycleGeomMeanSet w)` for a digraph `D` on
`Fin n` with finite extended digirth at least `g ≥ 1`. -/
theorem prefix_le_sInf_cycleGeomMeanSet_of_monotone {n g : ℕ} {D : Digraph (Fin n)}
    (hg : 1 ≤ g) (hge : (g : ℕ∞) ≤ D.egirth) (hfin : D.egirth ≠ ⊤)
    {w : Fin n → ℝ} (hw : Monotone w) (hnn : ∀ i : Fin n, 0 ≤ w i) :
    (∏ i : Fin g, w ⟨i.val, by
        have hle := hge.trans (egirth_le_card_of_ne_top hfin)
        rw [Fintype.card_fin] at hle
        exact lt_of_lt_of_le i.isLt (Nat.cast_le.mp hle)⟩) ^ ((1 : ℝ) / (g : ℝ)) ≤
      sInf (D.cycleGeomMeanSet w) := by
  refine le_csInf (nonempty_cycleGeomMeanSet_of_egirth_ne_top w hfin) ?_
  rintro r ⟨t, ht, γ, rfl⟩
  have hgt : g ≤ t := Nat.cast_le.mp (hge.trans (γ.egirth_le_length ht))
  exact prefix_le_cycleGeomMean_of_monotone hg hgt hw hnn γ

/-- Girth-indexed suffix upper bound on `sSup (D.cycleGeomMeanSet w)` for a digraph `D` on
`Fin n` with finite extended digirth at least `g ≥ 1`. -/
theorem sSup_cycleGeomMeanSet_le_suffix_of_monotone {n g : ℕ} {D : Digraph (Fin n)}
    (hg : 1 ≤ g) (hge : (g : ℕ∞) ≤ D.egirth) (hfin : D.egirth ≠ ⊤)
    {w : Fin n → ℝ} (hw : Monotone w) (hnn : ∀ i : Fin n, 0 ≤ w i) :
    sSup (D.cycleGeomMeanSet w) ≤
      (∏ i : Fin g, w ⟨n - g + i.val, by
        have hle := hge.trans (egirth_le_card_of_ne_top hfin)
        rw [Fintype.card_fin] at hle
        have hgn : g ≤ n := Nat.cast_le.mp hle
        omega⟩) ^ ((1 : ℝ) / (g : ℝ)) := by
  refine csSup_le (nonempty_cycleGeomMeanSet_of_egirth_ne_top w hfin) ?_
  rintro r ⟨t, ht, γ, rfl⟩
  have hgt : g ≤ t := Nat.cast_le.mp (hge.trans (γ.egirth_le_length ht))
  exact cycleGeomMean_le_suffix_of_monotone hg hgt hw hnn γ

end SortedGirthTruncation

section Witnesses

private lemma rpow_one_div_lt_rpow_one_div {a b : ℝ} {p q : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) (hq : 1 ≤ q) (hlt : a ^ q < b ^ p) :
    a ^ ((1 : ℝ) / (p : ℝ)) < b ^ ((1 : ℝ) / (q : ℝ)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hexp : 0 < (1 : ℝ) / ((p : ℝ) * (q : ℝ)) := by positivity
  have hr := Real.rpow_lt_rpow (pow_nonneg ha q) hlt hexp
  rw [← Real.rpow_natCast a q, ← Real.rpow_mul ha,
    ← Real.rpow_natCast b p, ← Real.rpow_mul hb] at hr
  have h1 : (q : ℝ) * (1 / ((p : ℝ) * (q : ℝ))) = 1 / (p : ℝ) := by field_simp
  have h2 : (p : ℝ) * (1 / ((p : ℝ) * (q : ℝ))) = 1 / (q : ℝ) := by field_simp
  rwa [h1, h2] at hr

/-- **Positive non-vacuity and tightness witness on `Fin 3`**:
the complete loopless digraph `K₃` on `Fin 3` is strongly connected, loopless, and symmetric with
`K₃.egirth = 2`; under the monotone positive weight `w i = i + 1`:
1. the 2-cycle `0 → 1 → 0` attains `sInf (K₃.cycleGeomMeanSet w) = (1 * 2) ^ (1 / 2)` (sharpness
   of the prefix girth bound);
2. the 2-cycle `1 → 2 → 1` attains `sSup (K₃.cycleGeomMeanSet w) = (2 * 3) ^ (1 / 2)` (sharpness
   of the suffix girth bound);
3. the 3-cycle `0 → 1 → 2 → 0` has geometric mean `(1 * 2 * 3) ^ (1 / 3)` strictly between the
   girth-2 prefix and suffix bounds;
4. `K₃` admits distinct `IndexedCycle`s witnessing the max and min out-neighbor conditions of
   Brualdi's lemma for `w`. -/
theorem exists_fin_three_cycleExtremal_witnesses :
    ∃ (K₃ : Digraph (Fin 3)) (w : Fin 3 → ℝ) (γ₀₁ : K₃.IndexedCycle 2)
      (γ₁₂ : K₃.IndexedCycle 2) (γ₀₁₂ : K₃.IndexedCycle 3),
      K₃.IsStronglyConnected ∧ K₃.IsLoopless ∧ K₃.IsSymmetric ∧ K₃.egirth = 2 ∧
      Monotone w ∧ (∀ i, 0 < w i) ∧
      cycleGeomMean γ₀₁ w = (1 * 2 : ℝ) ^ ((1 : ℝ) / 2) ∧
      sInf (K₃.cycleGeomMeanSet w) = cycleGeomMean γ₀₁ w ∧
      cycleGeomMean γ₁₂ w = (2 * 3 : ℝ) ^ ((1 : ℝ) / 2) ∧
      sSup (K₃.cycleGeomMeanSet w) = cycleGeomMean γ₁₂ w ∧
      cycleGeomMean γ₀₁ w < cycleGeomMean γ₀₁₂ w ∧
      cycleGeomMean γ₀₁₂ w < cycleGeomMean γ₁₂ w ∧
      (∀ i : Fin 2, IsMaxOn w (K₃.outNeighborSet (γ₁₂.vertex i))
        (γ₁₂.vertex ⟨(i.val + 1) % 2, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
      (∀ i : Fin 2, IsMinOn w (K₃.outNeighborSet (γ₀₁.vertex i))
        (γ₀₁.vertex ⟨(i.val + 1) % 2, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) := by
  let K₃ : Digraph (Fin 3) := (⊤ : Digraph (Fin 3)).loopless
  let w : Fin 3 → ℝ := fun i ↦ (i.val : ℝ) + 1
  have hloop : K₃.IsLoopless := isLoopless_loopless ⊤
  have hsym : K₃.IsSymmetric := isSymmetric_top.loopless
  have hadj : ∃ u v : Fin 3, K₃.Adj u v := ⟨0, 1, (loopless_adj ⊤ 0 1).mpr ⟨trivial, by decide⟩⟩
  have heg : K₃.egirth = 2 := egirth_eq_two_of_isLoopless_of_isSymmetric hloop hsym hadj
  have hsc : K₃.IsStronglyConnected := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact .refl
    · exact .single ((loopless_adj ⊤ u v).mpr ⟨trivial, huv⟩)
  have hw_mono : Monotone w := fun i j hij ↦ by
    dsimp [w]
    linarith [show (i.val : ℝ) ≤ j.val from Nat.cast_le.mpr hij]
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun i ↦ by dsimp [w]; positivity
  have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ (hw_pos i).le
  let γ₀₁ : K₃.IndexedCycle 2 :=
    ⟨fun i ↦ if i.val = 0 then 0 else 1,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ by fin_cases i <;> exact (loopless_adj ⊤ _ _).mpr ⟨trivial, by decide⟩⟩
  let γ₁₂ : K₃.IndexedCycle 2 :=
    ⟨fun i ↦ if i.val = 0 then 1 else 2,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ by fin_cases i <;> exact (loopless_adj ⊤ _ _).mpr ⟨trivial, by decide⟩⟩
  let γ₀₁₂ : K₃.IndexedCycle 3 :=
    ⟨id, injective_id, fun i ↦ (loopless_adj ⊤ _ _).mpr ⟨trivial, by fin_cases i <;> decide⟩⟩
  have h01 : cycleGeomMean γ₀₁ w = (1 * 2 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [cycleGeomMean_apply, Fin.prod_univ_two]
    norm_num [γ₀₁, w]
  have h12 : cycleGeomMean γ₁₂ w = (2 * 3 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [cycleGeomMean_apply, Fin.prod_univ_two]
    norm_num [γ₁₂, w]
  have h012 : cycleGeomMean γ₀₁₂ w = (1 * 2 * 3 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [cycleGeomMean_apply, Fin.prod_univ_three]
    norm_num [γ₀₁₂, w]
  have hsInf : sInf (K₃.cycleGeomMeanSet w) = cycleGeomMean γ₀₁ w := by
    refine le_antisymm (sInf_le_cycleGeomMean (by decide) γ₀₁) ?_
    have hlb := prefix_le_sInf_cycleGeomMeanSet_of_monotone (D := K₃) (g := 2)
      (by decide) (by rw [heg]; rfl) (by rw [heg]; simp) hw_mono hw_nn
    have hpref : (∏ i : Fin 2, w ⟨i.val, by omega⟩) ^ ((1 : ℝ) / (2 : ℝ)) =
        cycleGeomMean γ₀₁ w := by
      rw [h01, Fin.prod_univ_two]
      norm_num [w]
    simpa only [Nat.cast_ofNat, hpref] using hlb
  have hsSup : sSup (K₃.cycleGeomMeanSet w) = cycleGeomMean γ₁₂ w := by
    refine le_antisymm ?_ (cycleGeomMean_le_sSup (by decide) γ₁₂)
    have hub := sSup_cycleGeomMeanSet_le_suffix_of_monotone (D := K₃) (g := 2)
      (by decide) (by rw [heg]; rfl) (by rw [heg]; simp) hw_mono hw_nn
    have hsuff : (∏ i : Fin 2, w ⟨3 - 2 + i.val, by omega⟩) ^ ((1 : ℝ) / (2 : ℝ)) =
        cycleGeomMean γ₁₂ w := by
      rw [h12, Fin.prod_univ_two]
      norm_num [w]
    simpa only [Nat.cast_ofNat, hsuff] using hub
  have hlt₁ : cycleGeomMean γ₀₁ w < cycleGeomMean γ₀₁₂ w := by
    rw [h01, h012]
    simpa using rpow_one_div_lt_rpow_one_div (a := 1 * 2) (b := 1 * 2 * 3) (p := 2) (q := 3)
      (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  have hlt₂ : cycleGeomMean γ₀₁₂ w < cycleGeomMean γ₁₂ w := by
    rw [h012, h12]
    simpa using rpow_one_div_lt_rpow_one_div (a := 1 * 2 * 3) (b := 2 * 3) (p := 3) (q := 2)
      (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  have hmax : ∀ i : Fin 2, IsMaxOn w (K₃.outNeighborSet (γ₁₂.vertex i))
      (γ₁₂.vertex ⟨(i.val + 1) % 2, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
    intro i x hx
    rw [mem_outNeighborSet_iff, loopless_adj] at hx
    fin_cases i <;> fin_cases x <;> simp_all [γ₁₂, w]
  have hmin : ∀ i : Fin 2, IsMinOn w (K₃.outNeighborSet (γ₀₁.vertex i))
      (γ₀₁.vertex ⟨(i.val + 1) % 2, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
    intro i x hx
    rw [mem_outNeighborSet_iff, loopless_adj] at hx
    fin_cases i <;> fin_cases x <;> simp_all [γ₀₁, w]
  exact ⟨K₃, w, γ₀₁, γ₁₂, γ₀₁₂, hsc, hloop, hsym, heg, hw_mono, hw_pos,
    h01, hsInf, h12, hsSup, hlt₁, hlt₂, hmax, hmin⟩

/-- **Negative sharpness witnesses on `Fin 3`**:
1. the transitive tournament `T₃` lacks a universal out-neighbor at `2`, is acyclic
   (`T₃.egirth = ⊤`), has empty `cycleGeomMeanSet`, and admits no `IndexedCycle` of positive length;
2. `⊤` fails `IsLoopless` and has `egirth = 1 ≠ 2`, while the directed 3-cycle `C₃` is loopless
   and strongly connected yet fails `IsSymmetric` and has `egirth = 3 ≠ 2`;
3. on `K₃`, the monotone sign-changing weight `wNeg = (-2, -1, 0)` violates both
   `prefix_le_cycleGeomMean_of_monotone` (on `1 → 2 → 1`) and
   `cycleGeomMean_le_suffix_of_monotone` (on `0 → 1 → 0`), proving nonnegativity is essential;
4. on `C₃`, the nonnegative non-monotone weights `(3, 3, 1)` and `(3, 1, 1)` violate the prefix
   and suffix girth bounds respectively, proving monotonicity is essential. -/
theorem exists_fin_three_cycleExtremal_sharpness :
    (∃ (T₃ : Digraph (Fin 3)) (w : Fin 3 → ℝ),
      ¬ (∀ v : Fin 3, (T₃.outNeighborSet v).Nonempty) ∧
      T₃.egirth = ⊤ ∧ T₃.cycleGeomMeanSet w = ∅ ∧
      ¬ ∃ (t : ℕ) (_ : 1 ≤ t), Nonempty (T₃.IndexedCycle t)) ∧
    (∃ L : Digraph (Fin 3), L.IsSymmetric ∧ (∃ u v, L.Adj u v) ∧ ¬ L.IsLoopless ∧
      L.egirth = 1) ∧
    (∃ C₃ : Digraph (Fin 3), C₃.IsLoopless ∧ C₃.IsStronglyConnected ∧ ¬ C₃.IsSymmetric ∧
      C₃.egirth = 3) ∧
    (∃ (K₃ : Digraph (Fin 3)) (wNeg : Fin 3 → ℝ) (γ₁₂ γ₀₁ : K₃.IndexedCycle 2),
      Monotone wNeg ∧
      cycleGeomMean γ₁₂ wNeg <
        (∏ i : Fin 2, wNeg ⟨i.val, by omega⟩) ^ ((1 : ℝ) / 2) ∧
      (∏ i : Fin 2, wNeg ⟨3 - 2 + i.val, by omega⟩) ^ ((1 : ℝ) / 2) <
        cycleGeomMean γ₀₁ wNeg) ∧
    (∃ (C₃ : Digraph (Fin 3)) (w₁ w₂ : Fin 3 → ℝ) (γ : C₃.IndexedCycle 3),
      (∀ i, 0 ≤ w₁ i) ∧ (∀ i, 0 ≤ w₂ i) ∧
      cycleGeomMean γ w₁ < (∏ i : Fin 2, w₁ ⟨i.val, by omega⟩) ^ ((1 : ℝ) / 2) ∧
      (∏ i : Fin 2, w₂ ⟨3 - 2 + i.val, by omega⟩) ^ ((1 : ℝ) / 2) <
        cycleGeomMean γ w₂) := by
  let T₃ : Digraph (Fin 3) := ⟨fun u v ↦ u < v⟩
  have hT_out : ¬ (∀ v : Fin 3, (T₃.outNeighborSet v).Nonempty) := by
    intro h
    obtain ⟨w, hw⟩ := h 2
    rw [mem_outNeighborSet_iff] at hw
    change (2 : Fin 3) < w at hw
    omega
  have hT_acyc : T₃.IsAcyclic := by
    intro v hv
    have hlt : ∀ {a b : Fin 3}, TransGen T₃.Adj a b → a < b := by
      intro a b hab
      induction hab with
      | single h => exact h
      | tail _ h ih => exact lt_trans ih h
    exact lt_irrefl v (hlt hv)
  have hT_eg : T₃.egirth = ⊤ := egirth_eq_top_iff_isAcyclic.mpr hT_acyc
  have hT_nocyc : ¬ ∃ (t : ℕ) (_ : 1 ≤ t), Nonempty (T₃.IndexedCycle t) := by
    rintro ⟨t, ht, ⟨γ⟩⟩
    exact γ.not_isAcyclic ht hT_acyc
  have hT_empty : T₃.cycleGeomMeanSet (fun _ ↦ 1) = ∅ := by
    ext r
    simp only [mem_cycleGeomMeanSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨t, ht, γ, -⟩
    exact hT_nocyc ⟨t, ht, ⟨γ⟩⟩
  have hL : (⊤ : Digraph (Fin 3)).IsSymmetric ∧
      (∃ u v : Fin 3, (⊤ : Digraph (Fin 3)).Adj u v) ∧
      ¬ (⊤ : Digraph (Fin 3)).IsLoopless ∧ (⊤ : Digraph (Fin 3)).egirth = 1 :=
    ⟨isSymmetric_top, ⟨0, 1, trivial⟩, fun h ↦ h 0 trivial,
      egirth_eq_one_of_exists_adj_self ⟨0, trivial⟩⟩
  let C₃ : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  have hC_loop : C₃.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [C₃] at hv
  have hC_sym : ¬ C₃.IsSymmetric := fun h ↦ by
    have : C₃.Adj 1 0 := h (by decide : C₃.Adj 0 1)
    simp [C₃] at this
  let γ₃ : C₃.IndexedCycle 3 := ⟨id, injective_id, fun i ↦ by fin_cases i <;> decide⟩
  have hC_sc : C₃.IsStronglyConnected := fun u v ↦ by
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single rfl
    · exact ReflTransGen.tail (ReflTransGen.single (rfl : C₃.Adj 0 1)) (rfl : C₃.Adj 1 2)
    · exact ReflTransGen.tail (ReflTransGen.single (rfl : C₃.Adj 1 2)) (rfl : C₃.Adj 2 0)
    · exact .refl
    · exact .single rfl
    · exact .single rfl
    · exact ReflTransGen.tail (ReflTransGen.single (rfl : C₃.Adj 2 0)) (rfl : C₃.Adj 0 1)
    · exact .refl
  have hC_eg : C₃.egirth = 3 := by
    refine le_antisymm (γ₃.egirth_le_length (by decide)) ?_
    rw [le_egirth_iff]
    intro v c hc
    have h2 := hC_loop.two_le_length_of_isCycle hc
    have hne2 : c.length ≠ 2 := by
      intro hlen
      cases c with
      | nil => simp at hlen
      | @cons x _ p e =>
        cases p with
        | nil => simp at hlen
        | @cons y _ q e' =>
          have hq : TauCeti.ArrowWalk.length q = 0 := by
            change TauCeti.ArrowWalk.length q + 1 + 1 = 2 at hlen
            omega
          have hvy : v = y := @Quiver.Path.eq_of_length_zero (Fin 3) ⟨C₃.AdjHom⟩ v y q hq
          have h1 : x = v + 1 := hvy ▸ e'.down
          have h2' : v = x + 1 := e.down
          rw [h1] at h2'
          fin_cases v <;> exact absurd h2' (by decide)
    exact_mod_cast show 3 ≤ c.length by omega
  let K₃ : Digraph (Fin 3) := (⊤ : Digraph (Fin 3)).loopless
  let wNeg : Fin 3 → ℝ := ![(-2), (-1), 0]
  have hwNeg_mono : Monotone wNeg := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [wNeg]
  let γ₁₂ : K₃.IndexedCycle 2 :=
    ⟨fun i ↦ if i.val = 0 then 1 else 2,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ by fin_cases i <;> exact (loopless_adj ⊤ _ _).mpr ⟨trivial, by decide⟩⟩
  let γ₀₁ : K₃.IndexedCycle 2 :=
    ⟨fun i ↦ if i.val = 0 then 0 else 1,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ by fin_cases i <;> exact (loopless_adj ⊤ _ _).mpr ⟨trivial, by decide⟩⟩
  have hneg_pref : cycleGeomMean γ₁₂ wNeg <
      (∏ i : Fin 2, wNeg ⟨i.val, by omega⟩) ^ ((1 : ℝ) / 2) := by
    have h1 : cycleGeomMean γ₁₂ wNeg = 0 := by
      rw [cycleGeomMean_apply, Fin.prod_univ_two]
      norm_num [γ₁₂, wNeg]
    have h2 : (∏ i : Fin 2, wNeg ⟨i.val, by omega⟩) ^ ((1 : ℝ) / 2) =
        (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Fin.prod_univ_two]
      norm_num [wNeg]
    rw [h1, h2]
    positivity
  have hneg_suff : (∏ i : Fin 2, wNeg ⟨3 - 2 + i.val, by omega⟩) ^ ((1 : ℝ) / 2) <
      cycleGeomMean γ₀₁ wNeg := by
    have h1 : (∏ i : Fin 2, wNeg ⟨3 - 2 + i.val, by omega⟩) ^ ((1 : ℝ) / 2) = 0 := by
      rw [Fin.prod_univ_two]
      norm_num [wNeg]
    have h2 : cycleGeomMean γ₀₁ wNeg = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [cycleGeomMean_apply, Fin.prod_univ_two]
      norm_num [γ₀₁, wNeg]
    rw [h1, h2]
    positivity
  let w₁ : Fin 3 → ℝ := ![3, 3, 1]
  let w₂ : Fin 3 → ℝ := ![3, 1, 1]
  have hw₁_nn : ∀ i, 0 ≤ w₁ i := fun i ↦ by fin_cases i <;> norm_num [w₁]
  have hw₂_nn : ∀ i, 0 ≤ w₂ i := fun i ↦ by fin_cases i <;> norm_num [w₂]
  have hnonmono_pref :
      cycleGeomMean γ₃ w₁ < (∏ i : Fin 2, w₁ ⟨i.val, by omega⟩) ^ ((1 : ℝ) / 2) := by
    have h1 : cycleGeomMean γ₃ w₁ = (9 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [cycleGeomMean_apply, Fin.prod_univ_three]
      norm_num [γ₃, w₁]
    have h2 : (∏ i : Fin 2, w₁ ⟨i.val, by omega⟩) ^ ((1 : ℝ) / 2) =
        (9 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Fin.prod_univ_two]
      norm_num [w₁]
    rw [h1, h2]
    simpa using rpow_one_div_lt_rpow_one_div (a := 9) (b := 9) (p := 3) (q := 2)
      (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  have hnonmono_suff :
      (∏ i : Fin 2, w₂ ⟨3 - 2 + i.val, by omega⟩) ^ ((1 : ℝ) / 2) < cycleGeomMean γ₃ w₂ := by
    have h1 : (∏ i : Fin 2, w₂ ⟨3 - 2 + i.val, by omega⟩) ^ ((1 : ℝ) / 2) =
        (1 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Fin.prod_univ_two]
      norm_num [w₂]
    have h2 : cycleGeomMean γ₃ w₂ = (3 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [cycleGeomMean_apply, Fin.prod_univ_three]
      norm_num [γ₃, w₂]
    rw [h1, h2]
    simpa using rpow_one_div_lt_rpow_one_div (a := 1) (b := 3) (p := 2) (q := 3)
      (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  exact ⟨⟨T₃, fun _ ↦ 1, hT_out, hT_eg, hT_empty, hT_nocyc⟩,
    ⟨⊤, hL⟩, ⟨C₃, hC_loop, hC_sc, hC_sym, hC_eg⟩,
    ⟨K₃, wNeg, γ₁₂, γ₀₁, hwNeg_mono, hneg_pref, hneg_suff⟩,
    ⟨C₃, w₁, w₂, γ₃, hw₁_nn, hw₂_nn, hnonmono_pref, hnonmono_suff⟩⟩

end Witnesses

end Digraph
