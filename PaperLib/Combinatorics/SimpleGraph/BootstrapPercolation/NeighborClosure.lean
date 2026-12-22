module

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Defs
public import Mathlib.Data.Set.Card

import Mathlib.Order.Lattice.Nat

/-!
# Neighbor Bootstrap Percolation: Closure Properties and Minimum Percolating Sets

This module develops closure laws, graph-monotonicity, three-neighbor propagation,
cardinality characterization of the percolation number, and minimum percolating sets for
$r$-neighbor bootstrap percolation on arbitrary and finite simple graphs, building on the canonical
carrier and `Set`/`Finset` bridge in
`PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Defs`.

## Main definitions

- `PaperLib.SimpleGraph.IsMinPercolatingSet`: predicate asserting that `A` is an $r$-percolating
  set of cardinality `PaperLib.SimpleGraph.percolationNumber G r`.

## Main results

- `PaperLib.SimpleGraph.percolationClosure_idem`,
  `PaperLib.SimpleGraph.percolationClosure_subset_of_subset`: idempotence and substitution laws
  for bootstrap closure on arbitrary graphs.
- `PaperLib.SimpleGraph.mem_percolationClosure_of_three_neighbors`: three-neighbor propagation
  lemma for $3$-neighbor bootstrap percolation.
- `PaperLib.SimpleGraph.exists_isPercolatingSet_ncard_eq_percolationNumber`,
  `PaperLib.SimpleGraph.exists_isMinPercolatingSet`: attainment of the percolation number.
- `PaperLib.SimpleGraph.min_le_percolationNumber`: universal lower bound
  $\min(r, |V|) \le m(G, r)$.

## References

- J. Chalupa, P. L. Leath, and G. R. Reich, *Bootstrap percolation on a Bethe lattice*,
  J. Phys. C: Solid State Phys. **12** (1979), L31–L35. DOI: `10.1088/0022-3719/12/1/008`.
- R. Morris, *Minimal percolating sets in bootstrap percolation*,
  Electron. J. Combin. **16** (2009), #R2. DOI: `10.37236/91`.
- A. E. Holroyd, *Sharp metastability threshold for two-dimensional bootstrap percolation*,
  Probab. Theory Related Fields **125** (2003), 195–224. DOI: `10.1007/s00440-002-0239-x`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-0619-4`.
- B. Bollobás and O. Riordan, *Percolation*, Cambridge University Press, 2006.
  DOI: `10.1017/cbo9781139167383`.
- G. Grimmett, *Percolation*, 2nd ed., Springer, 1999. DOI: `10.1007/978-3-662-03981-6`.
* Jaka Hedžet, Michael A. Henning, *$3$-Neighbor bootstrap percolation on grids*,
  arXiv:2307.14033 (2023) (source licensed under CC BY 4.0).

## Tags

graph theory, bootstrap percolation, closure operator, percolation number
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Extended Step and Bootstrap Closure Laws -/

section BootstrapClosure

variable {V : Type*}

lemma percolationStep_mono_graph {G G' : SimpleGraph V} (hGG' : G ≤ G') (r : ℕ) (A : Set V) :
    percolationStep G r A ⊆ percolationStep G' r A := fun _ hv ↦
  hv.imp id fun hr ↦ hr.trans (Set.encard_le_encard
    (Set.inter_subset_inter_left _ fun _ hw ↦ hGG' hw))

lemma percolationStep_empty_of_pos (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) :
    percolationStep G r ∅ = ∅ := by
  ext v; simp [Nat.ne_of_gt hr]

lemma percolationStep_eq_self_of_encard_lt (G : SimpleGraph V) {r : ℕ} {A : Set V}
    (hA : A.encard < r) : percolationStep G r A = A := by
  refine Set.Subset.antisymm (fun v hv ↦ hv.elim id fun hr ↦ False.elim ?_)
    (subset_percolationStep G r A)
  exact not_lt_of_ge (hr.trans (Set.encard_le_encard Set.inter_subset_right)) hA

lemma percolationClosure_mono_graph {G G' : SimpleGraph V} (hGG' : G ≤ G') (r : ℕ) (A : Set V) :
    percolationClosure G r A ⊆ percolationClosure G' r A :=
  Set.iUnion_mono fun t ↦ Nat.rec Set.Subset.rfl (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']
    exact (percolationStep_mono ih).trans (percolationStep_mono_graph hGG' r _)) t

lemma percolationClosure_empty_of_pos (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) :
    percolationClosure G r ∅ = ∅ :=
  Set.iUnion_eq_empty.mpr fun t ↦ Nat.rec rfl (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', ih, percolationStep_empty_of_pos G hr]) t

lemma percolationClosure_eq_self_of_encard_lt (G : SimpleGraph V) {r : ℕ} {A : Set V}
    (hA : A.encard < r) : percolationClosure G r A = A := by
  have hiter : ∀ t : ℕ, (percolationStep G r)^[t] A = A := fun t ↦ Nat.rec rfl (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', ih, percolationStep_eq_self_of_encard_lt G hA]) t
  ext v; simp [mem_percolationClosure, hiter]

/-- The bootstrap closure operator is idempotent on arbitrary graphs. -/
@[simp]
theorem percolationClosure_idem (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    percolationClosure G r (percolationClosure G r A) = percolationClosure G r A := by
  have hiter : ∀ t : ℕ,
      (percolationStep G r)^[t] (percolationClosure G r A) = percolationClosure G r A :=
    fun t ↦ Nat.rec rfl (fun _ ih ↦ by
      rw [Function.iterate_succ_apply', ih, percolationStep_percolationClosure G r A]) t
  ext v; simp [mem_percolationClosure, hiter]

/-- **Substitution principle**: if `A` is contained in the closure of `B`, then the closure of
`A` is contained in the closure of `B`. -/
theorem percolationClosure_subset_of_subset {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (hAB : A ⊆ percolationClosure G r B) :
    percolationClosure G r A ⊆ percolationClosure G r B :=
  (percolationClosure_mono hAB).trans_eq (percolationClosure_idem G r B)

/-- In $3$-neighbor bootstrap percolation, if a vertex `v` has three distinct neighbors `w₁`,
`w₂`, `w₃` already belonging to `percolationClosure G 3 A`, then `v` also belongs to
`percolationClosure G 3 A`. -/
theorem mem_percolationClosure_of_three_neighbors {G : SimpleGraph V} {A : Set V}
    {v w₁ w₂ w₃ : V} (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (ha₁ : G.Adj v w₁) (ha₂ : G.Adj v w₂) (ha₃ : G.Adj v w₃)
    (hm₁ : w₁ ∈ percolationClosure G 3 A) (hm₂ : w₂ ∈ percolationClosure G 3 A)
    (hm₃ : w₃ ∈ percolationClosure G 3 A) : v ∈ percolationClosure G 3 A := by
  rw [← percolationStep_percolationClosure G 3 A, mem_percolationStep]
  refine Or.inr ?_
  have hsub : ({w₁, w₂, w₃} : Set V) ⊆ G.neighborSet v ∩ percolationClosure G 3 A := by
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨ha₁, hm₁⟩
    · exact ⟨ha₂, hm₂⟩
    · exact ⟨ha₃, hm₃⟩
  have h3 : ({w₁, w₂, w₃} : Set V).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [h12, h13]), Set.encard_pair h23]
    rfl
  exact h3.symm.le.trans (Set.encard_le_encard hsub)

end BootstrapClosure

/-! ### 2. Extended Percolating-Set Properties -/

section PercolatingSet

variable {V : Type*}

lemma isPercolatingSet_empty_iff (G : SimpleGraph V) (r : ℕ) :
    IsPercolatingSet G r ∅ ↔ r = 0 ∨ IsEmpty V := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [isPercolatingSet_iff, percolationClosure_empty_of_pos G hr, eq_comm, Set.univ_eq_empty_iff]
    simp [hr.ne']

lemma IsPercolatingSet.of_le {G G' : SimpleGraph V} {r : ℕ} {A : Set V}
    (hA : IsPercolatingSet G r A) (hGG' : G ≤ G') : IsPercolatingSet G' r A :=
  Set.eq_univ_of_univ_subset (hA ▸ percolationClosure_mono_graph hGG' r A)

lemma IsPercolatingSet.of_subset_percolationClosure {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (hA : IsPercolatingSet G r A) (hAB : A ⊆ percolationClosure G r B) : IsPercolatingSet G r B :=
  Set.eq_univ_of_univ_subset (hA ▸ percolationClosure_subset_of_subset hAB)

/-- Positive witness for `PaperLib.SimpleGraph.IsPercolatingSet` on a nontrivial vertex type. -/
theorem exists_nontrivial_isPercolatingSet [Nontrivial V] (G : SimpleGraph V) (r : ℕ) :
    ∃ A : Set V, A.Nontrivial ∧ IsPercolatingSet G r A :=
  let ⟨x, y, hxy⟩ := exists_pair_ne V
  ⟨Set.univ, ⟨x, Set.mem_univ x, y, Set.mem_univ y, hxy⟩, isPercolatingSet_univ G r⟩

/-- Negative witness for `PaperLib.SimpleGraph.IsPercolatingSet` on a nontrivial vertex type
(`0 < r`). -/
theorem exists_nontrivial_not_isPercolatingSet [Nontrivial V] (G : SimpleGraph V) {r : ℕ}
    (hr : 0 < r) : ∃ A : Set V, ¬ IsPercolatingSet G r A :=
  ⟨∅, by rw [isPercolatingSet_empty_iff]; simp [hr.ne', not_isEmpty_of_nonempty]⟩

end PercolatingSet

/-! ### 3. Cardinality Characterizations and Minimum Percolating Sets -/

section PercolationNumber

variable {V W : Type*}

/-- Every finite graph admits a percolating set whose `Set.ncard` equals
`PaperLib.SimpleGraph.percolationNumber`. -/
theorem exists_isPercolatingSet_ncard_eq_percolationNumber [Fintype V] (G : SimpleGraph V)
    (r : ℕ) : ∃ A : Set V, IsPercolatingSet G r A ∧ A.ncard = percolationNumber G r := by
  obtain ⟨S, hS, hcard⟩ := exists_isPercolatingSet_card_eq_percolationNumber G r
  exact ⟨(S : Set V), hS, by simpa using hcard⟩

lemma percolationNumber_le_of_isPercolatingSet_ncard [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {A : Set V} (hA : IsPercolatingSet G r A) : percolationNumber G r ≤ A.ncard := by
  classical
  have hS : IsPercolatingSet G r (((Set.toFinite A).toFinset : Finset V) : Set V) := by
    simpa using hA
  simpa [Set.ncard_eq_toFinset_card A (Set.toFinite A)] using
    percolationNumber_le_of_isPercolatingSet hS

lemma le_percolationNumber_iff [Fintype V] {G : SimpleGraph V} {r k : ℕ} :
    k ≤ percolationNumber G r ↔ ∀ A : Set V, IsPercolatingSet G r A → k ≤ A.ncard := by
  refine ⟨fun hk A hA ↦ hk.trans (percolationNumber_le_of_isPercolatingSet_ncard hA), fun h ↦ ?_⟩
  obtain ⟨A, hA, hcard⟩ := exists_isPercolatingSet_ncard_eq_percolationNumber G r
  exact hcard ▸ h A hA

lemma percolationNumber_eq_iff [Fintype V] {G : SimpleGraph V} {r k : ℕ} :
    percolationNumber G r = k ↔
      (∃ A : Set V, IsPercolatingSet G r A ∧ A.ncard = k) ∧
        ∀ A : Set V, IsPercolatingSet G r A → k ≤ A.ncard := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨A, hA, hcard⟩, hle⟩ ↦ le_antisymm ?_ ?_⟩
  · subst h
    exact ⟨exists_isPercolatingSet_ncard_eq_percolationNumber G r,
      le_percolationNumber_iff.mp le_rfl⟩
  · exact hcard ▸ percolationNumber_le_of_isPercolatingSet_ncard hA
  · exact le_percolationNumber_iff.mpr hle

@[simp]
lemma percolationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (r : ℕ) :
    percolationNumber G r = 0 :=
  Nat.eq_zero_of_le_zero (percolationNumber_le_card G r |>.trans_eq Fintype.card_eq_zero)

lemma percolationNumber_anti [Fintype V] {G G' : SimpleGraph V} (hGG' : G ≤ G') (r : ℕ) :
    percolationNumber G' r ≤ percolationNumber G r := by
  obtain ⟨S, hS, hcard⟩ := exists_isPercolatingSet_card_eq_percolationNumber G r
  exact hcard ▸ percolationNumber_le_of_isPercolatingSet (hS.of_le hGG')

/-- Every finite graph satisfies the universal lower bound $\min(r, |V|) \le m(G, r)$, since any
subset of cardinality strictly less than `r` is already a fixed point of `percolationStep`. -/
lemma min_le_percolationNumber [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    min r (Fintype.card V) ≤ percolationNumber G r := by
  refine le_percolationNumber_iff.mpr fun A hA ↦ ?_
  by_contra! hlt
  have hlt_r : A.encard < r := by
    rw [← (Set.toFinite A).cast_ncard_eq, Nat.cast_lt]
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  have huniv : A = Set.univ := by
    rw [← percolationClosure_eq_self_of_encard_lt G hlt_r]; exact hA
  have hcard : A.ncard = Fintype.card V := by
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
  exact not_le_of_gt (lt_of_lt_of_le hlt (min_le_right _ _)) hcard.ge

/-- A subset `A` is a **minimum $r$-percolating set** of a finite graph `G` if `A` $r$-percolates
in `G` and `A.ncard = percolationNumber G r`. -/
@[expose]
def IsMinPercolatingSet [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) : Prop :=
  IsPercolatingSet G r A ∧ A.ncard = percolationNumber G r

lemma isMinPercolatingSet_def [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    IsMinPercolatingSet G r A = (IsPercolatingSet G r A ∧ A.ncard = percolationNumber G r) := by
  rfl

@[simp, grind =]
lemma isMinPercolatingSet_iff [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    IsMinPercolatingSet G r A ↔ IsPercolatingSet G r A ∧ A.ncard = percolationNumber G r :=
  Iff.rfl

lemma IsMinPercolatingSet.isPercolatingSet [Fintype V] {G : SimpleGraph V} {r : ℕ} {A : Set V}
    (hA : IsMinPercolatingSet G r A) : IsPercolatingSet G r A := hA.1

lemma IsMinPercolatingSet.ncard_eq [Fintype V] {G : SimpleGraph V} {r : ℕ} {A : Set V}
    (hA : IsMinPercolatingSet G r A) : A.ncard = percolationNumber G r := hA.2

lemma IsMinPercolatingSet.ncard_le [Fintype V] {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (hA : IsMinPercolatingSet G r A) (hB : IsPercolatingSet G r B) : A.ncard ≤ B.ncard :=
  hA.ncard_eq.trans_le (percolationNumber_le_of_isPercolatingSet_ncard hB)

/-- Every finite graph admits a minimum $r$-percolating set. -/
theorem exists_isMinPercolatingSet [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    ∃ A : Set V, IsMinPercolatingSet G r A :=
  exists_isPercolatingSet_ncard_eq_percolationNumber G r

lemma Iso.isMinPercolatingSet_image_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) (A : Set V) :
    IsMinPercolatingSet H r (e '' A) ↔ IsMinPercolatingSet G r A := by
  simp only [isMinPercolatingSet_iff, Iso.isPercolatingSet_image_iff e,
    Set.ncard_image_of_injective A e.injective, Iso.percolationNumber_eq e]

end PercolationNumber

end PaperLib.SimpleGraph
