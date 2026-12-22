module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

import Mathlib.Order.Lattice.Nat

/-!
# Bootstrap Percolation on Simple Graphs: Definitions and Basic Bounds

This module defines the canonical `r`-neighbor bootstrap percolation theory on arbitrary and finite
simple graphs (`PaperLib.SimpleGraph.percolationStep`, `PaperLib.SimpleGraph.percolationClosure`,
`PaperLib.SimpleGraph.IsPercolatingSet`, `PaperLib.SimpleGraph.percolationStepFinset`,
`PaperLib.SimpleGraph.percolationNumber`), bridges the `Set V` and `Finset V` APIs
(`SimpleGraph.neighborBootstrapStep`, `SimpleGraph.neighborBootstrapSet`,
`SimpleGraph.IsNeighborPercolating`, `SimpleGraph.neighborPercolationNum`), defines `r`-edge
bootstrap percolation on finite simple graphs, establishes monotonicity, stabilization, and
graph-isomorphism invariance, proves the bipartite double cover upper bound
`b_r(G × K_2) ≤ 2 b_r(G)`, derives the vertex–edge percolation comparison inequalities
`m_r(G) ≤ r b_r(G)` and `b_r(G) ≤ m_r(G) + |{v ∈ V(G) | deg_G(v) < r}|`, and evaluates both
percolation numbers on the edgeless and complete graphs on three vertices at threshold `r = 2`.

## Main declarations

- `PaperLib.SimpleGraph.percolationStep`, `PaperLib.SimpleGraph.percolationClosure`,
  `PaperLib.SimpleGraph.IsPercolatingSet`, `PaperLib.SimpleGraph.percolationStepFinset`,
  `PaperLib.SimpleGraph.percolationNumber`:
  canonical `r`-neighbor one-step operator, iterative bootstrap closure, percolating vertex sets,
  computable `Finset` mirror, and `r`-percolation number.
- `SimpleGraph.neighborBootstrapStep`, `SimpleGraph.neighborBootstrapSet`,
  `SimpleGraph.IsNeighborPercolating`, `SimpleGraph.neighborPercolationNum`:
  `Finset`-based one-step activation, iterative contagion sequence, percolating vertex subsets, and
  minimum `r`-neighbor percolation number `b_r(G)`, factored onto the canonical carrier.
- `SimpleGraph.edgeBootstrapStep`, `SimpleGraph.edgeBootstrapSet`,
  `SimpleGraph.IsEdgePercolating`, `SimpleGraph.edgePercolationNum`:
  one-step edge activation, iterative edge contagion sequence, percolating edge subsets, and the
  minimum `r`-edge percolation number `m_r(G)`.
- `SimpleGraph.Iso.isNeighborPercolating_iff`, `SimpleGraph.Iso.neighborPercolationNum_eq`,
  `SimpleGraph.Iso.isEdgePercolating_iff`, `SimpleGraph.Iso.edgePercolationNum_eq`:
  invariance under simple graph isomorphisms.
- `SimpleGraph.neighborPercolationNum_bipartiteDoubleCover_le`:
  the upper bound `b_r(G.bipartiteDoubleCover) ≤ 2 * b_r(G)`.
- `SimpleGraph.edgePercolationNum_le_mul_neighborPercolationNum`,
  `SimpleGraph.edgePercolationNum_div_le_neighborPercolationNum`,
  `SimpleGraph.neighborPercolationNum_le_edgePercolationNum_add_card`:
  comparison bounds relating `m_r(G)` and `b_r(G)`.

## References

* Ali Mohammadian, Sina Rezaie Zareie, Behruz Tayfeh-Rezaie, *$\boldsymbol{2}$-Neighbor
  Bootstrap Percolation on Odd Graphs*, arXiv:2606.03687 (2026) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section BootstrapClosure

variable {V W : Type*}

/-- One synchronous step $\mathcal{B}_{G, r}(A)$ of $r$-neighbor bootstrap percolation on `G`:
every vertex in `A` remains infected, and every vertex having at least `r` infected neighbors
becomes infected. -/
@[expose]
noncomputable def percolationStep (G : SimpleGraph V) (r : ℕ) (A : Set V) : Set V :=
  A ∪ {v : V | (r : ℕ∞) ≤ (G.neighborSet v ∩ A).encard}

lemma percolationStep_def (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    percolationStep G r A = A ∪ {v : V | (r : ℕ∞) ≤ (G.neighborSet v ∩ A).encard} := by rfl

@[simp, grind =]
lemma mem_percolationStep (G : SimpleGraph V) (r : ℕ) (A : Set V) (v : V) :
    v ∈ percolationStep G r A ↔ v ∈ A ∨ (r : ℕ∞) ≤ (G.neighborSet v ∩ A).encard := Iff.rfl

lemma subset_percolationStep (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    A ⊆ percolationStep G r A :=
  Set.subset_union_left

@[gcongr]
lemma percolationStep_mono {G : SimpleGraph V} {r : ℕ} {A B : Set V} (hAB : A ⊆ B) :
    percolationStep G r A ⊆ percolationStep G r B := fun _ hv ↦
  hv.imp (fun h ↦ hAB h) fun hr ↦
    hr.trans (Set.encard_le_encard (Set.inter_subset_inter_right _ hAB))

lemma percolationStep_anti_threshold (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (A : Set V) :
    percolationStep G r₂ A ⊆ percolationStep G r₁ A := fun _ hv ↦
  (mem_percolationStep G r₂ A _).mp hv |>.imp id fun h ↦ le_trans (Nat.cast_le.mpr hr) h

@[simp]
lemma percolationStep_zero (G : SimpleGraph V) (A : Set V) :
    percolationStep G 0 A = Set.univ := by
  ext v; simp [mem_percolationStep]

@[simp]
lemma percolationStep_univ (G : SimpleGraph V) (r : ℕ) :
    percolationStep G r Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_percolationStep G r Set.univ)

lemma Iso.image_percolationStep {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ) (A : Set V) : e '' percolationStep G r A = percolationStep H r (e '' A) := by
  ext w; obtain ⟨v, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, mem_percolationStep, ← e.image_neighborSet,
    ← Set.image_inter e.injective, e.injective.encard_image]

/-- The **$r$-bootstrap closure** $\mathrm{cl}_{G, r}(A)$ of `A` in `G`: the union of all finite
iterates of `PaperLib.SimpleGraph.percolationStep`. -/
@[expose]
noncomputable def percolationClosure (G : SimpleGraph V) (r : ℕ) (A : Set V) : Set V :=
  ⋃ t : ℕ, (percolationStep G r)^[t] A

lemma percolationClosure_def (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    percolationClosure G r A = ⋃ t : ℕ, (percolationStep G r)^[t] A := by rfl

@[simp, grind =]
lemma mem_percolationClosure (G : SimpleGraph V) (r : ℕ) (A : Set V) (v : V) :
    v ∈ percolationClosure G r A ↔ ∃ t : ℕ, v ∈ (percolationStep G r)^[t] A :=
  Set.mem_iUnion

lemma percolationStep_iterate_mono (G : SimpleGraph V) (r : ℕ) (A : Set V) {m n : ℕ}
    (hmn : m ≤ n) : (percolationStep G r)^[m] A ⊆ (percolationStep G r)^[n] A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (subset_percolationStep G r _)

lemma subset_percolationClosure (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    A ⊆ percolationClosure G r A :=
  Set.subset_iUnion (fun t ↦ (percolationStep G r)^[t] A) 0

lemma percolationStep_subset_percolationClosure (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    percolationStep G r A ⊆ percolationClosure G r A :=
  Set.subset_iUnion (fun t ↦ (percolationStep G r)^[t] A) 1

lemma percolationStep_iterate_subset_percolationClosure (G : SimpleGraph V) (r : ℕ) (A : Set V)
    (t : ℕ) : (percolationStep G r)^[t] A ⊆ percolationClosure G r A :=
  Set.subset_iUnion (fun n ↦ (percolationStep G r)^[n] A) t

@[gcongr]
lemma percolationClosure_mono {G : SimpleGraph V} {r : ℕ} {A B : Set V} (hAB : A ⊆ B) :
    percolationClosure G r A ⊆ percolationClosure G r B :=
  Set.iUnion_mono fun t ↦ Nat.rec hAB (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']; exact percolationStep_mono ih) t

lemma percolationClosure_anti_threshold (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (A : Set V) :
    percolationClosure G r₂ A ⊆ percolationClosure G r₁ A :=
  Set.iUnion_mono fun t ↦ Nat.rec Set.Subset.rfl (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']
    exact (percolationStep_mono ih).trans (percolationStep_anti_threshold G hr _)) t

@[simp]
lemma percolationClosure_zero (G : SimpleGraph V) (A : Set V) :
    percolationClosure G 0 A = Set.univ :=
  Set.eq_univ_of_univ_subset
    ((percolationStep_zero G A).symm ▸ percolationStep_subset_percolationClosure G 0 A)

@[simp]
lemma percolationClosure_univ (G : SimpleGraph V) (r : ℕ) :
    percolationClosure G r Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_percolationClosure G r Set.univ)

/-- For every graph `G` (possibly infinite), threshold `r`, and set `A`, the bootstrap closure
`percolationClosure G r A` is a fixed point of `percolationStep G r`. -/
@[simp]
theorem percolationStep_percolationClosure (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    percolationStep G r (percolationClosure G r A) = percolationClosure G r A := by
  classical
  refine Set.Subset.antisymm (fun v hv ↦ hv.elim id fun hcard ↦ ?_)
    (subset_percolationStep G r _)
  obtain ⟨f, hfmem, hfinj⟩ := (Set.le_encard_iff_exists_fin_injective _ r).mp hcard
  have htex : ∀ i : Fin r, ∃ t : ℕ, f i ∈ (percolationStep G r)^[t] A :=
    fun i ↦ (mem_percolationClosure G r A (f i)).mp (hfmem i).2
  let t : Fin r → ℕ := fun i ↦ Classical.choose (htex i)
  let T : ℕ := Finset.univ.sup t
  have hfT : ∀ i : Fin r, f i ∈ G.neighborSet v ∩ (percolationStep G r)^[T] A := fun i ↦
    ⟨(hfmem i).1, percolationStep_iterate_mono G r A (Finset.le_sup (Finset.mem_univ i))
      (Classical.choose_spec (htex i))⟩
  have hcardT : (r : ℕ∞) ≤ (G.neighborSet v ∩ (percolationStep G r)^[T] A).encard :=
    (Set.le_encard_iff_exists_fin_injective _ r).mpr ⟨f, hfT, hfinj⟩
  exact percolationStep_iterate_subset_percolationClosure G r A (T + 1)
    ((Function.iterate_succ_apply' (percolationStep G r) T A).symm ▸ Or.inr hcardT)

lemma Iso.image_percolationClosure {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ) (A : Set V) :
    e '' percolationClosure G r A = percolationClosure H r (e '' A) := by
  have hiter : ∀ t : ℕ,
      e '' ((percolationStep G r)^[t] A) = (percolationStep H r)^[t] (e '' A) :=
    fun t ↦ Nat.rec rfl (fun _ ih ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Iso.image_percolationStep e, ih]) t
  simp [percolationClosure, Set.image_iUnion, hiter]

/-- On a finite graph, the bootstrap percolation process stabilizes in at most `Nat.card V`
rounds. -/
theorem percolationStep_iterate_natCard_eq_percolationClosure [Finite V]
    (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    (percolationStep G r)^[Nat.card V] A = percolationClosure G r A := by
  refine Set.Subset.antisymm
    (percolationStep_iterate_subset_percolationClosure G r A (Nat.card V)) ?_
  by_cases hstab : ∃ k < Nat.card V,
      (percolationStep G r)^[k + 1] A = (percolationStep G r)^[k] A
  · obtain ⟨k, hklt, hk⟩ := hstab
    have hconst : ∀ {m : ℕ}, k ≤ m →
        (percolationStep G r)^[m] A = (percolationStep G r)^[k] A := by
      intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using hk
    rw [hconst hklt.le]
    exact Set.iUnion_subset fun n ↦ (le_total n k).elim
      (percolationStep_iterate_mono G r A) fun hkn ↦ (hconst hkn).subset
  · push Not at hstab
    have hgrow : ∀ k ≤ Nat.card V, k ≤ ((percolationStep G r)^[k] A).ncard := by
      intro k hk; induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hsub : (percolationStep G r)^[k] A ⊆ (percolationStep G r)^[k + 1] A :=
          (Function.iterate_succ_apply' _ k A).symm ▸ subset_percolationStep G r _
        have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_ne (Ne.symm (hstab k hk))) (Set.toFinite _)
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hk)).trans_lt hlt)
    rw [Set.eq_of_subset_of_ncard_le (s := (percolationStep G r)^[Nat.card V] A) (Set.subset_univ _)
      ((Set.ncard_univ V).symm ▸ hgrow (Nat.card V) le_rfl) (Set.toFinite _)]
    exact Set.subset_univ _

end BootstrapClosure

section PercolatingSet

variable {V W : Type*}

/-- A vertex subset `A` is an **$r$-percolating set** in `G` if its $r$-bootstrap closure
is all of `Set.univ`. -/
@[expose]
def IsPercolatingSet (G : SimpleGraph V) (r : ℕ) (A : Set V) : Prop :=
  percolationClosure G r A = Set.univ

lemma isPercolatingSet_def (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    IsPercolatingSet G r A = (percolationClosure G r A = Set.univ) := by rfl

@[simp, grind =]
lemma isPercolatingSet_iff (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    IsPercolatingSet G r A ↔ percolationClosure G r A = Set.univ := Iff.rfl

lemma isPercolatingSet_univ (G : SimpleGraph V) (r : ℕ) : IsPercolatingSet G r Set.univ := by simp

lemma isPercolatingSet_zero (G : SimpleGraph V) (A : Set V) : IsPercolatingSet G 0 A := by simp

lemma IsPercolatingSet.mono {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (hA : IsPercolatingSet G r A) (hAB : A ⊆ B) : IsPercolatingSet G r B :=
  Set.eq_univ_of_univ_subset (hA ▸ percolationClosure_mono hAB)

lemma IsPercolatingSet.of_le_threshold {G : SimpleGraph V} {r₁ r₂ : ℕ} {A : Set V}
    (hA : IsPercolatingSet G r₂ A) (hr : r₁ ≤ r₂) : IsPercolatingSet G r₁ A :=
  Set.eq_univ_of_univ_subset (hA ▸ percolationClosure_anti_threshold G hr A)

lemma Iso.isPercolatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ) (A : Set V) : IsPercolatingSet H r (e '' A) ↔ IsPercolatingSet G r A := by
  rw [isPercolatingSet_iff, isPercolatingSet_iff, ← Iso.image_percolationClosure e r A]
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun v ↦
      e.injective.mem_set_image.mp (h ▸ Set.mem_univ (e v)),
    fun h ↦ by rw [h, Set.image_univ, e.surjective.range_eq]⟩

end PercolatingSet

section FinsetBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Computable `Finset` one-step $r$-bootstrap operator on a finite decidable graph. -/
@[expose]
def percolationStepFinset (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (S : Finset V) :
    Finset V :=
  S ∪ Finset.univ.filter fun v : V ↦ r ≤ (G.neighborFinset v ∩ S).card

lemma percolationStepFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (S : Finset V) :
    percolationStepFinset G r S =
      S ∪ Finset.univ.filter fun v : V ↦ r ≤ (G.neighborFinset v ∩ S).card := rfl

@[simp, norm_cast]
lemma coe_percolationStepFinset (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (S : Finset V) :
    (percolationStepFinset G r S : Set V) = percolationStep G r (S : Set V) := by
  ext v
  simp only [percolationStepFinset_def, Finset.coe_union, Finset.coe_filter, Finset.mem_coe,
    Finset.mem_univ, true_and, Set.mem_union, Set.mem_ofPred_eq, mem_percolationStep]
  refine or_congr_right ?_
  rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, Finset.coe_inter,
    coe_neighborFinset]

@[simp, grind =]
lemma mem_percolationStepFinset (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (S : Finset V) (v : V) :
    v ∈ percolationStepFinset G r S ↔ v ∈ S ∨ r ≤ (G.neighborFinset v ∩ S).card := by
  simp [percolationStepFinset_def]

@[norm_cast]
lemma coe_percolationStepFinset_iterate (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (S : Finset V) (t : ℕ) :
    ((percolationStepFinset G r)^[t] S : Set V) = (percolationStep G r)^[t] (S : Set V) := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply, ih, coe_percolationStepFinset]

/-- Iterating `PaperLib.SimpleGraph.percolationStepFinset` `Fintype.card V` times computes the
$r$-bootstrap closure of a finset. -/
theorem percolationStepFinset_iterate_card_eq (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (S : Finset V) :
    ((percolationStepFinset G r)^[Fintype.card V] S : Set V) =
      percolationClosure G r (S : Set V) := by
  rw [coe_percolationStepFinset_iterate, ← Nat.card_eq_fintype_card,
    percolationStep_iterate_natCard_eq_percolationClosure G r (S : Set V)]

/-- A finset `S` is $r$-percolating in `G` iff iterating
`PaperLib.SimpleGraph.percolationStepFinset` `Fintype.card V` times yields `Finset.univ`. -/
theorem isPercolatingSet_coe_iff_iterate_card_eq_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (S : Finset V) :
    IsPercolatingSet G r (S : Set V) ↔
      (percolationStepFinset G r)^[Fintype.card V] S = Finset.univ := by
  rw [isPercolatingSet_iff, ← percolationStepFinset_iterate_card_eq G r S, ← Finset.coe_univ,
    Finset.coe_inj]

/-- Decidability of `PaperLib.SimpleGraph.IsPercolatingSet` for a finset in a finite decidable
graph. -/
instance instDecidableIsPercolatingSetCoe (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (S : Finset V) : Decidable (IsPercolatingSet G r (S : Set V)) :=
  decidable_of_iff' ((percolationStepFinset G r)^[Fintype.card V] S = Finset.univ)
    (isPercolatingSet_coe_iff_iterate_card_eq_univ G r S)

end FinsetBridge

section PercolationNumber

variable {V W : Type*}

/-- The **$r$-percolation number** $m(G, r)$ of a finite graph `G`: the minimum cardinality of an
$r$-percolating set in `G`. Because `Finset.univ` always $r$-percolates, the infimum is taken over
a nonempty set of natural numbers. -/
noncomputable def percolationNumber [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, IsPercolatingSet G r (S : Set V) ∧ S.card = k}

lemma percolationNumber_def [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    percolationNumber G r =
      sInf {k | ∃ S : Finset V, IsPercolatingSet G r (S : Set V) ∧ S.card = k} := by
  rw [percolationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a percolating finset attaining
`PaperLib.SimpleGraph.percolationNumber`. -/
theorem exists_isPercolatingSet_card_eq_percolationNumber [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    ∃ S : Finset V, IsPercolatingSet G r (S : Set V) ∧ S.card = percolationNumber G r := by
  rw [percolationNumber_def]
  exact Nat.sInf_mem (s := {k | ∃ S : Finset V, IsPercolatingSet G r (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

lemma percolationNumber_le_of_isPercolatingSet [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {S : Finset V} (hS : IsPercolatingSet G r (S : Set V)) :
    percolationNumber G r ≤ S.card := by
  rw [percolationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

lemma percolationNumber_le_card [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    percolationNumber G r ≤ Fintype.card V :=
  (percolationNumber_le_of_isPercolatingSet (G := G) (S := Finset.univ) (by simp)).trans_eq
    Finset.card_univ

@[simp]
lemma percolationNumber_zero_eq_zero [Fintype V] (G : SimpleGraph V) :
    percolationNumber G 0 = 0 :=
  Nat.eq_zero_of_le_zero
    ((percolationNumber_le_of_isPercolatingSet (G := G) (S := ∅) (by simp)).trans_eq
      Finset.card_empty)

lemma percolationNumber_mono_threshold [Fintype V] (G : SimpleGraph V) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : percolationNumber G r₁ ≤ percolationNumber G r₂ := by
  obtain ⟨S, hS, hcard⟩ := exists_isPercolatingSet_card_eq_percolationNumber G r₂
  exact hcard ▸ percolationNumber_le_of_isPercolatingSet (hS.of_le_threshold hr)

lemma Iso.percolationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : percolationNumber G r = percolationNumber H r := by
  rw [percolationNumber_def, percolationNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (Iso.isPercolatingSet_image_iff e r (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (Iso.isPercolatingSet_image_iff e.symm r (T : Set W)).mpr hT

end PercolationNumber

end PaperLib.SimpleGraph

open Finset

namespace SimpleGraph

section NeighborBootstrap

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- One step of `r`-neighbor bootstrap percolation on `G`: adjoins to `S` every vertex of `G`
having at least `r` neighbors in `S`. -/
@[expose]
noncomputable def neighborBootstrapStep (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) : Finset V := by
  classical
  exact PaperLib.SimpleGraph.percolationStepFinset G r S

/-- Coercion bridge between `SimpleGraph.neighborBootstrapStep` and the canonical `Set V`
operator `PaperLib.SimpleGraph.percolationStep`. -/
@[simp, norm_cast]
theorem coe_neighborBootstrapStep [Fintype V] [DecidableEq V] (r : ℕ) (S : Finset V) :
    (G.neighborBootstrapStep r S : Set V) =
      PaperLib.SimpleGraph.percolationStep G r (S : Set V) := by
  classical
  exact PaperLib.SimpleGraph.coe_percolationStepFinset G r S

/-- Under a decidable adjacency relation, `SimpleGraph.neighborBootstrapStep` coincides with
`PaperLib.SimpleGraph.percolationStepFinset`. -/
theorem neighborBootstrapStep_eq_percolationStepFinset [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (r : ℕ) (S : Finset V) :
    G.neighborBootstrapStep r S = PaperLib.SimpleGraph.percolationStepFinset G r S := by
  rw [← Finset.coe_inj, coe_neighborBootstrapStep, PaperLib.SimpleGraph.coe_percolationStepFinset]

/-- Membership criterion for one step of `r`-neighbor bootstrap percolation. -/
@[simp, grind =]
theorem mem_neighborBootstrapStep [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r : ℕ} {S : Finset V} {v : V} :
    v ∈ G.neighborBootstrapStep r S ↔ v ∈ S ∨ r ≤ #{w ∈ S | G.Adj v w} := by
  rw [neighborBootstrapStep_eq_percolationStepFinset,
    PaperLib.SimpleGraph.mem_percolationStepFinset]
  have h : G.neighborFinset v ∩ S = {w ∈ S | G.Adj v w} := by
    ext w
    simp [and_comm]
  rw [h]

/-- Definitional expansion of `SimpleGraph.neighborBootstrapStep`. -/
theorem neighborBootstrapStep_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) (S : Finset V) :
    G.neighborBootstrapStep r S =
      S ∪ Finset.univ.filter fun v ↦ r ≤ #{w ∈ S | G.Adj v w} := by
  ext v
  simp

/-- Every infected vertex set is contained in its one-step `r`-neighbor closure. -/
theorem subset_neighborBootstrapStep [Fintype V] [DecidableEq V] (r : ℕ) (S : Finset V) :
    S ⊆ G.neighborBootstrapStep r S :=
  Finset.coe_subset.mp <| by
    rw [coe_neighborBootstrapStep]
    exact PaperLib.SimpleGraph.subset_percolationStep G r (S : Set V)

/-- One-step `r`-neighbor bootstrap activation is monotone in the infected set. -/
theorem neighborBootstrapStep_mono_set [Fintype V] [DecidableEq V]
    (r : ℕ) {S T : Finset V} (hST : S ⊆ T) :
    G.neighborBootstrapStep r S ⊆ G.neighborBootstrapStep r T :=
  Finset.coe_subset.mp <| by
    simpa only [coe_neighborBootstrapStep] using
      PaperLib.SimpleGraph.percolationStep_mono (G := G) (r := r) (Finset.coe_subset.mpr hST)

/-- Lowering the activation threshold `r` enlarges the one-step `r`-neighbor closure. -/
theorem neighborBootstrapStep_anti_radius [Fintype V] [DecidableEq V]
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (S : Finset V) :
    G.neighborBootstrapStep r₂ S ⊆ G.neighborBootstrapStep r₁ S :=
  Finset.coe_subset.mp <| by
    simpa only [coe_neighborBootstrapStep] using
      PaperLib.SimpleGraph.percolationStep_anti_threshold G hr (S : Set V)

/-- The full vertex set is fixed by one-step `r`-neighbor bootstrap activation. -/
@[simp]
theorem neighborBootstrapStep_univ [Fintype V] [DecidableEq V] (r : ℕ) :
    G.neighborBootstrapStep r Finset.univ = Finset.univ :=
  Finset.coe_inj.mp (by simp)

/-- At threshold `r = 0`, every vertex activates in a single step. -/
@[simp]
theorem neighborBootstrapStep_zero [Fintype V] [DecidableEq V] (S : Finset V) :
    G.neighborBootstrapStep 0 S = Finset.univ :=
  Finset.coe_inj.mp (by simp)

/-- The set of vertices infected after `t` steps of `r`-neighbor bootstrap percolation on `G`
starting from `S`. -/
@[expose]
noncomputable def neighborBootstrapSet (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) : ℕ → Finset V
  | 0 => S
  | t + 1 => G.neighborBootstrapStep r (G.neighborBootstrapSet r S t)

/-- At time `t = 0`, `neighborBootstrapSet` equals the initial set `S`. -/
@[simp, grind =]
theorem neighborBootstrapSet_zero [Fintype V] [DecidableEq V] (r : ℕ) (S : Finset V) :
    G.neighborBootstrapSet r S 0 = S := by rfl

/-- At time `t + 1`, `neighborBootstrapSet` applies `neighborBootstrapStep` to step `t`. -/
@[simp, grind =]
theorem neighborBootstrapSet_succ [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) (t : ℕ) :
    G.neighborBootstrapSet r S (t + 1) =
      G.neighborBootstrapStep r (G.neighborBootstrapSet r S t) := by rfl

/-- Expresses `SimpleGraph.neighborBootstrapSet` as an iterate of `neighborBootstrapStep`. -/
theorem neighborBootstrapSet_eq_iterate [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) (t : ℕ) :
    G.neighborBootstrapSet r S t = (G.neighborBootstrapStep r)^[t] S := by
  induction t with
  | zero => rfl
  | succ t ih => rw [neighborBootstrapSet_succ, Function.iterate_succ_apply', ih]

/-- Coercion bridge between `SimpleGraph.neighborBootstrapSet` and iterates of the canonical
`Set V` operator `PaperLib.SimpleGraph.percolationStep`. -/
@[simp, norm_cast]
theorem coe_neighborBootstrapSet [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) (t : ℕ) :
    (G.neighborBootstrapSet r S t : Set V) =
      (PaperLib.SimpleGraph.percolationStep G r)^[t] (S : Set V) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [neighborBootstrapSet_succ, coe_neighborBootstrapStep, Function.iterate_succ_apply', ih]

/-- Under a decidable adjacency relation, `SimpleGraph.neighborBootstrapSet` coincides with
iterates of `PaperLib.SimpleGraph.percolationStepFinset`. -/
theorem neighborBootstrapSet_eq_percolationStepFinset_iterate [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (r : ℕ) (S : Finset V) (t : ℕ) :
    G.neighborBootstrapSet r S t = (PaperLib.SimpleGraph.percolationStepFinset G r)^[t] S := by
  rw [← Finset.coe_inj, coe_neighborBootstrapSet,
    PaperLib.SimpleGraph.coe_percolationStepFinset_iterate]

/-- The infected vertex set in `r`-neighbor bootstrap percolation grows monotonically in time. -/
theorem neighborBootstrapSet_mono_time [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) {s t : ℕ} (hst : s ≤ t) :
    G.neighborBootstrapSet r S s ⊆ G.neighborBootstrapSet r S t :=
  Finset.coe_subset.mp <| by
    simpa only [coe_neighborBootstrapSet] using
      PaperLib.SimpleGraph.percolationStep_iterate_mono G r (S : Set V) hst

/-- The initial vertex set `S` remains infected at every time `t`. -/
theorem subset_neighborBootstrapSet [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) (t : ℕ) :
    S ⊆ G.neighborBootstrapSet r S t :=
  neighborBootstrapSet_mono_time r S (Nat.zero_le t)

/-- The `t`-step `r`-neighbor bootstrap closure is monotone in the initial vertex set `S`. -/
theorem neighborBootstrapSet_mono_set [Fintype V] [DecidableEq V]
    (r : ℕ) {S T : Finset V} (hST : S ⊆ T) (t : ℕ) :
    G.neighborBootstrapSet r S t ⊆ G.neighborBootstrapSet r T t := by
  induction t with
  | zero => exact hST
  | succ t ih => exact neighborBootstrapStep_mono_set r ih

/-- The `t`-step `r`-neighbor bootstrap closure is antitone in the threshold `r`. -/
theorem neighborBootstrapSet_anti_radius [Fintype V] [DecidableEq V]
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (S : Finset V) (t : ℕ) :
    G.neighborBootstrapSet r₂ S t ⊆ G.neighborBootstrapSet r₁ S t := by
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih =>
    exact (neighborBootstrapStep_anti_radius hr _).trans (neighborBootstrapStep_mono_set r₁ ih)

/-- Starting from `Finset.univ`, `r`-neighbor bootstrap percolation stays at `Finset.univ`. -/
@[simp]
theorem neighborBootstrapSet_univ [Fintype V] [DecidableEq V] (r : ℕ) (t : ℕ) :
    G.neighborBootstrapSet r Finset.univ t = Finset.univ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Once `r`-neighbor bootstrap percolation reaches `Finset.univ`, it remains `Finset.univ` at all
later times. -/
theorem neighborBootstrapSet_eq_univ_of_le [Fintype V] [DecidableEq V]
    {r : ℕ} {S : Finset V} {s t : ℕ} (hst : s ≤ t)
    (hs : G.neighborBootstrapSet r S s = Finset.univ) :
    G.neighborBootstrapSet r S t = Finset.univ :=
  Finset.Subset.antisymm (subset_univ _)
    (hs ▸ neighborBootstrapSet_mono_time r S hst)

/-- On a finite graph, `r`-neighbor bootstrap percolation stabilizes at a fixed point within
`Fintype.card V` steps. -/
theorem exists_neighborBootstrapStep_eq [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) :
    ∃ t : ℕ, G.neighborBootstrapStep r (G.neighborBootstrapSet r S t) =
      G.neighborBootstrapSet r S t := by
  refine ⟨Fintype.card V, Finset.coe_inj.mp ?_⟩
  rw [coe_neighborBootstrapStep, coe_neighborBootstrapSet, ← Nat.card_eq_fintype_card,
    PaperLib.SimpleGraph.percolationStep_iterate_natCard_eq_percolationClosure,
    PaperLib.SimpleGraph.percolationStep_percolationClosure]

/-- A vertex subset `S` is `r`-neighbor percolating in `G` if `r`-neighbor bootstrap percolation
started at `S` eventually infects every vertex of `G`. -/
@[expose]
def IsNeighborPercolating (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) : Prop :=
  ∃ t : ℕ, G.neighborBootstrapSet r S t = Finset.univ

/-- Definitional expansion of `SimpleGraph.IsNeighborPercolating`. -/
theorem isNeighborPercolating_def [Fintype V] [DecidableEq V] (r : ℕ) (S : Finset V) :
    G.IsNeighborPercolating r S = ∃ t : ℕ, G.neighborBootstrapSet r S t = Finset.univ := rfl

/-- Logical characterization of `SimpleGraph.IsNeighborPercolating`. -/
@[grind =]
theorem isNeighborPercolating_iff [Fintype V] [DecidableEq V] {r : ℕ} {S : Finset V} :
    G.IsNeighborPercolating r S ↔ ∃ t : ℕ, G.neighborBootstrapSet r S t = Finset.univ :=
  Iff.rfl

/-- Bridge between `SimpleGraph.IsNeighborPercolating` on `Finset V` and the canonical `Set V`
predicate `PaperLib.SimpleGraph.IsPercolatingSet`. -/
theorem isNeighborPercolating_iff_isPercolatingSet [Fintype V] [DecidableEq V]
    {r : ℕ} {S : Finset V} :
    G.IsNeighborPercolating r S ↔ PaperLib.SimpleGraph.IsPercolatingSet G r (S : Set V) := by
  rw [isNeighborPercolating_iff, PaperLib.SimpleGraph.isPercolatingSet_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ Set.eq_univ_of_univ_subset ?_, fun h ↦ ⟨Fintype.card V, ?_⟩⟩
  · have hcoe : (G.neighborBootstrapSet r S t : Set V) = Set.univ := by simp [ht]
    rw [← hcoe, coe_neighborBootstrapSet]
    exact PaperLib.SimpleGraph.percolationStep_iterate_subset_percolationClosure G r (S : Set V) t
  · rw [← Finset.coe_inj, Finset.coe_univ, coe_neighborBootstrapSet, ← Nat.card_eq_fintype_card,
      PaperLib.SimpleGraph.percolationStep_iterate_natCard_eq_percolationClosure, h]

/-- The full vertex set `Finset.univ` is `r`-neighbor percolating for every `r`. -/
theorem isNeighborPercolating_univ [Fintype V] [DecidableEq V] (r : ℕ) :
    G.IsNeighborPercolating r Finset.univ :=
  ⟨0, rfl⟩

/-- Every vertex subset `S` is `0`-neighbor percolating. -/
theorem isNeighborPercolating_zero [Fintype V] [DecidableEq V] (S : Finset V) :
    G.IsNeighborPercolating 0 S :=
  ⟨1, by simp⟩

/-- Any superset of an `r`-neighbor percolating vertex set is also `r`-neighbor percolating. -/
theorem IsNeighborPercolating.mono [Fintype V] [DecidableEq V]
    {r : ℕ} {S T : Finset V} (hS : G.IsNeighborPercolating r S) (hST : S ⊆ T) :
    G.IsNeighborPercolating r T :=
  isNeighborPercolating_iff_isPercolatingSet.mpr
    ((isNeighborPercolating_iff_isPercolatingSet.mp hS).mono (Finset.coe_subset.mpr hST))

/-- An `r₂`-neighbor percolating set is also `r₁`-neighbor percolating whenever `r₁ ≤ r₂`. -/
theorem IsNeighborPercolating.anti_radius [Fintype V] [DecidableEq V]
    {r₁ r₂ : ℕ} {S : Finset V} (hS : G.IsNeighborPercolating r₂ S) (hr : r₁ ≤ r₂) :
    G.IsNeighborPercolating r₁ S :=
  isNeighborPercolating_iff_isPercolatingSet.mpr
    ((isNeighborPercolating_iff_isPercolatingSet.mp hS).of_le_threshold hr)

/-- Graph isomorphisms commute with one-step `r`-neighbor bootstrap activation. -/
theorem Iso.map_neighborBootstrapStep [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (φ : G ≃g H) (r : ℕ) (S : Finset V) :
    (G.neighborBootstrapStep r S).map φ.toEquiv.toEmbedding =
      H.neighborBootstrapStep r (S.map φ.toEquiv.toEmbedding) := by
  rw [← Finset.coe_inj]
  simp only [Finset.coe_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk,
    coe_neighborBootstrapStep]
  exact PaperLib.SimpleGraph.Iso.image_percolationStep φ r (S : Set V)

/-- Graph isomorphisms commute with `t`-step `r`-neighbor bootstrap closures. -/
theorem Iso.map_neighborBootstrapSet [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (φ : G ≃g H) (r : ℕ) (S : Finset V) (t : ℕ) :
    (G.neighborBootstrapSet r S t).map φ.toEquiv.toEmbedding =
      H.neighborBootstrapSet r (S.map φ.toEquiv.toEmbedding) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [φ.map_neighborBootstrapStep, ih]

/-- Graph isomorphisms preserve `r`-neighbor percolating vertex sets. -/
theorem Iso.isNeighborPercolating_iff [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (φ : G ≃g H) {r : ℕ} {S : Finset V} :
    H.IsNeighborPercolating r (S.map φ.toEquiv.toEmbedding) ↔ G.IsNeighborPercolating r S := by
  rw [isNeighborPercolating_iff_isPercolatingSet, isNeighborPercolating_iff_isPercolatingSet,
    Finset.coe_map]
  exact PaperLib.SimpleGraph.Iso.isPercolatingSet_image_iff φ r (S : Set V)

/-- The `r`-neighbor bootstrap percolation number `b_r(G)` of a finite simple graph `G`: the
minimum cardinality of an `r`-neighbor percolating subset of `V`, defined directly as
`PaperLib.SimpleGraph.percolationNumber G r`. -/
noncomputable def neighborPercolationNum (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (r : ℕ) : ℕ :=
  let _ := ‹DecidableEq V›
  PaperLib.SimpleGraph.percolationNumber G r

/-- Bridge equality identifying `SimpleGraph.neighborPercolationNum` with
`PaperLib.SimpleGraph.percolationNumber`. -/
theorem neighborPercolationNum_eq_percolationNumber [Fintype V] [DecidableEq V] (r : ℕ) :
    G.neighborPercolationNum r = PaperLib.SimpleGraph.percolationNumber G r := by rfl

/-- Definitional expansion of `SimpleGraph.neighborPercolationNum`. -/
theorem neighborPercolationNum_def [Fintype V] [DecidableEq V] (r : ℕ) :
    G.neighborPercolationNum r =
      sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧ G.IsNeighborPercolating r S} := by
  rw [neighborPercolationNum_eq_percolationNumber, PaperLib.SimpleGraph.percolationNumber_def]
  congr 1
  ext n
  simp [isNeighborPercolating_iff_isPercolatingSet, and_comm]

/-- There exists an `r`-neighbor percolating vertex set of cardinality equal to
`G.neighborPercolationNum r`. -/
theorem exists_eq_neighborPercolationNum [Fintype V] [DecidableEq V] (r : ℕ) :
    ∃ S : Finset V, S.card = G.neighborPercolationNum r ∧ G.IsNeighborPercolating r S := by
  obtain ⟨S, hS, hcard⟩ :=
    PaperLib.SimpleGraph.exists_isPercolatingSet_card_eq_percolationNumber G r
  exact ⟨S, hcard, isNeighborPercolating_iff_isPercolatingSet.mpr hS⟩

/-- There exists an `r`-neighbor percolating vertex set of cardinality at most
`G.neighborPercolationNum r`. -/
theorem exists_le_neighborPercolationNum [Fintype V] [DecidableEq V] (r : ℕ) :
    ∃ S : Finset V, S.card ≤ G.neighborPercolationNum r ∧ G.IsNeighborPercolating r S := by
  obtain ⟨S, hcard, hS⟩ := exists_eq_neighborPercolationNum (G := G) r
  exact ⟨S, hcard.le, hS⟩

/-- Any `r`-neighbor percolating vertex set has cardinality at least
`G.neighborPercolationNum r`. -/
theorem neighborPercolationNum_le_of_isNeighborPercolating [Fintype V] [DecidableEq V]
    {r : ℕ} {S : Finset V} (hS : G.IsNeighborPercolating r S) :
    G.neighborPercolationNum r ≤ S.card :=
  PaperLib.SimpleGraph.percolationNumber_le_of_isPercolatingSet
    (isNeighborPercolating_iff_isPercolatingSet.mp hS)

/-- The `r`-neighbor percolation number is at most `Fintype.card V`. -/
theorem neighborPercolationNum_le_card [Fintype V] [DecidableEq V] (r : ℕ) :
    G.neighborPercolationNum r ≤ Fintype.card V :=
  PaperLib.SimpleGraph.percolationNumber_le_card G r

/-- The `r`-neighbor percolation number is monotone in the activation threshold `r`. -/
theorem neighborPercolationNum_anti_radius [Fintype V] [DecidableEq V]
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    G.neighborPercolationNum r₁ ≤ G.neighborPercolationNum r₂ :=
  PaperLib.SimpleGraph.percolationNumber_mono_threshold G hr

/-- At threshold `r = 0`, the `r`-neighbor percolation number vanishes. -/
@[simp]
theorem neighborPercolationNum_zero [Fintype V] [DecidableEq V] :
    G.neighborPercolationNum 0 = 0 :=
  PaperLib.SimpleGraph.percolationNumber_zero_eq_zero G

/-- Isomorphic finite simple graphs have equal `r`-neighbor percolation numbers. -/
theorem Iso.neighborPercolationNum_eq [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (φ : G ≃g H) (r : ℕ) :
    G.neighborPercolationNum r = H.neighborPercolationNum r :=
  PaperLib.SimpleGraph.Iso.percolationNumber_eq φ r

end NeighborBootstrap

section EdgeBootstrap

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- One step of `r`-edge bootstrap percolation on `G`: adjoins to `E` every edge of `G` incident
to at least one vertex that already has at least `r` incident edges in `E`. -/
@[expose]
def edgeBootstrapStep (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) (E : Finset G.edgeSet) : Finset G.edgeSet :=
  E ∪ Finset.univ.filter fun e ↦ ∃ v ∈ e.val.toFinset, r ≤ #{e' ∈ E | v ∈ e'.val}

/-- Definitional expansion of `SimpleGraph.edgeBootstrapStep`. -/
theorem edgeBootstrapStep_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) (E : Finset G.edgeSet) :
    G.edgeBootstrapStep r E =
      E ∪ Finset.univ.filter fun e ↦ ∃ v ∈ e.val.toFinset, r ≤ #{e' ∈ E | v ∈ e'.val} := by rfl

/-- Membership criterion for one step of `r`-edge bootstrap percolation. -/
@[simp, grind =]
theorem mem_edgeBootstrapStep [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r : ℕ} {E : Finset G.edgeSet} {e : G.edgeSet} :
    e ∈ G.edgeBootstrapStep r E ↔ e ∈ E ∨ ∃ v ∈ e.val, r ≤ #{e' ∈ E | v ∈ e'.val} := by
  simp [edgeBootstrapStep]

/-- Every infected edge set is contained in its one-step `r`-edge closure. -/
theorem subset_edgeBootstrapStep [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) (E : Finset G.edgeSet) :
    E ⊆ G.edgeBootstrapStep r E :=
  fun _ he ↦ mem_edgeBootstrapStep.mpr (Or.inl he)

/-- One-step `r`-edge bootstrap activation is monotone in the infected edge set. -/
theorem edgeBootstrapStep_mono_set [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) {E F : Finset G.edgeSet} (hEF : E ⊆ F) :
    G.edgeBootstrapStep r E ⊆ G.edgeBootstrapStep r F := by
  intro e he
  rcases mem_edgeBootstrapStep.mp he with heE | ⟨v, hv, hr⟩
  · exact mem_edgeBootstrapStep.mpr (Or.inl (hEF heE))
  · refine mem_edgeBootstrapStep.mpr (Or.inr ⟨v, hv, hr.trans (card_le_card ?_)⟩)
    intro e' he'
    simp only [mem_filter] at he' ⊢
    exact ⟨hEF he'.1, he'.2⟩

/-- Lowering the activation threshold `r` enlarges the one-step `r`-edge closure. -/
theorem edgeBootstrapStep_anti_radius [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (E : Finset G.edgeSet) :
    G.edgeBootstrapStep r₂ E ⊆ G.edgeBootstrapStep r₁ E := by
  intro e he
  rcases mem_edgeBootstrapStep.mp he with heE | ⟨v, hv, hr₂⟩
  · exact mem_edgeBootstrapStep.mpr (Or.inl heE)
  · exact mem_edgeBootstrapStep.mpr (Or.inr ⟨v, hv, hr.trans hr₂⟩)

/-- The full edge set is fixed by one-step `r`-edge bootstrap activation. -/
@[simp]
theorem edgeBootstrapStep_univ [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) :
    G.edgeBootstrapStep r Finset.univ = Finset.univ :=
  Finset.Subset.antisymm (subset_univ _) (subset_edgeBootstrapStep r Finset.univ)

/-- At threshold `r = 0`, every edge activates in a single step. -/
@[simp]
theorem edgeBootstrapStep_zero [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (E : Finset G.edgeSet) :
    G.edgeBootstrapStep 0 E = Finset.univ := by
  ext ⟨s, hs⟩
  simp only [mem_edgeBootstrapStep, zero_le, and_true, mem_univ, iff_true]
  refine Or.inr ?_
  induction s with
  | mk u v => exact ⟨u, Sym2.mem_mk_left u v⟩

/-- The set of edges infected after `t` steps of `r`-edge bootstrap percolation on `G` starting
from `E`. -/
@[expose]
def edgeBootstrapSet (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) (E : Finset G.edgeSet) : ℕ → Finset G.edgeSet
  | 0 => E
  | t + 1 => G.edgeBootstrapStep r (G.edgeBootstrapSet r E t)

/-- At time `t = 0`, `edgeBootstrapSet` equals the initial edge set `E`. -/
@[simp, grind =]
theorem edgeBootstrapSet_zero [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) (E : Finset G.edgeSet) :
    G.edgeBootstrapSet r E 0 = E := by rfl

/-- At time `t + 1`, `edgeBootstrapSet` applies `edgeBootstrapStep` to step `t`. -/
@[simp, grind =]
theorem edgeBootstrapSet_succ [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) (E : Finset G.edgeSet) (t : ℕ) :
    G.edgeBootstrapSet r E (t + 1) = G.edgeBootstrapStep r (G.edgeBootstrapSet r E t) := by rfl

/-- The infected edge set in `r`-edge bootstrap percolation grows monotonically in time. -/
theorem edgeBootstrapSet_mono_time [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) (E : Finset G.edgeSet) {s t : ℕ} (hst : s ≤ t) :
    G.edgeBootstrapSet r E s ⊆ G.edgeBootstrapSet r E t := by
  induction hst with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih => exact ih.trans (subset_edgeBootstrapStep r _)

/-- The initial edge set `E` remains infected at every time `t`. -/
theorem subset_edgeBootstrapSet [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) (E : Finset G.edgeSet) (t : ℕ) :
    E ⊆ G.edgeBootstrapSet r E t :=
  edgeBootstrapSet_mono_time r E (Nat.zero_le t)

/-- The `t`-step `r`-edge bootstrap closure is monotone in the initial edge set `E`. -/
theorem edgeBootstrapSet_mono_set [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) {E F : Finset G.edgeSet} (hEF : E ⊆ F) (t : ℕ) :
    G.edgeBootstrapSet r E t ⊆ G.edgeBootstrapSet r F t := by
  induction t with
  | zero => exact hEF
  | succ t ih => exact edgeBootstrapStep_mono_set r ih

/-- The `t`-step `r`-edge bootstrap closure is antitone in the threshold `r`. -/
theorem edgeBootstrapSet_anti_radius [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (E : Finset G.edgeSet) (t : ℕ) :
    G.edgeBootstrapSet r₂ E t ⊆ G.edgeBootstrapSet r₁ E t := by
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih =>
    exact (edgeBootstrapStep_anti_radius hr _).trans (edgeBootstrapStep_mono_set r₁ ih)

/-- Starting from `Finset.univ`, `r`-edge bootstrap percolation stays at `Finset.univ`. -/
@[simp]
theorem edgeBootstrapSet_univ [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) (t : ℕ) :
    G.edgeBootstrapSet r Finset.univ t = Finset.univ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Once `r`-edge bootstrap percolation reaches `Finset.univ`, it remains `Finset.univ` at all
later times. -/
theorem edgeBootstrapSet_eq_univ_of_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r : ℕ} {E : Finset G.edgeSet} {s t : ℕ} (hst : s ≤ t)
    (hs : G.edgeBootstrapSet r E s = Finset.univ) :
    G.edgeBootstrapSet r E t = Finset.univ :=
  Finset.Subset.antisymm (subset_univ _)
    (hs ▸ edgeBootstrapSet_mono_time r E hst)

/-- An edge subset `E` is `r`-edge percolating in `G` if `r`-edge bootstrap percolation started at
`E` eventually infects every edge of `G`. -/
@[expose]
def IsEdgePercolating (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) (E : Finset G.edgeSet) : Prop :=
  ∃ t : ℕ, G.edgeBootstrapSet r E t = Finset.univ

/-- Definitional expansion of `SimpleGraph.IsEdgePercolating`. -/
theorem isEdgePercolating_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) (E : Finset G.edgeSet) :
    G.IsEdgePercolating r E = ∃ t : ℕ, G.edgeBootstrapSet r E t = Finset.univ := rfl

/-- Logical characterization of `SimpleGraph.IsEdgePercolating`. -/
@[grind =]
theorem isEdgePercolating_iff [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r : ℕ} {E : Finset G.edgeSet} :
    G.IsEdgePercolating r E ↔ ∃ t : ℕ, G.edgeBootstrapSet r E t = Finset.univ :=
  Iff.rfl

/-- The full edge set `Finset.univ` is `r`-edge percolating for every `r`. -/
theorem isEdgePercolating_univ [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) :
    G.IsEdgePercolating r Finset.univ :=
  ⟨0, rfl⟩

/-- Every edge subset `E` is `0`-edge percolating. -/
theorem isEdgePercolating_zero [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (E : Finset G.edgeSet) :
    G.IsEdgePercolating 0 E :=
  ⟨1, by simp⟩

/-- Any superset of an `r`-edge percolating edge set is also `r`-edge percolating. -/
theorem IsEdgePercolating.mono [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r : ℕ} {E F : Finset G.edgeSet} (hE : G.IsEdgePercolating r E) (hEF : E ⊆ F) :
    G.IsEdgePercolating r F := by
  obtain ⟨t, ht⟩ := hE
  refine ⟨t, Finset.Subset.antisymm (subset_univ _) ?_⟩
  rw [← ht]
  exact edgeBootstrapSet_mono_set r hEF t

/-- An `r₂`-edge percolating set is also `r₁`-edge percolating whenever `r₁ ≤ r₂`. -/
theorem IsEdgePercolating.anti_radius [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r₁ r₂ : ℕ} {E : Finset G.edgeSet} (hE : G.IsEdgePercolating r₂ E) (hr : r₁ ≤ r₂) :
    G.IsEdgePercolating r₁ E := by
  obtain ⟨t, ht⟩ := hE
  refine ⟨t, Finset.Subset.antisymm (subset_univ _) ?_⟩
  rw [← ht]
  exact edgeBootstrapSet_anti_radius hr E t

/-- Graph isomorphisms commute with one-step `r`-edge bootstrap activation. -/
theorem Iso.map_edgeBootstrapStep [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (φ : G ≃g H) (r : ℕ) (E : Finset G.edgeSet) :
    (G.edgeBootstrapStep r E).map φ.mapEdgeSet.toEmbedding =
      H.edgeBootstrapStep r (E.map φ.mapEdgeSet.toEmbedding) := by
  ext f
  obtain ⟨e, rfl⟩ := φ.mapEdgeSet.surjective f
  simp only [mem_map, Function.Embedding.coeFn_mk, mem_edgeBootstrapStep, Iso.mapEdgeSet_apply,
    Hom.mapEdgeSet_coe, RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding, Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, hae⟩
    have ha_eq : a = e := φ.mapEdgeSet.injective hae
    subst a
    rcases ha with heE | ⟨v, hv, hr⟩
    · exact Or.inl ⟨e, heE, rfl⟩
    · refine Or.inr ⟨φ v, ⟨v, hv, rfl⟩, hr.trans (card_le_card_of_injOn (fun f' ↦ φ.mapEdgeSet f')
        (fun f' hf' ↦ ?_) (fun _ _ _ _ h ↦ φ.mapEdgeSet.injective h))⟩
      obtain ⟨hf'E, hv'⟩ := mem_filter.mp (Finset.mem_coe.mp hf')
      refine Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_map.mpr ⟨f', hf'E, rfl⟩, ?_⟩)
      simp only [Iso.mapEdgeSet_apply, Hom.mapEdgeSet_coe, RelEmbedding.coe_toRelHom,
        RelIso.coe_toRelEmbedding, Sym2.mem_map]
      exact ⟨v, hv', rfl⟩
  · rintro (⟨a, haE, hae⟩ | ⟨w, ⟨v, hv, rfl⟩, hr⟩)
    · have ha_eq : a = e := φ.mapEdgeSet.injective hae
      subst a
      exact ⟨e, Or.inl haE, rfl⟩
    · refine ⟨e, Or.inr ⟨v, hv, hr.trans (card_le_card_of_injOn (fun f' ↦ φ.mapEdgeSet.symm f')
        (fun f' hf' ↦ ?_) (fun _ _ _ _ h ↦ φ.mapEdgeSet.symm.injective h))⟩, rfl⟩
      obtain ⟨hf'E, hv'⟩ := mem_filter.mp (Finset.mem_coe.mp hf')
      obtain ⟨e', he', rfl⟩ := mem_map.mp hf'E
      dsimp only
      refine Finset.mem_coe.mpr (mem_filter.mpr ⟨?_, ?_⟩)
      · simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
        exact he'
      · obtain ⟨u, hu_eq⟩ := hv'
        have hmem_map : φ v ∈ e'.val.map φ := by
          change φ v ∈ (φ.mapEdgeSet.toEmbedding e').val
          rw [hu_eq]
          exact Sym2.mem_mk_left _ _
        obtain ⟨a, ha_mem, ha_eq⟩ := Sym2.mem_map.mp hmem_map
        have hav : a = v := φ.injective ha_eq
        rw [← hav]
        simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
        exact ha_mem

/-- Graph isomorphisms commute with `t`-step `r`-edge bootstrap closures. -/
theorem Iso.map_edgeBootstrapSet [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (φ : G ≃g H) (r : ℕ) (E : Finset G.edgeSet) (t : ℕ) :
    (G.edgeBootstrapSet r E t).map φ.mapEdgeSet.toEmbedding =
      H.edgeBootstrapSet r (E.map φ.mapEdgeSet.toEmbedding) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [φ.map_edgeBootstrapStep, ih]

/-- Graph isomorphisms preserve `r`-edge percolating edge sets. -/
theorem Iso.isEdgePercolating_iff [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (φ : G ≃g H) {r : ℕ} {E : Finset G.edgeSet} :
    H.IsEdgePercolating r (E.map φ.mapEdgeSet.toEmbedding) ↔ G.IsEdgePercolating r E := by
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
  · ext e
    have hmem : φ.mapEdgeSet e ∈ (G.edgeBootstrapSet r E t).map φ.mapEdgeSet.toEmbedding := by
      rw [φ.map_edgeBootstrapSet, ht]
      exact mem_univ _
    simp only [mem_map, Function.Embedding.coeFn_mk] at hmem
    obtain ⟨e', he', he'e⟩ := hmem
    have heq : e' = e := φ.mapEdgeSet.injective he'e
    subst heq
    simp [he']
  · rw [← φ.map_edgeBootstrapSet, ht]
    ext f
    obtain ⟨e, rfl⟩ := φ.mapEdgeSet.surjective f
    simp

/-- The `r`-edge bootstrap percolation number `m_r(G)` of a finite simple graph `G`: the minimum
cardinality of an `r`-edge percolating subset of `G.edgeSet`. -/
noncomputable def edgePercolationNum (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ E : Finset G.edgeSet, E.card = n ∧ G.IsEdgePercolating r E}

/-- Definitional expansion of `SimpleGraph.edgePercolationNum`. -/
theorem edgePercolationNum_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) :
    G.edgePercolationNum r =
      sInf {n : ℕ | ∃ E : Finset G.edgeSet, E.card = n ∧ G.IsEdgePercolating r E} := by rfl

private lemma edgePercolationSet_nonempty [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) :
    {n : ℕ | ∃ E : Finset G.edgeSet, E.card = n ∧ G.IsEdgePercolating r E}.Nonempty :=
  ⟨Fintype.card G.edgeSet, Finset.univ, card_univ, isEdgePercolating_univ r⟩

/-- There exists an `r`-edge percolating edge set of cardinality equal to
`G.edgePercolationNum r`. -/
theorem exists_eq_edgePercolationNum [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) :
    ∃ E : Finset G.edgeSet, E.card = G.edgePercolationNum r ∧ G.IsEdgePercolating r E :=
  Nat.sInf_mem (edgePercolationSet_nonempty (G := G) r)

/-- There exists an `r`-edge percolating edge set of cardinality at most
`G.edgePercolationNum r`. -/
theorem exists_le_edgePercolationNum [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) :
    ∃ E : Finset G.edgeSet, E.card ≤ G.edgePercolationNum r ∧ G.IsEdgePercolating r E := by
  obtain ⟨E, hcard, hE⟩ := exists_eq_edgePercolationNum (G := G) r
  exact ⟨E, hcard.le, hE⟩

/-- Any `r`-edge percolating edge set has cardinality at least `G.edgePercolationNum r`. -/
theorem edgePercolationNum_le_of_isEdgePercolating
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r : ℕ} {E : Finset G.edgeSet} (hE : G.IsEdgePercolating r E) :
    G.edgePercolationNum r ≤ E.card :=
  Nat.sInf_le ⟨E, rfl, hE⟩

/-- The `r`-edge percolation number is at most `Fintype.card G.edgeSet`. -/
theorem edgePercolationNum_le_card [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) :
    G.edgePercolationNum r ≤ Fintype.card G.edgeSet := by
  simpa using edgePercolationNum_le_of_isEdgePercolating
    (isEdgePercolating_univ (G := G) r)

/-- The `r`-edge percolation number is at most `#G.edgeFinset`. -/
theorem edgePercolationNum_le_card_edgeFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (r : ℕ) :
    G.edgePercolationNum r ≤ (G.edgeFinset).card := by
  rw [G.edgeFinset_card]
  exact edgePercolationNum_le_card (G := G) r

/-- The `r`-edge percolation number is monotone in the activation threshold `r`. -/
theorem edgePercolationNum_anti_radius [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    G.edgePercolationNum r₁ ≤ G.edgePercolationNum r₂ := by
  obtain ⟨E, hcard, hE⟩ := exists_eq_edgePercolationNum (G := G) r₂
  rw [← hcard]
  exact edgePercolationNum_le_of_isEdgePercolating (hE.anti_radius hr)

/-- At threshold `r = 0`, the `r`-edge percolation number vanishes. -/
@[simp]
theorem edgePercolationNum_zero [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    G.edgePercolationNum 0 = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using edgePercolationNum_le_of_isEdgePercolating
      (isEdgePercolating_zero (G := G) ∅)

/-- Isomorphic finite simple graphs have equal `r`-edge percolation numbers. -/
theorem Iso.edgePercolationNum_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj] (φ : G ≃g H) (r : ℕ) :
    G.edgePercolationNum r = H.edgePercolationNum r := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hcard, hF⟩ := exists_eq_edgePercolationNum (G := H) r
    have hmap : (F.map φ.mapEdgeSet.symm.toEmbedding).map φ.mapEdgeSet.toEmbedding = F := by
      ext f
      simp only [mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨x, ⟨f', hf', h1⟩, h2⟩ ↦ ?_,
        fun hf ↦ ⟨φ.mapEdgeSet.symm f, ⟨f, hf, rfl⟩, φ.mapEdgeSet.apply_symm_apply f⟩⟩
      have hf'f : f' = f := by
        rw [← h2, ← h1, φ.mapEdgeSet.apply_symm_apply]
      exact hf'f ▸ hf'
    have hG : G.IsEdgePercolating r (F.map φ.mapEdgeSet.symm.toEmbedding) := by
      apply φ.isEdgePercolating_iff.mp
      rwa [hmap]
    simpa [hcard] using edgePercolationNum_le_of_isEdgePercolating hG
  · obtain ⟨E, hcard, hE⟩ := exists_eq_edgePercolationNum (G := G) r
    have hH : H.IsEdgePercolating r (E.map φ.mapEdgeSet.toEmbedding) :=
      φ.isEdgePercolating_iff.mpr hE
    simpa [hcard] using edgePercolationNum_le_of_isEdgePercolating hH

end EdgeBootstrap

section DoubleCoverBound

variable {V : Type*} {G : SimpleGraph V}

private def doubleLift [DecidableEq V] (S : Finset V) : Finset (V ⊕ V) :=
  S.map Function.Embedding.inl ∪ S.map Function.Embedding.inr

private lemma card_doubleLift [DecidableEq V] (S : Finset V) :
    (doubleLift S).card = 2 * S.card := by
  have hdisj : Disjoint (S.map Function.Embedding.inl) (S.map Function.Embedding.inr) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx₁ hx₂
    simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx₁ hx₂
    rcases hx₁ with ⟨u, _, rfl⟩
    rcases hx₂ with ⟨v, _, h⟩
    cases h
  rw [doubleLift, card_union_of_disjoint hdisj, card_map, card_map, two_mul]

private lemma doubleLift_univ [Fintype V] [DecidableEq V] :
    doubleLift (Finset.univ : Finset V) = Finset.univ := by
  ext (v | v) <;> simp [doubleLift]

private lemma doubleLift_neighborBootstrapSet_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (S : Finset V) (t : ℕ) :
    doubleLift (G.neighborBootstrapSet r S t) ⊆
      G.bipartiteDoubleCover.neighborBootstrapSet r (doubleLift S) t := by
  classical
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih =>
    intro x hx
    simp only [doubleLift, mem_union, mem_map, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hx
    rcases hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rcases mem_neighborBootstrapStep.mp hv with hvA | hr
      · exact subset_neighborBootstrapStep r _ (ih (by simp [doubleLift, hvA]))
      · refine mem_neighborBootstrapStep.mpr (Or.inr (hr.trans (card_le_card_of_injOn
          (fun w ↦ Sum.inr w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Sum.inr.inj h))))
        obtain ⟨hwA, hadj⟩ := mem_filter.mp (Finset.mem_coe.mp hw)
        exact Finset.mem_coe.mpr (mem_filter.mpr ⟨ih (by simp [doubleLift, hwA]), hadj⟩)
    · rcases mem_neighborBootstrapStep.mp hv with hvA | hr
      · exact subset_neighborBootstrapStep r _ (ih (by simp [doubleLift, hvA]))
      · refine mem_neighborBootstrapStep.mpr (Or.inr (hr.trans (card_le_card_of_injOn
          (fun w ↦ Sum.inl w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Sum.inl.inj h))))
        obtain ⟨hwA, hadj⟩ := mem_filter.mp (Finset.mem_coe.mp hw)
        exact Finset.mem_coe.mpr (mem_filter.mpr ⟨ih (by simp [doubleLift, hwA]), hadj⟩)

/-- The `r`-neighbor bootstrap percolation number of the bipartite double cover of `G` is at
most twice the `r`-neighbor bootstrap percolation number of `G`. -/
theorem neighborPercolationNum_bipartiteDoubleCover_le [Fintype V] [DecidableEq V] (r : ℕ) :
    G.bipartiteDoubleCover.neighborPercolationNum r ≤ 2 * G.neighborPercolationNum r := by
  obtain ⟨S, hcard, ⟨t, ht⟩⟩ := exists_eq_neighborPercolationNum (G := G) r
  have hperc : G.bipartiteDoubleCover.IsNeighborPercolating r (doubleLift S) := by
    refine ⟨t, Finset.Subset.antisymm (subset_univ _) ?_⟩
    rw [← doubleLift_univ, ← ht]
    exact doubleLift_neighborBootstrapSet_subset G r S t
  calc
    G.bipartiteDoubleCover.neighborPercolationNum r ≤ (doubleLift S).card :=
      neighborPercolationNum_le_of_isNeighborPercolating hperc
    _ = 2 * S.card := card_doubleLift S
    _ = 2 * G.neighborPercolationNum r := by rw [hcard]

end DoubleCoverBound

section VertexEdgeComparison

variable {V : Type*} {G : SimpleGraph V}

private noncomputable def chosenIncidentEdges (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) (v : V) : Finset G.edgeSet :=
  if h : r ≤ #(Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.val) then
    (Finset.exists_subset_card_eq h).choose
  else
    Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.val

private lemma chosenIncidentEdges_subset (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) (v : V) :
    chosenIncidentEdges G r v ⊆ Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.val := by
  unfold chosenIncidentEdges
  split_ifs with h
  · exact (Finset.exists_subset_card_eq h).choose_spec.1
  · exact Finset.Subset.refl _

private lemma card_chosenIncidentEdges_le (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) (v : V) :
    (chosenIncidentEdges G r v).card ≤ r := by
  unfold chosenIncidentEdges
  split_ifs with h
  · exact (Finset.exists_subset_card_eq h).choose_spec.2.le
  · omega

private lemma card_chosenIncidentEdges_eq_of_le (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {r : ℕ} {v : V}
    (h : r ≤ #(Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.val)) :
    (chosenIncidentEdges G r v).card = r := by
  unfold chosenIncidentEdges
  split_ifs
  exact (Finset.exists_subset_card_eq h).choose_spec.2

private lemma incident_mem_edgeBootstrapSet_succ (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) (S : Finset V) (t : ℕ)
    {e : G.edgeSet} {v : V} (hv : v ∈ G.neighborBootstrapSet r S t) (hve : v ∈ e.val) :
    e ∈ G.edgeBootstrapSet r (S.biUnion (chosenIncidentEdges G r)) (t + 1) := by
  induction t generalizing v e with
  | zero =>
    rw [neighborBootstrapSet_zero] at hv
    by_cases hr : r ≤ #(Finset.univ.filter fun f : G.edgeSet ↦ v ∈ f.val)
    · refine mem_edgeBootstrapStep.mpr (Or.inr ⟨v, hve, ?_⟩)
      calc
        r = (chosenIncidentEdges G r v).card := (card_chosenIncidentEdges_eq_of_le G hr).symm
        _ ≤ #{f ∈ S.biUnion (chosenIncidentEdges G r) | v ∈ f.val} := by
          refine card_le_card fun f hf ↦ ?_
          simp only [mem_filter, mem_biUnion]
          exact ⟨⟨v, hv, hf⟩, (mem_filter.mp (chosenIncidentEdges_subset G r v hf)).2⟩
    · have he : e ∈ chosenIncidentEdges G r v := by
        unfold chosenIncidentEdges
        split_ifs
        simp [hve]
      exact subset_edgeBootstrapStep r _ (mem_biUnion.mpr ⟨v, hv, he⟩)
  | succ t ih =>
    rcases mem_neighborBootstrapStep.mp hv with hvt | hr
    · exact subset_edgeBootstrapStep r _ (ih hvt hve)
    · refine mem_edgeBootstrapStep.mpr (Or.inr ⟨v, hve, hr.trans (card_le_card_of_injOn
        (fun w ↦ if hadj : G.Adj v w then (⟨s(v, w), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) else e)
        (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_))⟩)
      · obtain ⟨hw_mem, hw_adj⟩ := mem_filter.mp (Finset.mem_coe.mp hw)
        dsimp only
        split_ifs
        exact Finset.mem_coe.mpr (mem_filter.mpr ⟨ih hw_mem (Sym2.mem_mk_right v w),
          Sym2.mem_mk_left v w⟩)
      · obtain ⟨_, hw₁_adj⟩ := mem_filter.mp (Finset.mem_coe.mp hw₁)
        obtain ⟨_, hw₂_adj⟩ := mem_filter.mp (Finset.mem_coe.mp hw₂)
        dsimp only at heq
        split_ifs at heq
        have hmk : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hmk with ⟨_, h2⟩ | ⟨_, h1⟩
        · exact h2
        · exact False.elim (G.ne_of_adj hw₁_adj h1.symm)

/-- The `r`-edge bootstrap percolation number of `G` is at most `r` times the `r`-neighbor
bootstrap percolation number of `G`. -/
theorem edgePercolationNum_le_mul_neighborPercolationNum
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) :
    G.edgePercolationNum r ≤ r * G.neighborPercolationNum r := by
  obtain ⟨S, hcard, ⟨t, ht⟩⟩ := exists_eq_neighborPercolationNum (G := G) r
  set E₀ : Finset G.edgeSet := S.biUnion (chosenIncidentEdges G r)
  have hE₀_card : E₀.card ≤ r * S.card := by
    calc
      E₀.card ≤ ∑ v ∈ S, (chosenIncidentEdges G r v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ S, r := sum_le_sum fun v _ ↦ card_chosenIncidentEdges_le G r v
      _ = S.card * r := by simp
      _ = r * S.card := Nat.mul_comm _ _
  have hperc : G.IsEdgePercolating r E₀ := by
    refine ⟨t + 1, Finset.Subset.antisymm (subset_univ _) ?_⟩
    rintro ⟨s, hs⟩ _
    induction s with
    | mk u v =>
      have hu : u ∈ G.neighborBootstrapSet r S t := by
        rw [ht]
        exact mem_univ u
      exact incident_mem_edgeBootstrapSet_succ G r S t hu (Sym2.mem_mk_left u v)
  calc
    G.edgePercolationNum r ≤ E₀.card := edgePercolationNum_le_of_isEdgePercolating hperc
    _ ≤ r * S.card := hE₀_card
    _ = r * G.neighborPercolationNum r := by rw [hcard]

/-- Real-division form of `SimpleGraph.edgePercolationNum_le_mul_neighborPercolationNum` for
positive thresholds `r > 0`. -/
theorem edgePercolationNum_div_le_neighborPercolationNum
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r) :
    (G.edgePercolationNum r : ℝ) / r ≤ G.neighborPercolationNum r := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [div_le_iff₀ hr_pos, mul_comm]
  exact_mod_cast edgePercolationNum_le_mul_neighborPercolationNum (G := G) r

private lemma exists_sym2_eq_mk_of_mem {α : Type*} {s : Sym2 α} {v : α} (hv : v ∈ s) :
    ∃ w : α, s = s(v, w) := by
  induction s with
  | mk a b =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨b, rfl⟩
    · exact ⟨a, Sym2.eq_swap⟩

private noncomputable def sym2OtherEnd {α : Type*} {s : Sym2 α} {v : α} (hv : v ∈ s) : α :=
  (exists_sym2_eq_mk_of_mem hv).choose

private lemma sym2_eq_mk_otherEnd {α : Type*} {s : Sym2 α} {v : α} (hv : v ∈ s) :
    s = s(v, sym2OtherEnd hv) :=
  (exists_sym2_eq_mk_of_mem hv).choose_spec

private noncomputable def pickEdgeEndpoint {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) : V :=
  (Quot.out e.val).1

private lemma pickEdgeEndpoint_mem {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    pickEdgeEndpoint e ∈ e.val := by
  unfold pickEdgeEndpoint
  have hq : s((Quot.out e.val).1, (Quot.out e.val).2) = e.val := Quot.out_eq e.val
  have hm : (Quot.out e.val).1 ∈ s((Quot.out e.val).1, (Quot.out e.val).2) := Sym2.mem_mk_left _ _
  rwa [hq] at hm

/-- The `r`-neighbor bootstrap percolation number of `G` is at most the `r`-edge bootstrap
percolation number of `G` plus the number of vertices of degree strictly less than `r`. -/
theorem neighborPercolationNum_le_edgePercolationNum_add_card
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) :
    G.neighborPercolationNum r ≤ G.edgePercolationNum r + #{v : V | G.degree v < r} := by
  obtain ⟨E, hcard, ⟨T, hT⟩⟩ := exists_eq_edgePercolationNum (G := G) r
  let L : Finset V := Finset.univ.filter fun v : V ↦ G.degree v < r
  let S₀ : Finset V := E.image pickEdgeEndpoint ∪ L
  have hS₀_card : S₀.card ≤ E.card + L.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  obtain ⟨t_fix, hfix⟩ := exists_neighborBootstrapStep_eq (G := G) r S₀
  set S_inf : Finset V := G.neighborBootstrapSet r S₀ t_fix
  have hL_sub : L ⊆ S_inf :=
    (subset_union_right (s₁ := E.image pickEdgeEndpoint)).trans
      (subset_neighborBootstrapSet r S₀ t_fix)
  have hE_covered : ∀ t : ℕ, ∀ e ∈ G.edgeBootstrapSet r E t, ∃ v ∈ e.val, v ∈ S_inf := by
    intro t
    induction t with
    | zero =>
      intro e he
      refine ⟨pickEdgeEndpoint e, pickEdgeEndpoint_mem e, ?_⟩
      exact subset_neighborBootstrapSet r S₀ t_fix (mem_union_left _ (mem_image_of_mem _ he))
    | succ t ih =>
      intro e he
      rcases mem_edgeBootstrapStep.mp he with het | ⟨v, hv, hr⟩
      · exact ih e het
      · by_cases hvS : v ∈ S_inf
        · exact ⟨v, hv, hvS⟩
        · exfalso
          have hlt : #{w ∈ S_inf | G.Adj v w} < r := by
            by_contra hge
            push Not at hge
            have hv_in : v ∈ G.neighborBootstrapStep r S_inf :=
              mem_neighborBootstrapStep.mpr (Or.inr hge)
            rw [hfix] at hv_in
            exact hvS hv_in
          have hle : #{e' ∈ G.edgeBootstrapSet r E t | v ∈ e'.val} ≤
              #{w ∈ S_inf | G.Adj v w} := by
            refine card_le_card_of_injOn (fun e' ↦ if hv' : v ∈ e'.val then sym2OtherEnd hv' else v)
              (fun e' he' ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
            · obtain ⟨he'_mem, hv'⟩ := mem_filter.mp (Finset.mem_coe.mp he')
              dsimp only
              split_ifs
              set w := sym2OtherEnd hv'
              have he'_eq : e'.val = s(v, w) := sym2_eq_mk_otherEnd hv'
              have hadj : G.Adj v w := G.mem_edgeSet.mp (he'_eq ▸ e'.property)
              obtain ⟨u, hu_mem, hu_S⟩ := ih e' he'_mem
              rw [he'_eq] at hu_mem
              rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
              · exact False.elim (hvS hu_S)
              · exact Finset.mem_coe.mpr (mem_filter.mpr ⟨hu_S, hadj⟩)
            · obtain ⟨_, hv₁⟩ := mem_filter.mp (Finset.mem_coe.mp he₁)
              obtain ⟨_, hv₂⟩ := mem_filter.mp (Finset.mem_coe.mp he₂)
              dsimp only at heq
              split_ifs at heq
              apply Subtype.ext
              rw [sym2_eq_mk_otherEnd hv₁, sym2_eq_mk_otherEnd hv₂, heq]
          omega
  have hS_inf_univ : S_inf = Finset.univ := by
    refine Finset.Subset.antisymm (subset_univ _) fun v _ ↦ ?_
    by_contra hvS
    have hdeg_ge : r ≤ G.degree v := by
      by_contra hdeg_lt
      push Not at hdeg_lt
      exact hvS (hL_sub (by simp [L, hdeg_lt]))
    have hnbr_sub : G.neighborFinset v ⊆ Finset.univ.filter fun w ↦ w ∈ S_inf ∧ G.Adj v w := by
      intro w hw
      rw [mem_neighborFinset] at hw
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, hw⟩
      have he_univ : (⟨s(v, w), G.mem_edgeSet.mpr hw⟩ : G.edgeSet) ∈
          G.edgeBootstrapSet r E T := by
        rw [hT]
        exact mem_univ _
      obtain ⟨u, hu_mem, hu_S⟩ := hE_covered T _ he_univ
      rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
      · exact False.elim (hvS hu_S)
      · exact hu_S
    have hcount : r ≤ #{w ∈ S_inf | G.Adj v w} := by
      calc
        r ≤ G.degree v := hdeg_ge
        _ = #(G.neighborFinset v) := (G.card_neighborFinset_eq_degree v).symm
        _ ≤ #(Finset.univ.filter fun w ↦ w ∈ S_inf ∧ G.Adj v w) := card_le_card hnbr_sub
        _ = #{w ∈ S_inf | G.Adj v w} := by
          congr 1
          ext w
          simp
    have hv_in : v ∈ G.neighborBootstrapStep r S_inf :=
      mem_neighborBootstrapStep.mpr (Or.inr hcount)
    rw [hfix] at hv_in
    exact hvS hv_in
  have hperc : G.IsNeighborPercolating r S₀ := ⟨t_fix, hS_inf_univ⟩
  calc
    G.neighborPercolationNum r ≤ S₀.card := neighborPercolationNum_le_of_isNeighborPercolating hperc
    _ ≤ E.card + L.card := hS₀_card
    _ = G.edgePercolationNum r + #{v : V | G.degree v < r} := by rw [hcard]

end VertexEdgeComparison

section ConcreteWitnesses

variable {V : Type*}

/-- In the edgeless simple graph `⊥` on a finite vertex type, the `r`-neighbor percolation number
for `r ≥ 1` equals `Fintype.card V`. -/
theorem neighborPercolationNum_bot [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) :
    (⊥ : SimpleGraph V).neighborPercolationNum r = Fintype.card V := by
  refine le_antisymm (neighborPercolationNum_le_card r) ?_
  obtain ⟨S, hcard, ⟨t, ht⟩⟩ := exists_eq_neighborPercolationNum (G := (⊥ : SimpleGraph V)) r
  have hstep : ∀ A : Finset V, (⊥ : SimpleGraph V).neighborBootstrapStep r A = A := fun A ↦ by
    ext v
    simp only [mem_neighborBootstrapStep, bot_adj, filter_false, card_empty, or_iff_left_iff_imp]
    omega
  have hset : ∀ s : ℕ, (⊥ : SimpleGraph V).neighborBootstrapSet r S s = S := fun s ↦ by
    induction s with | zero => rfl | succ s ih => simp [hstep, ih]
  rw [hset] at ht; rw [← hcard, ht, card_univ]

/-- In the edgeless simple graph `⊥` on a finite vertex type, the `r`-edge percolation number
vanishes for every `r`. -/
theorem edgePercolationNum_bot [Fintype V] [DecidableEq V] (r : ℕ) :
    (⊥ : SimpleGraph V).edgePercolationNum r = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hle := edgePercolationNum_le_card (G := (⊥ : SimpleGraph V)) r
  have h0 : Fintype.card (⊥ : SimpleGraph V).edgeSet = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun e ↦ by simpa using e.property⟩
  have heq : @Fintype.card _ (⊥ : SimpleGraph V).fintypeEdgeSet =
      Fintype.card (⊥ : SimpleGraph V).edgeSet := by congr 1; exact Subsingleton.elim _ _
  omega

/-- The `2`-neighbor percolation number of the edgeless graph on `3` vertices is `3`. -/
theorem neighborPercolationNum_bot_fin_three :
    neighborPercolationNum (⊥ : SimpleGraph (Fin 3)) 2 = 3 := by
  simpa using neighborPercolationNum_bot (V := Fin 3) (by decide : 1 ≤ 2)

/-- The `2`-edge percolation number of the edgeless graph on `3` vertices is `0`. -/
theorem edgePercolationNum_bot_fin_three :
    edgePercolationNum (⊥ : SimpleGraph (Fin 3)) 2 = 0 :=
  edgePercolationNum_bot (V := Fin 3) 2

/-- The `2`-neighbor percolation number of the complete graph `K_3` on `3` vertices is `2`. -/
theorem neighborPercolationNum_top_fin_three :
    neighborPercolationNum (⊤ : SimpleGraph (Fin 3)) 2 = 2 := by
  refine le_antisymm ?_ ?_
  · have hperc : (⊤ : SimpleGraph (Fin 3)).IsNeighborPercolating 2 ({0, 1} : Finset (Fin 3)) := by
      refine ⟨1, ?_⟩; ext v
      simp only [neighborBootstrapSet_succ, neighborBootstrapSet_zero, mem_neighborBootstrapStep,
        mem_univ, iff_true]
      fin_cases v <;> decide
    simpa using neighborPercolationNum_le_of_isNeighborPercolating hperc
  · obtain ⟨S, hcard, ⟨t, ht⟩⟩ :=
      exists_eq_neighborPercolationNum (G := (⊤ : SimpleGraph (Fin 3))) 2
    by_contra hlt; push Not at hlt
    have hstep : ∀ A : Finset (Fin 3), A.card ≤ 1 →
        (⊤ : SimpleGraph (Fin 3)).neighborBootstrapStep 2 A = A := fun A hA ↦ by
      ext v; simp only [mem_neighborBootstrapStep, or_iff_left_iff_imp]; intro hr
      have hle : #{w ∈ A | (⊤ : SimpleGraph (Fin 3)).Adj v w} ≤ A.card := card_filter_le _ _
      omega
    have hset : ∀ s : ℕ, (⊤ : SimpleGraph (Fin 3)).neighborBootstrapSet 2 S s = S := fun s ↦ by
      induction s with
      | zero => rfl
      | succ s ih => rw [neighborBootstrapSet_succ, ih, hstep S (by omega)]
    rw [hset] at ht; have h3 : S.card = 3 := by rw [ht]; decide
    omega

/-- The `2`-edge percolation number of the complete graph `K_3` on `3` vertices is `3`. -/
theorem edgePercolationNum_top_fin_three :
    edgePercolationNum (⊤ : SimpleGraph (Fin 3)) 2 = 3 := by
  refine le_antisymm ?_ ?_
  · calc
      edgePercolationNum (⊤ : SimpleGraph (Fin 3)) 2 ≤
          #(⊤ : SimpleGraph (Fin 3)).edgeFinset := edgePercolationNum_le_card_edgeFinset 2
      _ = 3 := by decide
  · obtain ⟨E, hcard, ⟨t, ht⟩⟩ := exists_eq_edgePercolationNum (G := (⊤ : SimpleGraph (Fin 3))) 2
    by_contra hlt; push Not at hlt
    have hstep : ∀ F : Finset (⊤ : SimpleGraph (Fin 3)).edgeSet, F.card ≤ 2 →
        (⊤ : SimpleGraph (Fin 3)).edgeBootstrapStep 2 F = F := fun F hF ↦ by
      ext e
      simp only [mem_edgeBootstrapStep, or_iff_left_iff_imp]
      rintro ⟨v, hv, hr⟩; by_contra heF
      have hsub : insert e {e' ∈ F | v ∈ e'.val} ⊆
          Finset.univ.filter fun e' : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦ v ∈ e'.val := by
        intro f hf; rcases mem_insert.mp hf with rfl | hf'
        · exact mem_filter.mpr ⟨mem_univ _, hv⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf').2⟩
      have he_notMem : e ∉ {e' ∈ F | v ∈ e'.val} := fun h ↦ heF (mem_filter.mp h).1
      have hdeg_all : ∀ u : Fin 3,
          #(Finset.univ.filter fun e' : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦ u ∈ e'.val) = 2 := by
        decide
      have hcard_ins := card_le_card hsub
      rw [card_insert_of_notMem he_notMem, hdeg_all v] at hcard_ins; omega
    have hset : ∀ s : ℕ, (⊤ : SimpleGraph (Fin 3)).edgeBootstrapSet 2 E s = E := fun s ↦ by
      induction s with
      | zero => rfl
      | succ s ih => rw [edgeBootstrapSet_succ, ih, hstep E (by omega)]
    rw [hset] at ht; have h3 : E.card = 3 := by rw [ht]; decide
    omega

end ConcreteWitnesses

end SimpleGraph
