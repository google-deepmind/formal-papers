module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find

/-!
# Iteration Number of Color Refinement and Long-Refinement Graphs

This module develops the iteration-count theory of the color refinement (1-dimensional
Weisfeiler–Leman) algorithm on finite simple graphs under standard Lean axioms.

The *iteration number* of a finite simple graph `G` with initial coloring `χ₀` is the least round
`n` at which the partition into color classes stabilizes (`Setoid.ker` stops changing). For the
constant initial coloring, this number is at most `|V| - 1`; graphs attaining `|V| - 1` are called
*long-refinement graphs*. We prove invariance of color-refinement partitions and iteration numbers
under graph complementation, and establish the fundamental structural properties of
long-refinement graphs: step-by-step block growth, discreteness of the stable partition,
triviality of the automorphism group, two-element degree set, connectedness, nonexistence for
orders `2` and `3`, and absence of examples of maximum degree at most `2`.

## Main definitions

* `PaperLib.SimpleGraph.refinementIteration`: the least round at which color refinement from `χ₀`
  stabilizes.
* `PaperLib.SimpleGraph.uncoloredRefinementIteration`: the color-refinement iteration number
  from a constant initial coloring.
* `PaperLib.SimpleGraph.IsLongRefinement`: predicate that uncolored color refinement takes
  `|V| - 1` rounds (`uncoloredRefinementIteration + 1 = Fintype.card V`).

## Main results

* `PaperLib.SimpleGraph.refinementIteration_le_card_sub_blocks`: color refinement stabilizes in at
  most `|V| - k₀` rounds, where `k₀` is the initial number of color classes.
* `PaperLib.SimpleGraph.ker_refinementColoring_compl`,
  `PaperLib.SimpleGraph.refinementIteration_compl`,
  `PaperLib.SimpleGraph.isLongRefinement_compl_iff`: color-refinement partitions, iteration numbers,
  and the long-refinement property are invariant under graph complementation.
* `PaperLib.SimpleGraph.isLongRefinement_iff_blocks_ker`: a graph is a long-refinement graph iff
  it is nonempty and round `i` has exactly `i + 1` color classes for every `i < |V|`.
* `PaperLib.SimpleGraph.IsLongRefinement.card_image_degree_eq_two`: every long-refinement graph of
  order at least `2` has exactly two distinct vertex degrees.
* `PaperLib.SimpleGraph.IsLongRefinement.connected`: every long-refinement graph of order at least
  `2` is connected.
* `PaperLib.SimpleGraph.not_isLongRefinement_of_maxDegree_le_two`: no graph of order at least `2`
  and maximum degree at most `2` is a long-refinement graph.

## References

* S. Kiefer and B. D. McKay, *The Iteration Number of Colour Refinement*, 47th International
  Colloquium on Automata, Languages, and Programming (ICALP 2020), LIPIcs 168, 73:1–73:19 (2020),
  doi:10.4230/LIPIcs.ICALP.2020.73.
* S. Kiefer and T. D. de Mel, *A Classification of Long-Refinement Graphs for Colour Refinement*,
  arXiv:2510.20802 (2025).

## Tags

color refinement, Weisfeiler-Leman, equitable partition, iteration number, long-refinement graph
-/

public section

open Finset

namespace PaperLib.SimpleGraph

section SetPartitionBlocks

variable {α : Type*}

/-- The number of blocks (equivalence classes) of a partition `s : Setoid α`. -/
@[expose] noncomputable def blocks (s : Setoid α) : ℕ :=
  Nat.card (Quotient s)

theorem blocks_bot : blocks (⊥ : Setoid α) = Nat.card α :=
  Nat.card_congr Setoid.quotientBotEquiv

theorem blocks_eq_one_iff [Nonempty α] {s : Setoid α} : blocks s = 1 ↔ s = ⊤ := by
  have : Nonempty (Quotient s) := ⟨Quotient.mk s (Classical.arbitrary α)⟩
  rw [blocks, Nat.card_eq_one_iff_unique, ← Quotient.subsingleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩

theorem blocks_le_of_le [Finite α] {r s : Setoid α} (h : r ≤ s) : blocks s ≤ blocks r :=
  Nat.card_le_card_of_surjective (Setoid.map_of_le h) (Quot.map_surjective h Function.surjective_id)

theorem eq_of_le_of_blocks_eq [Finite α] {r s : Setoid α} (h : r ≤ s)
    (hb : blocks r = blocks s) : r = s := by
  have hinj : Function.Injective (Setoid.map_of_le h) :=
    (Function.Surjective.bijective_of_nat_card_le
      (Quot.map_surjective h Function.surjective_id) hb.le).1
  refine le_antisymm h fun a b hab ↦ ?_
  exact Quotient.exact (hinj (Quotient.sound hab : Quotient.mk s a = Quotient.mk s b))

theorem blocks_lt_of_lt [Finite α] {r s : Setoid α} (h : r < s) : blocks s < blocks r :=
  (blocks_le_of_le h.le).lt_of_ne fun hb ↦ h.ne (eq_of_le_of_blocks_eq h.le hb.symm)

theorem blocks_le_card [Finite α] (s : Setoid α) : blocks s ≤ Nat.card α :=
  blocks_bot (α := α) ▸ blocks_le_of_le bot_le

theorem blocks_ker {β : Type*} (f : α → β) : blocks (Setoid.ker f) = Nat.card (Set.range f) :=
  Nat.card_congr (Setoid.quotientKerEquivRange f)

end SetPartitionBlocks

end PaperLib.SimpleGraph

namespace SimpleGraph

/-- The colors of round `n` of color refinement started from colors in `α`. -/
@[expose] def RefinementColor (α : Type*) : ℕ → Type _
  | 0 => α
  | n + 1 => RefinementColor α n × Multiset (RefinementColor α n)

instance RefinementColor.instDecidableEq {α : Type*} [DecidableEq α] :
    (n : ℕ) → DecidableEq (RefinementColor α n)
  | 0 => inferInstanceAs (DecidableEq α)
  | n + 1 =>
    haveI := RefinementColor.instDecidableEq (α := α) n
    inferInstanceAs (DecidableEq (RefinementColor α n × Multiset (RefinementColor α n)))

variable {V W α β γ : Type*}

private theorem multiset_map_eq_of_ker_le {f : α → β} {g : α → γ}
    (h : Setoid.ker f ≤ Setoid.ker g) {s t : Multiset α} (hst : s.map f = t.map f) :
    s.map g = t.map g := by
  have hfg : g.FactorsThrough f := fun _ _ hab ↦ h hab
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a⟩⟩
  · rw [Multiset.eq_zero_of_forall_notMem (s := s) (fun x _ ↦ hα.elim x),
      Multiset.eq_zero_of_forall_notMem (s := t) (fun x _ ↦ hα.elim x)]
  · rw [← hfg.extend_comp (fun _ ↦ g a), ← Multiset.map_map, ← Multiset.map_map, hst]

/-- One round of color refinement. -/
def refineColoring (G : SimpleGraph V) [G.LocallyFinite] (χ : V → β) (v : V) :
    β × Multiset β :=
  (χ v, (G.neighborFinset v).val.map χ)

/-- The coloring after `n` rounds of color refinement started from `χ₀`. -/
def refinementColoring (G : SimpleGraph V) [G.LocallyFinite] (χ₀ : V → α) :
    (n : ℕ) → V → RefinementColor α n
  | 0 => χ₀
  | n + 1 => G.refineColoring (G.refinementColoring χ₀ n)

/-- A coloring is *equitable* when vertices of the same color have the same neighbor-color
multiset. -/
def IsEquitable (G : SimpleGraph V) [G.LocallyFinite] (χ : V → β) : Prop :=
  ∀ ⦃v w⦄, χ v = χ w → (G.neighborFinset v).val.map χ = (G.neighborFinset w).val.map χ

/-- The coloring after `|V|` rounds of color refinement started from `χ₀`. -/
def stableColoring [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (χ₀ : V → α) :
    V → RefinementColor α (Fintype.card V) :=
  G.refinementColoring χ₀ (Fintype.card V)

/-- The color histogram of round `n`. -/
def colorHistogram [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (χ₀ : V → α) (n : ℕ) :
    Multiset (RefinementColor α n) :=
  (univ : Finset V).val.map (G.refinementColoring χ₀ n)

section ColorRefBasic

variable {G : SimpleGraph V} [G.LocallyFinite] {χ₀ : V → α}

theorem refineColoring_apply (χ : V → β) (v : V) :
    G.refineColoring χ v = (χ v, (G.neighborFinset v).val.map χ) := by
  rw [refineColoring]

theorem refinementColoring_zero : G.refinementColoring χ₀ 0 = χ₀ := by
  rw [refinementColoring]

theorem refinementColoring_succ (n : ℕ) :
    G.refinementColoring χ₀ (n + 1) = G.refineColoring (G.refinementColoring χ₀ n) := by
  rw [refinementColoring]

theorem colorHistogram_eq [Fintype V] (n : ℕ) :
    G.colorHistogram χ₀ n = (univ : Finset V).val.map (G.refinementColoring χ₀ n) := by
  rw [colorHistogram]

theorem colorHistogram_zero_const [Fintype V] (c : α) :
    G.colorHistogram (fun _ ↦ c) 0 = Multiset.replicate (Fintype.card V) c := by
  change (univ : Finset V).val.map (fun _ ↦ c) = Multiset.replicate (Fintype.card V) c
  rw [Multiset.map_const', Finset.card_val, Finset.card_univ]

theorem colorHistogram_zero_const_eq_iff [Fintype V] [Fintype W] {H : SimpleGraph W}
    [H.LocallyFinite] (c : α) :
    G.colorHistogram (fun _ ↦ c) 0 = H.colorHistogram (fun _ ↦ c) 0 ↔
      Fintype.card V = Fintype.card W := by
  rw [colorHistogram_zero_const, colorHistogram_zero_const]
  exact ⟨fun h ↦ by simpa only [Multiset.card_replicate] using congrArg Multiset.card h,
    fun h ↦ by rw [h]⟩

theorem refineColoring_eq_refineColoring_iff {H : SimpleGraph W} [H.LocallyFinite]
    {χ : V → β} {ψ : W → β} {v : V} {w : W} :
    G.refineColoring χ v = H.refineColoring ψ w ↔
      χ v = ψ w ∧ (G.neighborFinset v).val.map χ = (H.neighborFinset w).val.map ψ :=
  Prod.ext_iff

theorem ker_refineColoring_le (χ : V → β) : Setoid.ker (G.refineColoring χ) ≤ Setoid.ker χ :=
  fun _ _ h ↦ (refineColoring_eq_refineColoring_iff.1 h).1

theorem ker_refineColoring_mono {χ : V → β} {ψ : V → γ} (h : Setoid.ker χ ≤ Setoid.ker ψ) :
    Setoid.ker (G.refineColoring χ) ≤ Setoid.ker (G.refineColoring ψ) := fun _ _ hvw ↦ by
  obtain ⟨h1, h2⟩ := refineColoring_eq_refineColoring_iff.1 hvw
  exact refineColoring_eq_refineColoring_iff.2 ⟨h h1, multiset_map_eq_of_ker_le h h2⟩

theorem isEquitable_iff_ker_le {χ : V → β} :
    G.IsEquitable χ ↔ Setoid.ker χ ≤ Setoid.ker (G.refineColoring χ) :=
  ⟨fun h _ _ hvw ↦ refineColoring_eq_refineColoring_iff.2 ⟨hvw, h hvw⟩,
    fun h _ _ hvw ↦ (refineColoring_eq_refineColoring_iff.1 (h hvw)).2⟩

theorem isEquitable_const_iff (b : β) :
    G.IsEquitable (fun _ ↦ b) ↔ ∀ v w, G.degree v = G.degree w := by
  simp only [IsEquitable, Multiset.map_const', Finset.card_val, card_neighborFinset_eq_degree,
    forall_const, Multiset.replicate_left_injective b |>.eq_iff]

theorem ker_refinementColoring_succ_le (n : ℕ) :
    Setoid.ker (G.refinementColoring χ₀ (n + 1)) ≤ Setoid.ker (G.refinementColoring χ₀ n) :=
  ker_refineColoring_le _

theorem isEquitable_refinementColoring_iff {n : ℕ} :
    G.IsEquitable (G.refinementColoring χ₀ n) ↔
      Setoid.ker (G.refinementColoring χ₀ (n + 1)) = Setoid.ker (G.refinementColoring χ₀ n) :=
  isEquitable_iff_ker_le.trans
    ⟨fun h ↦ le_antisymm (ker_refinementColoring_succ_le n) h, fun h ↦ h.ge⟩

theorem ker_refinementColoring_eq_of_succ_eq {n : ℕ}
    (h : Setoid.ker (G.refinementColoring χ₀ (n + 1)) = Setoid.ker (G.refinementColoring χ₀ n))
    {m : ℕ} (hm : n ≤ m) :
    Setoid.ker (G.refinementColoring χ₀ m) = Setoid.ker (G.refinementColoring χ₀ n) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    exact (le_antisymm (ker_refineColoring_mono ih.le) (ker_refineColoring_mono ih.ge)).trans h

theorem blocks_ker_refinementColoring_lt_succ [Finite V] {n : ℕ}
    (h : Setoid.ker (G.refinementColoring χ₀ (n + 1)) ≠ Setoid.ker (G.refinementColoring χ₀ n)) :
    PaperLib.SimpleGraph.blocks (Setoid.ker (G.refinementColoring χ₀ n)) <
      PaperLib.SimpleGraph.blocks (Setoid.ker (G.refinementColoring χ₀ (n + 1))) :=
  PaperLib.SimpleGraph.blocks_lt_of_lt (lt_of_le_of_ne (ker_refinementColoring_succ_le n) h)

theorem ker_refinementColoring_eq [Fintype V] {m : ℕ}
    (hm : Fintype.card V - PaperLib.SimpleGraph.blocks (Setoid.ker χ₀) ≤ m) :
    Setoid.ker (G.refinementColoring χ₀ m) =
      Setoid.ker (G.refinementColoring χ₀
        (Fintype.card V - PaperLib.SimpleGraph.blocks (Setoid.ker χ₀))) := by
  set N := Fintype.card V - PaperLib.SimpleGraph.blocks (Setoid.ker χ₀)
  suffices ∃ i ≤ N, Setoid.ker (G.refinementColoring χ₀ (i + 1)) =
      Setoid.ker (G.refinementColoring χ₀ i) by
    obtain ⟨i, hi, h⟩ := this
    rw [ker_refinementColoring_eq_of_succ_eq h (hi.trans hm),
      ker_refinementColoring_eq_of_succ_eq h hi]
  by_contra! hne
  have key (i : ℕ) (hi : i ≤ N + 1) :
      PaperLib.SimpleGraph.blocks (Setoid.ker χ₀) + i ≤
        PaperLib.SimpleGraph.blocks (Setoid.ker (G.refinementColoring χ₀ i)) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have := blocks_ker_refinementColoring_lt_succ (hne i (by omega))
      have := ih (by omega)
      omega
  have h1 := key (N + 1) le_rfl
  have h2 := PaperLib.SimpleGraph.blocks_le_card (Setoid.ker (G.refinementColoring χ₀ (N + 1)))
  have h3 := PaperLib.SimpleGraph.blocks_le_card (Setoid.ker χ₀)
  rw [Nat.card_eq_fintype_card] at h2 h3
  omega

theorem refinementColoring_apply_of_neighborFinset_map {H : SimpleGraph W} [H.LocallyFinite]
    (f : V ↪ W) (hf : ∀ v, H.neighborFinset (f v) = (G.neighborFinset v).map f)
    {ψ₀ : W → α} (h₀ : ∀ v, ψ₀ (f v) = χ₀ v) (n : ℕ) (v : V) :
    H.refinementColoring ψ₀ n (f v) = G.refinementColoring χ₀ n v := by
  induction n generalizing v with
  | zero => exact h₀ v
  | succ n ih =>
    simp only [refinementColoring_succ, refineColoring, ih, hf, Finset.map_val, Multiset.map_map,
      Function.comp_def]
    rfl

theorem Iso.neighborFinset_apply {H : SimpleGraph W} [H.LocallyFinite] (e : G ≃g H) (v : V) :
    H.neighborFinset (e v) = (G.neighborFinset v).map e.toEquiv.toEmbedding := by
  ext w
  obtain ⟨w, rfl⟩ := e.surjective w
  simp only [mem_neighborFinset, mem_map_equiv, Iso.map_adj_iff]
  erw [e.toEquiv.symm_apply_apply]

theorem Iso.refinementColoring_apply {H : SimpleGraph W} [H.LocallyFinite] (e : G ≃g H)
    {ψ₀ : W → α} (h₀ : ∀ v, ψ₀ (e v) = χ₀ v) (n : ℕ) (v : V) :
    H.refinementColoring ψ₀ n (e v) = G.refinementColoring χ₀ n v :=
  refinementColoring_apply_of_neighborFinset_map e.toEquiv.toEmbedding e.neighborFinset_apply h₀ n v

def RefinementColor.truncate (n : ℕ) : (k : ℕ) → RefinementColor α (n + k) → RefinementColor α n
  | 0, c => c
  | k + 1, c => truncate n k c.1

theorem truncate_refinementColoring (χ₀ : V → α) (n k : ℕ) (v : V) :
    (G.refinementColoring χ₀ (n + k) v).truncate n k = G.refinementColoring χ₀ n v := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem refinementColoring_eq_of_le {H : SimpleGraph W} [H.LocallyFinite]
    {ψ₀ : W → α} {m n : ℕ} (hnm : n ≤ m) {v : V} {w : W}
    (h : G.refinementColoring χ₀ m v = H.refinementColoring ψ₀ m w) :
    G.refinementColoring χ₀ n v = H.refinementColoring ψ₀ n w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [← truncate_refinementColoring χ₀ n k v, ← truncate_refinementColoring ψ₀ n k w, h]

theorem colorHistogram_map_truncate [Fintype V] (χ₀ : V → α) (n k : ℕ) :
    (G.colorHistogram χ₀ (n + k)).map (RefinementColor.truncate n k) = G.colorHistogram χ₀ n := by
  simp only [colorHistogram, Multiset.map_map, Function.comp_def, truncate_refinementColoring]

theorem colorHistogram_eq_of_le [Fintype V] [Fintype W] {H : SimpleGraph W} [H.LocallyFinite]
    {ψ₀ : W → α} {m n : ℕ} (hnm : n ≤ m) (h : G.colorHistogram χ₀ m = H.colorHistogram ψ₀ m) :
    G.colorHistogram χ₀ n = H.colorHistogram ψ₀ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [← colorHistogram_map_truncate χ₀ n k, ← colorHistogram_map_truncate ψ₀ n k, h]

end ColorRefBasic

end SimpleGraph

namespace PaperLib.SimpleGraph

private lemma blocks_ker_eq_card_image {V α : Type*} [Fintype V] [DecidableEq α] (f : V → α) :
    blocks (Setoid.ker f) = (univ.image f).card := by
  rw [blocks_ker, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]

private lemma card_neighbor_filter_eq_single {U : Type*} [DecidableEq U]
    (K : _root_.SimpleGraph U) [DecidableRel K.Adj] [K.LocallyFinite] (u v : U) :
    ((K.neighborFinset u).filter (· = v)).card = if K.Adj u v then 1 else 0 := by
  split_ifs with h
  · have heq : (K.neighborFinset u).filter (· = v) = {v} := by
      ext x
      simp only [mem_filter, _root_.SimpleGraph.mem_neighborFinset, mem_singleton]
      exact ⟨And.right, fun hx ↦ ⟨hx ▸ h, hx⟩⟩
    rw [heq, card_singleton]
  · have heq : (K.neighborFinset u).filter (· = v) = ∅ := by
      ext x
      simp only [mem_filter, _root_.SimpleGraph.mem_neighborFinset, notMem_empty, iff_false,
        not_and]
      rintro hux rfl
      exact h hux
    rw [heq, card_empty]

/-! ### Iteration number -/

section IterationNumber

variable {V W α β : Type*}

private lemma exists_ker_refinementColoring_succ_eq [Finite V]
    (G : _root_.SimpleGraph V) [G.LocallyFinite] (χ₀ : V → α) :
    ∃ n, Setoid.ker (G.refinementColoring χ₀ (n + 1)) =
      Setoid.ker (G.refinementColoring χ₀ n) := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  have h1 := _root_.SimpleGraph.ker_refinementColoring_eq (G := G) (χ₀ := χ₀)
    (m := Fintype.card V + 1) (by omega)
  have h2 := _root_.SimpleGraph.ker_refinementColoring_eq (G := G) (χ₀ := χ₀)
    (m := Fintype.card V) (by omega)
  exact h1.trans h2.symm

/-- The *iteration number* of color refinement on a finite graph `G` with initial coloring `χ₀`:
the least round `n` such that round `n + 1` induces the same vertex partition as round `n`. -/
noncomputable def refinementIteration [Fintype V] (G : _root_.SimpleGraph V) [G.LocallyFinite]
    (χ₀ : V → α) : ℕ := by
  classical
  exact Nat.find (exists_ker_refinementColoring_succ_eq G χ₀)

/-- The *uncolored iteration number* `WL₁(G)` of color refinement on a finite graph `G`, started
from the constant coloring `fun _ ↦ ()`. -/
noncomputable def uncoloredRefinementIteration [Fintype V] (G : _root_.SimpleGraph V)
    [G.LocallyFinite] : ℕ :=
  refinementIteration G (fun _ ↦ ())

/-- Two initial colorings with the same partition induce the same color-class partition at every
round. -/
theorem ker_refinementColoring_congr {G : _root_.SimpleGraph V} [G.LocallyFinite]
    {χ₀ : V → α} {ψ₀ : V → β} (h : Setoid.ker χ₀ = Setoid.ker ψ₀) (n : ℕ) :
    Setoid.ker (G.refinementColoring χ₀ n) = Setoid.ker (G.refinementColoring ψ₀ n) := by
  induction n with
  | zero =>
    rw [_root_.SimpleGraph.refinementColoring_zero, _root_.SimpleGraph.refinementColoring_zero]
    exact h
  | succ n ih =>
    rw [_root_.SimpleGraph.refinementColoring_succ, _root_.SimpleGraph.refinementColoring_succ]
    exact le_antisymm (G.ker_refineColoring_mono ih.le) (G.ker_refineColoring_mono ih.ge)

/-- After one round of uncolored color refinement, two vertices share a color iff they have the
same degree. -/
theorem refinementColoring_one_const_eq_iff {G : _root_.SimpleGraph V} [G.LocallyFinite]
    (c : α) (u v : V) :
    G.refinementColoring (fun _ ↦ c) 1 u = G.refinementColoring (fun _ ↦ c) 1 v ↔
      G.degree u = G.degree v := by
  have h1 := congrFun (_root_.SimpleGraph.refinementColoring_succ (G := G) (χ₀ := fun _ ↦ c) 0)
  have h0 := _root_.SimpleGraph.refinementColoring_zero (G := G) (χ₀ := fun _ ↦ c)
  have heq : (G.refinementColoring (fun _ ↦ c) 1 u = G.refinementColoring (fun _ ↦ c) 1 v) ↔
      G.refineColoring (fun _ ↦ c) u = G.refineColoring (fun _ ↦ c) v := by
    rw [h1 u, h1 v, h0]; rfl
  rw [heq, _root_.SimpleGraph.refineColoring_eq_refineColoring_iff]
  simp only [true_and, Multiset.map_const', Finset.card_val, G.card_neighborFinset_eq_degree,
    (Multiset.replicate_left_injective c).eq_iff]

variable [Fintype V] {G : _root_.SimpleGraph V} [G.LocallyFinite] {χ₀ : V → α}

/-- Round `refinementIteration G χ₀ + 1` has the same color-class partition as round
`refinementIteration G χ₀`. -/
theorem ker_refinementColoring_succ_refinementIteration :
    Setoid.ker (G.refinementColoring χ₀ (refinementIteration G χ₀ + 1)) =
      Setoid.ker (G.refinementColoring χ₀ (refinementIteration G χ₀)) := by
  classical
  exact Nat.find_spec (exists_ker_refinementColoring_succ_eq G χ₀)

/-- The coloring at round `refinementIteration G χ₀` is equitable. -/
theorem isEquitable_refinementColoring_refinementIteration :
    G.IsEquitable (G.refinementColoring χ₀ (refinementIteration G χ₀)) :=
  _root_.SimpleGraph.isEquitable_refinementColoring_iff.2
    ker_refinementColoring_succ_refinementIteration

/-- From round `refinementIteration G χ₀` onwards, the color-class partition is stationary. -/
theorem ker_refinementColoring_eq_of_refinementIteration_le {m : ℕ}
    (hm : refinementIteration G χ₀ ≤ m) :
    Setoid.ker (G.refinementColoring χ₀ m) =
      Setoid.ker (G.refinementColoring χ₀ (refinementIteration G χ₀)) :=
  _root_.SimpleGraph.ker_refinementColoring_eq_of_succ_eq
    ker_refinementColoring_succ_refinementIteration hm

/-- The iteration number is at most `n` if and only if round `n` is already stable. -/
theorem refinementIteration_le_iff {n : ℕ} :
    refinementIteration G χ₀ ≤ n ↔
      Setoid.ker (G.refinementColoring χ₀ (n + 1)) = Setoid.ker (G.refinementColoring χ₀ n) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.find_min' (exists_ker_refinementColoring_succ_eq G χ₀) h⟩
  rw [ker_refinementColoring_eq_of_refinementIteration_le (Nat.le_succ_of_le h),
    ker_refinementColoring_eq_of_refinementIteration_le h]

/-- A round `n` strictly precedes `refinementIteration G χ₀` iff round `n + 1` strictly refines
round `n`. -/
theorem lt_refinementIteration_iff {n : ℕ} :
    n < refinementIteration G χ₀ ↔
      Setoid.ker (G.refinementColoring χ₀ (n + 1)) ≠ Setoid.ker (G.refinementColoring χ₀ n) := by
  rw [← not_le, refinementIteration_le_iff]

/-- The iteration number is `0` if and only if the initial coloring is equitable. -/
theorem refinementIteration_eq_zero_iff :
    refinementIteration G χ₀ = 0 ↔ G.IsEquitable χ₀ := by
  rw [← Nat.le_zero, refinementIteration_le_iff,
    ← _root_.SimpleGraph.isEquitable_refinementColoring_iff,
    _root_.SimpleGraph.refinementColoring_zero]
  rfl

/-- The uncolored iteration number is `0` iff all vertices of `G` have the same degree. -/
theorem uncoloredRefinementIteration_eq_zero_iff :
    uncoloredRefinementIteration G = 0 ↔ ∀ v w : V, G.degree v = G.degree w := by
  rw [uncoloredRefinementIteration, refinementIteration_eq_zero_iff,
    _root_.SimpleGraph.isEquitable_const_iff]

/-- Color refinement stabilizes in at most `|V| - k₀` rounds, where `k₀` is the number of initial
color classes. -/
theorem refinementIteration_le_card_sub_blocks :
    refinementIteration G χ₀ ≤ Fintype.card V - blocks (Setoid.ker χ₀) := by
  rw [refinementIteration_le_iff]
  exact _root_.SimpleGraph.ker_refinementColoring_eq (Nat.le_succ _)

/-- Uncolored color refinement stabilizes in at most `|V| - 1` rounds. -/
theorem uncoloredRefinementIteration_le_pred_card :
    uncoloredRefinementIteration G ≤ Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    have hzero : uncoloredRefinementIteration G = 0 := by
      rw [uncoloredRefinementIteration_eq_zero_iff]
      intro v
      exact hV.elim v
    omega
  · have htop : Setoid.ker (fun _ : V ↦ ()) = ⊤ := by ext u v; simp
    have hb : blocks (Setoid.ker (fun _ : V ↦ ())) = 1 := blocks_eq_one_iff.2 htop
    simpa [uncoloredRefinementIteration, hb] using
      (refinementIteration_le_card_sub_blocks (G := G) (χ₀ := fun _ : V ↦ ()))

/-- Up to `refinementIteration G χ₀`, each round adds at least one new color class. -/
theorem blocks_add_le_blocks_ker_refinementColoring {i : ℕ}
    (hi : i ≤ refinementIteration G χ₀) :
    blocks (Setoid.ker χ₀) + i ≤ blocks (Setoid.ker (G.refinementColoring χ₀ i)) := by
  induction i with
  | zero =>
    rw [_root_.SimpleGraph.refinementColoring_zero, Nat.add_zero]
    exact le_rfl
  | succ i ih =>
    have hlt : i < refinementIteration G χ₀ := Nat.lt_of_succ_le hi
    have hstep := _root_.SimpleGraph.blocks_ker_refinementColoring_lt_succ
      (lt_refinementIteration_iff.1 hlt)
    have hprev := ih (Nat.le_of_lt hlt)
    omega

/-- The iteration number depends on `χ₀` only through its color-class partition. -/
theorem refinementIteration_congr_ker {ψ₀ : V → β} (h : Setoid.ker χ₀ = Setoid.ker ψ₀) :
    refinementIteration G χ₀ = refinementIteration G ψ₀ := by
  apply le_antisymm
  · rw [refinementIteration_le_iff, ker_refinementColoring_congr (G := G) h,
      ker_refinementColoring_congr (G := G) h]
    exact ker_refinementColoring_succ_refinementIteration
  · rw [refinementIteration_le_iff, ← ker_refinementColoring_congr (G := G) h,
      ← ker_refinementColoring_congr (G := G) h]
    exact ker_refinementColoring_succ_refinementIteration

/-- Graph isomorphisms preserve the color-refinement iteration number. -/
theorem refinementIteration_eq_of_iso [Fintype W] {H : _root_.SimpleGraph W} [H.LocallyFinite]
    (e : G ≃g H) {ψ₀ : W → α} (h₀ : ∀ v, ψ₀ (e v) = χ₀ v) :
    refinementIteration H ψ₀ = refinementIteration G χ₀ := by
  have hker : ∀ n, Setoid.ker (H.refinementColoring ψ₀ (n + 1)) =
      Setoid.ker (H.refinementColoring ψ₀ n) ↔
      Setoid.ker (G.refinementColoring χ₀ (n + 1)) =
      Setoid.ker (G.refinementColoring χ₀ n) := by
    intro n
    simp only [Setoid.ext_iff, Setoid.ker_def]
    refine ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
    · simpa only [e.refinementColoring_apply h₀] using h (e u) (e v)
    · obtain ⟨u, rfl⟩ := e.surjective u
      obtain ⟨v, rfl⟩ := e.surjective v
      simpa only [e.refinementColoring_apply h₀] using h u v
  apply le_antisymm
  · rw [refinementIteration_le_iff, hker]
    exact ker_refinementColoring_succ_refinementIteration
  · rw [refinementIteration_le_iff, ← hker]
    exact ker_refinementColoring_succ_refinementIteration

/-- Graph isomorphisms preserve the uncolored color-refinement iteration number. -/
theorem uncoloredRefinementIteration_eq_of_iso [Fintype W] {H : _root_.SimpleGraph W}
    [H.LocallyFinite] (e : G ≃g H) :
    uncoloredRefinementIteration H = uncoloredRefinementIteration G :=
  refinementIteration_eq_of_iso e (χ₀ := fun _ ↦ ()) (ψ₀ := fun _ ↦ ()) (fun _ ↦ rfl)

end IterationNumber

/-! ### Complement invariance -/

section Complement

variable {V α β : Type*}

private lemma card_neighborFinset_compl_filter [Fintype V] (G : _root_.SimpleGraph V)
    [G.LocallyFinite] [Gᶜ.LocallyFinite] [DecidableEq V] [DecidableEq β]
    (χ : V → β) (v : V) (c : β) :
    ((Gᶜ.neighborFinset v).filter (χ · = c)).card +
      ((G.neighborFinset v).filter (χ · = c)).card =
      ((univ.filter (χ · = c)).erase v).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union, mem_filter, _root_.SimpleGraph.mem_neighborFinset,
      _root_.SimpleGraph.compl_adj, mem_erase, mem_univ, true_and]
    by_cases hxv : x = v
    · subst hxv; simp
    · have hne : v ≠ x := Ne.symm hxv; tauto
  · rw [disjoint_left]
    intro x hx₁ hx₂
    simp only [mem_filter, _root_.SimpleGraph.mem_neighborFinset,
      _root_.SimpleGraph.compl_adj] at hx₁ hx₂
    exact hx₁.1.2 hx₂.1

private lemma ker_refineColoring_compl [Finite V] (G : _root_.SimpleGraph V)
    [G.LocallyFinite] [Gᶜ.LocallyFinite] (χ : V → β) :
    Setoid.ker (Gᶜ.refineColoring χ) = Setoid.ker (G.refineColoring χ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcount : ∀ u v : V, χ u = χ v → ∀ c : β,
      Multiset.count c ((Gᶜ.neighborFinset u).val.map χ) =
        Multiset.count c ((Gᶜ.neighborFinset v).val.map χ) ↔
      Multiset.count c ((G.neighborFinset u).val.map χ) =
        Multiset.count c ((G.neighborFinset v).val.map χ) := by
    intro u v huv c
    have hmc : ∀ (K : _root_.SimpleGraph V) [K.LocallyFinite] (x : V),
        Multiset.count c ((K.neighborFinset x).val.map χ) =
          ((K.neighborFinset x).filter (χ · = c)).card := by
      intro K _ x
      rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun y _ ↦ eq_comm
    rw [hmc Gᶜ u, hmc Gᶜ v, hmc G u, hmc G v]
    have hu := card_neighborFinset_compl_filter G χ u c
    have hv := card_neighborFinset_compl_filter G χ v c
    have herase : ((univ.filter (χ · = c)).erase u).card =
        ((univ.filter (χ · = c)).erase v).card := by
      by_cases hc : χ u = c
      · have hmu : u ∈ univ.filter (χ · = c) := mem_filter.2 ⟨mem_univ u, hc⟩
        have hmv : v ∈ univ.filter (χ · = c) := mem_filter.2 ⟨mem_univ v, huv.symm.trans hc⟩
        rw [card_erase_of_mem hmu, card_erase_of_mem hmv]
      · have hmu : u ∉ univ.filter (χ · = c) := fun h ↦ hc (mem_filter.1 h).2
        have hmv : v ∉ univ.filter (χ · = c) := fun h ↦ hc (huv.trans (mem_filter.1 h).2)
        rw [erase_eq_of_notMem hmu, erase_eq_of_notMem hmv]
    omega
  ext u v
  simp only [Setoid.ker_def, _root_.SimpleGraph.refineColoring_eq_refineColoring_iff]
  refine and_congr_right fun huv ↦ ?_
  rw [Multiset.ext, Multiset.ext]
  exact forall_congr' (hcount u v huv)

/-- In every round, color refinement on `Gᶜ` induces the same partition into color classes as
color refinement on `G`. -/
theorem ker_refinementColoring_compl [Finite V] (G : _root_.SimpleGraph V) [G.LocallyFinite]
    [Gᶜ.LocallyFinite] (χ₀ : V → α) (n : ℕ) :
    Setoid.ker (Gᶜ.refinementColoring χ₀ n) = Setoid.ker (G.refinementColoring χ₀ n) := by
  induction n with
  | zero =>
    rw [_root_.SimpleGraph.refinementColoring_zero, _root_.SimpleGraph.refinementColoring_zero]
  | succ n ih =>
    rw [_root_.SimpleGraph.refinementColoring_succ, _root_.SimpleGraph.refinementColoring_succ]
    change Setoid.ker (Gᶜ.refineColoring (Gᶜ.refinementColoring χ₀ n)) =
      Setoid.ker (G.refineColoring (G.refinementColoring χ₀ n))
    rw [ker_refineColoring_compl G]
    exact le_antisymm (G.ker_refineColoring_mono ih.le) (G.ker_refineColoring_mono ih.ge)

/-- A coloring of a finite simple graph is equitable for `Gᶜ` iff it is equitable for `G`. -/
theorem isEquitable_compl_iff [Finite V] (G : _root_.SimpleGraph V) [G.LocallyFinite]
    [Gᶜ.LocallyFinite] (χ : V → β) : Gᶜ.IsEquitable χ ↔ G.IsEquitable χ := by
  rw [_root_.SimpleGraph.isEquitable_iff_ker_le, _root_.SimpleGraph.isEquitable_iff_ker_le,
    ker_refineColoring_compl G]

/-- Color refinement on `Gᶜ` takes the same number of iterations as on `G`. -/
@[simp]
theorem refinementIteration_compl [Fintype V] (G : _root_.SimpleGraph V) [G.LocallyFinite]
    [Gᶜ.LocallyFinite] (χ₀ : V → α) :
    refinementIteration Gᶜ χ₀ = refinementIteration G χ₀ := by
  apply le_antisymm
  · rw [refinementIteration_le_iff, ker_refinementColoring_compl G, ker_refinementColoring_compl G]
    exact ker_refinementColoring_succ_refinementIteration (G := G)
  · rw [refinementIteration_le_iff, ← ker_refinementColoring_compl G,
      ← ker_refinementColoring_compl G]
    exact ker_refinementColoring_succ_refinementIteration (G := Gᶜ)

/-- The uncolored iteration number of color refinement is invariant under graph complementation. -/
@[simp]
theorem uncoloredRefinementIteration_compl [Fintype V] (G : _root_.SimpleGraph V)
    [G.LocallyFinite] [Gᶜ.LocallyFinite] :
    uncoloredRefinementIteration Gᶜ = uncoloredRefinementIteration G :=
  refinementIteration_compl G (fun _ ↦ ())

end Complement

/-! ### Long-refinement graphs -/

section LongRefinement

variable {V W : Type*}

private lemma refinementColoring_closed_set {G : _root_.SimpleGraph V} [G.LocallyFinite]
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S)
    [(G.induce (S : Set V)).LocallyFinite] (n : ℕ) (x : {v // v ∈ (S : Set V)}) :
    G.refinementColoring (fun _ ↦ ()) n x.val =
      (G.induce (S : Set V)).refinementColoring (fun _ ↦ ()) n x := by
  classical
  refine _root_.SimpleGraph.refinementColoring_apply_of_neighborFinset_map
    (G := G.induce (S : Set V)) (H := G) (Function.Embedding.subtype _)
    (fun y ↦ ?_) (χ₀ := fun _ ↦ ()) (ψ₀ := fun _ ↦ ()) (fun _ ↦ rfl) n x
  ext z
  simp only [_root_.SimpleGraph.mem_neighborFinset, mem_map, Function.Embedding.coe_subtype,
    Subtype.exists, mem_coe, _root_.SimpleGraph.induce_adj]
  exact ⟨fun hyz ↦
      have ha : G.Adj y.val z := (G.mem_neighborFinset _ _).1 hyz
      ⟨z, hclosed y.val y.property z ha, ha, rfl⟩,
    fun ⟨_, _, hyz, hzeq⟩ ↦ (G.mem_neighborFinset _ _).2 (hzeq ▸ hyz)⟩

private lemma refinementColoring_eq_of_degree_eq_zero {G : _root_.SimpleGraph V} [G.LocallyFinite]
    {u v : V} (hu : G.degree u = 0) (hv : G.degree v = 0) (n : ℕ) :
    G.refinementColoring (fun _ ↦ ()) n u = G.refinementColoring (fun _ ↦ ()) n v := by
  have hnu : G.neighborFinset u = ∅ := card_eq_zero.1 (by rwa [G.card_neighborFinset_eq_degree])
  have hnv : G.neighborFinset v = ∅ := card_eq_zero.1 (by rwa [G.card_neighborFinset_eq_degree])
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs := _root_.SimpleGraph.refinementColoring_succ (G := G) (χ₀ := fun _ ↦ ()) n
    rw [congrFun hs u, congrFun hs v]
    change G.refineColoring (G.refinementColoring (fun _ ↦ ()) n) u =
      G.refineColoring (G.refinementColoring (fun _ ↦ ()) n) v
    rw [_root_.SimpleGraph.refineColoring_eq_refineColoring_iff]
    simp [ih, hnu, hnv]

private lemma exists_nontrivial_auto_of_path_order {U : Type*}
    (H : _root_.SimpleGraph U) (hconn : H.Connected) {s : ℕ} (hs : 2 ≤ s) (f : Fin s ≃ U)
    (hnonadj : ∀ i j : Fin s, i.val + 1 < j.val → ¬ H.Adj (f i) (f j)) :
    ∃ e : H ≃g H, e (f ⟨0, by omega⟩) = f ⟨s - 1, by omega⟩ := by
  have hconsec : ∀ k (hk : k + 1 < s), H.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩) := by
    intro k hk
    obtain ⟨p⟩ := hconn (f ⟨0, by omega⟩) (f ⟨s - 1, by omega⟩)
    have hcross : ∀ {x y : U} (q : H.Walk x y), (f.symm x).val ≤ k → k + 1 ≤ (f.symm y).val →
        H.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩) := by
      intro x y q
      induction q with
      | nil => omega
      | @cons a b c hab q ih =>
        intro ha hc
        by_cases hb : (f.symm b).val ≤ k
        · exact ih hb hc
        · push Not at hb
          have hstep : (f.symm b).val ≤ (f.symm a).val + 1 := by
            by_contra hgt
            push Not at hgt
            exact hnonadj (f.symm a) (f.symm b) hgt (by simpa using hab)
          have hfa : f.symm a = ⟨k, by omega⟩ := Fin.ext (show (f.symm a).val = k by omega)
          have hfb : f.symm b = ⟨k + 1, hk⟩ := Fin.ext (show (f.symm b).val = k + 1 by omega)
          have ha_eq : a = f ⟨k, by omega⟩ := by simpa using congrArg f hfa
          have hb_eq : b = f ⟨k + 1, hk⟩ := by simpa using congrArg f hfb
          rwa [← ha_eq, ← hb_eq]
    exact hcross p (by simp) (by simp; omega)
  have hadj_iff : ∀ i j : Fin s, H.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    intro i j
    refine ⟨fun hij ↦ ?_, fun h ↦ ?_⟩
    · have hne : i.val ≠ j.val := fun h ↦ H.loopless.irrefl _ (Fin.ext h ▸ hij)
      have h1 : ¬ (i.val + 1 < j.val) := fun hlt ↦ hnonadj i j hlt hij
      have h2 : ¬ (j.val + 1 < i.val) := fun hlt ↦ hnonadj j i hlt hij.symm
      omega
    · rcases h with h | h
      · have hj : j = ⟨i.val + 1, by rw [h]; exact j.isLt⟩ := Fin.ext h.symm
        rw [hj]; exact hconsec i.val (by rw [h]; exact j.isLt)
      · have hi : i = ⟨j.val + 1, by rw [h]; exact i.isLt⟩ := Fin.ext h.symm
        rw [hi]; exact (hconsec j.val (by rw [h]; exact i.isLt)).symm
  let rev : Fin s ≃ Fin s := Fin.revPerm
  refine ⟨{
    toEquiv := f.symm.trans (rev.trans f)
    map_rel_iff' := by
      intro a b
      obtain ⟨i, rfl⟩ := f.surjective a
      obtain ⟨j, rfl⟩ := f.surjective b
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hadj_iff, rev, Fin.revPerm_apply,
        Fin.val_rev]
      have hi := i.isLt; have hj := j.isLt; omega
  }, ?_⟩
  simp [rev, Fin.ext_iff, Fin.val_rev]

variable [Fintype V]

/-- A finite simple graph `G` is a *long-refinement graph* if uncolored color refinement takes the
maximum theoretically possible number `|V| - 1` of rounds to stabilize, written
`uncoloredRefinementIteration G + 1 = Fintype.card V` to exclude the empty graph. -/
def IsLongRefinement (G : _root_.SimpleGraph V) [G.LocallyFinite] : Prop :=
  uncoloredRefinementIteration G + 1 = Fintype.card V

variable {G : _root_.SimpleGraph V} [G.LocallyFinite]

/-- Every long-refinement graph has at least one vertex. -/
theorem IsLongRefinement.nonempty (hG : IsLongRefinement G) : Nonempty V :=
  Fintype.card_pos_iff.1 (by rw [← hG]; exact Nat.succ_pos _)

/-- The uncolored iteration number of a long-refinement graph is `|V| - 1`. -/
theorem IsLongRefinement.uncoloredRefinementIteration_eq (hG : IsLongRefinement G) :
    uncoloredRefinementIteration G = Fintype.card V - 1 := by
  rw [IsLongRefinement] at hG; omega

/-- A finite simple graph is a long-refinement graph if and only if it is nonempty and round `i` of
uncolored color refinement induces exactly `i + 1` color classes for every `i < |V|`. -/
theorem isLongRefinement_iff_blocks_ker :
    IsLongRefinement G ↔
      Nonempty V ∧ ∀ i < Fintype.card V,
        blocks (Setoid.ker (G.refinementColoring (fun _ ↦ ()) i)) = i + 1 := by
  refine ⟨fun hG ↦ ?_, fun ⟨hV, hblk⟩ ↦ ?_⟩
  · have hV : Nonempty V := hG.nonempty
    refine ⟨hV, ?_⟩
    have hinit : blocks (Setoid.ker (fun _ : V ↦ ())) = 1 :=
      blocks_eq_one_iff.2 (by ext u v; simp)
    have hlow : ∀ i < Fintype.card V,
        i + 1 ≤ blocks (Setoid.ker (G.refinementColoring (fun _ ↦ ()) i)) := by
      intro i hi
      have hle : i ≤ uncoloredRefinementIteration G := by rw [IsLongRefinement] at hG; omega
      have h := blocks_add_le_blocks_ker_refinementColoring (G := G) (χ₀ := fun _ ↦ ()) hle
      omega
    have htop : blocks (Setoid.ker (G.refinementColoring (fun _ ↦ ()) (Fintype.card V - 1))) ≤
        Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using
        blocks_le_card (Setoid.ker (G.refinementColoring (fun _ ↦ ()) (Fintype.card V - 1)))
    have hgap : ∀ i, i + 1 < Fintype.card V →
        blocks (Setoid.ker (G.refinementColoring (fun _ ↦ ()) i)) + 1 ≤
          blocks (Setoid.ker (G.refinementColoring (fun _ ↦ ()) (i + 1))) := by
      intro i hi
      have hlt : i < uncoloredRefinementIteration G := by rw [IsLongRefinement] at hG; omega
      exact _root_.SimpleGraph.blocks_ker_refinementColoring_lt_succ
        (lt_refinementIteration_iff.1 hlt)
    have hup : ∀ k < Fintype.card V,
        blocks (Setoid.ker (G.refinementColoring (fun _ ↦ ()) (Fintype.card V - 1 - k))) ≤
          Fintype.card V - k := by
      intro k hk
      induction k with
      | zero => simpa using htop
      | succ k ih =>
        have hstep := hgap (Fintype.card V - 1 - (k + 1)) (by omega)
        have hprev := ih (by omega)
        have heq : Fintype.card V - 1 - (k + 1) + 1 = Fintype.card V - 1 - k := by omega
        rw [heq] at hstep; omega
    intro i hi
    have h1 := hlow i hi
    have h2 := hup (Fintype.card V - 1 - i) (by omega)
    have heq : Fintype.card V - 1 - (Fintype.card V - 1 - i) = i := by omega
    rw [heq] at h2; omega
  · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 hV
    have hle := uncoloredRefinementIteration_le_pred_card (G := G)
    have hge : Fintype.card V - 1 ≤ uncoloredRefinementIteration G := by
      by_contra hlt
      push Not at hlt
      let r := uncoloredRefinementIteration G
      have hb1 := hblk r (by omega)
      have hb2 := hblk (r + 1) (by omega)
      have hstab : Setoid.ker (G.refinementColoring (fun _ ↦ ()) (r + 1)) =
          Setoid.ker (G.refinementColoring (fun _ ↦ ()) r) :=
        ker_refinementColoring_succ_refinementIteration (G := G) (χ₀ := fun _ ↦ ())
      rw [hstab] at hb2
      omega
    rw [IsLongRefinement]; omega

/-- In a long-refinement graph, round `i < |V|` has exactly `i + 1` color classes. -/
theorem IsLongRefinement.blocks_ker_eq (hG : IsLongRefinement G) {i : ℕ}
    (hi : i < Fintype.card V) :
    blocks (Setoid.ker (G.refinementColoring (fun _ ↦ ()) i)) = i + 1 :=
  (isLongRefinement_iff_blocks_ker.1 hG).2 i hi

/-- On a long-refinement graph, color refinement reaches the discrete partition at round
`|V| - 1` (and at every later round). -/
theorem IsLongRefinement.ker_eq_bot (hG : IsLongRefinement G) {m : ℕ}
    (hm : Fintype.card V - 1 ≤ m) :
    Setoid.ker (G.refinementColoring (fun _ ↦ ()) m) = ⊥ := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 hG.nonempty
  have hr : refinementIteration G (fun _ ↦ ()) = Fintype.card V - 1 :=
    hG.uncoloredRefinementIteration_eq
  rw [ker_refinementColoring_eq_of_refinementIteration_le (by omega), hr]
  apply (eq_of_le_of_blocks_eq bot_le ?_).symm
  rw [blocks_bot, Nat.card_eq_fintype_card, hG.blocks_ker_eq (by omega)]
  omega

/-- On a long-refinement graph, the coloring at any round `m ≥ |V| - 1` is injective. -/
theorem IsLongRefinement.refinementColoring_injective (hG : IsLongRefinement G) {m : ℕ}
    (hm : Fintype.card V - 1 ≤ m) :
    Function.Injective (G.refinementColoring (fun _ ↦ ()) m) := by
  intro u v huv
  have hmem : (Setoid.ker (G.refinementColoring (fun _ ↦ ()) m)) u v := huv
  rwa [hG.ker_eq_bot hm] at hmem

/-- Every automorphism of a long-refinement graph is the identity. -/
theorem IsLongRefinement.eq_refl_of_iso (hG : IsLongRefinement G) (e : G ≃g G) :
    e = _root_.SimpleGraph.Iso.refl := by
  ext v
  apply hG.refinementColoring_injective le_rfl
  exact e.refinementColoring_apply (χ₀ := fun _ ↦ ()) (ψ₀ := fun _ ↦ ())
    (fun _ ↦ rfl) (Fintype.card V - 1) v

/-- A finite simple graph is a long-refinement graph iff its complement `Gᶜ` is. -/
@[simp]
theorem isLongRefinement_compl_iff [Gᶜ.LocallyFinite] :
    IsLongRefinement Gᶜ ↔ IsLongRefinement G := by
  simp only [IsLongRefinement, uncoloredRefinementIteration_compl]

/-- Graph isomorphisms preserve the long-refinement property. -/
theorem isLongRefinement_iff_of_iso [Fintype W] {H : _root_.SimpleGraph W} [H.LocallyFinite]
    (e : G ≃g H) : IsLongRefinement G ↔ IsLongRefinement H := by
  simp only [IsLongRefinement, uncoloredRefinementIteration_eq_of_iso e,
    Fintype.card_congr e.toEquiv]

/-- Every long-refinement graph of order `|V| > 1` has exactly two distinct vertex degrees. -/
theorem IsLongRefinement.card_image_degree_eq_two (hG : IsLongRefinement G)
    (hcard : 1 < Fintype.card V) :
    (univ.image (fun v ↦ G.degree v)).card = 2 := by
  have hb := hG.blocks_ker_eq hcard
  have hker : Setoid.ker (G.refinementColoring (fun _ ↦ ()) 1) =
      Setoid.ker (fun v ↦ G.degree v) := by
    ext u v
    exact refinementColoring_one_const_eq_iff () u v
  rwa [hker, blocks_ker_eq_card_image] at hb

/-- No graph on `2` vertices is a long-refinement graph. -/
theorem not_isLongRefinement_of_card_eq_two (hcard : Fintype.card V = 2) :
    ¬ IsLongRefinement G := by
  classical
  intro hG
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
  let u₀ := e.symm 0
  let u₁ := e.symm 1
  have huniv : ∀ x : V, x = u₀ ∨ x = u₁ := by
    intro x
    have hx := (e x).isLt
    by_cases h0 : (e x).val = 0
    · left; simpa [u₀] using congrArg e.symm (Fin.ext (show (e x).val = (0 : Fin 2).val from h0))
    · right; simpa [u₁] using
        congrArg e.symm (Fin.ext (show (e x).val = (1 : Fin 2).val by omega))
  have hdeg : G.degree u₀ = G.degree u₁ := by
    have e0 : G.neighborFinset u₀ = (G.neighborFinset u₀).filter (· = u₁) := by
      ext x
      simp only [mem_filter, _root_.SimpleGraph.mem_neighborFinset]
      refine ⟨fun h ↦ ⟨h, ?_⟩, And.left⟩
      rcases huniv x with rfl | rfl
      · exact absurd h (G.loopless.irrefl _)
      · rfl
    have e1 : G.neighborFinset u₁ = (G.neighborFinset u₁).filter (· = u₀) := by
      ext x
      simp only [mem_filter, _root_.SimpleGraph.mem_neighborFinset]
      refine ⟨fun h ↦ ⟨h, ?_⟩, And.left⟩
      rcases huniv x with rfl | rfl
      · rfl
      · exact absurd h (G.loopless.irrefl _)
    rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, e0, e1,
      card_neighbor_filter_eq_single G u₀ u₁, card_neighbor_filter_eq_single G u₁ u₀, G.adj_comm]
  have hzero : uncoloredRefinementIteration G = 0 := by
    rw [uncoloredRefinementIteration_eq_zero_iff]
    intro a b
    rcases huniv a with rfl | rfl <;> rcases huniv b with rfl | rfl <;> simp [hdeg]
  have := hG.uncoloredRefinementIteration_eq
  omega

/-- No graph on `3` vertices is a long-refinement graph: every `3`-vertex graph admits a
nontrivial automorphism swapping two vertices of equal degree. -/
theorem not_isLongRefinement_of_card_eq_three (hcard : Fintype.card V = 3) :
    ¬ IsLongRefinement G := by
  classical
  intro hG
  obtain ⟨u, v, huv, hdeg⟩ : ∃ u v : V, u ≠ v ∧ G.degree u = G.degree v := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun x : V ↦ G.degree x) :=
      fun a b hd ↦ by_contra fun hne ↦ h a b hne hd
    have hc : (univ.image (fun x : V ↦ G.degree x)).card = 3 := by
      rw [card_image_of_injective _ hinj, card_univ, hcard]
    have hc2 := IsLongRefinement.card_image_degree_eq_two hG (by omega)
    omega
  obtain ⟨w, hwu, hwv, huniv⟩ : ∃ w : V, w ≠ u ∧ w ≠ v ∧ ∀ x : V, x = u ∨ x = v ∨ x = w := by
    have hrem : (univ \ {u, v}).card = 1 := by
      rw [card_sdiff, inter_univ, card_univ, hcard, card_pair huv]
    obtain ⟨w, hw⟩ := card_eq_one.1 hrem
    have hwm : w ∈ univ \ {u, v} := by rw [hw]; exact mem_singleton_self w
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hwm
    refine ⟨w, hwm.1, hwm.2, fun x ↦ ?_⟩
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · have hxm : x ∈ univ \ {u, v} := by simp [hxu, hxv]
        rw [hw, mem_singleton] at hxm
        exact Or.inr (Or.inr hxm)
  have hdu : G.degree u = (if G.Adj u v then 1 else 0) + (if G.Adj u w then 1 else 0) := by
    rw [← G.card_neighborFinset_eq_degree,
      ← card_neighbor_filter_eq_single G u v, ← card_neighbor_filter_eq_single G u w,
      ← card_union_of_disjoint]
    · congr 1; ext x
      simp only [mem_union, mem_filter, _root_.SimpleGraph.mem_neighborFinset]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases huniv x with rfl | rfl | rfl
      · exact absurd h (G.loopless.irrefl _)
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
    · exact disjoint_left.2 fun x h1 h2 ↦ hwv ((mem_filter.1 h2).2.symm.trans (mem_filter.1 h1).2)
  have hdv : G.degree v = (if G.Adj v u then 1 else 0) + (if G.Adj v w then 1 else 0) := by
    rw [← G.card_neighborFinset_eq_degree,
      ← card_neighbor_filter_eq_single G v u, ← card_neighbor_filter_eq_single G v w,
      ← card_union_of_disjoint]
    · congr 1; ext x
      simp only [mem_union, mem_filter, _root_.SimpleGraph.mem_neighborFinset]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases huniv x with rfl | rfl | rfl
      · exact Or.inl ⟨h, rfl⟩
      · exact absurd h (G.loopless.irrefl _)
      · exact Or.inr ⟨h, rfl⟩
    · exact disjoint_left.2 fun x h1 h2 ↦ hwu ((mem_filter.1 h2).2.symm.trans (mem_filter.1 h1).2)
  have huw_iff : G.Adj u w ↔ G.Adj v w := by
    rw [hdu, hdv, G.adj_comm v u] at hdeg
    by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> simp_all
  let e : G ≃g G :=
    { toEquiv := Equiv.swap u v
      map_rel_iff' := by
        intro a b
        change G.Adj (Equiv.swap u v a) (Equiv.swap u v b) ↔ G.Adj a b
        rcases huniv a with rfl | rfl | rfl <;> rcases huniv b with rfl | rfl | rfl
        · simp [Equiv.swap_apply_left]
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, G.adj_comm]
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwu hwv, huw_iff.symm]
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_left, G.adj_comm]
        · simp [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwu hwv, huw_iff]
        · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv, Equiv.swap_apply_left]
          exact ⟨fun h ↦ (huw_iff.2 h.symm).symm, fun h ↦ (huw_iff.1 h.symm).symm⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv, Equiv.swap_apply_right]
          exact ⟨fun h ↦ (huw_iff.1 h.symm).symm, fun h ↦ (huw_iff.2 h.symm).symm⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv] }
  have hfix : e u = u := congrArg (fun φ : G ≃g G ↦ φ u) (hG.eq_refl_of_iso e)
  exact huv (by simpa [e, Equiv.swap_apply_left] using hfix.symm)

/-- Every long-refinement graph of order at least `2` is connected (Kiefer–McKay 2020,
Proposition 10). -/
theorem IsLongRefinement.connected (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V) :
    G.Connected := by
  classical
  have : Nonempty V := hG.nonempty
  by_contra hnotconn
  -- Choose a connected component `C` with `2 * |C| ≤ |V|`.
  have hex_comp : ∃ C : G.ConnectedComponent,
      2 * C.supp.toFinset.card ≤ Fintype.card V := by
    obtain ⟨u, v, hnr⟩ : ∃ u v : V, ¬ G.Reachable u v := by
      by_contra hall; push Not at hall; exact hnotconn ⟨hall⟩
    let Cu := G.connectedComponentMk u
    let Cv := G.connectedComponentMk v
    have hdisj : Disjoint Cu.supp.toFinset Cv.supp.toFinset := by
      rw [disjoint_left]
      intro x hxu hxv
      simp only [Set.mem_toFinset, _root_.SimpleGraph.ConnectedComponent.mem_supp_iff] at hxu hxv
      exact hnr (_root_.SimpleGraph.ConnectedComponent.eq.1 (hxu.symm.trans hxv))
    have hsum : Cu.supp.toFinset.card + Cv.supp.toFinset.card ≤ Fintype.card V := by
      rw [← card_union_of_disjoint hdisj]; exact card_le_univ _
    by_cases hle : Cu.supp.toFinset.card ≤ Cv.supp.toFinset.card
    · exact ⟨Cu, by omega⟩
    · exact ⟨Cv, by omega⟩
  obtain ⟨C, hC2⟩ := hex_comp
  let S : Finset V := C.supp.toFinset
  let T : Finset V := univ \ S
  have hst : S.card + T.card = Fintype.card V := by
    have := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ] at this
    dsimp [T]; omega
  have hs_pos : 0 < S.card := by
    obtain ⟨u, hu⟩ := C.nonempty_supp
    exact card_pos.2 ⟨u, Set.mem_toFinset.2 hu⟩
  have hs_le_t : S.card ≤ T.card := by
    have : 2 * S.card ≤ Fintype.card V := hC2
    omega
  have hS_closed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S := by
    intro u hu w huw
    simp only [S, Set.mem_toFinset, _root_.SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
    rw [← hu, _root_.SimpleGraph.ConnectedComponent.eq]
    exact huw.symm.reachable
  have hT_closed : ∀ u ∈ T, ∀ w, G.Adj u w → w ∈ T := by
    intro u hu w huw
    simp only [T, mem_sdiff, mem_univ, true_and] at hu ⊢
    exact fun hwS ↦ hu (hS_closed w hwS u huw.symm)
  let χ := G.refinementColoring (fun _ ↦ ())
  -- Both `S` and `T` stabilize into singletons by round `|T| - 1`.
  have hclosed_inj : ∀ (U : Finset V), (∀ u ∈ U, ∀ w, G.Adj u w → w ∈ U) →
      0 < U.card → U.card ≤ T.card →
      ∀ {m : ℕ}, T.card - 1 ≤ m → ∀ u ∈ U, ∀ v ∈ U, χ m u = χ m v → u = v := by
    intro U hcl hUp hUle m hm u hu v hv hcol
    let GU := G.induce (U : Set V)
    have hcardU : Fintype.card {x // x ∈ (U : Set V)} = U.card := Fintype.card_coe U
    have hb1 : blocks (Setoid.ker (fun _ : {x // x ∈ (U : Set V)} ↦ ())) = 1 := by
      have : Nonempty {x // x ∈ (U : Set V)} := Fintype.card_pos_iff.1 (by rw [hcardU]; exact hUp)
      exact blocks_eq_one_iff.2 (by ext a b; simp)
    have e1 := _root_.SimpleGraph.ker_refinementColoring_eq (G := GU) (χ₀ := fun _ ↦ ())
      (m := Fintype.card V - 1) (by rw [hcardU, hb1]; omega)
    have e2 := _root_.SimpleGraph.ker_refinementColoring_eq (G := GU) (χ₀ := fun _ ↦ ())
      (m := m) (by rw [hcardU, hb1]; omega)
    have hmem : Setoid.ker (GU.refinementColoring (fun _ ↦ ()) m) ⟨u, hu⟩ ⟨v, hv⟩ := by
      have ru := refinementColoring_closed_set (G := G) U hcl m ⟨u, hu⟩
      have rv := refinementColoring_closed_set (G := G) U hcl m ⟨v, hv⟩
      exact ru.symm.trans (hcol.trans rv)
    have hmem' : Setoid.ker (GU.refinementColoring (fun _ ↦ ()) (Fintype.card V - 1))
        ⟨u, hu⟩ ⟨v, hv⟩ := (e1.trans e2.symm) ▸ hmem
    have hfin : χ (Fintype.card V - 1) u = χ (Fintype.card V - 1) v := by
      have ru := refinementColoring_closed_set (G := G) U hcl (Fintype.card V - 1) ⟨u, hu⟩
      have rv := refinementColoring_closed_set (G := G) U hcl (Fintype.card V - 1) ⟨v, hv⟩
      exact ru.trans (hmem'.trans rv.symm)
    exact hG.refinementColoring_injective le_rfl hfin
  have hS_inj : ∀ {m : ℕ}, T.card - 1 ≤ m → ∀ u ∈ S, ∀ v ∈ S, χ m u = χ m v → u = v :=
    fun hm ↦ hclosed_inj S hS_closed hs_pos hs_le_t hm
  have hT_inj : ∀ {m : ℕ}, T.card - 1 ≤ m → ∀ u ∈ T, ∀ v ∈ T, χ m u = χ m v → u = v :=
    fun hm ↦ hclosed_inj T hT_closed (by omega) le_rfl hm
  let matched (m : ℕ) : Finset V := S.filter (fun u ↦ ∃ w ∈ T, χ m u = χ m w)
  have hcard_matched : ∀ k ≤ S.card, (matched (T.card - 1 + k)).card = S.card - k := by
    intro k hk
    let m := T.card - 1 + k
    have hm_ge : T.card - 1 ≤ m := by omega
    have htot : (univ.image (χ m)).card = m + 1 := by
      have hb := hG.blocks_ker_eq (i := m) (by omega)
      rwa [blocks_ker_eq_card_image] at hb
    have hTimg : (T.image (χ m)).card = T.card :=
      card_image_of_injOn fun u hu v hv h ↦ hT_inj hm_ge u hu v hv h
    have hSdiff : ((S \ matched m).image (χ m)).card = (S \ matched m).card :=
      card_image_of_injOn fun u hu v hv h ↦
        hS_inj hm_ge u (mem_sdiff.1 hu).1 v (mem_sdiff.1 hv).1 h
    have hunion : univ.image (χ m) = T.image (χ m) ∪ (S \ matched m).image (χ m) := by
      ext c
      simp only [mem_image, mem_univ, true_and, mem_union, mem_sdiff, matched, mem_filter]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hxS : x ∈ S
        · by_cases hex : ∃ w ∈ T, χ m x = χ m w
          · obtain ⟨w, hwT, hxw⟩ := hex; exact Or.inl ⟨w, hwT, hxw.symm⟩
          · exact Or.inr ⟨x, ⟨hxS, fun ⟨_, h⟩ ↦ hex h⟩, rfl⟩
        · exact Or.inl ⟨x, mem_sdiff.2 ⟨mem_univ x, hxS⟩, rfl⟩
      · rintro (⟨w, _, rfl⟩ | ⟨u, _, rfl⟩)
        · exact ⟨w, rfl⟩
        · exact ⟨u, rfl⟩
    have hdisj : Disjoint (T.image (χ m)) ((S \ matched m).image (χ m)) := by
      rw [disjoint_left]
      intro c hcT hcS
      obtain ⟨w, hwT, rfl⟩ := mem_image.1 hcT
      obtain ⟨u, huS, huw⟩ := mem_image.1 hcS
      exact (mem_sdiff.1 huS).2 (mem_filter.2 ⟨(mem_sdiff.1 huS).1, w, hwT, huw⟩)
    rw [hunion, card_union_of_disjoint hdisj, hTimg, hSdiff] at htot
    have htot' : T.card + (S \ matched m).card = T.card - 1 + k + 1 := htot
    have hsc : (S \ matched m).card + (matched m).card = S.card :=
      card_sdiff_add_card_eq_card (filter_subset (fun u ↦ ∃ w ∈ T, χ m u = χ m w) S)
    have : (matched m).card = S.card - k := by omega
    exact this
  have hanti : ∀ k, matched (T.card - 1 + (k + 1)) ⊆ matched (T.card - 1 + k) := by
    intro k u hu
    obtain ⟨huS, w, hwT, hcol⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨huS, w, hwT,
      _root_.SimpleGraph.refinementColoring_eq_of_le (Nat.le_succ _) hcol⟩
  have hanti_le : ∀ a b, a ≤ b → matched (T.card - 1 + b) ⊆ matched (T.card - 1 + a) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact Subset.rfl
    | succ b _ ih => exact (hanti b).trans ih
  by_cases hs1 : S.card = 1
  · have hm0 : (matched (T.card - 1)).card = 1 := by
      simpa [hs1] using hcard_matched 0 (by omega)
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < (matched (T.card - 1)).card)
    obtain ⟨huS, w, hwT, hcol⟩ := mem_filter.1 hu
    have ht2 : 2 ≤ T.card := by
      by_contra hlt
      exact not_isLongRefinement_of_card_eq_two (by omega) hG
    have hcol1 : χ 1 u = χ 1 w :=
      _root_.SimpleGraph.refinementColoring_eq_of_le (by omega : 1 ≤ T.card - 1) hcol
    have hdeg_eq : G.degree u = G.degree w := (refinementColoring_one_const_eq_iff () u w).1 hcol1
    have hdu0 : G.degree u = 0 := by
      rw [← G.card_neighborFinset_eq_degree, card_eq_zero]
      obtain ⟨z, hz⟩ := card_eq_one.1 hs1
      ext x
      simp only [_root_.SimpleGraph.mem_neighborFinset, notMem_empty, iff_false]
      intro hux
      have h1 : u = z := mem_singleton.1 (hz ▸ huS)
      have h2 : x = z := mem_singleton.1 (hz ▸ hS_closed u huS x hux)
      exact G.loopless.irrefl u (h1.trans h2.symm ▸ hux)
    have hfin := refinementColoring_eq_of_degree_eq_zero hdu0 (hdeg_eq.symm.trans hdu0)
      (Fintype.card V - 1)
    exact (mem_sdiff.1 hwT).2 (hG.refinementColoring_injective le_rfl hfin ▸ huS)
  · have hs2 : 2 ≤ S.card := by omega
    have hex_u : ∀ k : Fin S.card,
        ∃ u, matched (T.card - 1 + k.val) \ matched (T.card - 1 + (k.val + 1)) = {u} := by
      intro k
      apply card_eq_one.1
      have h1 := hcard_matched k.val (Nat.le_of_lt k.isLt)
      have h2 := hcard_matched (k.val + 1) k.isLt
      have hsc := card_sdiff_add_card_eq_card (hanti k.val)
      omega
    choose uf huf using hex_u
    have huf_in : ∀ k : Fin S.card,
        uf k ∈ matched (T.card - 1 + k.val) ∧ uf k ∉ matched (T.card - 1 + (k.val + 1)) := by
      intro k
      exact mem_sdiff.1 (by rw [huf k]; exact mem_singleton_self _)
    have huf_mem_iff : ∀ (k : Fin S.card) (m : ℕ), m ≤ S.card →
        (uf k ∈ matched (T.card - 1 + m) ↔ m ≤ k.val) := fun k m _ ↦
      ⟨fun hm ↦ by_contra fun hgt ↦ (huf_in k).2 (hanti_le (k.val + 1) m (by omega) hm),
       fun hle ↦ hanti_le m k.val hle (huf_in k).1⟩
    have huf_S : ∀ k : Fin S.card, uf k ∈ (S : Set V) :=
      fun k ↦ mem_coe.2 (mem_filter.1 (huf_in k).1).1
    have huf_inj : Function.Injective
        (fun k : Fin S.card ↦ (⟨uf k, huf_S k⟩ : {x // x ∈ (S : Set V)})) := by
      intro i j hij
      have heq : uf i = uf j := congrArg Subtype.val hij
      have h1 := (huf_mem_iff j i.val (Nat.le_of_lt i.isLt)).1 (heq ▸ (huf_in i).1)
      have h2 := (huf_mem_iff i j.val (Nat.le_of_lt j.isLt)).1 (heq.symm ▸ (huf_in j).1)
      exact Fin.ext (by omega)
    let f : Fin S.card ≃ {x // x ∈ (S : Set V)} :=
      Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
        ⟨huf_inj, by rw [Fintype.card_fin]; exact (Fintype.card_coe S).symm⟩)
    have hnonadj : ∀ i j : Fin S.card, i.val + 1 < j.val →
        ¬ (G.induce (S : Set V)).Adj (f i) (f j) := by
      intro i j hij hadj
      have hGadj : G.Adj (uf i) (uf j) := hadj
      let m := T.card - 1 + (i.val + 1)
      have hjm : uf j ∈ matched (m + 1) := by
        have h : m + 1 = T.card - 1 + (i.val + 2) := by omega
        rw [h]; exact (huf_mem_iff j (i.val + 2) (by omega)).2 hij
      obtain ⟨_, w, hwT, hcol⟩ := mem_filter.1 hjm
      have hs := _root_.SimpleGraph.refinementColoring_succ (G := G) (χ₀ := fun _ ↦ ()) m
      have hcol' : G.refineColoring (χ m) (uf j) = G.refineColoring (χ m) w := by
        dsimp only [χ] at hcol
        rwa [congrFun hs (uf j), congrFun hs w] at hcol
      rw [_root_.SimpleGraph.refineColoring_eq_refineColoring_iff] at hcol'
      have hmem_c : χ m (uf i) ∈ (G.neighborFinset (uf j)).val.map (χ m) :=
        Multiset.mem_map.2 ⟨uf i, Finset.mem_def.1 ((G.mem_neighborFinset _ _).2 hGadj.symm), rfl⟩
      rw [hcol'.2] at hmem_c
      obtain ⟨w', hw'n, hw'c⟩ := Multiset.mem_map.1 hmem_c
      have hw'T : w' ∈ T :=
        hT_closed w hwT w' ((G.mem_neighborFinset _ _).1 (Finset.mem_def.2 hw'n))
      exact (huf_in i).2 (mem_filter.2 ⟨huf_S i, w', hw'T, hw'c.symm⟩)
    have hS_conn : (G.induce (S : Set V)).Connected := by
      have hmem_iff : ∀ x : V, x ∈ (S : Set V) ↔ x ∈ C.supp :=
        fun x ↦ by simp [S]
      have hpre : (G.induce (S : Set V)).Preconnected := by
        intro a b
        obtain ⟨p⟩ := C.connected_toSimpleGraph ⟨a.val, (hmem_iff a.val).1 a.property⟩
          ⟨b.val, (hmem_iff b.val).1 b.property⟩
        let emb : C.toSimpleGraph →g G.induce (S : Set V) :=
          { toFun := fun x ↦ ⟨x.val, (hmem_iff x.val).2 x.property⟩
            map_rel' := id }
        exact ⟨p.map emb⟩
      exact { preconnected := hpre, nonempty := ⟨f ⟨0, hs_pos⟩⟩ }
    obtain ⟨eS, heS⟩ := exists_nontrivial_auto_of_path_order (G.induce (S : Set V)) hS_conn hs2 f
      hnonadj
    let a0 : {x // x ∈ (S : Set V)} := f ⟨0, by omega⟩
    let a1 : {x // x ∈ (S : Set V)} := f ⟨S.card - 1, by omega⟩
    have hcolS : (G.induce (S : Set V)).refinementColoring (fun _ ↦ ()) (Fintype.card V - 1) a1 =
        (G.induce (S : Set V)).refinementColoring (fun _ ↦ ()) (Fintype.card V - 1) a0 := by
      change (G.induce (S : Set V)).refinementColoring (fun _ ↦ ()) (Fintype.card V - 1)
          (f ⟨S.card - 1, by omega⟩) = _
      rw [← heS]
      exact eS.refinementColoring_apply (χ₀ := fun _ ↦ ()) (ψ₀ := fun _ ↦ ())
        (fun _ ↦ rfl) (Fintype.card V - 1) a0
    have hcolG : χ (Fintype.card V - 1) a1.val = χ (Fintype.card V - 1) a0.val := by
      have e0 := refinementColoring_closed_set (G := G) S hS_closed (Fintype.card V - 1) a0
      have e1 := refinementColoring_closed_set (G := G) S hS_closed (Fintype.card V - 1) a1
      exact e1.trans (hcolS.trans e0.symm)
    have heq01 : a1 = a0 := Subtype.ext (hG.refinementColoring_injective le_rfl hcolG)
    have hidx : (⟨S.card - 1, by omega⟩ : Fin S.card) = ⟨0, by omega⟩ := f.injective heq01
    have : S.card - 1 = 0 := congrArg Fin.val hidx
    omega

/-- No graph of order at least `2` with maximum degree at most `2` is a long-refinement graph. -/
theorem not_isLongRefinement_of_maxDegree_le_two (hcard : 1 < Fintype.card V)
    (hdeg : ∀ v : V, G.degree v ≤ 2) :
    ¬ IsLongRefinement G := by
  classical
  intro hG
  have hconn : G.Connected := IsLongRefinement.connected hG hcard
  have h2deg := IsLongRefinement.card_image_degree_eq_two hG hcard
  have hpos_deg : ∀ v : V, 1 ≤ G.degree v := by
    intro v
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 hcard
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact absurd rfl hvw
    | @cons _ b _ hvb _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.2 ⟨b, (G.mem_neighborFinset _ _).2 hvb⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u : V, G.degree u = 1 := by
    by_contra hall; push Not at hall
    have hsub : univ.image (fun v ↦ G.degree v) ⊆ {2} := by
      intro d hd
      obtain ⟨v, _, rfl⟩ := mem_image.1 hd
      have := hpos_deg v; have := hdeg v; have := hall v
      exact mem_singleton.2 (by omega)
    have := card_le_card hsub
    rw [card_singleton] at this; omega
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, G.neighborFinset u₀ = {u₁} :=
    card_eq_one.1 (by rwa [G.card_neighborFinset_eq_degree])
  have hadj01 : G.Adj u₀ u₁ := (G.mem_neighborFinset _ _).1 (by rw [hu₁]; simp)
  -- Walk deterministically from `(u₀, u₁)` along vertices of degree `2` until hitting degree `1`.
  let nextV (prev cur : V) : Option V := ((G.neighborFinset cur).erase prev).toList.head?
  have hnext_some : ∀ prev cur, G.Adj prev cur → G.degree cur = 2 →
      ∃ nxt, nextV prev cur = some nxt ∧ G.neighborFinset cur = {prev, nxt} ∧ prev ≠ nxt := by
    intro prev cur hpc hdc
    have hmem : prev ∈ G.neighborFinset cur := (G.mem_neighborFinset _ _).2 hpc.symm
    obtain ⟨nxt, hnxt⟩ := card_eq_one.1
      (by rw [card_erase_of_mem hmem, G.card_neighborFinset_eq_degree, hdc] :
        ((G.neighborFinset cur).erase prev).card = 1)
    refine ⟨nxt, by dsimp [nextV]; rw [hnxt]; simp, ?_, ?_⟩
    · ext x
      by_cases hxp : x = prev
      · subst hxp; simp [hmem]
      · have : x ∈ G.neighborFinset cur ↔ x ∈ (G.neighborFinset cur).erase prev := by simp [hxp]
        rw [this, hnxt]; simp [hxp]
    · rintro rfl
      exact (mem_erase.1 (by rw [hnxt]; simp : prev ∈ _)).1 rfl
  have hnext_none : ∀ prev cur, G.Adj prev cur → G.degree cur = 1 →
      G.neighborFinset cur = {prev} := by
    intro prev cur hpc hdc
    obtain ⟨z, hz⟩ := card_eq_one.1 (by rwa [G.card_neighborFinset_eq_degree])
    have : prev = z := mem_singleton.1 (hz ▸ (G.mem_neighborFinset _ _).2 hpc.symm)
    rwa [this]
  let walkStep (p : V × V) : V × V :=
    match nextV p.1 p.2 with
    | some c => (p.2, c)
    | none => p
  let walkPair : ℕ → V × V := fun k ↦ Nat.rec (u₀, u₁) (fun _ p ↦ walkStep p) k
  let seq : ℕ → V := fun k ↦ Nat.rec u₀ (fun j _ ↦ (walkPair j).2) k
  have hwp_adj : ∀ k, G.Adj (walkPair k).1 (walkPair k).2 := by
    intro k
    induction k with
    | zero => exact hadj01
    | succ k ih =>
      have hd12 : G.degree (walkPair k).2 = 1 ∨ G.degree (walkPair k).2 = 2 := by
        have := hpos_deg (walkPair k).2; have := hdeg (walkPair k).2; omega
      rcases hd12 with hd1 | hd2
      · have her : (G.neighborFinset (walkPair k).2).erase (walkPair k).1 = ∅ := by
          rw [hnext_none _ _ ih hd1]; simp
        have hnn : nextV (walkPair k).1 (walkPair k).2 = none := by dsimp [nextV]; rw [her]; simp
        change G.Adj (walkStep (walkPair k)).1 (walkStep (walkPair k)).2
        simpa [walkStep, hnn] using ih
      · obtain ⟨nxt, hnxt, hnf, _⟩ := hnext_some _ _ ih hd2
        have hm : nxt ∈ G.neighborFinset (walkPair k).2 := by rw [hnf]; simp
        change G.Adj (walkStep (walkPair k)).1 (walkStep (walkPair k)).2
        simpa [walkStep, hnxt] using (G.mem_neighborFinset _ _).1 hm
  have hnf_of_mid : ∀ M : ℕ, (∀ k < M, G.degree (seq (k + 1)) = 2) →
      (∀ k ≤ M, (walkPair k).1 = seq k) ∧
      (∀ k < M, G.neighborFinset (seq (k + 1)) = {seq k, seq (k + 2)} ∧
        seq k ≠ seq (k + 2)) := by
    intro M hmid
    have hprev : ∀ k ≤ M, (walkPair k).1 = seq k := by
      intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        obtain ⟨nxt, hnxt, _, _⟩ := hnext_some _ _ (hwp_adj k) (hmid k (by omega))
        change (walkStep (walkPair k)).1 = (walkPair k).2
        simp [walkStep, hnxt]
    refine ⟨hprev, fun k hk ↦ ?_⟩
    obtain ⟨nxt, hnxt, hnf, hne⟩ := hnext_some _ _ (hwp_adj k) (hmid k hk)
    have hnxt_eq : seq (k + 2) = nxt := by
      change (walkStep (walkPair k)).2 = nxt
      simp [walkStep, hnxt]
    rw [hprev k (by omega), ← hnxt_eq] at hnf hne
    exact ⟨hnf, hne⟩
  have hno_repeat : ∀ M : ℕ, (∀ k < M, G.degree (seq (k + 1)) = 2) →
      (∀ a b, a < b → b ≤ M → seq a ≠ seq b) := by
    intro M hmid
    obtain ⟨_, hnf⟩ := hnf_of_mid M hmid
    intro a b
    induction b using Nat.strong_induction_on generalizing a with
    | ind b ih =>
      intro hab hbM heq
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      by_cases hi0 : a = 0
      · subst hi0
        have h1 : G.degree (seq 0) = 1 := hu₀
        have h2 : G.degree (seq (j' + 1)) = 2 := hmid j' (by omega)
        exact absurd (h1.symm.trans (heq ▸ h2)) (by decide)
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        have hpm : seq j' ∈ G.neighborFinset (seq (i' + 1)) := by
          rw [heq, (hnf j' (by omega)).1]; simp
        rw [(hnf i' (by omega)).1, mem_insert, mem_singleton] at hpm
        rcases hpm with h1 | h2
        · exact ih j' (Nat.lt_succ_self j') i' (by omega) (by omega) h1.symm
        · by_cases hlt : i' + 2 < j'
          · exact ih j' (Nat.lt_succ_self j') (i' + 2) hlt (by omega) h2.symm
          · by_cases heq2 : i' + 2 = j'
            · subst heq2; exact (hnf (i' + 1) (by omega)).2 heq
            · have : j' = i' + 1 := by omega
              subst this
              have hm : seq (i' + 1) ∈ G.neighborFinset (seq (i' + 2)) := by
                rw [(hnf (i' + 1) (by omega)).1]; simp
              rw [← heq] at hm
              exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).1 hm)
  have hex_stop : ∃ m : ℕ, G.degree (seq (m + 1)) = 1 := by
    by_contra hns; push Not at hns
    have hmid : ∀ k, G.degree (seq (k + 1)) = 2 := fun k ↦ by
      have := hpos_deg (seq (k + 1)); have := hdeg (seq (k + 1)); have := hns k; omega
    have hinj : Function.Injective seq := fun a b hab ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hno_repeat b (fun k _ ↦ hmid k) a b h le_rfl hab
      · exact hno_repeat a (fun k _ ↦ hmid k) b a h le_rfl hab.symm
    exact (Infinite.of_injective seq hinj).not_finite inferInstance
  let m := Nat.find hex_stop
  have hm_stop : G.degree (seq (m + 1)) = 1 := Nat.find_spec hex_stop
  have hmid : ∀ k < m, G.degree (seq (k + 1)) = 2 := fun k hk ↦ by
    have := hpos_deg (seq (k + 1)); have := hdeg (seq (k + 1))
    have := Nat.find_min hex_stop hk; omega
  obtain ⟨hprev, hnf_mid⟩ := hnf_of_mid m hmid
  have hnf_end : G.neighborFinset (seq (m + 1)) = {seq m} := by
    have h := hnext_none _ _ (hwp_adj m) hm_stop
    rwa [hprev m le_rfl] at h
  have hnf_start : G.neighborFinset (seq 0) = {seq 1} := hu₁
  have hno_end : ∀ a < m + 1, seq a ≠ seq (m + 1) := by
    intro a ha heq
    by_cases ha0 : a = 0
    · subst ha0
      have hm1 : seq m ∈ G.neighborFinset (seq 0) := by rw [heq, hnf_end]; simp
      rw [hnf_start, mem_singleton] at hm1
      by_cases hm0 : m = 0
      · have h01 : u₀ = u₁ := by simpa [hm0, seq, walkPair] using heq
        exact G.loopless.irrefl u₀ (h01 ▸ hadj01)
      · by_cases hm1' : m = 1
        · exact (hnf_mid 0 (by omega)).2 (by simpa [hm1'] using heq)
        · exact hno_repeat m hmid 1 m (by omega) le_rfl hm1.symm
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
      have h1 := hmid a' (by omega)
      rw [heq, hm_stop] at h1; omega
  let g : Fin (m + 2) → V := fun i ↦ seq i.val
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hlt : ∀ a b : ℕ, a < b → b ≤ m + 1 → seq a ≠ seq b := fun a b hab hb ↦ by
      by_cases hbm : b ≤ m
      · exact hno_repeat m hmid a b hab hbm
      · have : b = m + 1 := by omega
        subst this; exact hno_end a hab
    have : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne this with h | h
    · exact hlt i.val j.val h (by omega) hij
    · exact hlt j.val i.val h (by omega) hij.symm
  have hg_surj : Function.Surjective g := by
    intro x
    obtain ⟨p⟩ := hconn (seq 0) x
    have hwalk : ∀ {y z : V}, G.Walk y z → (∃ i : Fin (m + 2), g i = y) →
        ∃ j : Fin (m + 2), g j = z := by
      intro y z q
      induction q with
      | nil => exact id
      | @cons a b c hab q ih =>
        rintro ⟨i, rfl⟩
        apply ih
        have hbm : b ∈ G.neighborFinset (seq i.val) := (G.mem_neighborFinset _ _).2 hab
        by_cases hi0 : i.val = 0
        · rw [hi0, hnf_start, mem_singleton] at hbm; exact ⟨⟨1, by omega⟩, hbm.symm⟩
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          rw [hk] at hbm
          by_cases hkm : k < m
          · rw [(hnf_mid k hkm).1, mem_insert, mem_singleton] at hbm
            rcases hbm with rfl | rfl
            · exact ⟨⟨k, by omega⟩, rfl⟩
            · exact ⟨⟨k + 2, by omega⟩, rfl⟩
          · have hkm' : k = m := by have := i.isLt; omega
            rw [hkm', hnf_end, mem_singleton] at hbm; exact ⟨⟨m, by omega⟩, hbm.symm⟩
    exact hwalk p ⟨⟨0, by omega⟩, rfl⟩
  let f : Fin (m + 2) ≃ V := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  have hnonadj : ∀ i j : Fin (m + 2), i.val + 1 < j.val → ¬ G.Adj (f i) (f j) := by
    intro i j hij hadj
    have hjm : seq j.val ∈ G.neighborFinset (seq i.val) := (G.mem_neighborFinset _ _).2 hadj
    by_cases hi0 : i.val = 0
    · rw [hi0, hnf_start, mem_singleton] at hjm
      have hjeq : j = ⟨1, by omega⟩ := hg_inj hjm
      have : j.val = 1 := congrArg Fin.val hjeq
      omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      rw [hk] at hjm
      rw [(hnf_mid k (by have := j.isLt; omega)).1, mem_insert, mem_singleton] at hjm
      rcases hjm with h1 | h2
      · have hjeq : j = ⟨k, by omega⟩ := hg_inj h1
        have : j.val = k := congrArg Fin.val hjeq; omega
      · have hjeq : j = ⟨k + 2, by omega⟩ := hg_inj h2
        have : j.val = k + 2 := congrArg Fin.val hjeq; omega
  obtain ⟨e, he⟩ := exists_nontrivial_auto_of_path_order G hconn (by omega : 2 ≤ m + 2) f hnonadj
  have hfix : e (f ⟨0, by omega⟩) = f ⟨0, by omega⟩ :=
    congrArg (fun φ : G ≃g G ↦ φ (f ⟨0, by omega⟩)) (hG.eq_refl_of_iso e)
  have hval : m + 1 = 0 := congrArg Fin.val (f.injective (he.symm.trans hfix))
  omega

end LongRefinement

end PaperLib.SimpleGraph
