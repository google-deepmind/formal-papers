/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Finite.Sum

import Mathlib.Data.Finset.Max
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Sum Graphs, Sum Numbers, and Sum Range Numbers

This module establishes the foundational theory of Harary sum labellings, sum graphs, the sum
number `PaperLib.SimpleGraph.sumNumber`, the labeling range `PaperLib.SimpleGraph.labelingRange`,
and the sum range number `PaperLib.SimpleGraph.sumRangeNumber` for simple graphs, proved under
standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.IsSumLabeling`, `PaperLib.SimpleGraph.IsSumGraph`.
- `PaperLib.SimpleGraph.sumNumber`.
- `PaperLib.SimpleGraph.labelingRange`, `PaperLib.SimpleGraph.sumRangeNumber`.

## Main results

- `PaperLib.SimpleGraph.Iso.isSumLabeling_comp_iff`, `PaperLib.SimpleGraph.Iso.isSumGraph_iff`,
  `PaperLib.SimpleGraph.isSumLabeling_sum_bot_iff`,
  `PaperLib.SimpleGraph.IsSumLabeling.exists_isIsolated_of_nonempty`,
  `PaperLib.SimpleGraph.not_isSumGraph_of_hasNoIsolatedVertices`.
- `PaperLib.SimpleGraph.exists_le_card_edgeFinset_isSumGraph`,
  `PaperLib.SimpleGraph.exists_isSumGraph_sum_bot_fin`,
  `PaperLib.SimpleGraph.isSumGraph_sum_bot_sumNumber`,
  `PaperLib.SimpleGraph.isSumGraph_sum_bot_succ`, `PaperLib.SimpleGraph.sumNumber_le_iff`,
  `PaperLib.SimpleGraph.sumNumber_le_card_edgeFinset`,
  `PaperLib.SimpleGraph.minDegree_le_sumNumber`, `PaperLib.SimpleGraph.Iso.sumNumber_eq`.
- `PaperLib.SimpleGraph.two_mul_card_sub_le_labelingRange`,
  `PaperLib.SimpleGraph.two_mul_card_sub_le_sumRangeNumber`.
- `PaperLib.SimpleGraph.not_isSumGraph_cycleGraph_three`,
  `PaperLib.SimpleGraph.isSumLabeling_cycleGraph_three_sum_bot_two`,
  `PaperLib.SimpleGraph.sumNumber_cycleGraph_three`,
  `PaperLib.SimpleGraph.sumNumber_pathGraph_two`,
  `PaperLib.SimpleGraph.sumRangeNumber_pathGraph_two`.

## References

- F. Harary, *Sum graphs and difference graphs*, Congressus Numerantium 72 (1990), 101–108.
- J. Kratochvíl, M. Miller, and M. Nguyen, *On sum graphs and sum numbers*, Journal of Graph
  Theory 37 (2001), no. 4, 244–253, doi:10.1002/jgt.1018.
- S. Singla, A. Tiwari, and A. Tripathi, *Some results on the spum of graphs*, Discrete Applied
  Mathematics 298 (2021), 166–176, doi:10.1016/j.dam.2021.03.025.
* Henning Fernau, Kshitij Gajjar, *Sum Labelling Graphs of Maximum Degree Two*, arXiv:2301.02178
  (2023) (source licensed under CC BY 4.0).

## Tags

sum graph, sum labeling, sum number, sum range number, Harary
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### 1. Sum Labellings and Sum Graphs -/

section IsSumLabeling

/-- A vertex labelling `f : V → ℕ` is a **sum labelling** of `G` if every label is positive, `f` is
injective, and distinct vertices `u ≠ v` are adjacent in `G` if and only if `f u + f v` is the
label of some vertex in `V`. -/
def IsSumLabeling (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v : V, 0 < f v) ∧
  Function.Injective f ∧
  ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ∃ w : V, f u + f v = f w)

/-- Logical characterization of `PaperLib.SimpleGraph.IsSumLabeling`. -/
@[grind =]
theorem isSumLabeling_iff {G : SimpleGraph V} {f : V → ℕ} :
    IsSumLabeling G f ↔
      (∀ v : V, 0 < f v) ∧ Function.Injective f ∧
        ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ∃ w : V, f u + f v = f w) := Iff.rfl

/-- Constructor for `PaperLib.SimpleGraph.IsSumLabeling`. -/
theorem IsSumLabeling.mk {G : SimpleGraph V} {f : V → ℕ} (hpos : ∀ v : V, 0 < f v)
    (hinj : Function.Injective f)
    (hadj : ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ∃ w : V, f u + f v = f w)) :
    IsSumLabeling G f :=
  ⟨hpos, hinj, hadj⟩

/-- Every vertex label of a sum labelling is positive. -/
theorem IsSumLabeling.pos {f : V → ℕ} (hf : IsSumLabeling G f) (v : V) : 0 < f v := hf.1 v

/-- A sum labelling is injective. -/
theorem IsSumLabeling.injective {f : V → ℕ} (hf : IsSumLabeling G f) : Function.Injective f :=
  hf.2.1

/-- Distinct vertices are adjacent iff their label sum lies in the image of `f`. -/
theorem IsSumLabeling.adj_iff {f : V → ℕ} (hf : IsSumLabeling G f) {u v : V} (huv : u ≠ v) :
    G.Adj u v ↔ ∃ w : V, f u + f v = f w := hf.2.2 huv

/-- Adjacency characterization of a sum labelling without an explicit distinctness premise. -/
theorem IsSumLabeling.adj_iff' {f : V → ℕ} (hf : IsSumLabeling G f) (u v : V) :
    G.Adj u v ↔ u ≠ v ∧ ∃ w : V, f u + f v = f w :=
  ⟨fun h ↦ ⟨h.ne, (hf.adj_iff h.ne).mp h⟩, fun ⟨hne, h⟩ ↦ (hf.adj_iff hne).mpr h⟩

/-- Every edge of a sum-labelled graph has its endpoint label sum in the range of `f`. -/
theorem IsSumLabeling.exists_add_eq_of_adj {f : V → ℕ} (hf : IsSumLabeling G f) {u v : V}
    (hadj : G.Adj u v) : ∃ w : V, f u + f v = f w :=
  (hf.adj_iff hadj.ne).mp hadj

/-- Distinct vertices whose label sum appears in the range of `f` are adjacent. -/
theorem IsSumLabeling.adj_of_add_eq {f : V → ℕ} (hf : IsSumLabeling G f) {u v w : V}
    (huv : u ≠ v) (hsum : f u + f v = f w) : G.Adj u v :=
  (hf.adj_iff huv).mpr ⟨w, hsum⟩

/-- Distinct non-adjacent vertices have label sum outside `Set.range f`. -/
theorem IsSumLabeling.notMem_range_add_of_not_adj {f : V → ℕ} (hf : IsSumLabeling G f) {u v : V}
    (huv : u ≠ v) (hnot : ¬ G.Adj u v) : f u + f v ∉ Set.range f := by
  rintro ⟨w, hw⟩
  exact hnot (hf.adj_of_add_eq huv hw.symm)

/-- Transport of sum labellings along a graph isomorphism. -/
theorem IsSumLabeling.comp_iso (e : G ≃g H) {f : W → ℕ} (hf : IsSumLabeling H f) :
    IsSumLabeling G (f ∘ e) := by
  refine ⟨fun v ↦ hf.pos (e v), hf.injective.comp e.injective, fun u v huv ↦ ?_⟩
  rw [← e.map_rel_iff, hf.adj_iff (e.injective.ne huv)]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simp [hw]⟩, fun ⟨w, hw⟩ ↦ ⟨e w, hw⟩⟩

/-- Precomposing a labelling by a graph isomorphism preserves `IsSumLabeling`. -/
theorem Iso.isSumLabeling_comp_iff (e : G ≃g H) {f : W → ℕ} :
    IsSumLabeling G (f ∘ e) ↔ IsSumLabeling H f := by
  refine ⟨fun hg ↦ ?_, fun hh ↦ hh.comp_iso e⟩
  have hcomp : (f ∘ e) ∘ e.symm = f := by
    ext w
    simp
  rw [← hcomp]
  exact hg.comp_iso e.symm

/-- Scaling every vertex label of a sum labelling by a positive integer constant preserves
`IsSumLabeling`. -/
theorem IsSumLabeling.mul_const {f : V → ℕ} (hf : IsSumLabeling G f) {c : ℕ} (hc : 0 < c) :
    IsSumLabeling G (fun v ↦ c * f v) := by
  refine ⟨fun v ↦ Nat.mul_pos hc (hf.pos v),
    fun u v huv ↦ hf.injective (Nat.eq_of_mul_eq_mul_left hc huv), fun u v huv ↦ ?_⟩
  rw [hf.adj_iff huv]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, by rw [← Nat.mul_add, hw]⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, Nat.eq_of_mul_eq_mul_left hc ?_⟩
    rw [Nat.mul_add, hw]

/-- Sum-labelling characterization of a disjoint union `G ⊕g ⊥` with isolated vertices `W`. -/
theorem isSumLabeling_sum_bot_iff {G : SimpleGraph V} {f : V ⊕ W → ℕ} :
    IsSumLabeling (G ⊕g (⊥ : SimpleGraph W)) f ↔
      (∀ x, 0 < f x) ∧ Function.Injective f ∧
      (∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ∃ z, f (.inl u) + f (.inl v) = f z)) ∧
      (∀ (u : V) (i : W) (z : V ⊕ W), f (.inl u) + f (.inr i) ≠ f z) ∧
      (∀ ⦃i j : W⦄, i ≠ j → ∀ (z : V ⊕ W), f (.inr i) + f (.inr j) ≠ f z) := by
  refine ⟨fun hf ↦ ⟨hf.pos, hf.injective, ?_, ?_, ?_⟩, fun ⟨hpos, hinj, hG, hVI, hII⟩ ↦ ?_⟩
  · intro u v huv
    simpa [sum_adj] using hf.adj_iff (Sum.inl_injective.ne huv)
  · intro u i z hz
    have hadj := (hf.adj_iff (by simp)).mpr ⟨z, hz⟩
    simp [sum_adj] at hadj
  · intro i j hij z hz
    have hadj := (hf.adj_iff (Sum.inr_injective.ne hij)).mpr ⟨z, hz⟩
    simp [sum_adj] at hadj
  · refine ⟨hpos, hinj, fun x y hxy ↦ ?_⟩
    rcases x with u | i <;> rcases y with v | j
    · simpa [sum_adj] using hG (fun h ↦ hxy (congrArg Sum.inl h))
    · simp only [sum_adj, false_iff, not_exists]
      exact hVI u j
    · simp only [sum_adj, false_iff, not_exists]
      intro z hz
      exact hVI v i z (by rw [add_comm, hz])
    · simp only [sum_adj, bot_adj, false_iff, not_exists]
      exact hII (fun h ↦ hxy (congrArg Sum.inr h))

/-- Any vertex maximizing the labels of a sum labelling must be isolated. -/
theorem IsSumLabeling.isIsolated_of_forall_le {f : V → ℕ} (hf : IsSumLabeling G f) {v : V}
    (hmax : ∀ w : V, f w ≤ f v) : G.IsIsolated v := by
  intro w hadj
  obtain ⟨z, hz⟩ := hf.exists_add_eq_of_adj hadj
  have hle := hmax z
  have hpos := hf.pos w
  omega

/-- Every nonempty finite graph admitting a sum labelling has at least one isolated vertex. -/
theorem IsSumLabeling.exists_isIsolated_of_nonempty [Finite V] [Nonempty V] {f : V → ℕ}
    (hf : IsSumLabeling G f) : ∃ v : V, G.IsIsolated v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨v, hf.isIsolated_of_forall_le fun w ↦ hv w (Finset.mem_univ w)⟩

/-- In a sum labelling of `G ⊕g ⊥` where `G` has no isolated vertices and `V` is nonempty, the
global maximum label lies on an isolated vertex of `W` and strictly dominates every vertex label of
`G`. -/
theorem IsSumLabeling.exists_inr_forall_inl_lt [Finite V] [Finite W] [Nonempty V]
    {G : SimpleGraph V} (hnoiso : G.HasNoIsolatedVertices) {f : V ⊕ W → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph W)) f) :
    ∃ i : W, (∀ x : V ⊕ W, f x ≤ f (.inr i)) ∧ ∀ v : V, f (.inl v) < f (.inr i) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hmax : ∀ x : V ⊕ W, f x ≤ f z := fun x ↦ hz x (Finset.mem_univ x)
  have hiso : (G ⊕g (⊥ : SimpleGraph W)).IsIsolated z := hf.isIsolated_of_forall_le hmax
  rcases z with v | i
  · obtain ⟨w, hvw⟩ := hnoiso v
    exact absurd (sum_adj_inl.mpr hvw) (hiso (.inl w))
  · refine ⟨i, hmax, fun v ↦ ?_⟩
    exact lt_of_le_of_ne (hmax (.inl v)) (hf.injective.ne (by simp))

/-- A graph `G` is a **sum graph** if it admits a sum labelling. -/
def IsSumGraph (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℕ, IsSumLabeling G f

/-- Logical characterization of `PaperLib.SimpleGraph.IsSumGraph`. -/
@[grind =]
theorem isSumGraph_iff {G : SimpleGraph V} :
    IsSumGraph G ↔ ∃ f : V → ℕ, IsSumLabeling G f := Iff.rfl

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsSumGraph`. -/
theorem Iso.isSumGraph_iff (e : G ≃g H) : IsSumGraph G ↔ IsSumGraph H :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, (Iso.isSumLabeling_comp_iff e.symm).mpr hf⟩,
   fun ⟨f, hf⟩ ↦ ⟨f ∘ e, (Iso.isSumLabeling_comp_iff e).mpr hf⟩⟩

/-- Every graph on an empty vertex type is a sum graph. -/
@[simp]
theorem isSumGraph_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : IsSumGraph G :=
  ⟨isEmptyElim, fun v ↦ isEmptyElim v, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩

private lemma pow_inj_of_one_lt {b : ℕ} (hb : 1 < b) : Function.Injective (fun k ↦ b ^ k) :=
  fun a c h ↦ by
    rcases Nat.lt_trichotomy a c with hlt | he | hgt
    · exact absurd h (Nat.pow_lt_pow_right hb hlt).ne
    · exact he
    · exact absurd h.symm (Nat.pow_lt_pow_right hb hgt).ne

/-- Any finite edgeless graph is a sum graph (using powers of `2`). -/
theorem isSumGraph_bot_of_finite [Finite V] : IsSumGraph (⊥ : SimpleGraph V) := by
  classical
  have := Fintype.ofFinite V
  let e := Fintype.equivFin V
  refine ⟨fun v ↦ 2 ^ (e v).val, fun _ ↦ Nat.two_pow_pos _, ?_, fun u v huv ↦ ?_⟩
  · intro u v h
    exact e.injective (Fin.ext (pow_inj_of_one_lt (by decide : 1 < 2) h))
  · simp only [bot_adj, false_iff, not_exists]
    intro w hw
    have hne : (e u).val ≠ (e v).val := fun heq ↦ huv (e.injective (Fin.ext heq))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : 2 ^ (e v).val < 2 ^ (e u).val + 2 ^ (e v).val :=
        Nat.lt_add_of_pos_left (Nat.two_pow_pos _)
      have h2 : 2 ^ (e u).val + 2 ^ (e v).val < 2 ^ ((e v).val + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt) _
      rw [hw] at h1 h2
      rcases Nat.lt_trichotomy (e w).val (e v).val with hwv | hwv | hwv
      · exact absurd (Nat.pow_lt_pow_right (by decide : 1 < 2) hwv) (not_lt_of_gt h1)
      · exact absurd hwv (fun h ↦ lt_irrefl _ (h ▸ h1))
      · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hwv
        omega
    · have h1 : 2 ^ (e u).val < 2 ^ (e u).val + 2 ^ (e v).val :=
        Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
      have h2 : 2 ^ (e u).val + 2 ^ (e v).val < 2 ^ ((e u).val + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt) _
      rw [hw] at h1 h2
      rcases Nat.lt_trichotomy (e w).val (e u).val with hwu | hwu | hwu
      · exact absurd (Nat.pow_lt_pow_right (by decide : 1 < 2) hwu) (not_lt_of_gt h1)
      · exact absurd hwu (fun h ↦ lt_irrefl _ (h ▸ h1))
      · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hwu
        omega

/-- Every nonempty finite sum graph has at least one isolated vertex. -/
theorem IsSumGraph.exists_isIsolated_of_nonempty [Finite V] [Nonempty V] (hG : IsSumGraph G) :
    ∃ v : V, G.IsIsolated v :=
  let ⟨_, hf⟩ := hG
  hf.exists_isIsolated_of_nonempty

/-- A nonempty finite graph with no isolated vertices is never a sum graph. -/
theorem not_isSumGraph_of_hasNoIsolatedVertices [Finite V] [Nonempty V]
    (hG : G.HasNoIsolatedVertices) : ¬ (IsSumGraph G) := by
  intro hsum
  obtain ⟨v, hv⟩ := hsum.exists_isIsolated_of_nonempty
  obtain ⟨w, hvw⟩ := hG v
  exact hv w hvw

end IsSumLabeling

/-! ### 2. Unconditional Upper Bound and the Sum Number -/

section SumNumber

private lemma eight_pow_mod_seven (k : ℕ) : 8 ^ k % 7 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

private lemma eight_pow_pair_eq_iff {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (heq : 8 ^ a + 8 ^ b = 8 ^ c + 8 ^ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have aux : ∀ p q r s : ℕ, p < q → r < s → 8 ^ p + 8 ^ q = 8 ^ r + 8 ^ s →
      p = r ∧ q = s := by
    intro p q r s hpq hrs hsum
    have hqs : q = s := by
      rcases Nat.lt_trichotomy q s with hlt | he | hgt
      · have hpow : 8 ^ p < 8 ^ q := Nat.pow_lt_pow_right (by decide : 1 < 8) hpq
        have h1 : 8 ^ p + 8 ^ q < 8 ^ (q + 1) := by
          calc 8 ^ p + 8 ^ q < 8 ^ q + 8 ^ q := Nat.add_lt_add_right hpow _
            _ ≤ 8 ^ q * 8 := by omega
            _ = 8 ^ (q + 1) := (Nat.pow_succ 8 q).symm
        have h2 : 8 ^ (q + 1) ≤ 8 ^ s := Nat.pow_le_pow_right (by decide : 0 < 8) hlt
        exact absurd (hsum ▸ h1.trans_le h2) (not_lt_of_ge (Nat.le_add_left _ _))
      · exact he
      · have hpow : 8 ^ r < 8 ^ s := Nat.pow_lt_pow_right (by decide : 1 < 8) hrs
        have h1 : 8 ^ r + 8 ^ s < 8 ^ (s + 1) := by
          calc 8 ^ r + 8 ^ s < 8 ^ s + 8 ^ s := Nat.add_lt_add_right hpow _
            _ ≤ 8 ^ s * 8 := by omega
            _ = 8 ^ (s + 1) := (Nat.pow_succ 8 s).symm
        have h2 : 8 ^ (s + 1) ≤ 8 ^ q := Nat.pow_le_pow_right (by decide : 0 < 8) hgt
        exact absurd (hsum.symm ▸ h1.trans_le h2) (not_lt_of_ge (Nat.le_add_left _ _))
    subst hqs
    have hpow : 8 ^ p = 8 ^ r := Nat.add_right_cancel hsum
    exact ⟨pow_inj_of_one_lt (by decide : 1 < 8) hpow, rfl⟩
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hcd with h2 | h2
  · obtain ⟨rfl, rfl⟩ := aux a b c d h1 h2 heq
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := aux a b d c h1 h2 (by omega)
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := aux b a c d h1 h2 (by omega)
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := aux b a d c h1 h2 (by omega)
    exact Or.inl ⟨rfl, rfl⟩

private lemma sym2_mk_out (x : Sym2 V) : s(x.out.1, x.out.2) = x := Quot.out_eq x

/-- Every finite simple graph admits a sum-graph extension with at most `#G.edgeFinset` isolated
vertices (explicit base-`8` weighting). -/
theorem exists_le_card_edgeFinset_isSumGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ k : ℕ, k ≤ #G.edgeFinset ∧ IsSumGraph (G ⊕g (⊥ : SimpleGraph (Fin k))) := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eE : Fin #G.edgeFinset ≃ G.edgeFinset := G.edgeFinset.equivFin.symm
  let edgeVal : Fin #G.edgeFinset → ℕ := fun i ↦
    8 ^ (eV (eE i).val.out.1).val + 8 ^ (eV (eE i).val.out.2).val
  have hadj_eE : ∀ i : Fin #G.edgeFinset, G.Adj (eE i).val.out.1 (eE i).val.out.2 := fun i ↦ by
    have hi : (eE i).val ∈ G.edgeSet := G.mem_edgeFinset.mp (eE i).property
    rwa [← sym2_mk_out (eE i).val] at hi
  have hedgeVal_ne : ∀ i : Fin #G.edgeFinset,
      (eV (eE i).val.out.1).val ≠ (eV (eE i).val.out.2).val := fun i heq ↦
    (hadj_eE i).ne (eV.injective (Fin.ext heq))
  let f : V ⊕ Fin #G.edgeFinset → ℕ := Sum.elim (fun v ↦ 8 ^ (eV v).val) edgeVal
  have ha : ∀ v : V, (8 ^ (eV v).val) % 7 = 1 := fun v ↦ eight_pow_mod_seven _
  have hEdge : ∀ i : Fin #G.edgeFinset, edgeVal i % 7 = 2 := fun i ↦ by
    dsimp only [edgeVal]
    rw [Nat.add_mod, eight_pow_mod_seven, eight_pow_mod_seven]
  refine ⟨#G.edgeFinset, le_rfl, f, isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (v | i)
    · exact Nat.pow_pos (by decide)
    · exact Nat.add_pos_left (Nat.pow_pos (by decide)) _
  · rintro (u | i) (v | j) heq
    · exact congrArg Sum.inl (eV.injective (Fin.ext (pow_inj_of_one_lt (by decide : 1 < 8) heq)))
    · have hmod := congrArg (· % 7) heq
      change (8 ^ (eV u).val) % 7 = edgeVal j % 7 at hmod
      rw [ha u, hEdge j] at hmod
      omega
    · have hmod := congrArg (· % 7) heq
      change edgeVal i % 7 = (8 ^ (eV v).val) % 7 at hmod
      rw [hEdge i, ha v] at hmod
      omega
    · have hcases := eight_pow_pair_eq_iff (hedgeVal_ne i) (hedgeVal_ne j) heq
      have hsym : (eE i).val = (eE j).val := by
        rw [← sym2_mk_out (eE i).val, ← sym2_mk_out (eE j).val]
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [eV.injective (Fin.ext h1), eV.injective (Fin.ext h2)]
        · rw [eV.injective (Fin.ext h1), eV.injective (Fin.ext h2), Sym2.eq_swap]
      exact congrArg Sum.inr (eE.injective (Subtype.ext hsym))
  · intro u v huv
    constructor
    · intro hadj
      let edge : G.edgeFinset := ⟨s(u, v), G.mem_edgeFinset.mpr hadj⟩
      refine ⟨.inr (eE.symm edge), ?_⟩
      change 8 ^ (eV u).val + 8 ^ (eV v).val = edgeVal (eE.symm edge)
      have hsym : s((eE (eE.symm edge)).val.out.1, (eE (eE.symm edge)).val.out.2) = s(u, v) := by
        rw [sym2_mk_out, eE.apply_symm_apply]
      dsimp only [edgeVal]
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm]
    · rintro ⟨w | j, hw⟩
      · have hmod := congrArg (· % 7) hw
        change (8 ^ (eV u).val + 8 ^ (eV v).val) % 7 = (8 ^ (eV w).val) % 7 at hmod
        rw [Nat.add_mod, ha u, ha v, ha w] at hmod
        omega
      · have hcases := eight_pow_pair_eq_iff (fun h ↦ huv (eV.injective (Fin.ext h)))
          (hedgeVal_ne j) hw
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [eV.injective (Fin.ext h1), eV.injective (Fin.ext h2)]
          exact hadj_eE j
        · rw [eV.injective (Fin.ext h1), eV.injective (Fin.ext h2)]
          exact (hadj_eE j).symm
  · intro u i z hz
    have hmod := congrArg (· % 7) hz
    rcases z with w | j
    · change (8 ^ (eV u).val + edgeVal i) % 7 = (8 ^ (eV w).val) % 7 at hmod
      rw [Nat.add_mod, ha u, hEdge i, ha w] at hmod
      omega
    · change (8 ^ (eV u).val + edgeVal i) % 7 = edgeVal j % 7 at hmod
      rw [Nat.add_mod, ha u, hEdge i, hEdge j] at hmod
      omega
  · intro i j _ z hz
    have hmod := congrArg (· % 7) hz
    rcases z with w | k
    · change (edgeVal i + edgeVal j) % 7 = (8 ^ (eV w).val) % 7 at hmod
      rw [Nat.add_mod, hEdge i, hEdge j, ha w] at hmod
      omega
    · change (edgeVal i + edgeVal j) % 7 = edgeVal k % 7 at hmod
      rw [Nat.add_mod, hEdge i, hEdge j, hEdge k] at hmod
      omega

/-- Every finite simple graph becomes a sum graph after adding finitely many isolated vertices. -/
theorem exists_isSumGraph_sum_bot_fin [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, IsSumGraph (G ⊕g (⊥ : SimpleGraph (Fin k))) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨k, _, hk⟩ := exists_le_card_edgeFinset_isSumGraph G
  exact ⟨k, hk⟩

/-- Appending one additional isolated vertex preserves the property of being a sum-graph extension
for finite graphs (assigning the new vertex strictly more than twice the existing maximum label). -/
theorem isSumGraph_sum_bot_succ [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsSumGraph (G ⊕g (⊥ : SimpleGraph (Fin k)))) :
    IsSumGraph (G ⊕g (⊥ : SimpleGraph (Fin (k + 1)))) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨f, hf⟩ := h
  let M : ℕ :=
    if hne : Nonempty (V ⊕ Fin k) then
      f (Finset.exists_max_image Finset.univ f Finset.univ_nonempty).choose
    else 0
  have hle_M : ∀ x : V ⊕ Fin k, f x ≤ M := fun x ↦ by
    dsimp [M]
    split_ifs with hne
    · exact (Finset.exists_max_image Finset.univ f Finset.univ_nonempty).choose_spec.2
        x (Finset.mem_univ x)
    · exact False.elim (hne ⟨x⟩)
  let N : ℕ := 2 * M + 1
  let e : Fin (k + 1) ≃ Fin k ⊕ Unit :=
    ⟨fun i ↦ if hi : i.val < k then .inl ⟨i.val, hi⟩ else .inr (),
     Sum.elim Fin.castSucc (fun _ ↦ Fin.last k),
     fun i ↦ by
       by_cases hi : i.val < k
       · simp [hi]
       · have hi' : i = Fin.last k :=
           Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi))
         simp [hi'],
     fun x ↦ by
       rcases x with j | ⟨⟩
       · simp [j.isLt]
       · simp⟩
  let f' : V ⊕ Fin (k + 1) → ℕ := fun x ↦ match x with
    | .inl v => f (.inl v)
    | .inr i => match e i with
      | .inl j => f (.inr j)
      | .inr _ => N
  have hcast : ∀ j : Fin k, f' (.inr (Fin.castSucc j)) = f (.inr j) := fun j ↦ by
    simp [f', e, j.isLt]
  have hlast : f' (.inr (Fin.last k)) = N := by
    simp [f', e]
  have hpos_f' : ∀ x, 0 < f' x := by
    rintro (v | i)
    · exact hf.pos _
    · dsimp [f']
      cases e i with
      | inl j => exact hf.pos _
      | inr _ => exact Nat.succ_pos _
  have hlt_N : ∀ x : V ⊕ Fin k, f x < N := fun x ↦ by
    have := hle_M x
    dsimp [N]; omega
  have hlt_N' : ∀ {x : V ⊕ Fin (k + 1)}, x ≠ .inr (Fin.last k) → f' x < N := by
    rintro (v | i) hne
    · exact hlt_N (.inl v)
    · dsimp [f']
      cases hei : e i with
      | inl j => exact hlt_N (.inr j)
      | inr u =>
        exfalso
        apply hne
        have := congrArg e.symm hei
        rw [e.symm_apply_apply] at this
        simpa [e] using this
  have hinj_f' : Function.Injective f' := by
    rintro (u | i) (v | j) heq
    · exact congrArg Sum.inl (Sum.inl.inj (hf.injective heq))
    · cases hej : e j with
      | inl j' =>
        have : f (.inl u) = f (.inr j') := by simpa [f', hej] using heq
        exact absurd (hf.injective this) (by simp)
      | inr _ =>
        have h1 : f (.inl u) < N := hlt_N (.inl u)
        have h2 : f (.inl u) = N := by simpa [f', hej] using heq
        omega
    · cases hei : e i with
      | inl i' =>
        have : f (.inr i') = f (.inl v) := by simpa [f', hei] using heq
        exact absurd (hf.injective this) (by simp)
      | inr _ =>
        have h1 : f (.inl v) < N := hlt_N (.inl v)
        have h2 : N = f (.inl v) := by simpa [f', hei] using heq
        omega
    · cases hei : e i with
      | inl i' =>
        cases hej : e j with
        | inl j' =>
          have hij : i' = j' := Sum.inr.inj (hf.injective (by simpa [f', hei, hej] using heq))
          exact congrArg Sum.inr (e.injective (by rw [hei, hej, hij]))
        | inr _ =>
          have h1 : f (.inr i') < N := hlt_N (.inr i')
          have h2 : f (.inr i') = N := by simpa [f', hei, hej] using heq
          omega
      | inr _ =>
        cases hej : e j with
        | inl j' =>
          have h1 : f (.inr j') < N := hlt_N (.inr j')
          have h2 : N = f (.inr j') := by simpa [f', hei, hej] using heq
          omega
        | inr _ => exact congrArg Sum.inr (e.injective (by rw [hei, hej]))
  refine ⟨f', isSumLabeling_sum_bot_iff.mpr ⟨hpos_f', hinj_f', ?_, ?_, ?_⟩⟩
  · intro u v huv
    constructor
    · intro hadj
      obtain ⟨w, hw⟩ := (hf.adj_iff (Sum.inl_injective.ne huv)).mp (sum_adj_inl.mpr hadj)
      rcases w with w' | j
      · exact ⟨.inl w', hw⟩
      · exact ⟨.inr (Fin.castSucc j), by simpa [hcast] using hw⟩
    · rintro ⟨w | j, hw⟩
      · exact sum_adj_inl.mp ((hf.adj_iff (Sum.inl_injective.ne huv)).mpr ⟨.inl w, hw⟩)
      · cases hej : e j with
        | inl j' =>
          have hw' : f (.inl u) + f (.inl v) = f (.inr j') := by simpa [f', hej] using hw
          exact sum_adj_inl.mp ((hf.adj_iff (Sum.inl_injective.ne huv)).mpr ⟨.inr j', hw'⟩)
        | inr _ =>
          have hu : f (.inl u) ≤ M := hle_M (.inl u)
          have hv : f (.inl v) ≤ M := hle_M (.inl v)
          have hw' : f (.inl u) + f (.inl v) = N := by simpa [f', hej] using hw
          dsimp [N] at hw'; omega
  · intro u i z hz
    cases hei : e i with
    | inl i' =>
      rcases z with w | j
      · have hz' : f (.inl u) + f (.inr i') = f (.inl w) := by simpa [f', hei] using hz
        exact (isSumLabeling_sum_bot_iff.mp hf).2.2.2.1 u i' (.inl w) hz'
      · cases hej : e j with
        | inl j' =>
          have hz' : f (.inl u) + f (.inr i') = f (.inr j') := by simpa [f', hei, hej] using hz
          exact (isSumLabeling_sum_bot_iff.mp hf).2.2.2.1 u i' (.inr j') hz'
        | inr _ =>
          have hu : f (.inl u) ≤ M := hle_M (.inl u)
          have hi' : f (.inr i') ≤ M := hle_M (.inr i')
          have hz' : f (.inl u) + f (.inr i') = N := by simpa [f', hei, hej] using hz
          dsimp [N] at hz'; omega
    | inr _ =>
      have hu : 0 < f' (.inl u) := hpos_f' (.inl u)
      have hz' : N + f' (.inl u) = f' z := by simpa [f', hei, add_comm] using hz
      have hzle : f' z ≤ N := by
        by_cases hzn : z = .inr (Fin.last k)
        · subst hzn; rw [hlast]
        · exact le_of_lt (hlt_N' hzn)
      omega
  · intro i j hij z hz
    cases hei : e i with
    | inl i' =>
      cases hej : e j with
      | inl j' =>
        have hij' : i' ≠ j' := fun h ↦ hij (e.injective (by rw [hei, hej, h]))
        rcases z with w | m
        · have hz' : f (.inr i') + f (.inr j') = f (.inl w) := by simpa [f', hei, hej] using hz
          exact (isSumLabeling_sum_bot_iff.mp hf).2.2.2.2 hij' (.inl w) hz'
        · cases hem : e m with
          | inl m' =>
            have hz' : f (.inr i') + f (.inr j') = f (.inr m') := by
              simpa [f', hei, hej, hem] using hz
            exact (isSumLabeling_sum_bot_iff.mp hf).2.2.2.2 hij' (.inr m') hz'
          | inr _ =>
            have hi' : f (.inr i') ≤ M := hle_M (.inr i')
            have hj' : f (.inr j') ≤ M := hle_M (.inr j')
            have hz' : f (.inr i') + f (.inr j') = N := by simpa [f', hei, hej, hem] using hz
            dsimp [N] at hz'; omega
      | inr _ =>
        have hi' : 0 < f' (.inr i) := hpos_f' (.inr i)
        have hz' : f' (.inr i) + N = f' z := by simpa [f', hej] using hz
        have hzle : f' z ≤ N := by
          by_cases hzn : z = .inr (Fin.last k)
          · subst hzn; rw [hlast]
          · exact le_of_lt (hlt_N' hzn)
        omega
    | inr _ =>
      have hj' : 0 < f' (.inr j) := hpos_f' (.inr j)
      have hz' : N + f' (.inr j) = f' z := by simpa [f', hei] using hz
      have hzle : f' z ≤ N := by
        by_cases hzn : z = .inr (Fin.last k)
        · subst hzn; rw [hlast]
        · exact le_of_lt (hlt_N' hzn)
      omega

/-- The **sum number** `G.sumNumber` (denoted $\sigma(G)$) of a finite simple graph `G` is the
least natural number `k` such that `G ⊕g (⊥ : SimpleGraph (Fin k))` is a sum graph. -/
noncomputable def sumNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_isSumGraph_sum_bot_fin G)

/-- Adding `sumNumber G` isolated vertices to `G` produces a sum graph. -/
theorem isSumGraph_sum_bot_sumNumber [Finite V] (G : SimpleGraph V) :
    IsSumGraph (G ⊕g (⊥ : SimpleGraph (Fin (sumNumber G)))) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_isSumGraph_sum_bot_fin G)

/-- If `G ⊕g ⊥_k` is a sum graph, then `sumNumber G ≤ k`. -/
theorem sumNumber_le_of_isSumGraph [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsSumGraph (G ⊕g (⊥ : SimpleGraph (Fin k)))) : sumNumber G ≤ k :=
  @Nat.find_min' _ (Classical.decPred _) (exists_isSumGraph_sum_bot_fin G) _ h

/-- `sumNumber G ≤ k` iff `G ⊕g ⊥_k` is a sum graph. -/
@[simp]
theorem sumNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    sumNumber G ≤ k ↔ IsSumGraph (G ⊕g (⊥ : SimpleGraph (Fin k))) := by
  constructor
  · intro hle
    obtain ⟨m, rfl⟩ : ∃ m, k = sumNumber G + m := ⟨k - (sumNumber G), by omega⟩
    induction m with
    | zero => simpa using (isSumGraph_sum_bot_sumNumber G)
    | succ m ih => exact isSumGraph_sum_bot_succ (by simpa [Nat.add_assoc] using ih)
  · exact sumNumber_le_of_isSumGraph

/-- Lower-bound characterization `k ≤ sumNumber G`. -/
theorem le_sumNumber_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ sumNumber G ↔ ∀ m < k, ¬ IsSumGraph (G ⊕g (⊥ : SimpleGraph (Fin m))) := by
  classical
  simpa only [sumNumber] using Nat.le_find_iff (exists_isSumGraph_sum_bot_fin G) k

/-- Exact characterization of `sumNumber G = k`. -/
theorem sumNumber_eq_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    sumNumber G = k ↔ IsSumGraph (G ⊕g (⊥ : SimpleGraph (Fin k))) ∧
      ∀ m < k, ¬ IsSumGraph (G ⊕g (⊥ : SimpleGraph (Fin m))) := by
  rw [Nat.eq_iff_le_and_ge, sumNumber_le_iff, le_sumNumber_iff]

/-- Every finite simple graph satisfies `sumNumber G ≤ #G.edgeFinset`. -/
theorem sumNumber_le_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    sumNumber G ≤ #G.edgeFinset := by
  obtain ⟨k, hk, hsum⟩ := exists_le_card_edgeFinset_isSumGraph G
  exact (sumNumber_le_of_isSumGraph hsum).trans hk

/-- Isomorphic finite graphs have equal sum numbers. -/
theorem Iso.sumNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : sumNumber G = sumNumber H := by
  have hiso : ∀ k, IsSumGraph (G ⊕g (⊥ : SimpleGraph (Fin k))) ↔
      IsSumGraph (H ⊕g (⊥ : SimpleGraph (Fin k))) :=
    fun k ↦ Iso.isSumGraph_iff (Iso.sumCongr e (Iso.refl (G := (⊥ : SimpleGraph (Fin k)))))
  apply le_antisymm
  · exact sumNumber_le_of_isSumGraph ((hiso (sumNumber H)).mpr (isSumGraph_sum_bot_sumNumber H))
  · exact sumNumber_le_of_isSumGraph ((hiso (sumNumber G)).mp (isSumGraph_sum_bot_sumNumber G))

/-- Any graph on an empty vertex type has sum number `0`. -/
@[simp]
theorem sumNumber_bot_of_isEmpty [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    sumNumber G = 0 := by
  rw [← Nat.le_zero, sumNumber_le_iff]
  exact isSumGraph_of_isEmpty _

/-- Every nonempty finite graph without isolated vertices has positive sum number. -/
theorem sumNumber_pos_of_hasNoIsolatedVertices [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) : 0 < sumNumber G := by
  by_contra h0
  rw [Nat.not_lt, Nat.le_zero] at h0
  have : IsEmpty (Fin (sumNumber G)) := by rw [h0]; exact Fin.isEmpty
  have hiso : G ≃g G ⊕g (⊥ : SimpleGraph (Fin (sumNumber G))) :=
    ⟨(Equiv.sumEmpty V (Fin (sumNumber G))).symm, fun {a b} ↦ by simp [sum_adj]⟩
  exact not_isSumGraph_of_hasNoIsolatedVertices hG
    ((Iso.isSumGraph_iff hiso).mpr (isSumGraph_sum_bot_sumNumber G))

/-- **Harary's minimum-degree lower bound**: for every finite simple graph `G`, `δ(G) ≤ σ(G)`. -/
theorem minDegree_le_sumNumber [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree ≤ sumNumber G := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨f, hf⟩ := isSumGraph_sum_bot_sumNumber G
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v ↦ f (.inl v))
      Finset.univ_nonempty
    have hinj : ∀ u : G.neighborFinset v₀,
        ∃ i : Fin (sumNumber G), f (.inl v₀) + f (.inl u.val) = f (.inr i) := by
      intro ⟨u, hu⟩
      have hadj : G.Adj v₀ u := (G.mem_neighborFinset v₀ u).mp hu
      obtain ⟨z, hz⟩ := hf.exists_add_eq_of_adj (sum_adj_inl.mpr hadj)
      rcases z with w | i
      · have hle : f (.inl w) ≤ f (.inl v₀) := hv₀ w (Finset.mem_univ w)
        have hpos : 0 < f (.inl u) := hf.pos (.inl u)
        omega
      · exact ⟨i, hz⟩
    let phi : G.neighborFinset v₀ → Fin (sumNumber G) := fun u ↦ (hinj u).choose
    have hphi_inj : Function.Injective phi := fun u₁ u₂ heq ↦ by
      have h1 := (hinj u₁).choose_spec
      have h2 := (hinj u₂).choose_spec
      have heq' : (hinj u₁).choose = (hinj u₂).choose := heq
      rw [heq'] at h1
      have hfu : f (.inl u₁.val) = f (.inl u₂.val) := by omega
      exact Subtype.ext (Sum.inl.inj (hf.injective hfu))
    have hcard : Fintype.card (G.neighborFinset v₀) ≤ Fintype.card (Fin (sumNumber G)) :=
      Fintype.card_le_of_injective phi hphi_inj
    rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, Fintype.card_fin] at hcard
    exact (G.minDegree_le_degree v₀).trans hcard
  · have := not_nonempty_iff.mp hV
    simp [minDegree_of_subsingleton]

end SumNumber

/-! ### 3. Labeling Range and Sum Range Number -/

section SumRange

/-- The **range** `labelingRange f` of a labelling `f : U → ℕ` is
`sSup (Set.range f) - sInf (Set.range f)` (which equals `max f - min f` when `U` is finite and
nonempty, and `0` when `U` is empty). -/
noncomputable def labelingRange (f : U → ℕ) : ℕ :=
  sSup (Set.range f) - sInf (Set.range f)

/-- On a finite nonempty domain, `labelingRange f` equals `f umax - f umin`. -/
theorem labelingRange_eq_sub [Finite U] [Nonempty U] {f : U → ℕ} {umin umax : U}
    (hmin : ∀ u : U, f umin ≤ f u) (hmax : ∀ u : U, f u ≤ f umax) :
    labelingRange f = f umax - f umin := by
  have hsSup : sSup (Set.range f) = f umax := by
    refine le_antisymm (csSup_le (Set.range_nonempty f) ?_)
      (le_csSup (Set.finite_range f).bddAbove ⟨umax, rfl⟩)
    rintro _ ⟨u, rfl⟩
    exact hmax u
  have hsInf : sInf (Set.range f) = f umin := by
    refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨umin, rfl⟩)
      (le_csInf (Set.range_nonempty f) ?_)
    rintro _ ⟨u, rfl⟩
    exact hmin u
  rw [labelingRange, hsSup, hsInf]

/-- Every pairwise difference `f u - f v` is bounded above by `labelingRange f`. -/
theorem sub_le_labelingRange [Finite U] (f : U → ℕ) (u v : U) :
    f u - f v ≤ labelingRange f := by
  have hle : f u ≤ sSup (Set.range f) := le_csSup (Set.finite_range f).bddAbove ⟨u, rfl⟩
  have hge : sInf (Set.range f) ≤ f v := csInf_le (OrderBot.bddBelow _) ⟨v, rfl⟩
  rw [labelingRange]
  omega

/-- Upper-bound characterization of `labelingRange f` on finite nonempty domains. -/
theorem labelingRange_le_iff [Finite U] [Nonempty U] {f : U → ℕ} {r : ℕ} :
    labelingRange f ≤ r ↔ ∀ u v : U, f u - f v ≤ r := by
  refine ⟨fun h u v ↦ (sub_le_labelingRange f u v).trans h, fun h ↦ ?_⟩
  classical
  have := Fintype.ofFinite U
  obtain ⟨umax, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨umin, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  rw [labelingRange_eq_sub (fun u ↦ hmin u (Finset.mem_univ u))
    (fun u ↦ hmax u (Finset.mem_univ u))]
  exact h umax umin

/-- Precomposing by an equivalence leaves `labelingRange` invariant. -/
theorem labelingRange_comp_equiv (e : U ≃ V) (f : V → ℕ) :
    labelingRange (f ∘ e) = labelingRange f := by
  have hrange : Set.range (f ∘ e) = Set.range f := by
    ext n
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨e u, hu⟩, fun ⟨v, hv⟩ ↦ ⟨e.symm v, by simp [hv]⟩⟩
  rw [labelingRange, labelingRange, hrange]

/-- Every finite simple graph admits some sum-graph extension with finite range. -/
theorem exists_isSumLabeling_labelingRange [Finite V] (G : SimpleGraph V) :
    ∃ r : ℕ, ∃ (k : ℕ) (f : V ⊕ Fin k → ℕ),
      IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin k))) f ∧ labelingRange f = r := by
  obtain ⟨k, f, hf⟩ := exists_isSumGraph_sum_bot_fin G
  exact ⟨labelingRange f, k, f, hf, rfl⟩

/-- The **sum range number** `sumRangeNumber G` (denoted $r_\sigma(G)$) of a finite simple graph
`G` is the minimum range `labelingRange f` of a sum labelling `f` of
`G ⊕g (⊥ : SimpleGraph (Fin k))` over all `k : ℕ`. -/
noncomputable def sumRangeNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_isSumLabeling_labelingRange G)

/-- Existence of a sum labelling attaining `sumRangeNumber G`. -/
theorem sumRangeNumber_spec [Finite V] (G : SimpleGraph V) :
    ∃ (k : ℕ) (f : V ⊕ Fin k → ℕ),
      IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin k))) f ∧ labelingRange f = sumRangeNumber G :=
  @Nat.find_spec _ (Classical.decPred _) (exists_isSumLabeling_labelingRange G)

/-- Every sum labelling of `G ⊕g ⊥_k` has range at least `sumRangeNumber G`. -/
theorem sumRangeNumber_le [Finite V] {G : SimpleGraph V} {k : ℕ} {f : V ⊕ Fin k → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin k))) f) :
    sumRangeNumber G ≤ labelingRange f :=
  @Nat.find_min' _ (Classical.decPred _) (exists_isSumLabeling_labelingRange G) _ ⟨k, f, hf, rfl⟩

/-- Lower-bound characterization of `sumRangeNumber G`. -/
theorem le_sumRangeNumber_iff [Finite V] {G : SimpleGraph V} {r : ℕ} :
    r ≤ sumRangeNumber G ↔
      ∀ (k : ℕ) (f : V ⊕ Fin k → ℕ),
        IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin k))) f → r ≤ labelingRange f := by
  constructor
  · intro hr k f hf
    exact hr.trans (sumRangeNumber_le hf)
  · intro h
    obtain ⟨k, f, hf, hrf⟩ := sumRangeNumber_spec G
    exact hrf ▸ h k f hf

private lemma sumRangeNumber_le_of_iso {A B : Type*} [Finite A] [Finite B]
    {GA : SimpleGraph A} {GB : SimpleGraph B} (e : GA ≃g GB) :
    sumRangeNumber GA ≤ sumRangeNumber GB := by
  obtain ⟨k, f, hf, hrf⟩ := sumRangeNumber_spec GB
  let iso : GA ⊕g (⊥ : SimpleGraph (Fin k)) ≃g GB ⊕g (⊥ : SimpleGraph (Fin k)) :=
    Iso.sumCongr e (Iso.refl (G := (⊥ : SimpleGraph (Fin k))))
  have hf' : IsSumLabeling (GA ⊕g (⊥ : SimpleGraph (Fin k))) (f ∘ iso) :=
    ((Iso.isSumLabeling_comp_iff iso)).mpr hf
  rw [← hrf, ← labelingRange_comp_equiv iso.toEquiv f]
  exact sumRangeNumber_le hf'

/-- Isomorphic finite graphs have equal sum range numbers. -/
theorem Iso.sumRangeNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : sumRangeNumber G = sumRangeNumber H :=
  le_antisymm (sumRangeNumber_le_of_iso e) (sumRangeNumber_le_of_iso e.symm)

/-- Lower bound on the range of any sum labelling of `G ⊕g ⊥` for a graph `G` without isolated
vertices: `2 * |V| - (Δ(G) - δ(G)) - 2 ≤ r(f)`. -/
theorem two_mul_card_sub_le_labelingRange [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.HasNoIsolatedVertices) {k : ℕ} {f : V ⊕ Fin k → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin k))) f) :
    2 * Fintype.card V - (G.maxDegree - G.minDegree) - 2 ≤ labelingRange f := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₁, _, hv₁⟩ := Finset.exists_min_image Finset.univ (fun v ↦ f (.inl v))
      Finset.univ_nonempty
    obtain ⟨vₙ, _, hvₙ⟩ := Finset.exists_max_image Finset.univ (fun v ↦ f (.inl v))
      Finset.univ_nonempty
    obtain ⟨zₘ, _, hzₘ⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    set a₁ : ℕ := f (.inl v₁)
    set aₙ : ℕ := f (.inl vₙ)
    set M : ℕ := f zₘ
    have ha₁_le : ∀ v : V, a₁ ≤ f (.inl v) := fun v ↦ hv₁ v (Finset.mem_univ v)
    have hle_aₙ : ∀ v : V, f (.inl v) ≤ aₙ := fun v ↦ hvₙ v (Finset.mem_univ v)
    have hle_M : ∀ x : V ⊕ Fin k, f x ≤ M := fun x ↦ hzₘ x (Finset.mem_univ x)
    have ha₁M : a₁ ≤ M := hle_M (.inl v₁)
    have hM_sub : M - a₁ ≤ labelingRange f := sub_le_labelingRange f zₘ (.inl v₁)
    let S₁ : Finset ℕ := Finset.univ.image (fun v : V ↦ f (.inl v))
    let S₂ : Finset ℕ := (G.neighborFinset vₙ).image (fun u : V ↦ aₙ + f (.inl u))
    let rem : Finset V := Finset.univ \ insert v₁ (G.neighborFinset v₁)
    let S₃ : Finset ℕ := rem.image (fun w : V ↦ a₁ + f (.inl w))
    have hS₁_sub : S₁ ⊆ Finset.Icc a₁ M := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨ha₁_le v, hle_M (.inl v)⟩
    have hS₂_sub : S₂ ⊆ Finset.Icc a₁ M := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      have hadj : G.Adj vₙ u := (G.mem_neighborFinset vₙ u).mp hu
      obtain ⟨z, hz⟩ := hf.exists_add_eq_of_adj (sum_adj_inl.mpr hadj)
      have hzM : f z ≤ M := hle_M z
      have ha₁ₙ : a₁ ≤ aₙ := ha₁_le vₙ
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hS₃_sub : S₃ ⊆ Finset.Icc a₁ M := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
      have hw' := Finset.mem_sdiff.mp hw
      have hnot_adj : ¬ G.Adj v₁ w := fun hadj ↦
        hw'.2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v₁ w).mpr hadj))
      obtain ⟨u, hu⟩ := hG w
      have hu_ne : u ≠ v₁ := fun h ↦ hnot_adj ((h ▸ hu).symm)
      have ha₁u : a₁ < f (.inl u) :=
        lt_of_le_of_ne (ha₁_le u) (fun h ↦ hu_ne (Sum.inl.inj (hf.injective h.symm)))
      obtain ⟨z, hz⟩ := hf.exists_add_eq_of_adj (sum_adj_inl.mpr hu)
      have hzM : f z ≤ M := hle_M z
      exact Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩
    have hS₁_range : ∀ y ∈ S₁, y ∈ Set.range f := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      exact ⟨.inl v, rfl⟩
    have hS₂_range : ∀ y ∈ S₂, y ∈ Set.range f := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      have hadj : G.Adj vₙ u := (G.mem_neighborFinset vₙ u).mp hu
      obtain ⟨z, hz⟩ := hf.exists_add_eq_of_adj (sum_adj_inl.mpr hadj)
      exact ⟨z, hz.symm⟩
    have hS₃_not_range : ∀ y ∈ S₃, y ∉ Set.range f := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
      have hw' := Finset.mem_sdiff.mp hw
      have hne : v₁ ≠ w := fun h ↦ hw'.2 (Finset.mem_insert_self v₁ _ |> fun hm ↦ h ▸ hm)
      have hnot_adj : ¬ G.Adj v₁ w := fun hadj ↦
        hw'.2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v₁ w).mpr hadj))
      exact hf.notMem_range_add_of_not_adj (Sum.inl_injective.ne hne)
        (fun h ↦ hnot_adj (sum_adj_inl.mp h))
    have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
      rcases Finset.mem_image.mp hy1 with ⟨v, _, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨u, _, hu⟩
      have hle : f (.inl v) ≤ aₙ := hle_aₙ v
      have hpos : 0 < f (.inl u) := hf.pos (.inl u)
      omega
    have hdisj13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun y hy1 hy3 ↦
      hS₃_not_range y hy3 (hS₁_range y hy1)
    have hdisj23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun y hy2 hy3 ↦
      hS₃_not_range y hy3 (hS₂_range y hy2)
    have hcard_union : #S₁ + #S₂ + #S₃ ≤ #(Finset.Icc a₁ M) := by
      have hsub : S₁ ∪ S₂ ∪ S₃ ⊆ Finset.Icc a₁ M :=
        Finset.union_subset (Finset.union_subset hS₁_sub hS₂_sub) hS₃_sub
      have hunion12 : #(S₁ ∪ S₂) = #S₁ + #S₂ := Finset.card_union_of_disjoint hdisj12
      have hunion123 : #(S₁ ∪ S₂ ∪ S₃) = #(S₁ ∪ S₂) + #S₃ :=
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩)
      rw [← hunion12, ← hunion123]
      exact Finset.card_le_card hsub
    have hS₁_card : #S₁ = Fintype.card V := by
      rw [Finset.card_image_of_injective _ (fun u v h ↦ Sum.inl.inj (hf.injective h)),
        Finset.card_univ]
    have hS₂_card : #S₂ = G.degree vₙ := by
      rw [Finset.card_image_of_injective _ (fun u v h ↦ Sum.inl.inj (hf.injective (by omega))),
        G.card_neighborFinset_eq_degree]
    have hS₃_card : #S₃ = #rem :=
      Finset.card_image_of_injective _ (fun u v h ↦ Sum.inl.inj (hf.injective (by omega)))
    have hrem_card : Fintype.card V ≤ #rem + (1 + G.degree v₁) := by
      have h1 : Fintype.card V ≤ #rem + #(insert v₁ (G.neighborFinset v₁)) := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card_sdiff_add_card
      have h2 : #(insert v₁ (G.neighborFinset v₁)) ≤ 1 + G.degree v₁ := by
        rw [← G.card_neighborFinset_eq_degree v₁]
        exact (Finset.card_insert_le _ _).trans (by omega)
      omega
    have hIcc : #(Finset.Icc a₁ M) = M + 1 - a₁ := Nat.card_Icc a₁ M
    have hδ : G.minDegree ≤ G.degree vₙ := G.minDegree_le_degree vₙ
    have hΔ : G.degree v₁ ≤ G.maxDegree := G.degree_le_maxDegree v₁
    have hδΔ : G.minDegree ≤ G.maxDegree := G.minDegree_le_maxDegree
    have hΔn : G.maxDegree < Fintype.card V := G.maxDegree_lt_card_verts
    omega
  · have := not_nonempty_iff.mp hV
    simp [Fintype.card_eq_zero]

/-- **Degree-spread lower bound on the sum range number** (Singla–Tiwari–Tripathi 2021): for any
finite graph `G` without isolated vertices, `2 * |V| - (Δ(G) - δ(G)) - 2 ≤ r_σ(G)`. -/
theorem two_mul_card_sub_le_sumRangeNumber [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.HasNoIsolatedVertices) :
    2 * Fintype.card V - (G.maxDegree - G.minDegree) - 2 ≤ sumRangeNumber G := by
  obtain ⟨k, f, hf, hrf⟩ := sumRangeNumber_spec G
  rw [← hrf]
  exact two_mul_card_sub_le_labelingRange hG hf

end SumRange

/-! ### 4. Small Benchmark Graphs -/

section Witnesses

/-- The triangle graph `cycleGraph 3` is not a sum graph (every vertex has degree `2`). -/
theorem not_isSumGraph_cycleGraph_three : ¬ IsSumGraph (cycleGraph 3) := by
  refine not_isSumGraph_of_hasNoIsolatedVertices fun v ↦ ?_
  have hdeg : (cycleGraph 3).degree v = 2 := cycleGraph_degree_three_le (n := 0) (v := v)
  exact ((cycleGraph 3).degree_pos_iff_exists_adj v).mp (by omega)

/-- Valid sum labelling `(1, 4, 3; 7, 5)` of `cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2))`. -/
theorem isSumLabeling_cycleGraph_three_sum_bot_two :
    IsSumLabeling (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2))) (Sum.elim ![1, 4, 3] ![7, 5]) := by
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | i)
    · fin_cases v <;> decide
    · fin_cases i <;> decide
  · rintro (u | i) (v | j) heq
    · fin_cases u <;> fin_cases v <;> simp_all
    · fin_cases u <;> fin_cases j <;> simp_all
    · fin_cases i <;> fin_cases v <;> simp_all
    · fin_cases i <;> fin_cases j <;> simp_all
  · intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd rfl huv
      | decide
  · intro u i z
    fin_cases u <;> fin_cases i <;> rcases z with w | j <;>
      first | (fin_cases w <;> simp) | (fin_cases j <;> simp)
  · intro i j hij z
    fin_cases i <;> fin_cases j <;> rcases z with w | m <;>
      first | exact absurd rfl hij | (fin_cases w <;> simp) | (fin_cases m <;> simp)

/-- The triangle `cycleGraph 3` has sum number `2`. -/
theorem sumNumber_cycleGraph_three : sumNumber (cycleGraph 3) = 2 := by
  apply le_antisymm
  · exact sumNumber_le_of_isSumGraph ⟨_, isSumLabeling_cycleGraph_three_sum_bot_two⟩
  · have hreg : (cycleGraph 3).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 0)
    have hmin : (cycleGraph 3).minDegree = 2 := hreg.minDegree_eq
    exact hmin ▸ minDegree_le_sumNumber (cycleGraph 3)

private lemma isSumLabeling_pathGraph_two_sum_bot_one :
    IsSumLabeling (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 1))) (Sum.elim ![1, 2] ![3]) := by
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | i)
    · fin_cases v <;> decide
    · fin_cases i; decide
  · rintro (u | i) (v | j) heq
    · fin_cases u <;> fin_cases v <;> simp_all
    · fin_cases u <;> (fin_cases j; simp_all)
    · fin_cases i; fin_cases v <;> simp_all
    · fin_cases i; fin_cases j; simp_all
  · intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd rfl huv
      | decide
  · intro u i z
    fin_cases u <;> (fin_cases i; rcases z with w | j <;>
      first | (fin_cases w <;> simp) | (fin_cases j; simp))
  · intro i j hij _
    exact absurd (Subsingleton.elim i j) hij

/-- The single-edge path `pathGraph 2` has sum number `1` and sum range number `2`, witnessing
sharpness of the lower bound `two_mul_card_sub_le_sumRangeNumber`. -/
theorem sumNumber_pathGraph_two : sumNumber (pathGraph 2) = 1 := by
  apply le_antisymm
  · exact sumNumber_le_of_isSumGraph ⟨_, isSumLabeling_pathGraph_two_sum_bot_one⟩
  · refine sumNumber_pos_of_hasNoIsolatedVertices fun v ↦ ?_
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩

/-- The single-edge path `pathGraph 2` has sum range number `2`, witnessing sharpness of
`two_mul_card_sub_le_sumRangeNumber`. -/
theorem sumRangeNumber_pathGraph_two : sumRangeNumber (pathGraph 2) = 2 := by
  apply le_antisymm
  · refine (sumRangeNumber_le isSumLabeling_pathGraph_two_sum_bot_one).trans ?_
    rw [labelingRange_eq_sub (umin := .inl 0) (umax := .inr 0)]
    · decide
    · intro u; rcases u with u | i <;> first | (fin_cases u <;> decide) | (fin_cases i; decide)
    · intro u; rcases u with u | i <;> first | (fin_cases u <;> decide) | (fin_cases i; decide)
  · have hnoiso : (pathGraph 2).HasNoIsolatedVertices := fun v ↦ by
      fin_cases v
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
    have hlb := two_mul_card_sub_le_sumRangeNumber hnoiso
    have hcard : Fintype.card (Fin 2) = 2 := by simp
    have hreg : (pathGraph 2).IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
    have hdeg1 : (pathGraph 2).minDegree = 1 := hreg.minDegree_eq
    have hdeg2 : (pathGraph 2).maxDegree = 1 := hreg.maxDegree_eq
    rw [hcard, hdeg1, hdeg2] at hlb
    exact hlb

end Witnesses

end PaperLib.SimpleGraph
