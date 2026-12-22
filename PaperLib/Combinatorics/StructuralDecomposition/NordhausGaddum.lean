module

public import PaperLib.Combinatorics.StructuralDecomposition.PseudoSplit

import PaperLib.Combinatorics.SimpleGraph.Brooks
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Nordhaus–Gaddum Extremal Graphs and Pseudo-Split Characterization

This module develops the chromatic Nordhaus–Gaddum sum inequality and the complete structural
classification of finite Nordhaus–Gaddum extremal simple graphs (`IsNordhausGaddum`) on canonical
`SimpleGraph` carriers, under standard Lean axioms:

1. **Nordhaus–Gaddum predicate & invariance (`def:sd_nordhaus_gaddum`,
   `prop:sd_nordhaus_gaddum_basic`)**: `SimpleGraph.IsNordhausGaddum`, self-complementarity
   (`IsNordhausGaddum.compl`, `isNordhausGaddum_compl`), isomorphism invariance
   (`Iso.isNordhausGaddum_iff`), and nonemptiness (`IsNordhausGaddum.nonempty`).
2. **Nordhaus–Gaddum chromatic sum upper bound (`thm:sd_nordhaus_gaddum_upper`)**:
   `SimpleGraph.chromaticNumber_add_compl_le`, via degree-ordered degeneracy colorings.
3. **Chromatic numbers of split graphs and `C₅` pseudo-split partitions
   (`thm:sd_nordhaus_gaddum_sufficient`)**: `IsSplit.chromaticNumber_eq_cliqueNum`,
   `IsSplit.chromaticNumber_compl_eq_indepNum`,
   `IsBalancedSplit.chromaticNumber_add_compl_eq_natCard`, `IsBalancedSplit.not_isNordhausGaddum`,
   `IsUnbalancedSplit.isNordhausGaddum`,
   `IsPseudoSplitPartition.chromaticNumber_eq_of_iso_cycleGraph_five`,
   `IsPseudoSplitPartition.chromaticNumber_compl_eq_of_iso_cycleGraph_five`, and
   `IsPseudoSplitPartition.isNordhausGaddum_of_iso_cycleGraph_five`.
4. **Finck–Starr–Turner / Cheng–Collins–Trenk characterization (`thm:sd_nordhaus_gaddum_iff`)**:
   `isNordhausGaddum_iff_isPseudoSplit_and_not_isBalancedSplit` and
   `isNordhausGaddum_iff_isUnbalancedSplit_or_exists_isPseudoSplitPartition`.
5. **Concrete witnesses (`rem:sd_nordhaus_gaddum_witnesses`)**:
   `isNordhausGaddum_cycleGraph_five`, `isNordhausGaddum_top_fin_two`,
   `isNordhausGaddum_top_fin_one`, `not_isNordhausGaddum_pathGraph_four`,
   `not_isNordhausGaddum_cycleGraph_four`, and `not_isNordhausGaddum_empty`.

## Main declarations

- `SimpleGraph.IsNordhausGaddum`, `SimpleGraph.isNordhausGaddum_compl`,
  `SimpleGraph.Iso.isNordhausGaddum_iff`, `SimpleGraph.IsNordhausGaddum.nonempty`
- `SimpleGraph.chromaticNumber_add_compl_le`
- `SimpleGraph.IsSplit.chromaticNumber_eq_cliqueNum`,
  `SimpleGraph.IsSplit.chromaticNumber_compl_eq_indepNum`,
  `SimpleGraph.IsBalancedSplit.not_isNordhausGaddum`,
  `SimpleGraph.IsUnbalancedSplit.isNordhausGaddum`,
  `SimpleGraph.IsPseudoSplitPartition.isNordhausGaddum_of_iso_cycleGraph_five`
- `SimpleGraph.isNordhausGaddum_iff_isPseudoSplit_and_not_isBalancedSplit`,
  `SimpleGraph.isNordhausGaddum_iff_isUnbalancedSplit_or_exists_isPseudoSplitPartition`

## References

* Hany Ibrahim, *Characterizations for split graphs and unbalanced split graphs*,
  arXiv:2107.10660 (2021) (source licensed under CC BY 4.0).
-/

open scoped Finset

namespace SimpleGraph

/-! ### Private Structural and Coloring Helpers -/

section PrivateHelpers

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def complIso (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    change Hᶜ.Adj (e x) (e y) ↔ Gᶜ.Adj x y
    rw [compl_adj, compl_adj, e.injective.ne_iff, e.map_adj_iff]

private def induceComplIso (G : SimpleGraph V) (s : Set V) : Gᶜ.induce s ≃g (G.induce s)ᶜ where
  toEquiv := Equiv.refl s
  map_rel_iff' {x y} := by
    rw [Equiv.refl_apply, compl_adj, induce_adj, induce_adj, compl_adj]
    exact ⟨fun ⟨hne, hn⟩ ↦ ⟨fun h ↦ hne (Subtype.ext h), hn⟩,
      fun ⟨hne, hn⟩ ↦ ⟨fun h ↦ hne (congrArg Subtype.val h), hn⟩⟩

private noncomputable def induceImageIso (G : SimpleGraph V) {U : Set V} (C : Set U) :
    (G.induce U).induce C ≃g G.induce (Subtype.val '' C) where
  toEquiv := Equiv.Set.image Subtype.val C Subtype.val_injective
  map_rel_iff' := Iff.rfl

private lemma disjoint_image_of_injective {f : V → W} (hf : f.Injective) {A B : Set V}
    (h : Disjoint A B) : Disjoint (f '' A) (f '' B) :=
  Set.disjoint_left.mpr fun _ ⟨_, ha, hae⟩ ⟨_, hb, hbe⟩ ↦
    h.notMem_of_mem_left ha (hf (hae.trans hbe.symm) ▸ hb)

private lemma chromaticNumber_eq_coe_toNat [Finite V] (G : SimpleGraph V) :
    (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  exact ENat.natCast_toNat (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne

private lemma card_earlierNeighborFinset_le_degree [Fintype V] {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (ord : Fin n ≃ V) (i : Fin n) :
    #(G.earlierNeighborFinset ord i) ≤ G.degree (ord i) := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn ord
    (fun j hj ↦ Finset.mem_coe.mpr
      ((mem_neighborFinset G (ord i) (ord j)).mpr (mem_earlierNeighborFinset.mp hj).2.symm))
    (fun _ _ _ _ h ↦ ord.injective h)

private lemma card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.val < k) = k := by
  refine (Finset.card_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩).trans
    (Finset.card_range k)

private def cycleFivePinColor : Fin 5 → Fin 3
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2

private lemma cycleFivePinColor_valid {x y : Fin 5} (hadj : (cycleGraph 5).Adj x y) :
    cycleFivePinColor x ≠ cycleFivePinColor y := by
  fin_cases x <;> fin_cases y <;> revert hadj <;> decide

private lemma cycleFivePinColor_eq_zero_iff (x : Fin 5) :
    cycleFivePinColor x = 0 ↔ x = 0 := by
  fin_cases x <;> decide

/-- Constructs an `(A.ncard + 3)`-coloring of a graph with a pseudo-split partition `(A, B, C)` and
`e : G.induce C ≃g cycleGraph 5` such that each vertex of `A` is the unique vertex of its color and
the preimage of `i₀` in `C` is the unique vertex of color `0`. -/
private lemma exists_pseudoSplitColoring [Finite V] {A B C : Set V}
    (h : G.IsPseudoSplitPartition A B C) (e : G.induce C ≃g cycleGraph 5) (i₀ : Fin 5) :
    ∃ col : G.Coloring (Fin (A.ncard + 3)),
      (∀ a ∈ A, ∀ u, col u = col a → u = a) ∧
      (∀ u, col u = ⟨0, by omega⟩ → ∃ huC : u ∈ C, e ⟨u, huC⟩ = i₀) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hcardA : Fintype.card A = A.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let eA : A ≃ Fin A.ncard := (Fintype.equivFin A).trans (finCongr hcardA)
  let fn : V → Fin (A.ncard + 3) := fun v ↦
    if hvA : v ∈ A then ⟨(eA ⟨v, hvA⟩).val + 3, by omega⟩
    else if hvC : v ∈ C then
      ⟨(cycleFivePinColor (e ⟨v, hvC⟩ - i₀)).val, by
        have := (cycleFivePinColor (e ⟨v, hvC⟩ - i₀)).isLt; omega⟩
    else ⟨1, by omega⟩
  have hlt3 : ∀ x ∉ A, (fn x).val < 3 := fun x hxA ↦ by
    dsimp [fn]; simp only [hxA, ↓reduceDIte]
    split_ifs with hxC; · exact (cycleFivePinColor _).isLt
    · change 1 < 3; omega
  have hge3 : ∀ x ∈ A, 3 ≤ (fn x).val := fun x hxA ↦ by
    dsimp [fn]; simp only [hxA, ↓reduceDIte]; omega
  have hvalid : ∀ {u v : V}, G.Adj u v → fn u ≠ fn v := by
    intro u v hadj
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · simp only [fn, huA, hvA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      exact fun heq ↦ hadj.ne (congrArg Subtype.val
        (eA.injective (Fin.ext (Nat.add_right_cancel heq))))
    · intro heq; have := hge3 u huA; have := hlt3 v hvA; rw [heq] at *; omega
    · intro heq; have := hlt3 u huA; have := hge3 v hvA; rw [heq] at *; omega
    · have huBC := (h.mem_or_mem_or_mem u).resolve_left huA
      have hvBC := (h.mem_or_mem_or_mem v).resolve_left hvA
      by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
      · simp only [fn, huA, hvA, huC, hvC, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have hadj5 : (cycleGraph 5).Adj (e ⟨u, huC⟩ - i₀) (e ⟨v, hvC⟩ - i₀) := by
          have hadj_e : (cycleGraph 5).Adj (e ⟨u, huC⟩) (e ⟨v, hvC⟩) := e.map_adj_iff.mpr hadj
          rw [cycleGraph_adj] at hadj_e ⊢; simpa only [sub_sub_sub_cancel_right] using hadj_e
        exact fun heq ↦ cycleFivePinColor_valid hadj5 (Fin.ext heq)
      · exact (h.not_adj_BC (hvBC.resolve_right hvC) huC hadj.symm).elim
      · exact (h.not_adj_BC (huBC.resolve_right huC) hvC hadj).elim
      · exact (h.isIndepSet (huBC.resolve_right huC) (hvBC.resolve_right hvC) hadj.ne hadj).elim
  refine ⟨Coloring.mk fn hvalid, fun a ha u hu ↦ ?_, fun u hu ↦ ?_⟩
  · change fn u = fn a at hu
    by_cases huA : u ∈ A
    · simp only [fn, huA, ha, ↓reduceDIte, Fin.mk.injEq] at hu
      exact congrArg Subtype.val (eA.injective (Fin.ext (Nat.add_right_cancel hu)))
    · have := hlt3 u huA; have := hge3 a ha; rw [hu] at *; omega
  · change fn u = ⟨0, _⟩ at hu
    by_cases huA : u ∈ A
    · have := hge3 u huA; rw [hu] at this; change 3 ≤ 0 at this; omega
    · by_cases huC : u ∈ C
      · simp only [fn, huA, huC, ↓reduceDIte, Fin.mk.injEq] at hu
        exact ⟨huC, sub_eq_zero.mp ((cycleFivePinColor_eq_zero_iff _).mp (Fin.ext hu))⟩
      · simp only [fn, huA, huC, ↓reduceDIte, Fin.mk.injEq] at hu; omega

end PrivateHelpers

/-! ### 1. Definition and Basic Invariance Properties -/

section BasicAPI

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` on `V` is *Nordhaus–Gaddum extremal* (`IsNordhausGaddum`) if the sum of the
chromatic numbers of `G` and its complement `Gᶜ` attains `Nat.card V + 1`. -/
@[expose] public def IsNordhausGaddum (G : SimpleGraph V) : Prop :=
  G.chromaticNumber + Gᶜ.chromaticNumber = (Nat.card V + 1 : ℕ)

/-- Definitional expansion of `SimpleGraph.IsNordhausGaddum`. -/
public lemma isNordhausGaddum_def (G : SimpleGraph V) :
    G.IsNordhausGaddum = (G.chromaticNumber + Gᶜ.chromaticNumber = (Nat.card V + 1 : ℕ)) := rfl

-- `@[simp]` omitted on `isNordhausGaddum_iff` so `isNordhausGaddum_compl` stays in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsNordhausGaddum`. -/
@[grind =]
public theorem isNordhausGaddum_iff :
    G.IsNordhausGaddum ↔ G.chromaticNumber + Gᶜ.chromaticNumber = (Nat.card V + 1 : ℕ) := Iff.rfl

/-- The complement `Gᶜ` of any Nordhaus–Gaddum extremal graph `G` is Nordhaus–Gaddum extremal. -/
public theorem IsNordhausGaddum.compl (hG : G.IsNordhausGaddum) : Gᶜ.IsNordhausGaddum := by
  rw [isNordhausGaddum_iff, compl_compl, add_comm, hG]

/-- `Gᶜ` is Nordhaus–Gaddum extremal if and only if `G` is Nordhaus–Gaddum extremal. -/
@[simp]
public theorem isNordhausGaddum_compl : Gᶜ.IsNordhausGaddum ↔ G.IsNordhausGaddum :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsNordhausGaddum.compl⟩

/-- Being Nordhaus–Gaddum extremal is invariant under graph isomorphism. -/
public theorem Iso.isNordhausGaddum_iff (e : G ≃g H) :
    G.IsNordhausGaddum ↔ H.IsNordhausGaddum := by
  rw [SimpleGraph.isNordhausGaddum_iff, SimpleGraph.isNordhausGaddum_iff,
    chromaticNumber_congr e, chromaticNumber_congr (complIso e), Nat.card_congr e.toEquiv]

/-- Every Nordhaus–Gaddum extremal graph has a nonempty vertex type. -/
public theorem IsNordhausGaddum.nonempty (hG : G.IsNordhausGaddum) : Nonempty V := by
  by_contra! hempty
  rw [isNordhausGaddum_iff, chromaticNumber_eq_zero_of_isEmpty,
    chromaticNumber_eq_zero_of_isEmpty, @Nat.card_of_isEmpty V hempty, zero_add, zero_add,
    Nat.cast_one] at hG
  exact zero_ne_one hG

/-- No graph on an empty vertex type is Nordhaus–Gaddum extremal. -/
@[simp]
public theorem not_isNordhausGaddum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    ¬ G.IsNordhausGaddum :=
  fun h ↦ IsEmpty.false h.nonempty.some

end BasicAPI

/-! ### 2. The Nordhaus–Gaddum Chromatic Sum Upper Bound -/

section SumUpperBound

variable {V : Type*}

/-- **Nordhaus–Gaddum Chromatic Sum Upper Bound**: for any finite simple graph `G` on `V`,
`G.chromaticNumber + Gᶜ.chromaticNumber ≤ (Nat.card V + 1 : ℕ)`. -/
public theorem chromaticNumber_add_compl_le [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber + Gᶜ.chromaticNumber ≤ (Nat.card V + 1 : ℕ) := by
  cases isEmpty_or_nonempty V with
  | inl _ => simp
  | inr _ =>
    let _ : Fintype V := Fintype.ofFinite V
    classical
    set n := Fintype.card V
    have hn_pos : 1 ≤ n := Fintype.card_pos
    let e₀ : Fin n ≃ V := (Fintype.equivFin V).symm
    let σ : Fin n ≃ V := (Tuple.sort fun i ↦ Gᶜ.degree (e₀ i)).trans e₀
    have hmono : ∀ i j : Fin n, i ≤ j → Gᶜ.degree (σ i) ≤ Gᶜ.degree (σ j) :=
      fun _ _ hij ↦ Tuple.monotone_sort (fun k ↦ Gᶜ.degree (e₀ k)) hij
    have hsum_deg : ∀ v : V, G.degree v + Gᶜ.degree v = n - 1 := fun v ↦ by
      have hc := G.degree_compl (v := v); have hlt := G.degree_lt_card_verts v
      change Gᶜ.degree v = n - 1 - G.degree v at hc; change G.degree v < n at hlt; omega
    have hanti : ∀ i j : Fin n, i ≤ j → G.degree (σ j) ≤ G.degree (σ i) := fun i j hij ↦ by
      have := hmono i j hij; have := hsum_deg (σ i); have := hsum_deg (σ j); omega
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val ≤ G.degree (σ i)
    set r := #S
    have hr_pos : 1 ≤ r := Finset.card_pos.mpr
      ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
    have hr_le : r ≤ n := by simpa [n] using Finset.card_le_univ S
    have hmem_lt : ∀ i ∈ S, i.val < r := fun i hi ↦ by
      have hsub : (Finset.univ.filter fun j : Fin n ↦ j.val < i.val + 1) ⊆ S := fun j hj ↦ by
        have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_filter.mp hj).2
        have hiS : i.val ≤ G.degree (σ i) := (Finset.mem_filter.mp hi).2
        have hdeg := hanti j i hji
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hcard_le := Finset.card_le_card hsub
      rw [card_filter_val_lt (Nat.succ_le_of_lt i.isLt)] at hcard_le; omega
    have hS_eq : S = Finset.univ.filter (fun i : Fin n ↦ i.val < r) :=
      Finset.eq_of_subset_of_card_le
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_lt i hi⟩)
        (by rw [card_filter_val_lt hr_le])
    have hdegG_ge_r : ∀ i : Fin n, r ≤ i.val → G.degree (σ i) ≤ r - 1 := fun i hi ↦ by
      let i_r : Fin n := ⟨r, by omega⟩
      have hlt_r : ¬ i_r.val ≤ G.degree (σ i_r) := fun h ↦
        (by simp [hS_eq, i_r] : i_r ∉ S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hle_ir : G.degree (σ i) ≤ G.degree (σ i_r) := hanti i_r i hi
      change ¬ r ≤ G.degree (σ i_r) at hlt_r; omega
    have hdegGc_lt_r : ∀ j : Fin n, j.val < r → Gᶜ.degree (σ j) ≤ n - r := fun j hj ↦ by
      let j₀ : Fin n := ⟨r - 1, by omega⟩
      have hj₀S : j₀ ∈ S := by rw [hS_eq]; simp [j₀]; omega
      have hge₀ : r - 1 ≤ G.degree (σ j₀) := (Finset.mem_filter.mp hj₀S).2
      have hgej : G.degree (σ j₀) ≤ G.degree (σ j) := hanti j j₀ (show j.val ≤ r - 1 by omega)
      have := hsum_deg (σ j); omega
    have hordG : G.IsDegeneracyOrdering (r - 1) σ :=
      isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mpr fun i ↦ by
        by_cases hi : i.val < r
        · have := G.card_earlierNeighborFinset_le σ i; omega
        · exact (card_earlierNeighborFinset_le_degree G σ i).trans (hdegG_ge_r i (by omega))
    have hcolG : G.Colorable r := (Nat.sub_add_cancel hr_pos) ▸ hordG.colorable
    let τ : Fin n ≃ V := Fin.revPerm.trans σ
    have hordGc : Gᶜ.IsDegeneracyOrdering (n - r) τ :=
      isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mpr fun k ↦ by
        by_cases hk : k.val < n - r
        · have := Gᶜ.card_earlierNeighborFinset_le τ k; omega
        · have hrev : (Fin.rev k).val < r := by rw [Fin.val_rev]; omega
          exact (card_earlierNeighborFinset_le_degree Gᶜ τ k).trans (hdegGc_lt_r (Fin.rev k) hrev)
    have hcard_eq : r + (n - r + 1) = Nat.card V + 1 := by
      rw [Nat.card_eq_fintype_card]; change r + (n - r + 1) = n + 1; omega
    calc G.chromaticNumber + Gᶜ.chromaticNumber
        ≤ (r : ℕ) + (n - r + 1 : ℕ) :=
          add_le_add hcolG.chromaticNumber_le hordGc.colorable.chromaticNumber_le
      _ = ((r + (n - r + 1) : ℕ) : ℕ∞) := (Nat.cast_add r (n - r + 1)).symm
      _ = (Nat.card V + 1 : ℕ) := by rw [hcard_eq]

end SumUpperBound

/-! ### 3. Chromatic Numbers of Split Graphs and `C₅` Pseudo-Split Partitions -/

section SufficientConditions

variable {V : Type*} {G : SimpleGraph V}

/-- Every finite split graph satisfies `G.chromaticNumber = G.cliqueNum`. -/
public theorem IsSplit.chromaticNumber_eq_cliqueNum [Finite V] (hG : G.IsSplit) :
    G.chromaticNumber = G.cliqueNum :=
  hG.isChordal.chromaticNumber_eq_cliqueNum

/-- For every finite split graph `G`, `Gᶜ.chromaticNumber = G.indepNum`. -/
public theorem IsSplit.chromaticNumber_compl_eq_indepNum [Finite V] (hG : G.IsSplit) :
    Gᶜ.chromaticNumber = G.indepNum := by
  rw [hG.compl.chromaticNumber_eq_cliqueNum, G.cliqueNum_compl]

/-- Every finite balanced split graph satisfies
`G.chromaticNumber + Gᶜ.chromaticNumber = Nat.card V`. -/
public theorem IsBalancedSplit.chromaticNumber_add_compl_eq_natCard [Finite V]
    (hG : G.IsBalancedSplit) : G.chromaticNumber + Gᶜ.chromaticNumber = Nat.card V := by
  obtain ⟨hS, hcard⟩ := isBalancedSplit_iff_natCard_eq.mp hG
  rw [hS.chromaticNumber_eq_cliqueNum, hS.chromaticNumber_compl_eq_indepNum, ← Nat.cast_add,
    ← hcard]

/-- No finite balanced split graph is Nordhaus–Gaddum extremal. -/
public theorem IsBalancedSplit.not_isNordhausGaddum [Finite V] (hG : G.IsBalancedSplit) :
    ¬ G.IsNordhausGaddum := by
  rw [isNordhausGaddum_iff, hG.chromaticNumber_add_compl_eq_natCard]; norm_cast; omega

/-- Every finite unbalanced split graph is Nordhaus–Gaddum extremal. -/
public theorem IsUnbalancedSplit.isNordhausGaddum [Finite V] (hG : G.IsUnbalancedSplit) :
    G.IsNordhausGaddum := by
  obtain ⟨hS, hcard⟩ := isUnbalancedSplit_iff_natCard_add_one_eq.mp hG
  rw [isNordhausGaddum_iff, hS.chromaticNumber_eq_cliqueNum,
    hS.chromaticNumber_compl_eq_indepNum, ← Nat.cast_add, hcard]

/-- If `(A, B, C)` is a pseudo-split partition of a finite graph `G` with
`G.induce C ≃g cycleGraph 5`, then `G.chromaticNumber = (A.ncard + 3 : ℕ)`. -/
public theorem IsPseudoSplitPartition.chromaticNumber_eq_of_iso_cycleGraph_five [Finite V]
    {A B C : Set V} (h : G.IsPseudoSplitPartition A B C)
    (hC : Nonempty (G.induce C ≃g cycleGraph 5)) :
    G.chromaticNumber = (A.ncard + 3 : ℕ) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨e⟩ := hC
  obtain ⟨col₀, -, -⟩ := exists_pseudoSplitColoring h e 0
  have hncol : ¬ G.Colorable (A.ncard + 2) := by
    rintro ⟨col⟩
    let SA : Finset (Fin (A.ncard + 2)) := Finset.univ.image fun a : A ↦ col a.val
    let SC : Finset (Fin (A.ncard + 2)) := Finset.univ.image fun c : C ↦ col c.val
    have hSA_card : #SA = A.ncard := by
      rw [Finset.card_image_of_injective _ fun x y hxy ↦ ?_, Finset.card_univ,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      by_contra hne
      exact col.valid (h.isClique x.property y.property (Subtype.val_injective.ne hne)) hxy
    have hdisj : Disjoint SA SC := Finset.disjoint_left.mpr fun _ ha hc ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨c, _, heq⟩ := Finset.mem_image.mp hc
      exact col.valid (h.adj_AC a.property c.property) heq.symm
    have hSC_ge : 3 ≤ #SC := by
      by_contra! hlt
      let cC : (G.induce C).Coloring SC :=
        Coloring.mk (fun c ↦ ⟨col c.val, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩)
          fun hadj heq ↦ col.valid hadj (congrArg Subtype.val heq)
      have hcolC : (G.induce C).Colorable #SC := by simpa using cC.colorable
      exact not_colorable_cycleGraph_five_two (((colorable_congr e).mp hcolC).mono (by omega))
    have hle : #(SA ∪ SC) ≤ A.ncard + 2 := by simpa using Finset.card_le_univ (SA ∪ SC)
    rw [Finset.card_union_of_disjoint hdisj, hSA_card] at hle; omega
  rw [show (A.ncard + 3 : ℕ) = (A.ncard + 2) + 1 from rfl, Nat.cast_add_one]
  exact chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨⟨col₀⟩, hncol⟩

/-- If `(A, B, C)` is a pseudo-split partition of a finite graph `G` with
`G.induce C ≃g cycleGraph 5`, then `Gᶜ.chromaticNumber = (B.ncard + 3 : ℕ)`. -/
public theorem IsPseudoSplitPartition.chromaticNumber_compl_eq_of_iso_cycleGraph_five [Finite V]
    {A B C : Set V} (h : G.IsPseudoSplitPartition A B C)
    (hC : Nonempty (G.induce C ≃g cycleGraph 5)) :
    Gᶜ.chromaticNumber = (B.ncard + 3 : ℕ) := by
  obtain ⟨e⟩ := hC
  have hC_ne : C ≠ ∅ := fun hEq ↦ Set.eq_empty_iff_forall_notMem.mp hEq _ (e.symm 0).property
  exact h.compl.chromaticNumber_eq_of_iso_cycleGraph_five
    (h.compl.eq_empty_or_nonempty_iso.resolve_left hC_ne)

/-- Every finite graph admitting a pseudo-split partition `(A, B, C)` with
`G.induce C ≃g cycleGraph 5` is Nordhaus–Gaddum extremal. -/
public theorem IsPseudoSplitPartition.isNordhausGaddum_of_iso_cycleGraph_five [Finite V]
    {A B C : Set V} (h : G.IsPseudoSplitPartition A B C)
    (hC : Nonempty (G.induce C ≃g cycleGraph 5)) :
    G.IsNordhausGaddum := by
  obtain ⟨e⟩ := hC
  have hC_ncard : C.ncard = 5 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv, Nat.card_fin]
  have hdisj_ABC : Disjoint (A ∪ B) C := Disjoint.union_left h.disjoint_AC h.disjoint_BC
  have hsum : A.ncard + B.ncard + C.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq h.disjoint_AB (Set.toFinite A) (Set.toFinite B),
      ← Set.ncard_union_eq hdisj_ABC (Set.toFinite (A ∪ B)) (Set.toFinite C),
      h.union_eq_univ, Set.ncard_univ]
  rw [isNordhausGaddum_iff, h.chromaticNumber_eq_of_iso_cycleGraph_five ⟨e⟩,
    h.chromaticNumber_compl_eq_of_iso_cycleGraph_five ⟨e⟩, ← Nat.cast_add]
  congr 1; omega

end SufficientConditions

/-! ### 4. The Finck–Starr–Turner / Cheng–Collins–Trenk Characterization -/

section Characterization

variable {V : Type*}

private lemma isUnbalancedSplit_of_isNordhausGaddum_of_isSplit [Finite V] {G : SimpleGraph V}
    (hNG : G.IsNordhausGaddum) (hS : G.IsSplit) : G.IsUnbalancedSplit := by
  rw [isUnbalancedSplit_iff_natCard_add_one_eq]
  refine ⟨hS, ?_⟩
  rw [isNordhausGaddum_iff, hS.chromaticNumber_eq_cliqueNum,
    hS.chromaticNumber_compl_eq_indepNum, ← Nat.cast_add] at hNG
  exact (Nat.cast_injective hNG).symm

private lemma colorable_succ_of_induce_compl_singleton {G : SimpleGraph V} (v : V) {k : ℕ}
    (hc : (G.induce ({v}ᶜ : Set V)).Colorable k) : G.Colorable (k + 1) := by
  classical
  obtain ⟨c⟩ := hc
  refine ⟨Coloring.mk (fun x ↦ if hx : x = v then Fin.last k else (c ⟨x, hx⟩).castSucc) ?_⟩
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact (hxy.ne (hx.trans hy.symm)).elim
  · simp only [hx, hy, ↓reduceDIte]; exact (Fin.castSucc_ne_last _).symm
  · simp only [hx, hy, ↓reduceDIte]; exact Fin.castSucc_ne_last _
  · simp only [hx, hy, ↓reduceDIte]; exact (Fin.castSucc_injective k).ne (c.valid hxy)

/-- If `Gᶜ` is not `m`-colorable and `colH` is an `m`-coloring of `(G.induce {v}ᶜ)ᶜ` in which `u₀`
is the unique vertex receiving color `c₀`, then `v` cannot be adjacent in `G` to `u₀`. -/
private lemma not_adj_of_unique_color_compl {G : SimpleGraph V} {v : V} {m : ℕ}
    (hncol : ¬ Gᶜ.Colorable m) (colH : (G.induce ({v}ᶜ : Set V))ᶜ.Coloring (Fin m))
    {u₀ : ({v}ᶜ : Set V)} {c₀ : Fin m} (huniq : ∀ u, colH u = c₀ → u = u₀) :
    ¬ G.Adj v u₀.val := fun hadj₀ ↦ by
  classical
  refine hncol ⟨Coloring.mk (fun x ↦ if hx : x = v then c₀ else colH ⟨x, hx⟩) ?_⟩
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact (hxy.ne (hx.trans hy.symm)).elim
  · subst hx; simp only [↓reduceDIte, hy]
    intro heq; have hEq : y = u₀.val := congrArg Subtype.val (huniq ⟨y, hy⟩ heq.symm)
    rw [hEq] at hxy; exact hxy.2 hadj₀
  · subst hy; simp only [hx, ↓reduceDIte]
    intro heq; have hEq : x = u₀.val := congrArg Subtype.val (huniq ⟨x, hx⟩ heq)
    rw [hEq] at hxy; exact hxy.2 hadj₀.symm
  · simp only [hx, hy, ↓reduceDIte]
    exact colH.valid ⟨fun h ↦ hxy.1 (congrArg Subtype.val h), hxy.2⟩

/-- Vertex-lifting step in the inductive characterization: if `G` is Nordhaus–Gaddum extremal and
`(G.induce {v}ᶜ).chromaticNumber = G.chromaticNumber`, then `(G.induce {v}ᶜ)` is Nordhaus–Gaddum
extremal and any unbalanced split or `C₅` pseudo-split structure on `{v}ᶜ` lifts to `G`. -/
private lemma ng_lift_of_induce_chromaticNumber_eq [Finite V] {G : SimpleGraph V}
    (hNG : G.IsNordhausGaddum) {v : V}
    (hχ : (G.induce ({v}ᶜ : Set V)).chromaticNumber = G.chromaticNumber)
    (ihH : (G.induce ({v}ᶜ : Set V)).IsNordhausGaddum →
      (G.induce ({v}ᶜ : Set V)).IsPseudoSplit ∧ ¬ (G.induce ({v}ᶜ : Set V)).IsBalancedSplit) :
    G.IsPseudoSplit ∧ ¬ G.IsBalancedSplit := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let U : Set V := {v}ᶜ
  let H : SimpleGraph U := G.induce U
  have hcardU_add : Nat.card U + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hc : Fintype.card U = Fintype.card V - 1 := Fintype.card_compl_set ({v} : Set V)
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hNG.nonempty
    omega
  set k := G.chromaticNumber.toNat
  set l := Gᶜ.chromaticNumber.toNat
  set lH := Hᶜ.chromaticNumber.toNat
  have hk_coe : (k : ℕ∞) = G.chromaticNumber := chromaticNumber_eq_coe_toNat G
  have hl_coe : (l : ℕ∞) = Gᶜ.chromaticNumber := chromaticNumber_eq_coe_toNat Gᶜ
  have hlH_coe : (lH : ℕ∞) = Hᶜ.chromaticNumber := chromaticNumber_eq_coe_toNat Hᶜ
  have hsum_G : k + l = Nat.card V + 1 := by
    have h := hNG; rw [isNordhausGaddum_iff, ← hk_coe, ← hl_coe, ← Nat.cast_add] at h
    exact Nat.cast_injective h
  have hl_le : l ≤ lH + 1 := by
    have hcolGcU : (Gᶜ.induce U).Colorable lH := (colorable_congr (induceComplIso G U).symm).mp
      (chromaticNumber_le_iff_colorable.mp hlH_coe.symm.le)
    have hle := (colorable_succ_of_induce_compl_singleton v hcolGcU).chromaticNumber_le
    rw [← hl_coe] at hle; exact Nat.cast_le.mp hle
  have hsum_H_le : k + lH ≤ Nat.card U + 1 := by
    have hle := chromaticNumber_add_compl_le H
    change H.chromaticNumber + Hᶜ.chromaticNumber ≤ (Nat.card U + 1 : ℕ) at hle
    rw [hχ, ← hk_coe, ← hlH_coe, ← Nat.cast_add] at hle; exact Nat.cast_le.mp hle
  have hH_NG : H.IsNordhausGaddum := by
    rw [isNordhausGaddum_iff, hχ, ← hk_coe, ← hlH_coe, ← Nat.cast_add]; congr 1; omega
  have hncol_Gc : ¬ Gᶜ.Colorable lH := fun hcol ↦ by
    have hle := hcol.chromaticNumber_le; rw [← hl_coe] at hle
    have := Nat.cast_le.mp hle; omega
  rcases isPseudoSplit_and_not_isBalancedSplit_iff.mp (ihH hH_NG) with
      hU | ⟨A, B, C, hABC, ⟨eC⟩⟩
  · obtain ⟨K, S, hKS, _, hS⟩ := hU.exists_isSplitPartition_indepNum_sub_one
    have hlH_S : lH = S.ncard + 1 := by
      have hch := hU.isSplit.chromaticNumber_compl_eq_indepNum
      rw [← hlH_coe, ← hS] at hch; exact Nat.cast_injective hch
    have hcardS : Fintype.card S = S.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    let eS : S ≃ Fin S.ncard := (Fintype.equivFin S).trans (finCongr hcardS)
    let colS : Hᶜ.Coloring (Fin (S.ncard + 1)) :=
      Coloring.mk (fun u ↦ if huS : u ∈ S then (eS ⟨u, huS⟩).castSucc else Fin.last S.ncard) <| by
        intro u w huw
        by_cases huS : u ∈ S <;> by_cases hwS : w ∈ S
        · simp only [huS, hwS, ↓reduceDIte]
          exact (Fin.castSucc_injective _).ne (eS.injective.ne fun h ↦
            huw.1 (congrArg Subtype.val h))
        · simp only [huS, hwS, ↓reduceDIte]; exact Fin.castSucc_ne_last _
        · simp only [huS, hwS, ↓reduceDIte]; exact (Fin.castSucc_ne_last _).symm
        · exact (huw.2 (hKS.isClique ((hKS.mem_or_mem u).resolve_right huS)
            ((hKS.mem_or_mem w).resolve_right hwS) huw.1)).elim
    have hno_adj_S : ∀ s ∈ S, ¬ G.Adj v s.val := fun s₀ hs₀ ↦
      not_adj_of_unique_color_compl (hlH_S ▸ hncol_Gc) colS (c₀ := (eS ⟨s₀, hs₀⟩).castSucc)
        fun u hu ↦ by
          change (if h : u ∈ S then (eS ⟨u, h⟩).castSucc else Fin.last _) = _ at hu
          split_ifs at hu with huS
          · exact congrArg Subtype.val (eS.injective (Fin.castSucc_injective _ hu))
          · exact ((Fin.castSucc_ne_last _).symm hu).elim
    have hSplitG : G.IsSplit := by
      refine ⟨Subtype.val '' K, insert v (Subtype.val '' S),
        isSplitPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [Set.disjoint_insert_right]
        exact ⟨fun ⟨u, _, hu⟩ ↦ u.property hu,
          disjoint_image_of_injective Subtype.val_injective hKS.disjoint⟩
      · ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_image, Set.mem_univ, iff_true]
        exact if hxv : x = v then .inr (.inl hxv) else
          (hKS.mem_or_mem ⟨x, hxv⟩).imp (fun h ↦ ⟨⟨x, hxv⟩, h, rfl⟩)
            (fun h ↦ .inr ⟨⟨x, hxv⟩, h, rfl⟩)
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        exact hKS.isClique ha hb fun h ↦ hne (congrArg Subtype.val h)
      · rintro x (rfl | ⟨a, ha, rfl⟩) y (rfl | ⟨b, hb, rfl⟩) hne hadj
        · exact hne rfl
        · exact hno_adj_S b hb hadj
        · exact hno_adj_S a ha hadj.symm
        · exact hKS.isIndepSet ha hb (fun h ↦ hne (congrArg Subtype.val h)) hadj
    exact isPseudoSplit_and_not_isBalancedSplit_iff.mpr
      (.inl (isUnbalancedSplit_of_isNordhausGaddum_of_isSplit hNG hSplitG))
  · have hlH_B : lH = B.ncard + 3 := by
      have hch := hABC.chromaticNumber_compl_eq_of_iso_cycleGraph_five ⟨eC⟩
      rw [← hlH_coe] at hch; exact Nat.cast_injective hch
    have hC_ne : C ≠ ∅ := fun hEq ↦ Set.eq_empty_iff_forall_notMem.mp hEq _ (eC.symm 0).property
    obtain ⟨eCc⟩ := hABC.compl.eq_empty_or_nonempty_iso.resolve_left hC_ne
    have hno_adj_B : ∀ b ∈ B, ¬ G.Adj v b.val := fun b₀ hb₀ ↦ by
      obtain ⟨colH, huniqB, -⟩ := exists_pseudoSplitColoring hABC.compl eCc 0
      exact not_adj_of_unique_color_compl (hlH_B ▸ hncol_Gc) colH (huniqB b₀ hb₀)
    have hno_adj_C : ∀ c ∈ C, ¬ G.Adj v c.val := fun c₀ hc₀ ↦ by
      obtain ⟨colH, -, hzeroC⟩ := exists_pseudoSplitColoring hABC.compl eCc (eCc ⟨c₀, hc₀⟩)
      refine not_adj_of_unique_color_compl (hlH_B ▸ hncol_Gc) colH
        (c₀ := ⟨0, by omega⟩) fun u hu ↦ ?_
      obtain ⟨_, heq⟩ := hzeroC u hu; exact congrArg Subtype.val (eCc.injective heq)
    have hIsoC' : Nonempty (G.induce (Subtype.val '' C) ≃g cycleGraph 5) :=
      ⟨(induceImageIso G C).symm.trans eC⟩
    refine isPseudoSplit_and_not_isBalancedSplit_iff.mpr
      (.inr ⟨Subtype.val '' A, insert v (Subtype.val '' B), Subtype.val '' C, ?_, hIsoC'⟩)
    rw [isPseudoSplitPartition_iff]
    refine ⟨?_, disjoint_image_of_injective Subtype.val_injective hABC.disjoint_AC, ?_,
      ?_, ?_, ?_, .inr hIsoC', ?_, ?_⟩
    · rw [Set.disjoint_insert_right]
      exact ⟨fun ⟨u, _, hu⟩ ↦ u.property hu,
        disjoint_image_of_injective Subtype.val_injective hABC.disjoint_AB⟩
    · rw [Set.disjoint_insert_left]
      exact ⟨fun ⟨u, _, hu⟩ ↦ u.property hu,
        disjoint_image_of_injective Subtype.val_injective hABC.disjoint_BC⟩
    · ext x
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_image, Set.mem_univ, iff_true]
      by_cases hxv : x = v
      · exact .inl (.inr (.inl hxv))
      · rcases hABC.mem_or_mem_or_mem ⟨x, hxv⟩ with hxA | hxB | hxC
        · exact .inl (.inl ⟨⟨x, hxv⟩, hxA, rfl⟩)
        · exact .inl (.inr (.inr ⟨⟨x, hxv⟩, hxB, rfl⟩))
        · exact .inr ⟨⟨x, hxv⟩, hxC, rfl⟩
    · rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne
      exact hABC.isClique ha₁ ha₂ fun h ↦ hne (congrArg Subtype.val h)
    · rintro x (rfl | ⟨b₁, hb₁, rfl⟩) y (rfl | ⟨b₂, hb₂, rfl⟩) hne hadj
      · exact hne rfl
      · exact hno_adj_B b₂ hb₂ hadj
      · exact hno_adj_B b₁ hb₁ hadj.symm
      · exact hABC.isIndepSet hb₁ hb₂ (fun h ↦ hne (congrArg Subtype.val h)) hadj
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩; exact hABC.adj_AC ha hc
    · rintro x (rfl | ⟨b, hb, rfl⟩) _ ⟨c, hc, rfl⟩ hadj
      · exact hno_adj_C c hc hadj
      · exact hABC.not_adj_BC hb hc hadj

private lemma sub_one_le_degree_of_critical_at [Fintype V] {M : SimpleGraph V} [DecidableRel M.Adj]
    {m : ℕ} (hncol : ¬ M.Colorable (m - 1)) {v : V}
    (hcol_v : (M.induce ({v}ᶜ : Set V)).Colorable (m - 1)) :
    m - 1 ≤ M.degree v := by
  classical
  by_contra! hlt
  obtain ⟨c⟩ := hcol_v
  let used : Finset (Fin (m - 1)) := (M.neighborFinset v).attach.image fun w ↦
    c ⟨w.val, (M.ne_of_adj ((mem_neighborFinset M v w.val).mp w.property)).symm⟩
  have hlt_univ : #used < #(Finset.univ : Finset (Fin (m - 1))) := by
    calc #used ≤ #(M.neighborFinset v).attach := Finset.card_image_le
      _ = M.degree v := by rw [Finset.card_attach, card_neighborFinset_eq_degree]
      _ < m - 1 := hlt
      _ = #(Finset.univ : Finset (Fin (m - 1))) := by simp
  obtain ⟨a, _, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  refine hncol ⟨Coloring.mk (fun x ↦ if hx : x = v then a else c ⟨x, hx⟩) ?_⟩
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact (hxy.ne (hx.trans hy.symm)).elim
  · subst hx; simp only [↓reduceDIte, hy]
    exact fun heq ↦ ha_not (Finset.mem_image.mpr
      ⟨⟨y, (mem_neighborFinset M x y).mpr hxy⟩, Finset.mem_attach _ _, heq.symm⟩)
  · subst hy; simp only [hx, ↓reduceDIte]
    exact fun heq ↦ ha_not (Finset.mem_image.mpr
      ⟨⟨x, (mem_neighborFinset M y x).mpr hxy.symm⟩, Finset.mem_attach _ _, heq⟩)
  · simp only [hx, hy, ↓reduceDIte]; exact c.valid hxy

private lemma colorable_two_of_card_four_of_degree_two [Fintype V] {M : SimpleGraph V}
    [DecidableRel M.Adj] (hcard : Fintype.card V = 4) (hdeg : ∀ v, M.degree v = 2) :
    M.Colorable 2 := by
  classical
  refine colorable_two_of_forall_degree_le_two_of_even_twoRegular
    (fun v ↦ (hdeg v).le) fun C hreg ↦ ?_
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hge3 : 3 ≤ Fintype.card C.supp := by
    have hlt := (M.induce C.supp).degree_lt_card_verts ⟨x, hx⟩
    rw [hreg ⟨x, hx⟩] at hlt; omega
  have hle4 : Fintype.card C.supp ≤ 4 :=
    hcard ▸ Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  by_cases heq4 : Fintype.card C.supp = 4
  · rw [heq4]; exact ⟨2, rfl⟩
  · have hcompl1 : Fintype.card (C.suppᶜ : Set V) = 1 := by
      have hc := Fintype.card_compl_set C.supp; omega
    obtain ⟨⟨z, hz⟩⟩ : Nonempty (C.suppᶜ : Set V) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w, hw⟩ : (M.neighborFinset z).Nonempty :=
      Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hdeg z]; omega)
    have hzw : M.Adj z w := (mem_neighborFinset M z w).mp hw
    have hw_notC : w ∉ C.supp := fun hwC ↦ hz ((C.mem_supp_congr_adj hzw).mpr hwC)
    exact (hzw.ne (congrArg Subtype.val
      ((Fintype.card_le_one_iff.mp hcompl1.le) ⟨z, hz⟩ ⟨w, hw_notC⟩))).elim

/-- Every `2`-regular graph on `5` vertices is isomorphic to `cycleGraph 5`. -/
private lemma nonempty_iso_cycleGraph_five_of_card_five [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 5) (hdeg : ∀ v, G.degree v = 2) :
    Nonempty (cycleGraph 5 ≃g G) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ by
    obtain ⟨v, _, hcard_nbr⟩ :=
      hacyc.isSubgraphDegenerate_one Set.univ Set.finite_univ ⟨Classical.arbitrary V, trivial⟩
    have hle : G.degree v ≤ 1 := by rw [← ncard_neighborSet]; simpa [neighborSet] using hcard_nbr
    have := hdeg v; omega
  rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc; push Not at hnot_acyc
  obtain ⟨_, c, hc⟩ := hnot_acyc
  set m := c.length
  have hm3 : 3 ≤ m := hc.three_le_length
  have : NeZero m := ⟨by omega⟩
  let f : Fin m → V := fun i ↦ c.getVert (i.val + 1)
  have hf_inj : Function.Injective f := fun i j heq ↦ by
    have hlt : ∀ k : Fin m, k.val < c.support.tail.length := fun k ↦ by
      rw [List.length_tail, Walk.length_support]; omega
    have hget : ∀ k : Fin m, c.support.tail[k.val]'(hlt k) = f k := fun k ↦ by
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hc.support_nodup).mp
      ((hget i).trans (heq.trans (hget j).symm)))
  have hm_le5 : m ≤ 5 := by
    simpa [Fintype.card_fin, hcard] using Fintype.card_le_of_injective f hf_inj
  have hval_add : ∀ i : Fin m, (i + 1).val = if i.val + 1 = m then 0 else i.val + 1 := fun i ↦ by
    rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
    split_ifs with h; · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hf_adj : ∀ i : Fin m, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    by_cases hlast : i.val + 1 = m
    · have h0 : f i = c.getVert 0 := by
        simp only [f, hlast, m, Walk.getVert_length, Walk.getVert_zero]
      have h1 : f (i + 1) = c.getVert 1 := by simp only [f, hval_add i, hlast, ↓reduceIte, zero_add]
      rw [h0, h1]; exact c.adj_getVert_succ (by omega)
    · have h1 : (i + 1).val = i.val + 1 := by simp [hval_add i, hlast]
      simpa only [f, h1] using c.adj_getVert_succ (show i.val + 1 < c.length by omega)
  have hf_adj_prev : ∀ i : Fin m, G.Adj (f i) (f (i - 1)) := fun i ↦ by
    simpa only [sub_add_cancel] using (hf_adj (i - 1)).symm
  have hnbr : ∀ (i : Fin m) (w : V), G.Adj (f i) w ↔ w = f (i + 1) ∨ w = f (i - 1) := by
    intro i w
    have hab : f (i + 1) ≠ f (i - 1) := fun h ↦ by
      have hv := congrArg Fin.val (show i + 1 + 1 = i by rw [hf_inj h, sub_add_cancel])
      rw [hval_add (i + 1), hval_add i] at hv; split_ifs at hv <;> omega
    have hsub : ({f (i + 1), f (i - 1)} : Finset V) ⊆ G.neighborFinset (f i) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset G _ _).mpr (hf_adj i)
      · rw [Finset.mem_singleton.mp hx']; exact (mem_neighborFinset G _ _).mpr (hf_adj_prev i)
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hdeg (f i), Finset.card_pair hab])
    rw [← mem_neighborFinset, ← heq, Finset.mem_insert, Finset.mem_singleton]
  have hm5 : m = 5 := by
    by_contra hne5
    let S : Finset V := Finset.univ.image f
    have hSc_card : #(Finset.univ \ S) = 5 - m := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard,
        Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    obtain ⟨z, hz⟩ : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
    have hsub_z : G.neighborFinset z ⊆ (Finset.univ \ S).erase z := fun w hw ↦ by
      have hzw : G.Adj z w := (mem_neighborFinset G z w).mp hw
      refine Finset.mem_erase.mpr ⟨hzw.ne', Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwS ↦ ?_⟩⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwS
      exact (Finset.mem_sdiff.mp hz).2 (((hnbr i z).mp hzw.symm).elim
        (· ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
        (· ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)))
    have hc_z := Finset.card_le_card hsub_z
    rw [card_neighborFinset_eq_degree, hdeg z, Finset.card_erase_of_mem hz, hSc_card] at hc_z
    omega
  let f5 : Fin 5 → V := f ∘ finCongr hm5.symm
  have hf5_inj : Function.Injective f5 := hf_inj.comp (finCongr hm5.symm).injective
  have hf5_surj : Function.Surjective f5 :=
    ((Fintype.bijective_iff_injective_and_card f5).mpr ⟨hf5_inj, by rw [Fintype.card_fin, hcard]⟩).2
  refine ⟨{ toEquiv := Equiv.ofBijective f5 ⟨hf5_inj, hf5_surj⟩, map_rel_iff' := ?_ }⟩
  intro i j
  have hcong : ∀ x : Fin 5, (finCongr hm5.symm x).val = x.val := fun _ ↦ rfl
  change G.Adj (f (finCongr hm5.symm i)) (f (finCongr hm5.symm j)) ↔ (cycleGraph 5).Adj i j
  rw [hnbr, hf_inj.eq_iff, hf_inj.eq_iff,
    show finCongr hm5.symm j = finCongr hm5.symm i - 1 ↔
      finCongr hm5.symm j + 1 = finCongr hm5.symm i from
      ⟨fun h ↦ by rw [h, sub_add_cancel], fun h ↦ by rw [← h, add_sub_cancel_right]⟩,
    Fin.ext_iff, Fin.ext_iff, hval_add, hval_add, hcong, hcong, hm5]
  fin_cases i <;> fin_cases j <;> decide

private lemma not_regular_compl_of_deg_le_two_of_six_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hn6 : 6 ≤ Fintype.card V) (hdegG : ∀ v, G.degree v = d)
    (hdegGc : ∀ v, Gᶜ.degree v = Fintype.card V - 1 - d)
    (hncolGc : ¬ Gᶜ.Colorable (Fintype.card V - 1 - d)) : False := by
  classical
  set n := Fintype.card V
  have hnot_cf : ¬ Gᶜ.CliqueFree (n - d) := fun hcf ↦
    hncolGc (colorable_of_forall_degree_le_of_cliqueFree (k := n - 1 - d) (by omega)
      (fun v ↦ (hdegGc v).le) (by simpa [show n - 1 - d + 1 = n - d by omega] using hcf))
  rw [CliqueFree] at hnot_cf; push Not at hnot_cf
  obtain ⟨S, hS⟩ := hnot_cf
  have hS_indep : G.IsIndepSet (S : Set V) := G.isClique_compl.mp hS.isClique
  have hcard_compl : #(Finset.univ \ S) = d := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS.card_eq]
    change n - (n - d) = d; omega
  obtain ⟨w, hw⟩ : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
  have hS_sub_nbr : S ⊆ G.neighborFinset w := fun s hs ↦ by
    have hsub : G.neighborFinset s ⊆ Finset.univ \ S := fun z hz ↦ by
      have hsz : G.Adj s z := (mem_neighborFinset G s z).mp hz
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzS ↦ hS_indep hs hzS hsz.ne hsz⟩
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [hcard_compl, card_neighborFinset_eq_degree, hdegG s])
    exact (mem_neighborFinset G w s).mpr (((mem_neighborFinset G s w).mp (heq.symm ▸ hw)).symm)
  have hc := Finset.card_le_card hS_sub_nbr
  rw [hS.card_eq, card_neighborFinset_eq_degree, hdegG w] at hc; omega

private lemma not_doubly_critical_ge_four_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk4 : 4 ≤ k) (hk_lt : k < Fintype.card V)
    (hdegG : ∀ v, G.degree v = k - 1) (hncolG : ¬ G.Colorable (k - 1))
    (hncolGc : ¬ Gᶜ.Colorable (Fintype.card V - k)) : False := by
  classical
  set n := Fintype.card V
  have hnot_cf : ¬ G.CliqueFree k := fun hcf ↦
    hncolG (colorable_of_forall_degree_le_of_cliqueFree (k := k - 1) (by omega)
      (fun v ↦ (hdegG v).le) (by simpa [show k - 1 + 1 = k by omega] using hcf))
  rw [CliqueFree] at hnot_cf; push Not at hnot_cf
  obtain ⟨K, hK⟩ := hnot_cf
  have hno_cross : ∀ x ∈ K, ∀ y ∉ K, ¬ G.Adj x y := fun x hx y hy hadj ↦ by
    have hsub : K.erase x ⊆ G.neighborFinset x := fun z hz ↦
      (mem_neighborFinset G x z).mpr
        (hK.isClique hx (Finset.mem_of_mem_erase hz) (Finset.mem_erase.mp hz).1.symm)
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_erase_of_mem hx, hK.card_eq, card_neighborFinset_eq_degree, hdegG x])
    exact hy (Finset.mem_of_mem_erase (heq ▸ (mem_neighborFinset G x y).mpr hadj))
  let R : Set V := (K : Set V)ᶜ
  have hcardR : Fintype.card R = n - k := by
    rw [Fintype.card_compl_set]; have hcK : Fintype.card (K : Set V) = k := by simp [hK.card_eq]
    rw [hcK]
  obtain ⟨y₀⟩ : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y₁_val, hy₁_nbr⟩ : (G.neighborFinset y₀.val).Nonempty :=
    Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hdegG y₀.val]; omega)
  have hadj_y : G.Adj y₀.val y₁_val := (mem_neighborFinset G y₀.val y₁_val).mp hy₁_nbr
  have hy₁R : y₁_val ∈ R := fun hy₁K ↦ hno_cross y₁_val hy₁K y₀.val y₀.property hadj_y.symm
  have hne_y : y₀ ≠ ⟨y₁_val, hy₁R⟩ := fun h ↦ hadj_y.ne (congrArg Subtype.val h)
  have hlt_R : (Gᶜ.induce R).chromaticNumber < (n - k : ℕ) :=
    lt_of_le_of_ne (hcardR ▸ (Gᶜ.induce R).chromaticNumber_le_card)
      (hcardR ▸ mt chromaticNumber_eq_card_iff.mp
        (ne_top_iff_exists_not_adj.mpr ⟨y₀, ⟨y₁_val, hy₁R⟩, hne_y, fun h ↦ h.2 hadj_y⟩))
  have hnk_ge2 : 2 ≤ n - k := hcardR ▸ Fintype.one_lt_card_iff.mpr ⟨y₀, ⟨y₁_val, hy₁R⟩, hne_y⟩
  rw [show ((n - k : ℕ) : ℕ∞) = ((n - k - 1 : ℕ) + 1 : ℕ) from by norm_cast; omega,
    Nat.cast_add_one, ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable] at hlt_R
  obtain ⟨cR⟩ := hlt_R
  refine hncolGc (by
    rw [show n - k = (n - k - 1) + 1 by omega]
    refine ⟨Coloring.mk (fun x ↦
      if hxK : x ∈ (K : Set V) then Fin.last (n - k - 1) else (cR ⟨x, hxK⟩).castSucc) ?_⟩
    intro x y hxy
    by_cases hxK : x ∈ (K : Set V) <;> by_cases hyK : y ∈ (K : Set V)
    · exact (hxy.2 (hK.isClique hxK hyK hxy.1)).elim
    · simp only [hxK, hyK, ↓reduceDIte]; exact (Fin.castSucc_ne_last _).symm
    · simp only [hxK, hyK, ↓reduceDIte]; exact Fin.castSucc_ne_last _
    · simp only [hxK, hyK, ↓reduceDIte]; exact (Fin.castSucc_injective _).ne (cR.valid hxy))

/-- Doubly vertex-critical case of the Nordhaus–Gaddum characterization: if removing any vertex
strictly lowers the chromatic number of both `G` and `Gᶜ`, then `G` is pseudo-split and not
balanced split. -/
private lemma ng_doubly_critical [Finite V] {G : SimpleGraph V} (hNG : G.IsNordhausGaddum)
    (hcritG : ∀ v : V, (G.induce ({v}ᶜ : Set V)).chromaticNumber < G.chromaticNumber)
    (hcritGc : ∀ v : V, (Gᶜ.induce ({v}ᶜ : Set V)).chromaticNumber < Gᶜ.chromaticNumber) :
    G.IsPseudoSplit ∧ ¬ G.IsBalancedSplit := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hne : Nonempty V := hNG.nonempty
  set n := Fintype.card V
  set k := G.chromaticNumber.toNat
  set l := Gᶜ.chromaticNumber.toNat
  have hk_coe : (k : ℕ∞) = G.chromaticNumber := chromaticNumber_eq_coe_toNat G
  have hl_coe : (l : ℕ∞) = Gᶜ.chromaticNumber := chromaticNumber_eq_coe_toNat Gᶜ
  have hk1 : 1 ≤ k := by
    have hpos := G.colorable_of_fintype.chromaticNumber_pos; rw [← hk_coe, Nat.cast_pos] at hpos
    omega
  have hl1 : 1 ≤ l := by
    have hpos := Gᶜ.colorable_of_fintype.chromaticNumber_pos; rw [← hl_coe, Nat.cast_pos] at hpos
    omega
  have hkl : k + l = n + 1 := by
    have h := hNG
    rw [isNordhausGaddum_iff, ← hk_coe, ← hl_coe, ← Nat.cast_add, Nat.card_eq_fintype_card] at h
    exact Nat.cast_injective h
  have hncolG : ¬ G.Colorable (k - 1) := fun hc ↦ by
    have hle := hc.chromaticNumber_le; rw [← hk_coe] at hle; have := Nat.cast_le.mp hle; omega
  have hncolGc : ¬ Gᶜ.Colorable (l - 1) := fun hc ↦ by
    have hle := hc.chromaticNumber_le; rw [← hl_coe] at hle; have := Nat.cast_le.mp hle; omega
  have hdegG_ge : ∀ v : V, k - 1 ≤ G.degree v := fun v ↦ by
    have hlt := hcritG v
    rw [← hk_coe, show (k : ℕ∞) = ((k - 1 : ℕ) + 1 : ℕ) from by norm_cast; omega,
      Nat.cast_add_one, ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable] at hlt
    exact sub_one_le_degree_of_critical_at hncolG hlt
  have hdegGc_ge : ∀ v : V, l - 1 ≤ Gᶜ.degree v := fun v ↦ by
    have hlt := hcritGc v
    rw [← hl_coe, show (l : ℕ∞) = ((l - 1 : ℕ) + 1 : ℕ) from by norm_cast; omega,
      Nat.cast_add_one, ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable] at hlt
    exact sub_one_le_degree_of_critical_at hncolGc hlt
  have hdegG : ∀ v : V, G.degree v = k - 1 := fun v ↦ by
    have := hdegG_ge v; have := hdegGc_ge v
    have hc := G.degree_compl (v := v); have hlt := G.degree_lt_card_verts v
    change Gᶜ.degree v = n - 1 - G.degree v at hc; change G.degree v < n at hlt; omega
  have hdegGc : ∀ v : V, Gᶜ.degree v = l - 1 := fun v ↦ by
    have := hdegG v; have hc := G.degree_compl (v := v)
    change Gᶜ.degree v = n - 1 - G.degree v at hc; omega
  by_cases hk_eq1 : k = 1
  · have hbot : G = ⊥ := (chromaticNumber_eq_one_iff.mp (by rw [← hk_coe, hk_eq1]; rfl)).1
    exact isPseudoSplit_and_not_isBalancedSplit_iff.mpr
      (.inl (isUnbalancedSplit_of_isNordhausGaddum_of_isSplit hNG (hbot ▸ isSplit_bot)))
  · by_cases hkn : k = n
    · have htop : G = ⊤ := eq_top_of_chromaticNumber_eq_card (by rw [← hk_coe, hkn])
      exact isPseudoSplit_and_not_isBalancedSplit_iff.mpr
        (.inl (isUnbalancedSplit_of_isNordhausGaddum_of_isSplit hNG (htop ▸ isSplit_top)))
    · have hk_lt_n : k < n := by omega
      by_cases hk_eq2 : k = 2
      · have hreg1 : ∀ v : V, G.degree v = 1 := fun v ↦ by rw [hdegG v, hk_eq2]
        have heven_n : 2 * #G.edgeFinset = n := by
          have hsh := G.sum_degrees_eq_twice_card_edges
          simp only [hreg1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsh
          exact hsh.symm
        by_cases hn4 : n = 4
        · have hl3 : l - 1 = 2 := by omega
          exact (hncolGc (hl3 ▸ colorable_two_of_card_four_of_degree_two hn4
            (fun v ↦ by rw [hdegGc v, hl3]))).elim
        · exact (not_regular_compl_of_deg_le_two_of_six_le (d := 1) le_rfl (by omega) (by omega)
            hreg1 (fun v ↦ by rw [hdegGc v]; change l - 1 = n - 1 - 1; omega)
            ((show l - 1 = n - 1 - 1 by omega) ▸ hncolGc)).elim
      · by_cases hk_eq3 : k = 3
        · have hreg2 : ∀ v : V, G.degree v = 2 := fun v ↦ by rw [hdegG v, hk_eq3]
          by_cases hn4 : n = 4
          · exact (hncolG ((show k - 1 = 2 by omega) ▸
              colorable_two_of_card_four_of_degree_two hn4 hreg2)).elim
          · by_cases hn5 : n = 5
            · obtain ⟨e⟩ := nonempty_iso_cycleGraph_five_of_card_five hn5 hreg2
              exact ⟨e.isPseudoSplit_iff.mp isPseudoSplit_cycleGraph_five,
                fun hb ↦ not_isBalancedSplit_cycleGraph_five (e.isBalancedSplit_iff.mpr hb)⟩
            · exact (not_regular_compl_of_deg_le_two_of_six_le (d := 2) (by omega) le_rfl
                (by omega) hreg2 (fun v ↦ by rw [hdegGc v]; change l - 1 = n - 1 - 2; omega)
                ((show l - 1 = n - 1 - 2 by omega) ▸ hncolGc)).elim
        · exact (not_doubly_critical_ge_four_lt (by omega) hk_lt_n hdegG hncolG
            ((show l - 1 = n - k by omega) ▸ hncolGc)).elim

private lemma ng_forward_strong_ind :
    ∀ n : ℕ, ∀ {W : Type*} [Finite W] (G : SimpleGraph W),
      Nat.card W = n → G.IsNordhausGaddum → G.IsPseudoSplit ∧ ¬ G.IsBalancedSplit := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ G hn hNG
    have hcard_lt : ∀ v : W, Nat.card ({v}ᶜ : Set W) < n := fun v ↦ by
      let _ : Fintype W := Fintype.ofFinite W; classical
      rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have : Fintype.card ({v}ᶜ : Set W) = Fintype.card W - 1 := Fintype.card_compl_set _
      have : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩; omega
    by_cases hexG : ∃ v : W, (G.induce ({v}ᶜ : Set W)).chromaticNumber = G.chromaticNumber
    · obtain ⟨v, hv⟩ := hexG
      exact ng_lift_of_induce_chromaticNumber_eq hNG hv
        (ih _ (hcard_lt v) (G.induce ({v}ᶜ : Set W)) rfl)
    · by_cases hexGc : ∃ v : W, (Gᶜ.induce ({v}ᶜ : Set W)).chromaticNumber = Gᶜ.chromaticNumber
      · obtain ⟨v, hv⟩ := hexGc
        obtain ⟨hPS, hnb⟩ := ng_lift_of_induce_chromaticNumber_eq hNG.compl hv
          (ih _ (hcard_lt v) (Gᶜ.induce ({v}ᶜ : Set W)) rfl)
        exact ⟨isPseudoSplit_compl.mp hPS, fun hb ↦ hnb hb.compl⟩
      · push Not at hexG hexGc
        exact ng_doubly_critical hNG
          (fun v ↦ lt_of_le_of_ne (chromaticNumber_mono_of_hom (Embedding.induce _).toHom) (hexG v))
          (fun v ↦ lt_of_le_of_ne (chromaticNumber_mono_of_hom (Embedding.induce _).toHom)
            (hexGc v))

/-- **Finck–Starr–Turner / Cheng–Collins–Trenk Characterization**: a finite simple graph `G`
attains the Nordhaus–Gaddum chromatic sum bound (`G.IsNordhausGaddum`) if and only if `G` is
pseudo-split and not balanced split. -/
public theorem isNordhausGaddum_iff_isPseudoSplit_and_not_isBalancedSplit [Finite V]
    {G : SimpleGraph V} :
    G.IsNordhausGaddum ↔ G.IsPseudoSplit ∧ ¬ G.IsBalancedSplit := by
  refine ⟨ng_forward_strong_ind (Nat.card V) G rfl, fun h ↦ ?_⟩
  rcases isPseudoSplit_and_not_isBalancedSplit_iff.mp h with hU | ⟨A, B, C, hABC, hC⟩
  · exact hU.isNordhausGaddum
  · exact hABC.isNordhausGaddum_of_iso_cycleGraph_five hC

/-- Partition form of the Nordhaus–Gaddum extremal characterization: a finite simple graph `G` is
Nordhaus–Gaddum extremal if and only if either `G` is unbalanced split or `G` admits a pseudo-split
partition `(A, B, C)` with `G.induce C ≃g cycleGraph 5`. -/
public theorem isNordhausGaddum_iff_isUnbalancedSplit_or_exists_isPseudoSplitPartition [Finite V]
    {G : SimpleGraph V} :
    G.IsNordhausGaddum ↔
      G.IsUnbalancedSplit ∨ ∃ A B C : Set V,
        G.IsPseudoSplitPartition A B C ∧ Nonempty (G.induce C ≃g cycleGraph 5) :=
  isNordhausGaddum_iff_isPseudoSplit_and_not_isBalancedSplit.trans
    isPseudoSplit_and_not_isBalancedSplit_iff

end Characterization

/-! ### 5. Concrete Extremal and Separation Witnesses -/

section Witnesses

/-- The `5`-cycle `cycleGraph 5` is Nordhaus–Gaddum extremal (`χ(C₅) + χ(C₅ᶜ) = 3 + 3 = 6`). -/
public theorem isNordhausGaddum_cycleGraph_five : (cycleGraph 5).IsNordhausGaddum :=
  isPseudoSplitPartition_cycleGraph_five.isNordhausGaddum_of_iso_cycleGraph_five ⟨induceUnivIso _⟩

/-- The `2`-vertex complete graph `(⊤ : SimpleGraph (Fin 2))` (`K₂`) is Nordhaus–Gaddum extremal
(`χ(K₂) + χ(K₂ᶜ) = 2 + 1 = 3`). -/
public theorem isNordhausGaddum_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsNordhausGaddum :=
  isUnbalancedSplit_top_fin_two.isNordhausGaddum

/-- The `1`-vertex complete graph `(⊤ : SimpleGraph (Fin 1))` (`K₁`) is Nordhaus–Gaddum extremal
(`χ(K₁) + χ(K₁ᶜ) = 1 + 1 = 2`). -/
public theorem isNordhausGaddum_top_fin_one : (⊤ : SimpleGraph (Fin 1)).IsNordhausGaddum := by
  rw [isNordhausGaddum_iff, chromaticNumber_top, compl_top, chromaticNumber_bot]
  simp only [Fintype.card_fin, Nat.card_eq_fintype_card]; norm_cast

/-- The `4`-vertex path graph `pathGraph 4` is balanced split and therefore not Nordhaus–Gaddum
extremal (`χ(P₄) + χ(P₄ᶜ) = 2 + 2 = 4 < 5`). -/
public theorem not_isNordhausGaddum_pathGraph_four : ¬ (pathGraph 4).IsNordhausGaddum :=
  isBalancedSplit_pathGraph_four.not_isNordhausGaddum

/-- The `4`-cycle `cycleGraph 4` is not pseudo-split and therefore not Nordhaus–Gaddum extremal
(`χ(C₄) + χ(C₄ᶜ) = 2 + 2 = 4 < 5`). -/
public theorem not_isNordhausGaddum_cycleGraph_four : ¬ (cycleGraph 4).IsNordhausGaddum :=
  fun h ↦ not_isPseudoSplit_cycleGraph_four
    (isNordhausGaddum_iff_isPseudoSplit_and_not_isBalancedSplit.mp h).1

/-- No graph on `Empty` is Nordhaus–Gaddum extremal (`0 + 0 = 0 < 1`). -/
public theorem not_isNordhausGaddum_empty (G : SimpleGraph Empty) : ¬ G.IsNordhausGaddum :=
  not_isNordhausGaddum_of_isEmpty G

end Witnesses

end SimpleGraph
