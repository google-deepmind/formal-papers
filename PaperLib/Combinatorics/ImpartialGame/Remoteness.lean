module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Boundary

/-!
# Impartial Normal-Play Games, Height, P/N Classification, and Smith's Remoteness

This module develops the combinatorial theory of impartial normal-play games directly on Mathlib's
canonical directed-graph carrier `Digraph V`, where vertices represent game positions, directed arcs
`G.Adj s t` represent legal moves (`s → t`), and sinks (`G.IsSink s`) represent terminal positions.
A game digraph is well-founded in the reverse move relation (`WellFounded (flip G.Adj)`) and
out-locally finite (`G.IsOutLocallyFinite`), a condition shown equivalent to directed acyclicity
together with finiteness of the reachable subgraph from every position (and automatically satisfied
by every finite acyclic digraph as well as every out-locally finite digraph admitting a strictly
decreasing natural-number potential).

1. **Well-foundedness and finite reachability bridges**:
   - `Digraph.IsAcyclic.wellFounded_flip`, `Digraph.wellFounded_flip_of_measure`,
     `Digraph.isAcyclic_of_wellFounded_flip`;
   - `Digraph.finite_reachable_of_wellFounded_flip` and the converse
     `Digraph.wellFounded_flip_of_isAcyclic_finite_reachable` and
     `Digraph.isOutLocallyFinite_of_finite_reachable`.
2. **Longest-path height**:
   - `Digraph.height` defined by well-founded recursion (`0` at sinks,
     `1 + max_{s → t} height t` at non-sinks), with `Digraph.height_eq_zero_iff_isSink`,
     `Digraph.height_lt_of_adj`, and `Digraph.Iso.height_eq`.
3. **P-positions, N-positions, and Smith's remoteness**:
   - `Digraph.IsPPosition` and `Digraph.IsNPosition` defined by well-founded recursion, with
     `Digraph.isPPosition_iff`, `Digraph.isNPosition_iff`,
     `Digraph.isNPosition_iff_not_isPPosition`, and `Digraph.isPPosition_of_isSink`;
   - `Digraph.remoteness` (Smith's remoteness function) defined by well-founded recursion (`0` at
     sinks, `1 + min {R(t) | s → t, R(t) even}` when an even option exists, and
     `1 + max {R(t) | s → t}` otherwise), together with parity characterizations
     `Digraph.isPPosition_iff_even_remoteness` and `Digraph.isNPosition_iff_odd_remoteness`,
     `Digraph.remoteness_le_height`, `Digraph.IsRemotenessOptimal`, and digraph isomorphism
     invariance `Digraph.Iso.remoteness_eq`;
   - `[Nontrivial]` concrete witnesses on `Fin 3`.

## Main declarations

- `Digraph.IsAcyclic.wellFounded_flip`, `Digraph.wellFounded_flip_of_measure`,
  `Digraph.finite_reachable_of_wellFounded_flip`,
  `Digraph.wellFounded_flip_of_isAcyclic_finite_reachable`,
  `Digraph.isOutLocallyFinite_of_finite_reachable`
- `Digraph.height`, `Digraph.height_eq_zero_iff_isSink`, `Digraph.height_lt_of_adj`,
  `Digraph.Iso.height_eq`
- `Digraph.IsPPosition`, `Digraph.IsNPosition`, `Digraph.isPPosition_iff`,
  `Digraph.isNPosition_iff`, `Digraph.isNPosition_iff_not_isPPosition`
- `Digraph.remoteness`, `Digraph.remoteness_eq_zero_iff_isSink`,
  `Digraph.remoteness_eq_succ_min_even`, `Digraph.remoteness_eq_succ_max_of_forall_odd`,
  `Digraph.isPPosition_iff_even_remoteness`, `Digraph.isNPosition_iff_odd_remoteness`,
  `Digraph.remoteness_le_height`, `Digraph.IsRemotenessOptimal`,
  `Digraph.Iso.remoteness_eq`

## References

* Shun-ichi Kimura, Takahiro Yamashita, *On variations of Yama Nim and Triangular Nim*,
  arXiv:2310.06610 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Relation Set

namespace Digraph

section WellFoundedBridges
variable {V : Type*}

/-- Every digraph whose reverse adjacency relation is well-founded is acyclic. -/
theorem isAcyclic_of_wellFounded_flip {G : Digraph V} (hwf : WellFounded (flip G.Adj)) :
    G.IsAcyclic := by
  intro v hvv
  have hwfT : WellFounded (Relation.TransGen (flip G.Adj)) := hwf.transGen
  have hirr : Std.Irrefl (Relation.TransGen (flip G.Adj)) := hwfT.irrefl
  have hflip : Relation.TransGen (flip G.Adj) v v := transGen_reverse_iff.mpr hvv
  exact hirr.irrefl v hflip

/-- Every acyclic digraph on a finite vertex type has well-founded reverse adjacency. -/
theorem IsAcyclic.wellFounded_flip [Finite V] {G : Digraph V} (hG : G.IsAcyclic) :
    WellFounded (flip G.Adj) := by
  have : IsTrans V (flip (TransGen G.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen G.Adj)) := ⟨hG⟩
  exact Subrelation.wf (r := flip (TransGen G.Adj)) (fun {_ _} hab ↦ TransGen.single hab)
    (Finite.wellFounded_of_trans_of_irrefl (flip (TransGen G.Adj)))

/-- A digraph admitting a strictly decreasing natural-number potential along every directed arc
has well-founded reverse adjacency. -/
theorem wellFounded_flip_of_measure {G : Digraph V} {f : V → ℕ}
    (hf : ∀ {u v : V}, G.Adj u v → f v < f u) : WellFounded (flip G.Adj) :=
  Subrelation.wf (fun {_ _} h ↦ hf h) (InvImage.wf f wellFounded_lt)

/-- If `flip G.Adj` is well-founded and `G` is out-locally finite, then the set of vertices
reachable from any starting vertex `s` is finite. -/
theorem finite_reachable_of_wellFounded_flip {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (s : V) :
    {t : V | ReflTransGen G.Adj s t}.Finite := by
  induction s using hwf.induction with
  | h s ih =>
    have heq : {t : V | ReflTransGen G.Adj s t} =
        insert s (⋃ u ∈ G.outNeighborSet s, {t : V | ReflTransGen G.Adj u t}) := by
      ext t
      simp only [mem_ofPred_eq, mem_insert_iff, mem_iUnion, mem_outNeighborSet_iff]
      constructor
      · intro hst
        cases hst using ReflTransGen.head_induction_on with
        | refl => exact .inl rfl
        | head hadj hrest _ => exact .inr ⟨_, hadj, hrest⟩
      · rintro (rfl | ⟨u, hsu, hut⟩)
        · exact .refl
        · exact .head hsu hut
    rw [heq]
    exact ((hfin s).biUnion fun u hu ↦ ih u hu).insert s

/-- If every vertex has a finite reachable set, then `G` is out-locally finite. -/
theorem isOutLocallyFinite_of_finite_reachable {G : Digraph V}
    (hreach : ∀ s : V, {t : V | ReflTransGen G.Adj s t}.Finite) : G.IsOutLocallyFinite :=
  fun s ↦ (hreach s).subset fun _ ht ↦ .single ht

/-- Conversely, if `G` is acyclic and every vertex has a finite reachable set, then `flip G.Adj`
is well-founded. -/
theorem wellFounded_flip_of_isAcyclic_finite_reachable {G : Digraph V}
    (hG : G.IsAcyclic) (hreach : ∀ s : V, {t : V | ReflTransGen G.Adj s t}.Finite) :
    WellFounded (flip G.Adj) := by
  refine ⟨fun s ↦ ?_⟩
  let S : Set V := {t : V | ReflTransGen G.Adj s t}
  have : Finite S := (hreach s).to_subtype
  have hwfS : WellFounded (flip (G.induce S).Adj) := (hG.induce S).wellFounded_flip
  have hacc : ∀ x : S, Acc (flip G.Adj) x.val := by
    intro x
    induction x using hwfS.induction with
    | h x ih =>
      refine Acc.intro x.val fun y hy ↦ ?_
      have hyS : y ∈ S := x.property.tail hy
      exact ih ⟨y, hyS⟩ (induce_adj.mpr hy)
  exact hacc ⟨s, .refl⟩

/-- Well-foundedness of `flip G.Adj` transfers across a digraph isomorphism. -/
theorem Iso.wellFounded_flip {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwf : WellFounded (flip G.Adj)) : WellFounded (flip H.Adj) :=
  Subrelation.wf (r := InvImage (flip G.Adj) φ.symm)
    (fun {_ _} hab ↦ φ.symm.map_rel_iff.mpr hab)
    (InvImage.wf φ.symm hwf)

private lemma exists_mem_outNeighborSet_of_not_isSink {G : Digraph V} {s : V}
    (hs : ¬ G.IsSink s) : (G.outNeighborSet s).Nonempty := by
  rw [isSink_iff_outNeighborSet_eq_empty] at hs
  exact Set.ne_empty_iff_nonempty.mp hs

end WellFoundedBridges

section Height
variable {V : Type*}

/-- The longest-path height of a position `s` in a well-founded out-locally finite digraph `G`:
`0` at sinks, and `1 + max_{s → t} height t` at non-sinks. -/
noncomputable def height (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : V → ℕ :=
  hwf.fix fun s f ↦ by
    classical
    exact if hs : (G.outNeighborSet s).Nonempty then
      ((hfin s).toFinset.attach.image fun t ↦ f t.val ((hfin s).mem_toFinset.mp t.property)).max'
        (by
          obtain ⟨t, ht⟩ := hs
          exact ⟨f t ht, Finset.mem_image.mpr ⟨⟨t, (hfin s).mem_toFinset.mpr ht⟩,
            Finset.mem_attach _ _, rfl⟩⟩) + 1
    else 0

/-- Definitional recurrence of `Digraph.height`: `0` at sinks, and `1 + sSup (height '' N⁺(s))`
at non-sinks. -/
lemma height_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s : V) :
    G.height hwf hfin s =
      @ite _ (G.outNeighborSet s).Nonempty (Classical.propDecidable _)
        (sSup (G.height hwf hfin '' G.outNeighborSet s) + 1) 0 := by
  classical
  conv_lhs => rw [height, WellFounded.fix_eq]
  set S : Finset ℕ := (hfin s).toFinset.attach.image fun t ↦ G.height hwf hfin t.val
  have hcoe : (S : Set ℕ) = G.height hwf hfin '' G.outNeighborSet s := by
    ext n
    simp only [S, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
      Subtype.exists, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩, fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩⟩
  change (if hs : (G.outNeighborSet s).Nonempty then
      S.max' (by
        obtain ⟨t, ht⟩ := hs
        exact ⟨G.height hwf hfin t, Finset.mem_image.mpr ⟨⟨t, (hfin s).mem_toFinset.mpr ht⟩,
          Finset.mem_attach _ _, rfl⟩⟩) + 1
    else 0) = _
  by_cases hs : (G.outNeighborSet s).Nonempty
  · have hS : S.Nonempty := by
      obtain ⟨t, ht⟩ := hs
      exact ⟨G.height hwf hfin t, Finset.mem_image.mpr ⟨⟨t, (hfin s).mem_toFinset.mpr ht⟩,
        Finset.mem_attach _ _, rfl⟩⟩
    rw [dite_eq_left hs, ite_eq_left hs, ← hcoe, ← Finset.sup'_id_eq_csSup S hS]
    rfl
  · rw [dite_eq_right hs, ite_eq_right hs]

/-- The height of any sink is `0`. -/
@[simp] theorem height_eq_zero_of_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : G.IsSink s) : G.height hwf hfin s = 0 := by
  rw [height_def]
  have hne : ¬ (G.outNeighborSet s).Nonempty := by
    rw [Set.not_nonempty_iff_eq_empty]
    exact isSink_iff_outNeighborSet_eq_empty.mp hs
  exact ite_eq_right hne

/-- The height of a position is `0` if and only if it is a sink. -/
@[simp] theorem height_eq_zero_iff_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} : G.height hwf hfin s = 0 ↔ G.IsSink s := by
  refine ⟨fun h ↦ ?_, height_eq_zero_of_isSink⟩
  by_contra hns
  have hs := exists_mem_outNeighborSet_of_not_isSink hns
  rw [height_def, ite_eq_left hs] at h
  exact Nat.succ_ne_zero _ h

/-- Every legal move strictly decreases height. -/
theorem height_lt_of_adj {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s t : V} (hst : G.Adj s t) :
    G.height hwf hfin t < G.height hwf hfin s := by
  have hs : (G.outNeighborSet s).Nonempty := ⟨t, hst⟩
  rw [height_def G hwf hfin s, ite_eq_left hs]
  have hbdd : BddAbove (G.height hwf hfin '' G.outNeighborSet s) :=
    ((hfin s).image (G.height hwf hfin)).bddAbove
  have hle : G.height hwf hfin t ≤ sSup (G.height hwf hfin '' G.outNeighborSet s) :=
    le_csSup hbdd ⟨t, hst, rfl⟩
  omega

/-- Every non-sink has an option whose height is `height s - 1`. -/
theorem exists_adj_height_add_one {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : ¬ G.IsSink s) :
    ∃ t : V, G.Adj s t ∧ G.height hwf hfin t + 1 = G.height hwf hfin s := by
  have hne := exists_mem_outNeighborSet_of_not_isSink hs
  rw [height_def, ite_eq_left hne]
  have hbdd : BddAbove (G.height hwf hfin '' G.outNeighborSet s) :=
    ((hfin s).image (G.height hwf hfin)).bddAbove
  have hmem := Nat.sSup_mem (hne.image (G.height hwf hfin)) hbdd
  obtain ⟨t, hst, hteq⟩ := hmem
  exact ⟨t, hst, by rw [hteq]⟩

/-- The height at a non-sink equals `1 + max_{s → t} height t` characterized by upper bound and
attainment. -/
theorem height_le_iff_of_not_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : ¬ G.IsSink s) {n : ℕ} :
    G.height hwf hfin s ≤ n + 1 ↔ ∀ t : V, G.Adj s t → G.height hwf hfin t ≤ n := by
  refine ⟨fun h t hst ↦ ?_, fun h ↦ ?_⟩
  · have := height_lt_of_adj (hwf := hwf) (hfin := hfin) hst
    omega
  · obtain ⟨t, hst, ht⟩ := exists_adj_height_add_one (hwf := hwf) (hfin := hfin) hs
    have := h t hst
    omega

/-- `Digraph.height` is independent of the proof witnesses `hwf` and `hfin`. -/
theorem height_congr {G : Digraph V} {hwf₁ hwf₂ : WellFounded (flip G.Adj)}
    {hfin₁ hfin₂ : G.IsOutLocallyFinite} (s : V) :
    G.height hwf₁ hfin₁ s = G.height hwf₂ hfin₂ s := rfl

/-- Digraph isomorphisms preserve `Digraph.height`. -/
theorem Iso.height_eq {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite) (s : V) :
    H.height hwfH hfinH (φ s) = G.height hwfG hfinG s := by
  induction s using hwfG.induction with
  | h s ih =>
    by_cases hs : G.IsSink s
    · rw [height_eq_zero_of_isSink hs, height_eq_zero_of_isSink (φ.isSink_iff.mpr hs)]
    · have hsH : ¬ H.IsSink (φ s) := fun h ↦ hs (φ.isSink_iff.mp h)
      obtain ⟨t, hst, ht⟩ := exists_adj_height_add_one (hwf := hwfG) (hfin := hfinG) hs
      obtain ⟨u, hsu, hu⟩ := exists_adj_height_add_one (hwf := hwfH) (hfin := hfinH) hsH
      obtain ⟨t', rfl⟩ := φ.surjective u
      have hst' : G.Adj s t' := φ.map_rel_iff.mp hsu
      have h1 : G.height hwfG hfinG t < H.height hwfH hfinH (φ s) := by
        rw [← ih t hst]
        exact height_lt_of_adj (φ.map_rel_iff.mpr hst)
      have h2 : H.height hwfH hfinH (φ t') < G.height hwfG hfinG s := by
        rw [ih t' hst']
        exact height_lt_of_adj hst'
      omega

end Height

section PNPositions
variable {V : Type*}

/-- A position `s` in an impartial normal-play game digraph `G` is a **P-position** (losing for
the player to move) if every option of `s` is not a P-position, defined by well-founded recursion
on `flip G.Adj`. -/
def IsPPosition (G : Digraph V) (hwf : WellFounded (flip G.Adj)) : V → Prop :=
  hwf.fix fun s f ↦ ∀ t : V, (h : G.Adj s t) → ¬ f t h

/-- Definitional unfolding of `Digraph.IsPPosition`. -/
lemma isPPosition_def (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (s : V) :
    G.IsPPosition hwf s = ∀ t : V, G.Adj s t → ¬ G.IsPPosition hwf t := by
  conv_lhs => rw [IsPPosition, WellFounded.fix_eq]
  rfl

/-- A position `s` is a P-position if and only if no option of `s` is a P-position. -/
@[grind =] theorem isPPosition_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V} :
    G.IsPPosition hwf s ↔ ∀ t : V, G.Adj s t → ¬ G.IsPPosition hwf t := by
  rw [isPPosition_def]

/-- Every sink (terminal position) is a P-position. -/
theorem isPPosition_of_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V}
    (hs : G.IsSink s) : G.IsPPosition hwf s :=
  isPPosition_iff.mpr fun t hst ↦ (hs t hst).elim

/-- A position `s` in an impartial normal-play game digraph `G` is an **N-position** (winning for
the player to move) if it has at least one P-position option. -/
def IsNPosition (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (s : V) : Prop :=
  ∃ t : V, G.Adj s t ∧ G.IsPPosition hwf t

/-- Definitional unfolding of `Digraph.IsNPosition`. -/
lemma isNPosition_def (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (s : V) :
    G.IsNPosition hwf s = ∃ t : V, G.Adj s t ∧ G.IsPPosition hwf t := rfl

/-- A position `s` is an N-position if and only if it has a P-position option. -/
@[grind =] theorem isNPosition_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V} :
    G.IsNPosition hwf s ↔ ∃ t : V, G.Adj s t ∧ G.IsPPosition hwf t := .rfl

/-- A position is an N-position if and only if it is not a P-position. -/
theorem isNPosition_iff_not_isPPosition {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V} :
    G.IsNPosition hwf s ↔ ¬ G.IsPPosition hwf s := by
  rw [isNPosition_iff, isPPosition_iff]
  push Not
  rfl

/-- A position is a P-position if and only if every option is an N-position. -/
theorem isPPosition_iff_forall_isNPosition {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {s : V} : G.IsPPosition hwf s ↔ ∀ t : V, G.Adj s t → G.IsNPosition hwf t := by
  rw [isPPosition_iff]
  simp only [isNPosition_iff_not_isPPosition]

/-- No sink is an N-position. -/
theorem not_isNPosition_of_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V}
    (hs : G.IsSink s) : ¬ G.IsNPosition hwf s :=
  isNPosition_iff_not_isPPosition.not.mpr (not_not.mpr (isPPosition_of_isSink hs))

/-- Every N-position is non-terminal. -/
theorem IsNPosition.not_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V}
    (hs : G.IsNPosition hwf s) : ¬ G.IsSink s :=
  fun h ↦ not_isNPosition_of_isSink h hs

/-- Digraph isomorphisms preserve and reflect P-positions. -/
theorem Iso.isPPosition_iff {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hwfH : WellFounded (flip H.Adj)) (s : V) :
    H.IsPPosition hwfH (φ s) ↔ G.IsPPosition hwfG s := by
  induction s using hwfG.induction with
  | h s ih =>
    rw [Digraph.isPPosition_iff, Digraph.isPPosition_iff]
    constructor
    · intro h t hst
      exact (ih t hst).not.mp (h (φ t) (φ.map_rel_iff.mpr hst))
    · intro h u hsu
      obtain ⟨t, rfl⟩ := φ.surjective u
      have hst : G.Adj s t := φ.map_rel_iff.mp hsu
      exact (ih t hst).not.mpr (h t hst)

/-- Digraph isomorphisms preserve and reflect N-positions. -/
theorem Iso.isNPosition_iff {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hwfH : WellFounded (flip H.Adj)) (s : V) :
    H.IsNPosition hwfH (φ s) ↔ G.IsNPosition hwfG s := by
  rw [isNPosition_iff_not_isPPosition, isNPosition_iff_not_isPPosition, φ.isPPosition_iff]

end PNPositions

section Remoteness
variable {V : Type*}

/-- Smith's remoteness function `R(s)` on a well-founded out-locally finite impartial game digraph
`G`: `0` at sinks; `1 + min {R(t) | s → t, R(t) even}` if an even option exists; and
`1 + max {R(t) | s → t}` otherwise. -/
noncomputable def remoteness (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : V → ℕ :=
  hwf.fix fun s f ↦ by
    classical
    let allVals : Finset ℕ :=
      (hfin s).toFinset.attach.image fun t ↦ f t.val ((hfin s).mem_toFinset.mp t.property)
    let evenVals : Finset ℕ := allVals.filter Even
    exact if hev : evenVals.Nonempty then evenVals.min' hev + 1
      else if hall : allVals.Nonempty then allVals.max' hall + 1
      else 0

/-- Definitional recurrence of `Digraph.remoteness` via `WellFounded.fix`. -/
lemma remoteness_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s : V) :
    G.remoteness hwf hfin s =
      @ite _ ({n : ℕ | ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t) ∧
          G.remoteness hwf hfin t = n}).Nonempty (Classical.propDecidable _)
        (sInf {n : ℕ | ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t) ∧
          G.remoteness hwf hfin t = n} + 1)
        (@ite _ (G.remoteness hwf hfin '' G.outNeighborSet s).Nonempty (Classical.propDecidable _)
          (sSup (G.remoteness hwf hfin '' G.outNeighborSet s) + 1) 0) := by
  classical
  conv_lhs => rw [remoteness, WellFounded.fix_eq]
  set allF : Finset ℕ :=
    (hfin s).toFinset.attach.image fun t ↦ G.remoteness hwf hfin t.val
  set evenF : Finset ℕ := allF.filter Even
  set evenS : Set ℕ := {n : ℕ | ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t) ∧
    G.remoteness hwf hfin t = n}
  set allS : Set ℕ := G.remoteness hwf hfin '' G.outNeighborSet s
  have hall_coe : (allF : Set ℕ) = allS := by
    ext n
    simp only [allF, allS, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and, Subtype.exists, Set.Finite.mem_toFinset, mem_outNeighborSet_iff]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩, fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩⟩
  have heven_coe : (evenF : Set ℕ) = evenS := by
    ext n
    have hmem : n ∈ (evenF : Set ℕ) ↔ n ∈ allS ∧ Even n := by
      rw [← hall_coe, Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe]
    rw [hmem]
    simp only [allS, evenS, mem_image, mem_outNeighborSet_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨t, hst, rfl⟩, hev⟩
      exact ⟨t, hst, hev, rfl⟩
    · rintro ⟨t, hst, hev, rfl⟩
      exact ⟨⟨t, hst, rfl⟩, hev⟩
  change (if hev : evenF.Nonempty then evenF.min' hev + 1
    else if hall : allF.Nonempty then allF.max' hall + 1
    else 0) =
    @ite _ evenS.Nonempty (Classical.propDecidable _) (sInf evenS + 1)
      (@ite _ allS.Nonempty (Classical.propDecidable _) (sSup allS + 1) 0)
  by_cases hev : evenF.Nonempty
  · have hevS : evenS.Nonempty := heven_coe ▸ Finset.coe_nonempty.mpr hev
    rw [dite_eq_left hev, ite_eq_left hevS, ← heven_coe, ← Finset.inf'_id_eq_csInf evenF hev]
    rfl
  · have hevS : ¬ evenS.Nonempty := fun h ↦ hev (Finset.coe_nonempty.mp (heven_coe.symm ▸ h))
    rw [dite_eq_right hev, ite_eq_right hevS]
    by_cases hall : allF.Nonempty
    · have hallS : allS.Nonempty := hall_coe ▸ Finset.coe_nonempty.mpr hall
      rw [dite_eq_left hall, ite_eq_left hallS, ← hall_coe, ← Finset.sup'_id_eq_csSup allF hall]
      rfl
    · have hallS : ¬ allS.Nonempty := fun h ↦ hall (Finset.coe_nonempty.mp (hall_coe.symm ▸ h))
      rw [dite_eq_right hall, ite_eq_right hallS]

/-- The remoteness of any sink is `0`. -/
@[simp] theorem remoteness_eq_zero_of_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : G.IsSink s) : G.remoteness hwf hfin s = 0 := by
  have h1 : ¬ ({n : ℕ | ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t) ∧
      G.remoteness hwf hfin t = n}).Nonempty := by
    rintro ⟨_, t, hst, -⟩
    exact hs t hst
  have h2 : ¬ (G.remoteness hwf hfin '' G.outNeighborSet s).Nonempty := by
    rintro ⟨_, t, hst, -⟩
    exact hs t hst
  rw [remoteness_def, ite_eq_right h1, ite_eq_right h2]

/-- The remoteness of a position is `0` if and only if it is a sink. -/
@[simp] theorem remoteness_eq_zero_iff_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} : G.remoteness hwf hfin s = 0 ↔ G.IsSink s := by
  refine ⟨fun h ↦ ?_, remoteness_eq_zero_of_isSink⟩
  by_contra hns
  obtain ⟨t, hst⟩ := exists_mem_outNeighborSet_of_not_isSink hns
  rw [remoteness_def G hwf hfin s] at h
  by_cases h1 : ({n : ℕ | ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t) ∧
      G.remoteness hwf hfin t = n}).Nonempty
  · rw [ite_eq_left h1] at h
    exact Nat.succ_ne_zero _ h
  · have h2 : (G.remoteness hwf hfin '' G.outNeighborSet s).Nonempty :=
      ⟨G.remoteness hwf hfin t, t, hst, rfl⟩
    rw [ite_eq_right h1, ite_eq_left h2] at h
    exact Nat.succ_ne_zero _ h

/-- When `s` has at least one option of even remoteness, `remoteness s` equals
`1 + sInf {remoteness t | s → t, Even (remoteness t)}`. -/
theorem remoteness_eq_succ_min_even {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V}
    (h : ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t)) :
    G.remoteness hwf hfin s =
      sInf {n : ℕ | ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t) ∧
        G.remoteness hwf hfin t = n} + 1 := by
  have hev : ({n : ℕ | ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t) ∧
      G.remoteness hwf hfin t = n}).Nonempty := by
    obtain ⟨t, hst, ht⟩ := h
    exact ⟨G.remoteness hwf hfin t, t, hst, ht, rfl⟩
  rw [remoteness_def, ite_eq_left hev]

/-- When `s` is not a sink and every option of `s` has odd remoteness, `remoteness s` equals
`1 + sSup (remoteness '' N⁺(s))`. -/
theorem remoteness_eq_succ_max_of_forall_odd {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : ¬ G.IsSink s)
    (hodd : ∀ t : V, G.Adj s t → Odd (G.remoteness hwf hfin t)) :
    G.remoteness hwf hfin s = sSup (G.remoteness hwf hfin '' G.outNeighborSet s) + 1 := by
  have hnoev : ¬ ({n : ℕ | ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t) ∧
      G.remoteness hwf hfin t = n}).Nonempty := by
    rintro ⟨_, t, hst, hev, -⟩
    exact Nat.not_even_iff_odd.mpr (hodd t hst) hev
  have hall : (G.remoteness hwf hfin '' G.outNeighborSet s).Nonempty :=
    (exists_mem_outNeighborSet_of_not_isSink hs).image _
  rw [remoteness_def, ite_eq_right hnoev, ite_eq_left hall]

/-- For every option `t` of `s` with even remoteness, `remoteness s ≤ remoteness t + 1`. -/
theorem remoteness_le_succ_of_adj_even {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s t : V} (hst : G.Adj s t)
    (ht : Even (G.remoteness hwf hfin t)) :
    G.remoteness hwf hfin s ≤ G.remoteness hwf hfin t + 1 := by
  rw [remoteness_eq_succ_min_even ⟨t, hst, ht⟩]
  have hmem : G.remoteness hwf hfin t ∈
      {n : ℕ | ∃ u : V, G.Adj s u ∧ Even (G.remoteness hwf hfin u) ∧
        G.remoteness hwf hfin u = n} := ⟨t, hst, ht, rfl⟩
  exact Nat.add_le_add_right (Nat.sInf_le hmem) 1

/-- If `s` has an option of even remoteness, then `s` has an option `t` of even remoteness
attaining `remoteness t + 1 = remoteness s`. -/
theorem exists_adj_even_remoteness_add_one_of_exists_even {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite} {s : V}
    (h : ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t)) :
    ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t) ∧
      G.remoteness hwf hfin t + 1 = G.remoteness hwf hfin s := by
  have heq := remoteness_eq_succ_min_even (hwf := hwf) (hfin := hfin) h
  set S : Set ℕ := {n : ℕ | ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t) ∧
    G.remoteness hwf hfin t = n}
  have hS : S.Nonempty := by
    obtain ⟨t, hst, ht⟩ := h
    exact ⟨G.remoteness hwf hfin t, t, hst, ht, rfl⟩
  obtain ⟨t, hst, hevt, hteq⟩ := Nat.sInf_mem hS
  exact ⟨t, hst, hevt, by rw [heq, hteq]⟩

/-- If every option of `s` has odd remoteness, then `remoteness t + 1 ≤ remoteness s` for every
option `t` of `s`. -/
theorem succ_remoteness_le_of_forall_odd {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s t : V}
    (hodd : ∀ u : V, G.Adj s u → Odd (G.remoteness hwf hfin u)) (hst : G.Adj s t) :
    G.remoteness hwf hfin t + 1 ≤ G.remoteness hwf hfin s := by
  have hs : ¬ G.IsSink s := fun h ↦ h t hst
  rw [remoteness_eq_succ_max_of_forall_odd hs hodd]
  have hbdd : BddAbove (G.remoteness hwf hfin '' G.outNeighborSet s) :=
    ((hfin s).image (G.remoteness hwf hfin)).bddAbove
  exact Nat.add_le_add_right (le_csSup hbdd ⟨t, hst, rfl⟩) 1

/-- If `s` is a non-sink and every option of `s` has odd remoteness, then `s` has an option `t`
attaining `remoteness t + 1 = remoteness s`. -/
theorem exists_adj_remoteness_add_one_of_forall_odd {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite} {s : V} (hs : ¬ G.IsSink s)
    (hodd : ∀ u : V, G.Adj s u → Odd (G.remoteness hwf hfin u)) :
    ∃ t : V, G.Adj s t ∧ G.remoteness hwf hfin t + 1 = G.remoteness hwf hfin s := by
  have heq := remoteness_eq_succ_max_of_forall_odd (hwf := hwf) (hfin := hfin) hs hodd
  have hne : (G.remoteness hwf hfin '' G.outNeighborSet s).Nonempty :=
    (exists_mem_outNeighborSet_of_not_isSink hs).image _
  have hbdd : BddAbove (G.remoteness hwf hfin '' G.outNeighborSet s) :=
    ((hfin s).image (G.remoteness hwf hfin)).bddAbove
  obtain ⟨t, hst, hteq⟩ := Nat.sSup_mem hne hbdd
  exact ⟨t, hst, by rw [heq, hteq]⟩

/-- A position is a P-position if and only if its remoteness is even. -/
theorem isPPosition_iff_even_remoteness {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} :
    G.IsPPosition hwf s ↔ Even (G.remoteness hwf hfin s) := by
  induction s using hwf.induction with
  | h s ih =>
    by_cases hs : G.IsSink s
    · rw [remoteness_eq_zero_of_isSink hs]
      exact ⟨fun _ ↦ Even.zero, fun _ ↦ isPPosition_of_isSink hs⟩
    · by_cases hev : ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t)
      · obtain ⟨t, hst, ht_ev, ht_eq⟩ :=
          exists_adj_even_remoteness_add_one_of_exists_even (hwf := hwf) (hfin := hfin) hev
        have hnotP : ¬ G.IsPPosition hwf s := by
          rw [isPPosition_iff]
          push Not
          exact ⟨t, hst, (ih t hst).mpr ht_ev⟩
        have hodd : Odd (G.remoteness hwf hfin s) := by
          rw [← ht_eq]
          exact ht_ev.add_one
        exact iff_of_false hnotP (Nat.not_even_iff_odd.mpr hodd)
      · push Not at hev
        have hodd_all : ∀ t : V, G.Adj s t → Odd (G.remoteness hwf hfin t) := hev
        have hP : G.IsPPosition hwf s :=
          isPPosition_iff.mpr fun t hst hPt ↦
            Nat.not_even_iff_odd.mpr (hev t hst) ((ih t hst).mp hPt)
        obtain ⟨t, hst, ht_eq⟩ :=
          exists_adj_remoteness_add_one_of_forall_odd (hwf := hwf) (hfin := hfin) hs hodd_all
        have hev_s : Even (G.remoteness hwf hfin s) := by
          rw [← ht_eq]
          exact (hodd_all t hst).add_one
        exact iff_of_true hP hev_s

/-- A position is an N-position if and only if its remoteness is odd. -/
theorem isNPosition_iff_odd_remoteness {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} :
    G.IsNPosition hwf s ↔ Odd (G.remoteness hwf hfin s) := by
  rw [isNPosition_iff_not_isPPosition, isPPosition_iff_even_remoteness (hfin := hfin),
    Nat.not_even_iff_odd]

/-- Every N-position `s` has an option `t` of even remoteness satisfying
`remoteness t + 1 = remoteness s`. -/
theorem exists_adj_even_remoteness_add_one {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : G.IsNPosition hwf s) :
    ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t) ∧
      G.remoteness hwf hfin t + 1 = G.remoteness hwf hfin s := by
  obtain ⟨t, hst, htP⟩ := isNPosition_iff.mp hs
  exact exists_adj_even_remoteness_add_one_of_exists_even
    ⟨t, hst, isPPosition_iff_even_remoteness.mp htP⟩

/-- For every non-sink P-position `s` and every option `t` of `s`,
`remoteness t + 1 ≤ remoteness s`. -/
theorem succ_remoteness_le_of_isPPosition {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s t : V} (hs : G.IsPPosition hwf s) (hst : G.Adj s t) :
    G.remoteness hwf hfin t + 1 ≤ G.remoteness hwf hfin s :=
  succ_remoteness_le_of_forall_odd
    (fun u hsu ↦ isNPosition_iff_odd_remoteness.mp (isPPosition_iff_forall_isNPosition.mp hs u hsu))
    hst

/-- Smith's remoteness is always bounded above by the longest-path height. -/
theorem remoteness_le_height {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} (s : V) :
    G.remoteness hwf hfin s ≤ G.height hwf hfin s := by
  induction s using hwf.induction with
  | h s ih =>
    by_cases hs : G.IsSink s
    · rw [remoteness_eq_zero_of_isSink hs, height_eq_zero_of_isSink hs]
    · by_cases hN : G.IsNPosition hwf s
      · obtain ⟨t, hst, -, ht⟩ := exists_adj_even_remoteness_add_one (hfin := hfin) hN
        have hlt := height_lt_of_adj (hwf := hwf) (hfin := hfin) hst
        have hih := ih t hst
        omega
      · have hP : G.IsPPosition hwf s := not_not.mp (isNPosition_iff_not_isPPosition.not.mp hN)
        have hodd : ∀ u : V, G.Adj s u → Odd (G.remoteness hwf hfin u) :=
          fun u hsu ↦ isNPosition_iff_odd_remoteness.mp
            (isPPosition_iff_forall_isNPosition.mp hP u hsu)
        obtain ⟨t, hst, ht⟩ :=
          exists_adj_remoteness_add_one_of_forall_odd (hwf := hwf) (hfin := hfin) hs hodd
        have hlt := height_lt_of_adj (hwf := hwf) (hfin := hfin) hst
        have hih := ih t hst
        omega

/-- A legal move `s → t` is **remoteness-optimal** if it decreases remoteness by `1`, i.e.,
`G.remoteness t + 1 = G.remoteness s`. -/
def IsRemotenessOptimal (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s t : V) : Prop :=
  G.Adj s t ∧ G.remoteness hwf hfin t + 1 = G.remoteness hwf hfin s

/-- Definitional unfolding of `Digraph.IsRemotenessOptimal`. -/
lemma isRemotenessOptimal_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (s t : V) :
    G.IsRemotenessOptimal hwf hfin s t =
      (G.Adj s t ∧ G.remoteness hwf hfin t + 1 = G.remoteness hwf hfin s) := rfl

/-- Characterization of `Digraph.IsRemotenessOptimal`. -/
@[grind =] theorem isRemotenessOptimal_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s t : V} :
    G.IsRemotenessOptimal hwf hfin s t ↔
      G.Adj s t ∧ G.remoteness hwf hfin t + 1 = G.remoteness hwf hfin s := .rfl

/-- Every non-sink position admits at least one remoteness-optimal move. -/
theorem exists_isRemotenessOptimal {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : ¬ G.IsSink s) :
    ∃ t : V, G.IsRemotenessOptimal hwf hfin s t := by
  by_cases hN : G.IsNPosition hwf s
  · obtain ⟨t, hst, -, ht⟩ := exists_adj_even_remoteness_add_one (hfin := hfin) hN
    exact ⟨t, hst, ht⟩
  · have hP : G.IsPPosition hwf s := not_not.mp (isNPosition_iff_not_isPPosition.not.mp hN)
    have hodd : ∀ u : V, G.Adj s u → Odd (G.remoteness hwf hfin u) :=
      fun u hsu ↦ isNPosition_iff_odd_remoteness.mp
        (isPPosition_iff_forall_isNPosition.mp hP u hsu)
    obtain ⟨t, hst, ht⟩ :=
      exists_adj_remoteness_add_one_of_forall_odd (hwf := hwf) (hfin := hfin) hs hodd
    exact ⟨t, hst, ht⟩

/-- At an N-position `s`, an option `t` is remoteness-optimal if and only if it has even remoteness
and minimizes remoteness among all even-remoteness options of `s`. -/
theorem isRemotenessOptimal_iff_min_even_of_isNPosition {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite} {s t : V}
    (hs : G.IsNPosition hwf s) (hst : G.Adj s t) :
    G.IsRemotenessOptimal hwf hfin s t ↔
      Even (G.remoteness hwf hfin t) ∧
        ∀ u : V, G.Adj s u → Even (G.remoteness hwf hfin u) →
          G.remoteness hwf hfin t ≤ G.remoteness hwf hfin u := by
  have hs_odd : Odd (G.remoteness hwf hfin s) := isNPosition_iff_odd_remoteness.mp hs
  constructor
  · rintro ⟨-, ht⟩
    have ht_ev : Even (G.remoteness hwf hfin t) := by
      rcases Nat.even_or_odd (G.remoteness hwf hfin t) with hev | hodd
      · exact hev
      · exfalso
        have hevs : Even (G.remoteness hwf hfin s) := ht ▸ hodd.add_one
        exact Nat.not_even_iff_odd.mpr hs_odd hevs
    refine ⟨ht_ev, fun u hsu hu_ev ↦ ?_⟩
    have hle := remoteness_le_succ_of_adj_even (hwf := hwf) (hfin := hfin) hsu hu_ev
    omega
  · rintro ⟨ht_ev, hmin⟩
    obtain ⟨u, hsu, hu_ev, hu_eq⟩ := exists_adj_even_remoteness_add_one (hfin := hfin) hs
    have hle1 : G.remoteness hwf hfin t ≤ G.remoteness hwf hfin u := hmin u hsu hu_ev
    have hle2 : G.remoteness hwf hfin s ≤ G.remoteness hwf hfin t + 1 :=
      remoteness_le_succ_of_adj_even hst ht_ev
    exact ⟨hst, by omega⟩

/-- At a P-position `s`, an option `t` is remoteness-optimal if and only if it maximizes remoteness
among all options of `s`. -/
theorem isRemotenessOptimal_iff_max_of_isPPosition {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite} {s t : V}
    (hs : G.IsPPosition hwf s) (hst : G.Adj s t) :
    G.IsRemotenessOptimal hwf hfin s t ↔
      ∀ u : V, G.Adj s u → G.remoteness hwf hfin u ≤ G.remoteness hwf hfin t := by
  have hns : ¬ G.IsSink s := fun h ↦ h t hst
  have hodd : ∀ u : V, G.Adj s u → Odd (G.remoteness hwf hfin u) :=
    fun u hsu ↦ isNPosition_iff_odd_remoteness.mp
      (isPPosition_iff_forall_isNPosition.mp hs u hsu)
  constructor
  · rintro ⟨-, ht⟩ u hsu
    have hle := succ_remoteness_le_of_isPPosition (hfin := hfin) hs hsu
    omega
  · intro hmax
    obtain ⟨u, hsu, hu_eq⟩ :=
      exists_adj_remoteness_add_one_of_forall_odd (hwf := hwf) (hfin := hfin) hns hodd
    have hle1 : G.remoteness hwf hfin u ≤ G.remoteness hwf hfin t := hmax u hsu
    have hle2 : G.remoteness hwf hfin t + 1 ≤ G.remoteness hwf hfin s :=
      succ_remoteness_le_of_isPPosition hs hst
    exact ⟨hst, by omega⟩

/-- Digraph isomorphisms preserve Smith's remoteness function. -/
theorem Iso.remoteness_eq {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite) (s : V) :
    H.remoteness hwfH hfinH (φ s) = G.remoteness hwfG hfinG s := by
  induction s using hwfG.induction with
  | h s ih =>
    by_cases hs : G.IsSink s
    · rw [remoteness_eq_zero_of_isSink hs, remoteness_eq_zero_of_isSink (φ.isSink_iff.mpr hs)]
    · have hsH : ¬ H.IsSink (φ s) := fun h ↦ hs (φ.isSink_iff.mp h)
      by_cases hN : G.IsNPosition hwfG s
      · have hNH : H.IsNPosition hwfH (φ s) := (φ.isNPosition_iff hwfG hwfH s).mpr hN
        obtain ⟨t, hst, ht_ev, ht_eq⟩ := exists_adj_even_remoteness_add_one (hfin := hfinG) hN
        obtain ⟨u, hsu, hu_ev, hu_eq⟩ := exists_adj_even_remoteness_add_one (hfin := hfinH) hNH
        obtain ⟨t', rfl⟩ := φ.surjective u
        have hst' : G.Adj s t' := φ.map_rel_iff.mp hsu
        have h1 : H.remoteness hwfH hfinH (φ s) ≤ G.remoteness hwfG hfinG t + 1 := by
          rw [← ih t hst]
          exact remoteness_le_succ_of_adj_even (φ.map_rel_iff.mpr hst)
            (by rw [ih t hst]; exact ht_ev)
        have h2 : G.remoteness hwfG hfinG s ≤ H.remoteness hwfH hfinH (φ t') + 1 := by
          rw [ih t' hst']
          exact remoteness_le_succ_of_adj_even hst' (by rw [← ih t' hst']; exact hu_ev)
        omega
      · have hP : G.IsPPosition hwfG s := not_not.mp (isNPosition_iff_not_isPPosition.not.mp hN)
        have hPH : H.IsPPosition hwfH (φ s) := (φ.isPPosition_iff hwfG hwfH s).mpr hP
        have hoddG : ∀ u : V, G.Adj s u → Odd (G.remoteness hwfG hfinG u) :=
          fun u hsu ↦ isNPosition_iff_odd_remoteness.mp
            (isPPosition_iff_forall_isNPosition.mp hP u hsu)
        have hoddH : ∀ u : W, H.Adj (φ s) u → Odd (H.remoteness hwfH hfinH u) :=
          fun u hsu ↦ isNPosition_iff_odd_remoteness.mp
            (isPPosition_iff_forall_isNPosition.mp hPH u hsu)
        obtain ⟨t, hst, ht_eq⟩ :=
          exists_adj_remoteness_add_one_of_forall_odd (hwf := hwfG) (hfin := hfinG) hs hoddG
        obtain ⟨u, hsu, hu_eq⟩ :=
          exists_adj_remoteness_add_one_of_forall_odd (hwf := hwfH) (hfin := hfinH) hsH hoddH
        obtain ⟨t', rfl⟩ := φ.surjective u
        have hst' : G.Adj s t' := φ.map_rel_iff.mp hsu
        have h1 : G.remoteness hwfG hfinG t + 1 ≤ H.remoteness hwfH hfinH (φ s) := by
          rw [← ih t hst]
          exact succ_remoteness_le_of_isPPosition hPH (φ.map_rel_iff.mpr hst)
        have h2 : H.remoteness hwfH hfinH (φ t') + 1 ≤ G.remoteness hwfG hfinG s := by
          rw [ih t' hst']
          exact succ_remoteness_le_of_isPPosition hP hst'
        omega

/-- Digraph isomorphisms preserve and reflect `Digraph.IsRemotenessOptimal`. -/
theorem Iso.isRemotenessOptimal_iff {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite) (s t : V) :
    H.IsRemotenessOptimal hwfH hfinH (φ s) (φ t) ↔ G.IsRemotenessOptimal hwfG hfinG s t := by
  rw [Digraph.isRemotenessOptimal_iff, Digraph.isRemotenessOptimal_iff, φ.map_rel_iff,
    φ.remoteness_eq hwfG hfinG hwfH hfinH t, φ.remoteness_eq hwfG hfinG hwfH hfinH s]

end Remoteness

section Witnesses

/-- Nontrivial witness on `Fin 3` (`2 → 1 → 0` and `2 → 0`): position `0` is a terminal
P-position of remoteness `0`, position `1` is an N-position of remoteness `1`, and position `2`
is an N-position of remoteness `1` (strictly less than its height `2`), with `2 → 0`
remoteness-optimal and `2 → 1` non-optimal. -/
theorem exists_fin_three_remoteness_lt_height_and_optimal_witness :
    ∃ (G : Digraph (Fin 3)) (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite),
      G.IsPPosition hwf 0 ∧ G.IsNPosition hwf 1 ∧ G.IsNPosition hwf 2 ∧
      G.remoteness hwf hfin 0 = 0 ∧ G.remoteness hwf hfin 1 = 1 ∧ G.remoteness hwf hfin 2 = 1 ∧
      G.height hwf hfin 2 = 2 ∧
      G.IsRemotenessOptimal hwf hfin 2 0 ∧ ¬ G.IsRemotenessOptimal hwf hfin 2 1 := by
  let G : Digraph (Fin 3) := ⟨fun u v ↦ v < u⟩
  have hwf : WellFounded (flip G.Adj) := wellFounded_flip_of_measure (f := Fin.val) fun h ↦ h
  have hfin : G.IsOutLocallyFinite := IsOutLocallyFinite.of_finite G
  have h0_sink : G.IsSink 0 := fun w hw ↦ Nat.not_lt_zero w.val hw
  have h0_r : G.remoteness hwf hfin 0 = 0 := remoteness_eq_zero_of_isSink h0_sink
  have h0_h : G.height hwf hfin 0 = 0 := height_eq_zero_of_isSink h0_sink
  have h0_P : G.IsPPosition hwf 0 := isPPosition_of_isSink h0_sink
  have h10 : G.Adj 1 0 := by decide
  have h20 : G.Adj 2 0 := by decide
  have h21 : G.Adj 2 1 := by decide
  have h1_N : G.IsNPosition hwf 1 := ⟨0, h10, h0_P⟩
  have h2_N : G.IsNPosition hwf 2 := ⟨0, h20, h0_P⟩
  have h1_r : G.remoteness hwf hfin 1 = 1 := by
    have hle : G.remoteness hwf hfin 1 ≤ 1 := by
      simpa [h0_r] using remoteness_le_succ_of_adj_even (hwf := hwf) (hfin := hfin) h10
        (by rw [h0_r]; exact Even.zero)
    have hne : G.remoteness hwf hfin 1 ≠ 0 :=
      (remoteness_eq_zero_iff_isSink (hwf := hwf) (hfin := hfin)).not.mpr fun h ↦ h 0 h10
    omega
  have h2_r : G.remoteness hwf hfin 2 = 1 := by
    have hle : G.remoteness hwf hfin 2 ≤ 1 := by
      simpa [h0_r] using remoteness_le_succ_of_adj_even (hwf := hwf) (hfin := hfin) h20
        (by rw [h0_r]; exact Even.zero)
    have hne : G.remoteness hwf hfin 2 ≠ 0 :=
      (remoteness_eq_zero_iff_isSink (hwf := hwf) (hfin := hfin)).not.mpr fun h ↦ h 0 h20
    omega
  have h1_h : G.height hwf hfin 1 = 1 := by
    have hlt := height_lt_of_adj (hwf := hwf) (hfin := hfin) h10
    have hle : G.height hwf hfin 1 ≤ 1 :=
      (height_le_iff_of_not_isSink (hwf := hwf) (hfin := hfin) (fun h ↦ h 0 h10)).mpr fun t ht ↦ by
        have ht0 : t = 0 := Fin.ext (by change t.val < 1 at ht; omega)
        subst ht0; rw [h0_h]
    omega
  have h2_h : G.height hwf hfin 2 = 2 := by
    have hlt := height_lt_of_adj (hwf := hwf) (hfin := hfin) h21
    have hle : G.height hwf hfin 2 ≤ 2 :=
      (height_le_iff_of_not_isSink (hwf := hwf) (hfin := hfin) (fun h ↦ h 0 h20)).mpr fun t ht ↦ by
        have htlt : t.val < 2 := ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp htlt with h0 | h1
        · have ht0 : t = 0 := Fin.ext (by omega)
          subst ht0; omega
        · have ht1 : t = 1 := Fin.ext h1
          subst ht1; omega
    omega
  refine ⟨G, hwf, hfin, h0_P, h1_N, h2_N, h0_r, h1_r, h2_r, h2_h, ?_, ?_⟩
  · exact ⟨h20, by rw [h0_r, h2_r]⟩
  · intro hopt
    have := hopt.2
    rw [h1_r, h2_r] at this
    omega

end Witnesses

end Digraph
