module

public import PaperLib.Computability.Automata.ParityGame.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Subarenas, Iterated Attractors, Traps, and Subarena Winning Strategies

This module develops sink-free subarenas, opponent traps, iterated `p`-attractor layers, minimum
attractor ranks, positional attractor strategies, and subarena-restricted positional winning
strategies (`ParityGame.IsWinningPositionalStrategyIn`) together with their closure under
attractor expansion and trap-escape gluing.

## Main declarations

* `TurnArena.IsSubarena`, `TurnArena.IsTrapIn`, `TurnArena.attrStep`, `TurnArena.attrLayer`,
  `TurnArena.attractor`, `TurnArena.attrRank`, `TurnArena.attrPositionalStrategy`:
  sink-free subarenas, opponent traps, iterated attractor layers, the full `p`-attractor inside a
  subarena, and the positional attractor strategy forcing entry into the target set in finitely
  many steps while remaining inside the attractor.
* `TurnArena.compl_attractor_isTrapIn`:
  the complement `S \ A.attractor p S T` of a `p`-attractor in a finite-branching subarena `S` is
  a `p`-trap in `S`.
* `ParityGame.IsWinningPositionalStrategyIn`,
  `ParityGame.IsWinningPositionalStrategyIn.of_isTrapIn_opp`,
  `ParityGame.IsWinningPositionalStrategyIn.attractor`,
  `ParityGame.IsWinningPositionalStrategyIn.sdiff_union`:
  positional winning strategies restricted to subarenas, lifting from opponent traps, extension
  across `p`-attractors, and trap-escape gluing across complements.

## References

* Michaël Cadilhac, Guillermo A. Pérez, *Acacia-Bonsai: A Modern Implementation of Downset-Based
  LTL Realizability*, arXiv:2204.06079 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

section SubarenaAttractorLayers

namespace TurnArena

variable {V : Type*}

private def cycleThreeDigraph : Digraph (ZMod 3) where
  Adj u v := v = u + 1

private def cycleThreeArena : TurnArena (ZMod 3) :=
  ofDigraph (fun v ↦ if v = 0 then .eve else .adam) cycleThreeDigraph

/-- A subset `S ⊆ V` is a sink-free subarena of `A` if every vertex `v ∈ S` has at least one
outgoing successor inside `S`. -/
def IsSubarena (A : TurnArena V) (S : Set V) : Prop :=
  ∀ v ∈ S, (A.succs v ∩ S).Nonempty

/-- Characterization of `TurnArena.IsSubarena`. -/
@[simp, grind =]
lemma isSubarena_iff (A : TurnArena V) (S : Set V) :
    A.IsSubarena S ↔ ∀ v ∈ S, (A.succs v ∩ S).Nonempty := Iff.rfl

/-- The empty subset `∅` is vacuously a sink-free subarena of any arena `A`. -/
lemma isSubarena_empty (A : TurnArena V) : A.IsSubarena ∅ := fun _ hv ↦ False.elim hv

/-- In a sink-free arena `A`, `Set.univ` is a sink-free subarena. -/
lemma IsSinkFree.isSubarena_univ {A : TurnArena V} (hA : A.IsSinkFree) :
    A.IsSubarena Set.univ :=
  fun v _ ↦ by simpa using hA v

/-- Non-vacuity witness for `TurnArena.IsSubarena` on a nontrivial vertex type. -/
lemma exists_isSubarena :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (S : Set V) (_ : S.Nonempty),
      A.IsSubarena S :=
  ⟨ZMod 3, inferInstance, cycleThreeArena, Set.univ, ⟨0, trivial⟩,
    fun v _ ↦ ⟨v + 1, rfl, trivial⟩⟩

/-- Non-tautology witness for `TurnArena.IsSubarena` on a nontrivial vertex type. -/
lemma exists_not_isSubarena :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (S : Set V), ¬ A.IsSubarena S := by
  refine ⟨ZMod 3, inferInstance, cycleThreeArena, {0}, fun h ↦ ?_⟩
  obtain ⟨x, hx1, hx2⟩ := h 0 rfl
  have hx1' : x = 1 := hx1
  have hx2' : x = 0 := hx2
  exact absurd (hx1'.symm.trans hx2') (by decide)

/-- A subset `U ⊆ S` is a `p`-trap inside `S` if `U ⊆ S`, every `p`-owned vertex in `U` has all its
`S`-successors in `U`, and every `p.opp`-owned vertex in `U` has at least one successor in `U`. -/
def IsTrapIn (A : TurnArena V) (p : ParityPlayer) (S U : Set V) : Prop :=
  U ⊆ S ∧
    (∀ v ∈ U, A.owner v = p → A.succs v ∩ S ⊆ U) ∧
    (∀ v ∈ U, A.owner v = p.opp → (A.succs v ∩ U).Nonempty)

/-- Characterization of `TurnArena.IsTrapIn`. -/
@[simp, grind =]
lemma isTrapIn_iff (A : TurnArena V) (p : ParityPlayer) (S U : Set V) :
    A.IsTrapIn p S U ↔
      U ⊆ S ∧
        (∀ v ∈ U, A.owner v = p → A.succs v ∩ S ⊆ U) ∧
        (∀ v ∈ U, A.owner v = p.opp → (A.succs v ∩ U).Nonempty) := Iff.rfl

/-- The empty subset `∅` is a `p`-trap inside any subset `S`. -/
lemma isTrapIn_empty (A : TurnArena V) (p : ParityPlayer) (S : Set V) :
    A.IsTrapIn p S ∅ :=
  ⟨Set.empty_subset _, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

/-- Every `p`-trap `U` inside a sink-free subarena `S` is itself a sink-free subarena. -/
lemma IsTrapIn.isSubarena {A : TurnArena V} {p : ParityPlayer} {S U : Set V}
    (hS : A.IsSubarena S) (hU : A.IsTrapIn p S U) : A.IsSubarena U := by
  intro v hv
  by_cases hown : A.owner v = p
  · obtain ⟨w, hw⟩ := hS v (hU.1 hv)
    exact ⟨w, hw.1, hU.2.1 v hv hown hw⟩
  · have hopp : A.owner v = p.opp := by rcases hp : A.owner v <;> rcases p <;> simp_all
    exact hU.2.2 v hv hopp

/-- Transitivity of traps: if `U` is a `p`-trap in `S` and `W` is a `p`-trap in `U`, then `W` is a
`p`-trap in `S`. -/
lemma IsTrapIn.trans {A : TurnArena V} {p : ParityPlayer} {S U W : Set V}
    (hSU : A.IsTrapIn p S U) (hUW : A.IsTrapIn p U W) : A.IsTrapIn p S W :=
  ⟨hUW.1.trans hSU.1,
    fun v hv hown _ hw ↦ hUW.2.1 v hv hown ⟨hw.1, hSU.2.1 v (hUW.1 hv) hown hw⟩, hUW.2.2⟩

/-- Non-vacuity witness for `TurnArena.IsTrapIn` on a nontrivial vertex type. -/
lemma exists_isTrapIn :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (S U : Set V) (_ : U.Nonempty),
      A.IsTrapIn .eve S U :=
  ⟨ZMod 3, inferInstance, cycleThreeArena, Set.univ, Set.univ, ⟨0, trivial⟩,
    Set.Subset.rfl, fun _ _ _ _ _ ↦ trivial, fun v _ _ ↦ ⟨v + 1, rfl, trivial⟩⟩

/-- Non-tautology witness for `TurnArena.IsTrapIn` on a nontrivial vertex type. -/
lemma exists_not_isTrapIn :
    ∃ (V : Type) (_ : Nontrivial V) (A : TurnArena V) (S U : Set V), ¬ A.IsTrapIn .eve S U := by
  refine ⟨ZMod 3, inferInstance, cycleThreeArena, Set.univ, {0}, fun h ↦ ?_⟩
  have hmem : (1 : ZMod 3) ∈ ({0} : Set (ZMod 3)) :=
    h.2.1 0 rfl (by simp [cycleThreeArena]) ⟨rfl, trivial⟩
  exact absurd (Set.mem_singleton_iff.mp hmem) (by decide)

/-- Single-step `p`-attractor expansion inside `S`: adds to `X` all vertices `v ∈ S` from which `p`
can force a move into `X` in one step within `S`. -/
def attrStep (A : TurnArena V) (p : ParityPlayer) (S X : Set V) : Set V :=
  X ∪ {v : V | v ∈ S ∧
    ((A.owner v = p ∧ (A.succs v ∩ X).Nonempty) ∨
     (A.owner v = p.opp ∧ A.succs v ∩ S ⊆ X))}

/-- Definitional unfolding of `TurnArena.attrStep`. -/
lemma attrStep_def (A : TurnArena V) (p : ParityPlayer) (S X : Set V) :
    A.attrStep p S X =
      X ∪ {v : V | v ∈ S ∧
        ((A.owner v = p ∧ (A.succs v ∩ X).Nonempty) ∨
         (A.owner v = p.opp ∧ A.succs v ∩ S ⊆ X))} := rfl

/-- Membership characterization for `TurnArena.attrStep`. -/
@[simp, grind =]
lemma mem_attrStep_iff (A : TurnArena V) (p : ParityPlayer) (S X : Set V) (v : V) :
    v ∈ A.attrStep p S X ↔
      v ∈ X ∨ (v ∈ S ∧
        ((A.owner v = p ∧ (A.succs v ∩ X).Nonempty) ∨
         (A.owner v = p.opp ∧ A.succs v ∩ S ⊆ X))) := Iff.rfl

/-- `TurnArena.attrStep` is inflationary: `X ⊆ A.attrStep p S X`. -/
lemma subset_attrStep (A : TurnArena V) (p : ParityPlayer) (S X : Set V) :
    X ⊆ A.attrStep p S X := Set.subset_union_left

/-- If `X ⊆ S`, then `A.attrStep p S X ⊆ S`. -/
lemma attrStep_subset {A : TurnArena V} {p : ParityPlayer} {S X : Set V} (hX : X ⊆ S) :
    A.attrStep p S X ⊆ S := by
  rintro v (hv | ⟨hvS, _⟩)
  · exact hX hv
  · exact hvS

/-- Monotonicity of `TurnArena.attrStep` in the set argument `X`. -/
lemma attrStep_mono (A : TurnArena V) (p : ParityPlayer) (S : Set V) {X Y : Set V}
    (hXY : X ⊆ Y) : A.attrStep p S X ⊆ A.attrStep p S Y := by
  rintro v (hv | ⟨hvS, ⟨hown, w, hw1, hw2⟩ | ⟨hown, hsub⟩⟩)
  · exact Or.inl (hXY hv)
  · exact Or.inr ⟨hvS, Or.inl ⟨hown, w, hw1, hXY hw2⟩⟩
  · exact Or.inr ⟨hvS, Or.inr ⟨hown, hsub.trans hXY⟩⟩

/-- Iterated `k`-step `p`-attractor layer of a target `T` inside `S`. -/
def attrLayer (A : TurnArena V) (p : ParityPlayer) (S T : Set V) : ℕ → Set V
  | 0 => T ∩ S
  | k + 1 => A.attrStep p S (A.attrLayer p S T k)

/-- Definitional unfolding of `TurnArena.attrLayer`. -/
lemma attrLayer_def (A : TurnArena V) (p : ParityPlayer) (S T : Set V) (k : ℕ) :
    A.attrLayer p S T k =
      match k with
      | 0 => T ∩ S
      | m + 1 => A.attrStep p S (A.attrLayer p S T m) := by
  cases k <;> rfl

/-- The `0`-th `p`-attractor layer of `T` in `S` is `T ∩ S`. -/
@[simp, grind =]
lemma attrLayer_zero (A : TurnArena V) (p : ParityPlayer) (S T : Set V) :
    A.attrLayer p S T 0 = T ∩ S := rfl

/-- Step recurrence for `TurnArena.attrLayer`. -/
@[simp, grind =]
lemma attrLayer_succ (A : TurnArena V) (p : ParityPlayer) (S T : Set V) (k : ℕ) :
    A.attrLayer p S T (k + 1) = A.attrStep p S (A.attrLayer p S T k) := rfl

/-- Every `p`-attractor layer `A.attrLayer p S T k` is contained in `S`. -/
lemma attrLayer_subset (A : TurnArena V) (p : ParityPlayer) (S T : Set V) (k : ℕ) :
    A.attrLayer p S T k ⊆ S := by
  induction k with
  | zero => exact Set.inter_subset_right
  | succ _ ih => exact A.attrStep_subset ih

/-- The iterated attractor layers `A.attrLayer p S T k` are monotone in `k`. -/
lemma attrLayer_mono (A : TurnArena V) (p : ParityPlayer) (S T : Set V) :
    Monotone (A.attrLayer p S T) :=
  monotone_nat_of_le_succ fun k ↦ A.subset_attrStep p S (A.attrLayer p S T k)

/-- The full `p`-attractor `⋃ k : ℕ, A.attrLayer p S T k` inside `S`. -/
def attractor (A : TurnArena V) (p : ParityPlayer) (S T : Set V) : Set V :=
  ⋃ k : ℕ, A.attrLayer p S T k

/-- Definitional unfolding of `TurnArena.attractor`. -/
lemma attractor_def (A : TurnArena V) (p : ParityPlayer) (S T : Set V) :
    A.attractor p S T = ⋃ k : ℕ, A.attrLayer p S T k := rfl

/-- Membership characterization for `TurnArena.attractor`. -/
@[simp, grind =]
lemma mem_attractor_iff (A : TurnArena V) (p : ParityPlayer) (S T : Set V) (v : V) :
    v ∈ A.attractor p S T ↔ ∃ k : ℕ, v ∈ A.attrLayer p S T k := Set.mem_iUnion

/-- For any arena `A`, player `p`, and subsets `S, T ⊆ V`, the target intersection `T ∩ S` is
contained in `A.attractor p S T`. -/
lemma inter_subset_attractor (A : TurnArena V) (p : ParityPlayer) (S T : Set V) :
    T ∩ S ⊆ A.attractor p S T :=
  fun _ hv ↦ Set.mem_iUnion.mpr ⟨0, hv⟩

/-- Any target subset `T ⊆ S` is contained in its `p`-attractor `A.attractor p S T` inside `S`. -/
lemma subset_attractor_of_subset {A : TurnArena V} (p : ParityPlayer) {S T : Set V}
    (hTS : T ⊆ S) : T ⊆ A.attractor p S T :=
  fun _ hv ↦ A.inter_subset_attractor p S T ⟨hv, hTS hv⟩

/-- For any arena `A`, player `p`, and subsets `S, T ⊆ V`, `A.attractor p S T` is contained in
`S`. -/
lemma attractor_subset (A : TurnArena V) (p : ParityPlayer) (S T : Set V) :
    A.attractor p S T ⊆ S :=
  Set.iUnion_subset (A.attrLayer_subset p S T)

/-- In any finite-branching subarena `S`, the complement `S \ A.attractor p S T` is a `p`-trap in
`S`. -/
theorem compl_attractor_isTrapIn {A : TurnArena V} {p : ParityPlayer} {S T : Set V}
    (hfin : ∀ v ∈ S, (A.succs v ∩ S).Finite) :
    A.IsTrapIn p S (S \ A.attractor p S T) := by
  refine ⟨Set.sdiff_subset, fun v ⟨hvS, hvA⟩ hown w ⟨hw1, hwS⟩ ↦ ⟨hwS, fun hwA ↦ ?_⟩,
    fun v ⟨hvS, hvA⟩ hown ↦ ?_⟩
  · obtain ⟨k, hwk⟩ := Set.mem_iUnion.mp hwA
    exact hvA (Set.mem_iUnion.mpr ⟨k + 1, Or.inr ⟨hvS, Or.inl ⟨hown, w, hw1, hwk⟩⟩⟩)
  · classical
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : A.succs v ∩ S ⊆ A.attractor p S T := fun w ⟨hw1, hwS⟩ ↦ by
      by_contra hwA
      have hmem : w ∈ A.succs v ∩ (S \ A.attractor p S T) := ⟨hw1, hwS, hwA⟩
      rw [hne] at hmem; exact hmem
    have hfin_v := hfin v hvS
    choose idx hidx using fun w (hw : w ∈ A.succs v ∩ S) ↦ Set.mem_iUnion.mp (hsub hw)
    let K := hfin_v.toFinset.sup fun w ↦ if hw : w ∈ A.succs v ∩ S then idx w hw else 0
    have hsubK : A.succs v ∩ S ⊆ A.attrLayer p S T K := fun w hw ↦ by
      have hle : idx w hw ≤ K := by
        simpa [K, hw] using Finset.le_sup
          (f := fun x ↦ if hx : x ∈ A.succs v ∩ S then idx x hx else 0)
          (hfin_v.mem_toFinset.mpr hw)
      exact A.attrLayer_mono p S T hle (hidx w hw)
    exact hvA (Set.mem_iUnion.mpr ⟨K + 1, Or.inr ⟨hvS, Or.inr ⟨hown, hsubK⟩⟩⟩)

end TurnArena

end SubarenaAttractorLayers

section AttractorRankStrategy

namespace TurnArena

variable {V : Type*}

/-- Minimum attractor rank of `v ∈ A.attractor p S T` (defaulting to `0` outside
`A.attractor p S T`). -/
noncomputable def attrRank (A : TurnArena V) (p : ParityPlayer) (S T : Set V) (v : V) : ℕ :=
  sInf {k : ℕ | v ∈ A.attrLayer p S T k}

/-- Definitional unfolding of `TurnArena.attrRank`. -/
lemma attrRank_def (A : TurnArena V) (p : ParityPlayer) (S T : Set V) (v : V) :
    A.attrRank p S T v = sInf {k : ℕ | v ∈ A.attrLayer p S T k} := rfl

/-- Outside `A.attractor p S T`, the default attractor rank `A.attrRank p S T v` is `0`. -/
@[simp, grind =]
lemma attrRank_of_not_mem {A : TurnArena V} {p : ParityPlayer} {S T : Set V} {v : V}
    (hv : v ∉ A.attractor p S T) : A.attrRank p S T v = 0 := by
  have hemp : {k : ℕ | v ∈ A.attrLayer p S T k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hvk ↦ hv (Set.mem_iUnion.mpr ⟨k, hvk⟩)
  simp [attrRank_def, hemp]

/-- Every vertex `v ∈ A.attractor p S T` belongs to the layer at its minimum rank
`A.attrRank p S T v`. -/
lemma mem_attrLayer_attrRank {A : TurnArena V} {p : ParityPlayer} {S T : Set V} {v : V}
    (hv : v ∈ A.attractor p S T) : v ∈ A.attrLayer p S T (A.attrRank p S T v) := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
  exact Nat.sInf_mem (s := {m : ℕ | v ∈ A.attrLayer p S T m}) ⟨k, hk⟩

/-- For `v ∈ A.attractor p S T`, `A.attrRank p S T v = 0` holds iff `v ∈ T ∩ S`. -/
@[simp, grind =]
lemma attrRank_eq_zero_iff {A : TurnArena V} {p : ParityPlayer} {S T : Set V} {v : V}
    (hv : v ∈ A.attractor p S T) : A.attrRank p S T v = 0 ↔ v ∈ T ∩ S :=
  ⟨fun h0 ↦ by simpa [h0] using A.mem_attrLayer_attrRank hv,
    fun hv0 ↦ Nat.eq_zero_of_le_zero (Nat.sInf_le hv0)⟩

private lemma exists_attrRank_eq_succ {A : TurnArena V} {p : ParityPlayer} {S T : Set V} {v : V}
    (hv : v ∈ A.attractor p S T) (hnot : v ∉ T ∩ S) :
    ∃ k : ℕ, A.attrRank p S T v = k + 1 ∧
      v ∈ A.attrLayer p S T (k + 1) ∧ v ∉ A.attrLayer p S T k := by
  have hpos : 0 < A.attrRank p S T v :=
    Nat.pos_of_ne_zero fun h0 ↦ hnot ((A.attrRank_eq_zero_iff hv).mp h0)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hmem : v ∈ A.attrLayer p S T (k + 1) := by
    have hm := A.mem_attrLayer_attrRank hv; rwa [hk] at hm
  refine ⟨k, hk, hmem, fun hvk ↦ ?_⟩
  have hle : A.attrRank p S T v ≤ k := Nat.sInf_le hvk
  omega

/-- Every `p`-owned vertex `v ∈ A.attractor p S T \ (T ∩ S)` has a successor in
`A.attractor p S T` of strictly smaller attractor rank. -/
lemma exists_succ_lt_attrRank_of_owner {A : TurnArena V} {p : ParityPlayer} {S T : Set V} {v : V}
    (hv : v ∈ A.attractor p S T) (hnot : v ∉ T ∩ S) (hown : A.owner v = p) :
    ∃ w ∈ A.succs v ∩ A.attractor p S T, A.attrRank p S T w < A.attrRank p S T v := by
  obtain ⟨k, hk, hmem, hnotk⟩ := A.exists_attrRank_eq_succ hv hnot
  rcases hmem with hvk | ⟨_, ⟨_, w, hw1, hwk⟩ | ⟨hopp, _⟩⟩
  · exact False.elim (hnotk hvk)
  · refine ⟨w, ⟨hw1, Set.mem_iUnion.mpr ⟨k, hwk⟩⟩, ?_⟩
    have hle : A.attrRank p S T w ≤ k := Nat.sInf_le hwk
    omega
  · exact False.elim (ParityPlayer.opp_ne_self p (hown ▸ hopp.symm))

/-- Every `S`-successor of a `p.opp`-owned vertex `v ∈ A.attractor p S T \ (T ∩ S)` lies in
`A.attractor p S T` with strictly smaller attractor rank. -/
lemma succ_lt_attrRank_of_opp {A : TurnArena V} {p : ParityPlayer} {S T : Set V} {v w : V}
    (hv : v ∈ A.attractor p S T) (hnot : v ∉ T ∩ S) (hown : A.owner v = p.opp)
    (hw : w ∈ A.succs v ∩ S) :
    w ∈ A.attractor p S T ∧ A.attrRank p S T w < A.attrRank p S T v := by
  obtain ⟨k, hk, hmem, hnotk⟩ := A.exists_attrRank_eq_succ hv hnot
  rcases hmem with hvk | ⟨_, ⟨hp, _⟩ | ⟨_, hsub⟩⟩
  · exact False.elim (hnotk hvk)
  · exact False.elim (ParityPlayer.opp_ne_self p (hp.symm.trans hown).symm)
  · have hwk : w ∈ A.attrLayer p S T k := hsub hw
    refine ⟨Set.mem_iUnion.mpr ⟨k, hwk⟩, ?_⟩
    have hle : A.attrRank p S T w ≤ k := Nat.sInf_le hwk
    omega

/-- Positional attractor strategy for player `p` on `A.attractor p S T \ (T ∩ S)`: selects a
successor inside `A.attractor p S T` of strictly smaller `attrRank`, falling back to `base`
otherwise. -/
noncomputable def attrPositionalStrategy (A : TurnArena V) (p : ParityPlayer) (S T : Set V)
    (base : PositionalStrategy V) : PositionalStrategy V :=
  fun v ↦ by
    classical
    exact if h : v ∈ A.attractor p S T ∧ v ∉ T ∩ S ∧ A.owner v = p then
      (A.exists_succ_lt_attrRank_of_owner h.1 h.2.1 h.2.2).choose
    else base v

/-- Definitional unfolding of `TurnArena.attrPositionalStrategy`. -/
lemma attrPositionalStrategy_def (A : TurnArena V) (p : ParityPlayer) (S T : Set V)
    (base : PositionalStrategy V) :
    A.attrPositionalStrategy p S T base =
      fun v ↦ by
        classical
        exact if h : v ∈ A.attractor p S T ∧ v ∉ T ∩ S ∧ A.owner v = p then
          (A.exists_succ_lt_attrRank_of_owner h.1 h.2.1 h.2.2).choose
        else base v := rfl

/-- Outside `A.attractor p S T`, `A.attrPositionalStrategy p S T base` agrees with `base`. -/
@[simp, grind =]
lemma attrPositionalStrategy_of_not_mem {A : TurnArena V} {p : ParityPlayer} {S T : Set V}
    {base : PositionalStrategy V} {v : V} (hv : v ∉ A.attractor p S T) :
    A.attrPositionalStrategy p S T base v = base v := by
  classical simp [attrPositionalStrategy, hv]

/-- On the target intersection `T ∩ S`, `A.attrPositionalStrategy p S T base` agrees with `base`. -/
@[simp, grind =]
lemma attrPositionalStrategy_of_mem_target {A : TurnArena V} {p : ParityPlayer} {S T : Set V}
    {base : PositionalStrategy V} {v : V} (hv : v ∈ T ∩ S) :
    A.attrPositionalStrategy p S T base v = base v := by
  classical simp [attrPositionalStrategy, hv]

/-- At vertices not owned by `p`, `A.attrPositionalStrategy p S T base` agrees with `base`. -/
@[simp, grind =]
lemma attrPositionalStrategy_of_owner_ne {A : TurnArena V} {p : ParityPlayer} {S T : Set V}
    {base : PositionalStrategy V} {v : V} (hown : A.owner v ≠ p) :
    A.attrPositionalStrategy p S T base v = base v := by
  classical simp [attrPositionalStrategy, hown]

/-- At any `p`-owned vertex `v ∈ A.attractor p S T \ (T ∩ S)`, `attrPositionalStrategy` moves to
a successor in `A.attractor p S T` of strictly smaller attractor rank. -/
lemma attrPositionalStrategy_step {A : TurnArena V} {p : ParityPlayer} {S T : Set V}
    {base : PositionalStrategy V} {v : V}
    (hv : v ∈ A.attractor p S T) (hnot : v ∉ T ∩ S) (hown : A.owner v = p) :
    A.attrPositionalStrategy p S T base v ∈ A.succs v ∩ A.attractor p S T ∧
      A.attrRank p S T (A.attrPositionalStrategy p S T base v) < A.attrRank p S T v := by
  classical
  have hcond : v ∈ A.attractor p S T ∧ v ∉ T ∩ S ∧ A.owner v = p := ⟨hv, hnot, hown⟩
  have hspec := (A.exists_succ_lt_attrRank_of_owner hv hnot hown).choose_spec
  have heq : A.attrPositionalStrategy p S T base v =
      (A.exists_succ_lt_attrRank_of_owner hv hnot hown).choose := by
    simp [attrPositionalStrategy, hcond]
  rwa [heq]

/-- Any sequence inside `S` starting in `A.attractor p S T` that follows `attrPositionalStrategy`
at `p`-vertices in `A.attractor p S T \ (T ∩ S)` reaches `T ∩ S` in at most `attrRank (play 0)`
steps while remaining inside `A.attractor p S T`. -/
theorem attrPositionalStrategy_reaches {A : TurnArena V} {p : ParityPlayer} {S T : Set V}
    {base : PositionalStrategy V} {play : ℕ → V}
    (hplayS : ∀ n : ℕ, play (n + 1) ∈ A.succs (play n) ∩ S)
    (h0 : play 0 ∈ A.attractor p S T)
    (hfol : ∀ n : ℕ, play n ∈ A.attractor p S T → play n ∉ T ∩ S → A.owner (play n) = p →
      play (n + 1) = A.attrPositionalStrategy p S T base (play n)) :
    ∃ k ≤ A.attrRank p S T (play 0),
      play k ∈ T ∩ S ∧ ∀ j ≤ k, play j ∈ A.attractor p S T := by
  suffices ∀ (r : ℕ) (play : ℕ → V),
      (∀ n : ℕ, play (n + 1) ∈ A.succs (play n) ∩ S) →
      play 0 ∈ A.attractor p S T →
      A.attrRank p S T (play 0) ≤ r →
      (∀ n : ℕ, play n ∈ A.attractor p S T → play n ∉ T ∩ S → A.owner (play n) = p →
        play (n + 1) = A.attrPositionalStrategy p S T base (play n)) →
      ∃ k ≤ A.attrRank p S T (play 0),
        play k ∈ T ∩ S ∧ ∀ j ≤ k, play j ∈ A.attractor p S T by
    exact this (A.attrRank p S T (play 0)) play hplayS h0 le_rfl hfol
  intro r
  induction r with
  | zero =>
    intro play _ h0 hr0 _
    have h0' : A.attrRank p S T (play 0) = 0 := Nat.eq_zero_of_le_zero hr0
    refine ⟨0, Nat.zero_le _, (A.attrRank_eq_zero_iff h0).mp h0', fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact h0
  | succ m ih =>
    intro play hplayS h0 hr hfol
    by_cases hmem0 : play 0 ∈ T ∩ S
    · refine ⟨0, Nat.zero_le _, hmem0, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      exact h0
    · have hstep : play 1 ∈ A.attractor p S T ∧
          A.attrRank p S T (play 1) < A.attrRank p S T (play 0) := by
        by_cases hown : A.owner (play 0) = p
        · have heq := hfol 0 h0 hmem0 hown
          have hs := A.attrPositionalStrategy_step (base := base) h0 hmem0 hown
          exact ⟨heq ▸ hs.1.2, heq ▸ hs.2⟩
        · have hopp : A.owner (play 0) = p.opp := by
            rcases hp : A.owner (play 0) <;> rcases p <;> simp_all
          exact A.succ_lt_attrRank_of_opp h0 hmem0 hopp (hplayS 0)
      have hr1 : A.attrRank p S T ((fun n ↦ play (n + 1)) 0) ≤ m := by
        dsimp only; rw [Nat.zero_add]; omega
      obtain ⟨k, hk_le, hk_mem, hk_all⟩ := ih (fun n ↦ play (n + 1))
        (fun n ↦ hplayS (n + 1)) hstep.1 hr1
        (fun n hn hnot hown ↦ hfol (n + 1) hn hnot hown)
      rw [Nat.zero_add] at hk_le
      refine ⟨k + 1, by omega, hk_mem, fun j hj ↦ ?_⟩
      cases j with
      | zero => exact h0
      | succ i => exact hk_all i (Nat.le_of_succ_le_succ hj)

end TurnArena

end AttractorRankStrategy

section SubarenaWinningStrategies

namespace ParityGame

variable {V : Type*}

/-- A positional strategy `f : V → V` is winning for player `p` inside a subarena `S` on a winning
region `W ⊆ S` if `W` is closed under `f` at `p`-vertices and under all `S`-successors at
`p.opp`-vertices, and every infinite play inside `S` starting in `W` and conforming to `f` on `W`
is won by `p`. -/
def IsWinningPositionalStrategyIn (G : ParityGame V) (p : ParityPlayer) (S W : Set V)
    (f : TurnArena.PositionalStrategy V) : Prop :=
  W ⊆ S ∧
    (∀ v ∈ W, G.owner v = p → f v ∈ G.succs v ∩ W) ∧
    (∀ v ∈ W, G.owner v = p.opp → G.succs v ∩ S ⊆ W) ∧
    (∀ play : ℕ → V, play 0 ∈ W → (∀ n : ℕ, play (n + 1) ∈ G.succs (play n) ∩ S) →
      (∀ n : ℕ, play n ∈ W → G.owner (play n) = p → play (n + 1) = f (play n)) →
      G.PlayerWinsPlay p play)

/-- Characterization of `ParityGame.IsWinningPositionalStrategyIn`. -/
@[simp, grind =]
lemma isWinningPositionalStrategyIn_iff (G : ParityGame V) (p : ParityPlayer) (S W : Set V)
    (f : TurnArena.PositionalStrategy V) :
    G.IsWinningPositionalStrategyIn p S W f ↔
      W ⊆ S ∧
        (∀ v ∈ W, G.owner v = p → f v ∈ G.succs v ∩ W) ∧
        (∀ v ∈ W, G.owner v = p.opp → G.succs v ∩ S ⊆ W) ∧
        (∀ play : ℕ → V, play 0 ∈ W → (∀ n : ℕ, play (n + 1) ∈ G.succs (play n) ∩ S) →
          (∀ n : ℕ, play n ∈ W → G.owner (play n) = p → play (n + 1) = f (play n)) →
          G.PlayerWinsPlay p play) := Iff.rfl

/-- Every positional strategy `f` is vacuously winning on the empty region `∅` inside `S`. -/
lemma isWinningPositionalStrategyIn_empty (G : ParityGame V) (p : ParityPlayer) (S : Set V)
    (f : TurnArena.PositionalStrategy V) :
    G.IsWinningPositionalStrategyIn p S ∅ f :=
  ⟨Set.empty_subset _, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

private lemma play_mem_of_closed {A : TurnArena V} {p : ParityPlayer} {S W : Set V}
    {f : TurnArena.PositionalStrategy V}
    (hOwn : ∀ v ∈ W, A.owner v = p → f v ∈ A.succs v ∩ W)
    (hOpp : ∀ v ∈ W, A.owner v = p.opp → A.succs v ∩ S ⊆ W)
    {play : ℕ → V} (h0 : play 0 ∈ W)
    (hplayS : ∀ n : ℕ, play (n + 1) ∈ A.succs (play n) ∩ S)
    (hfol : ∀ n : ℕ, play n ∈ W → A.owner (play n) = p → play (n + 1) = f (play n)) :
    ∀ n : ℕ, play n ∈ W := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih =>
    by_cases hown : A.owner (play k) = p
    · rw [hfol k ih hown]; exact (hOwn (play k) ih hown).2
    · have hopp : A.owner (play k) = p.opp := by
        rcases hp : A.owner (play k) <;> rcases p <;> simp_all
      exact hOpp (play k) ih hopp (hplayS k)

/-- Any play in `S` starting in `W` and conforming to a strategy `f` satisfying
`IsWinningPositionalStrategyIn G p S W f` remains in `W` at all steps. -/
lemma IsWinningPositionalStrategyIn.play_mem {G : ParityGame V} {p : ParityPlayer}
    {S W : Set V} {f : TurnArena.PositionalStrategy V}
    (hf : G.IsWinningPositionalStrategyIn p S W f) {play : ℕ → V}
    (h0 : play 0 ∈ W) (hplayS : ∀ n : ℕ, play (n + 1) ∈ G.succs (play n) ∩ S)
    (hfol : ∀ n : ℕ, play n ∈ W → G.owner (play n) = p → play (n + 1) = f (play n)) :
    ∀ n : ℕ, play n ∈ W :=
  play_mem_of_closed hf.2.1 hf.2.2.1 h0 hplayS hfol

/-- Lifting a winning positional strategy on `W ⊆ U` from a `p.opp`-trap `U` in `S` to the ambient
subarena `S`. -/
lemma IsWinningPositionalStrategyIn.of_isTrapIn_opp {G : ParityGame V} {p : ParityPlayer}
    {S U W : Set V} {f : TurnArena.PositionalStrategy V}
    (hTrap : G.IsTrapIn p.opp S U) (hf : G.IsWinningPositionalStrategyIn p U W f) :
    G.IsWinningPositionalStrategyIn p S W f := by
  have hOpp : ∀ v ∈ W, G.owner v = p.opp → G.succs v ∩ S ⊆ W :=
    fun v hv hown _ hw ↦ hf.2.2.1 v hv hown ⟨hw.1, hTrap.2.1 v (hf.1 hv) hown hw⟩
  refine ⟨hf.1.trans hTrap.1, hf.2.1, hOpp, fun play h0 hplayS hfol ↦ ?_⟩
  have hmemW := play_mem_of_closed hf.2.1 hOpp h0 hplayS hfol
  exact hf.2.2.2 play h0 (fun n ↦ ⟨(hplayS n).1, hf.1 (hmemW (n + 1))⟩) hfol

private def cycleThreeEvenGame : ParityGame (ZMod 3) where
  toTurnArena := TurnArena.ofDigraph (fun v ↦ if v = 0 then .eve else .adam)
    ⟨fun u v ↦ v = u + 1⟩
  priority v := if v = 0 then 0 else 2

/-- Non-vacuity witness for `ParityGame.IsWinningPositionalStrategyIn` on a nontrivial vertex type.
-/
lemma exists_isWinningPositionalStrategyIn :
    ∃ (V : Type) (_ : Nontrivial V) (G : ParityGame V) (S W : Set V)
      (f : TurnArena.PositionalStrategy V) (_ : W.Nonempty),
      G.IsWinningPositionalStrategyIn .eve S W f := by
  have htrap : ∀ v ∈ (Set.univ : Set (ZMod 3)),
      cycleThreeEvenGame.owner v = ParityPlayer.eve.opp →
        cycleThreeEvenGame.succs v ∩ Set.univ ⊆ Set.univ :=
    fun _ _ _ _ _ ↦ trivial
  refine ⟨ZMod 3, inferInstance, cycleThreeEvenGame, Set.univ, Set.univ, fun v ↦ v + 1,
    ⟨0, trivial⟩, Set.Subset.rfl, fun _ _ _ ↦ ⟨rfl, trivial⟩, htrap,
    fun play _ _ _ ↦ ?_⟩
  rw [playerWinsPlay_eve_iff, cycleThreeEvenGame.eveWinsPlay_of_finite_range_iff
    (Set.finite_range _)]
  have hmem := cycleThreeEvenGame.minInfPriority_mem_infOftenPriorities (Set.finite_range _) play
  obtain ⟨v, heq⟩ := cycleThreeEvenGame.infOftenPriorities_subset_range play hmem
  rw [← heq]
  by_cases hv : v = 0 <;> simp [cycleThreeEvenGame, hv]

/-- Non-tautology witness for `ParityGame.IsWinningPositionalStrategyIn` on a nontrivial vertex
type. -/
lemma exists_not_isWinningPositionalStrategyIn :
    ∃ (V : Type) (_ : Nontrivial V) (G : ParityGame V) (S W : Set V)
      (f : TurnArena.PositionalStrategy V),
      ¬ G.IsWinningPositionalStrategyIn .eve S W f := by
  refine ⟨ZMod 3, inferInstance, cycleThreeEvenGame, Set.univ, {0}, fun v ↦ v + 1, fun h ↦ ?_⟩
  have hm : (1 : ZMod 3) ∈ ({0} : Set (ZMod 3)) :=
    (h.2.1 0 rfl (by simp [cycleThreeEvenGame])).2
  exact absurd (Set.mem_singleton_iff.mp hm) (by decide)

/-- Extending a positional strategy winning on `W ⊆ S` across its `p`-attractor `G.attractor p S W`
yields a positional strategy winning on `G.attractor p S W` inside `S`. -/
theorem IsWinningPositionalStrategyIn.attractor {G : ParityGame V} {p : ParityPlayer}
    {S W : Set V} {f : TurnArena.PositionalStrategy V}
    (hf : G.IsWinningPositionalStrategyIn p S W f) :
    G.IsWinningPositionalStrategyIn p S (G.attractor p S W)
      (G.attrPositionalStrategy p S W f) := by
  refine ⟨G.attractor_subset p S W, fun v hv hown ↦ ?_, fun v hv hown _ hw ↦ ?_,
    fun play h0 hplayS hfol ↦ ?_⟩
  · by_cases hvW : v ∈ W ∩ S
    · rw [G.attrPositionalStrategy_of_mem_target hvW]
      have hstep := hf.2.1 v hvW.1 hown
      exact ⟨hstep.1, G.subset_attractor_of_subset p hf.1 hstep.2⟩
    · exact (G.attrPositionalStrategy_step (base := f) hv hvW hown).1
  · by_cases hvW : v ∈ W ∩ S
    · exact G.subset_attractor_of_subset p hf.1 (hf.2.2.1 v hvW.1 hown hw)
    · exact (G.succ_lt_attrRank_of_opp hv hvW hown hw).1
  · obtain ⟨k, _, hkW, _⟩ := G.attrPositionalStrategy_reaches hplayS h0
      (fun n hn _ hown ↦ hfol n hn hown)
    let tail : ℕ → V := fun n ↦ play (k + n)
    have htail0 : tail 0 ∈ W := by simpa [tail] using hkW.1
    have htailS : ∀ n : ℕ, tail (n + 1) ∈ G.succs (tail n) ∩ S :=
      fun n ↦ by simpa [tail, Nat.add_assoc] using hplayS (k + n)
    have htailFol : ∀ n : ℕ, tail n ∈ W → G.owner (tail n) = p → tail (n + 1) = f (tail n) := by
      intro n hn hown
      have hnA : tail n ∈ G.attractor p S W := G.subset_attractor_of_subset p hf.1 hn
      have heq1 : tail (n + 1) = G.attrPositionalStrategy p S W f (tail n) := by
        simpa [tail, Nat.add_assoc] using hfol (k + n) hnA hown
      exact heq1.trans (G.attrPositionalStrategy_of_mem_target ⟨hn, hf.1 hn⟩)
    exact (G.playerWinsPlay_shift_iff p play k).mp (hf.2.2.2 tail htail0 htailS htailFol)

/-- Trap-escape gluing lemma for Zielonka's second recursive branch: if player `q` wins on `B ⊆ U`
inside `U` via `f_B` and also wins on `W₂ ⊆ U \ B` inside `U \ B` via `f₂`, then gluing `f_B` on
`B` with `f₂` outside `B` wins on `W₂ ∪ B` inside `U`. -/
theorem IsWinningPositionalStrategyIn.sdiff_union {G : ParityGame V} {q : ParityPlayer}
    {U B W₂ : Set V} {f_B f₂ : TurnArena.PositionalStrategy V}
    (hB : G.IsWinningPositionalStrategyIn q U B f_B)
    (hW₂ : G.IsWinningPositionalStrategyIn q (U \ B) W₂ f₂) :
    G.IsWinningPositionalStrategyIn q U (W₂ ∪ B)
      (fun v ↦ by classical exact if v ∈ B then f_B v else f₂ v) := by
  classical
  refine ⟨Set.union_subset (hW₂.1.trans Set.sdiff_subset) hB.1,
    fun v hv hown ↦ ?_, fun v hv hown w hw ↦ ?_, fun play h0 hplayU hfol ↦ ?_⟩
  · by_cases hvB : v ∈ B
    · have hs := hB.2.1 v hvB hown
      simpa [hvB] using ⟨hs.1, Or.inr hs.2⟩
    · have hs := hW₂.2.1 v (hv.resolve_right hvB) hown
      simpa [hvB] using ⟨hs.1, Or.inl hs.2⟩
  · rcases hv with hvW₂ | hvB
    · by_cases hwB : w ∈ B
      · exact Or.inr hwB
      · exact Or.inl (hW₂.2.2.1 v hvW₂ hown ⟨hw.1, hw.2, hwB⟩)
    · exact Or.inr (hB.2.2.1 v hvB hown hw)
  · by_cases hexB : ∃ k : ℕ, play k ∈ B
    · obtain ⟨k, hkB⟩ := hexB
      let tail : ℕ → V := fun n ↦ play (k + n)
      have htailU : ∀ n : ℕ, tail (n + 1) ∈ G.succs (tail n) ∩ U :=
        fun n ↦ by simpa [tail, Nat.add_assoc] using hplayU (k + n)
      have htailFol : ∀ n : ℕ, tail n ∈ B → G.owner (tail n) = q →
          tail (n + 1) = f_B (tail n) := by
        intro n hnB hown
        have heq : tail (n + 1) = (if tail n ∈ B then f_B (tail n) else f₂ (tail n)) := by
          simpa [tail, Nat.add_assoc] using hfol (k + n) (Or.inr hnB) hown
        simpa [hnB] using heq
      exact (G.playerWinsPlay_shift_iff q play k).mp (hB.2.2.2 tail hkB htailU htailFol)
    · push Not at hexB
      have h0W₂ : play 0 ∈ W₂ := h0.resolve_right (hexB 0)
      have hplayU' : ∀ n : ℕ, play (n + 1) ∈ G.succs (play n) ∩ (U \ B) :=
        fun n ↦ ⟨(hplayU n).1, (hplayU n).2, hexB (n + 1)⟩
      have hfol₂ : ∀ n : ℕ, play n ∈ W₂ → G.owner (play n) = q →
          play (n + 1) = f₂ (play n) := fun n hnW₂ hown ↦ by
        simpa [hexB n] using hfol n (Or.inl hnW₂) hown
      exact hW₂.2.2.2 play h0W₂ hplayU' hfol₂

end ParityGame

end SubarenaWinningStrategies
