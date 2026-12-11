/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Modifications copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Ali Uyar (aliuyar1234), lefttosolve2/open-math-agents, PR 88555,
with contributions by yuka30240 (compactness), dk8827 (waves and concatenation)
and AttaQ (source trimming). See README.md for the pinned sources and license notices.
Changes include generalization to arbitrary universes, modularization and the Lean 4.36 port.
Authors: Chunqing Liu, Chuyu Liu (adaptation)
-/
module

public import PaperLib.Combinatorics.InfiniteMatching.Menger.LadderBoundaries
import Mathlib.Tactic.Choose

/-!
# Repairing a linkage at a regular cardinal

Arrange the repair tasks along a ladder and bound the paths affected at each stage.
Regularity keeps the exceptional sets small until the construction reaches the
target cardinal.

## Main definitions

* `pathsMeeting`

## Main results

* `exists_ladder_with_closed_range`
* `regular_batch_repair`

## References

* R. Aharoni and E. Berger, *Menger's theorem for infinite graphs*,
  Invent. Math. 176 (2009), no. 1, 1–62. DOI 10.1007/s00222-008-0157-3.
  For the undirected conclusion see `PaperLib.SimpleGraph.infiniteMenger`.
-/

universe z

public section

noncomputable section
open Function (Injective Surjective)
open Subtype (val val_injective)
open SimpleGraph

namespace PaperLib.Menger
variable {V : Type z} {G : SimpleGraph V} {A B : Set V}

namespace Web

namespace CardinalInduction

section
open Set Cardinal Order

/-- A vertex set of cardinality at most the cofinality of the index order. -/
private abbrev BoundedSet (I V : Type z) [LinearOrder I] :=
  { Z : Set V // #Z ≤ cof I }

/-- A chosen injection of a bounded vertex set into the index order. -/
private def indexEmbedding {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
    (Z : BoundedSet I V) : Z.val ↪ I :=
  ((Cardinal.le_def ..).mp (Z.property.trans_eq Order.cof_eq_cardinalMk)).some

/-- Vertices of earlier sets whose assigned indices are below the current stage. -/
private def diagonalUnion {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
    (i : I) (h : Iio i → BoundedSet I V) : Set V :=
  {v | ∃ j : Iio i, ∃ hv : v ∈ (h j).val, indexEmbedding (h j) ⟨v, hv⟩ < i}

private lemma diagonalUnion_properties {I : Type z} [LinearOrder I] [WellFoundedLT I]
    [IsRegularCardinalOrder I] (r : Cardinal.aleph0 < cof I) (Z : I → Set V)
    (g : ∀ i, #(Z i) ≤ cof I) :
    let D i := diagonalUnion i (fun j => ⟨_, g j.val⟩)
    Monotone D ∧
      (∀ i, #(D i) < cof I ∧ D i ⊆ ⋃ j < i, Z j) ∧
        (∀ U ⊆ ⋃ j, Z j, #U < cof I → ∃ i, U ⊆ D i) ∧
          ∀ i, (∀ j < i, ∃ k, j < k ∧ k < i) → D i = ⋃ j < i, D j := by
  let d (i : I) := indexEmbedding (I := I) ⟨Z i, g i⟩
  let D (i : I) := diagonalUnion i (fun j => ⟨_, g j.val⟩)
  have p : Monotone D := fun _ _ le _ ⟨j, s, h⟩ =>
    ⟨⟨j.val, j.property.trans_le le⟩, s, h.trans_le le⟩
  refine ⟨p, fun i => ⟨?_, fun v ⟨j, s, _⟩ => mem_iUnion₂.mpr ⟨j.val, j.property, s⟩⟩, ?_, ?_⟩
  -- Encode a vertex by its stage and its position there, both strictly below i.
  · have m (v : D i) : ∃ j < i, ∃ h : v.val ∈ Z j, d j ⟨v.val, h⟩ < i := by
      have ⟨j, s, lt⟩ := v.property
      exact ⟨j.val, j.property, s, lt⟩
    choose j lt mem f using m
    let q (v : D i) : Iio i × Iio i := (⟨j v, lt v⟩, ⟨_, f v⟩)
    have inj : Function.Injective q := by
      intro x y h
      have e : j x = j y := congrArg (fun a : Iio i × Iio i => a.fst.val) h
      have n := congrArg (fun a : Iio i × Iio i => a.snd.val) h
      -- The second coordinate of the code records the value of the index embedding.
      change d (j x) ⟨x.val, mem x⟩ = d (j y) ⟨y.val, mem y⟩ at n
      have A : x.val ∈ Z (j y) := e ▸ mem x
      exact
        Subtype.ext
          (congrArg (fun z : Z (j y) => z.val)
            ((d _).injective
              (by
                have l {b c : I} (e : b = c) {v} (h : v ∈ Z b) :
                  d b ⟨v, h⟩ = d c ⟨v, e ▸ h⟩ := by
                  subst c
                  rfl
                exact (l e (mem x)).symm.trans n)))
    have lt := (mk_Iio_lt i (ord_cardinalMk (α := I))).trans_eq Order.cof_eq_cardinalMk.symm
    exact
      (Cardinal.mk_le_of_injective inj).trans_lt
        (by simpa only [mk_prod, Cardinal.lift_id] using mul_lt_of_lt r.le lt lt)
  -- A small set cannot be cofinal in either coordinate, so one stage contains it.
  · intro U sub small
    choose j hit using fun u : U => Set.mem_iUnion.mp (sub u.property)
    let o (u : U) := max (j u) (d (j u) ⟨u.val, hit u⟩)
    have w : ¬IsCofinal (Set.range o) := fun h =>
      (Order.cof_le h).not_gt (Cardinal.mk_range_le.trans_lt small)
    have ⟨i, f⟩ := not_isCofinal_iff.mp w
    exact
      ⟨i, fun v s =>
        ⟨⟨_, (le_max_left ..).trans_lt (f _ ⟨_, rfl⟩)⟩, hit ⟨v, s⟩,
          (le_max_right ..).trans_lt (f _ ⟨⟨v, s⟩, rfl⟩)⟩⟩
  -- At a limit, both coordinates already lie below an earlier stage.
  · intro i limit
    refine Subset.antisymm ?_ (iUnion₂_subset fun j h => p h.le)
    rintro v ⟨j, s, sm⟩
    have ⟨k, t, hi⟩ := limit _ (max_lt j.property sm)
    exact
      mem_iUnion₂.mpr
        ⟨k, hi, ⟨j.val, (le_max_left ..).trans_lt t⟩, s, (le_max_right ..).trans_lt t⟩

open scoped Classical in
private lemma exists_ladder_of_recursion {I Q : Type z} [LinearOrder I] [WellFoundedLT I]
    (G : SimpleGraph V) (A B : Set V) (d : Q → V)
    (next : ∀ i : I, (Iio i → TerminalWalks G × Q) → TerminalWalks G → Q) :
    ∃ (q : I → Q) (L : Ladder G A B (d ∘ q)),
      (∀ i, q i = next i (fun j => (L.rung j.val, q j.val)) (L.rung i)) ∧
        (∀ i, IsFree (G.induce (L.remainderAt i)) (L.boundaryAt i) (Set.preimage val B)) ∧
          ∀ i C K,
            C ⊆ roofSet G B (L.ends i) →
              IsWave G C B K → roofSet G B K ⊆ roofSet G B (L.ends i) := by
  -- Store the source set, its path family and the scheduling data in one recursion.
  let M := Σ S : Set V, PathFamily G S × Q
  let c {i : I} (h : Iio i → M) := A ∪ Set.range (fun j => d (h j).snd.snd)
  let e {i : I} (h : Iio i → M) (W : PathFamily G (c h)) :=
    W.IsDominating B ∧ ∀ j, (h j).snd.fst.AgreesOnEnds W ∧ (h j).snd.fst.ExtendsOutsideRoof W B
  let g {i : I} (h : Iio i → M) : PathFamily G (c h) :=
    if E : ∃ W, e h W then E.choose
    else
      ⟨∅, fun j => j.property.elim, fun j => j.property.elim, fun j =>
        j.property.elim, fun j => j.property.elim,
        fun {j} => j.property.elim⟩
  let u (i : I) (f : ∀ j, j < i → M) : M :=
    let h (j : Iio i) := f j.val j.property
    ⟨c h, g h,
      next i (fun j => (toTerminalWalks (h j).snd.fst, (h j).snd.snd)) (toTerminalWalks (g h))⟩
  let D := wellFounded_lt.fix (C := fun _ : I => M) u
  let n (i : I) (j : Iio i) := D j.val
  have b (i) : D i = u i (fun j _ => D j) := wellFounded_lt.fix_eq _ i
  let q (i) := (D i).snd.snd
  have src (i) : (D i).fst = A ∪ (d ∘ q) '' Iio i := by
    calc
      _ = c (n i) := congrArg Sigma.fst (b i)
      _ = _ := by
        ext z
        simp [c, n, q, Function.comp]
  have v : Monotone (fun i => (D i).fst) := fun i j le =>
    by
    -- Unfold the order on sets to compare the two source sets by inclusion.
    change (D i).fst ⊆ (D j).fst
    rw [src, src]
    exact Set.union_subset_union_right _ (image_mono (Iio_subset_Iio le))
  let W (i) := (D i).snd.fst
  -- Extension of chains supplies a dominating family, ruling out the fallback choice.
  have a (i) :
    (W i).IsDominating B ∧
      ∀ j < i, (W j).AgreesOnEnds (W i) ∧ (W j).ExtendsOutsideRoof (W i) B := by
    induction i using (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).induction with
    | h i
      ih =>
      have E : ∃ w, e (n i) w :=
        PathFamily.exists_dominating_extension_of_chain (fun j : Iio i => W j.val)
          (fun _ _ h => v h)
          (fun (j : Iio i) => (v j.property.le).trans (subset_of_eq (congrArg Sigma.fst (b i))))
          (fun j => (ih _ j.property).left)
          (fun j k le =>
            by
            rcases (show j.val ≤ k.val from le).eq_or_lt with eq | lt
            · rw [eq]
              exact ⟨fun _ _ _ => rfl, fun t => Or.inr ⟨t, [], by simp, by simp⟩⟩
            · exact (ih _ k.property).right _ lt)
      have F : e (n i) (g (n i)) := by simpa only [g, dite_eq_left E] using E.choose_spec
      -- Expose the fixed point at stage i to apply its defining equation.
      change
        ((D i).snd.fst.IsDominating B ∧
          ∀ j < i, (W j).AgreesOnEnds (D i).snd.fst ∧ (W j).ExtendsOutsideRoof (D i).snd.fst B)
      rw [b]
      exact ⟨F.left, fun j hj => F.right ⟨j, hj⟩⟩
  have o (i j : I) (le : i ≤ j) :
    (W i).AgreesOnEnds (W j) ∧ (W i).ExtendsOutsideRoof (W j) B := by
    rcases le.eq_or_lt with rfl | lt
    · exact ⟨fun _ _ _ => rfl, fun t => Or.inr ⟨t, [], by simp, by simp⟩⟩
    · exact (a j).right i lt
  have l (i) := (W i).isWaveEnd (a i).left.left
  refine
    ⟨q,
      (⟨_, _, _, fun i => src i ▸ l i, fun i =>
        Subset.antisymm (a i).left.right.right (fun _ h => h.left), fun i j le =>
        (a j).left.right.left _ (v le) _ (l i), fun i t => src i ▸ (W i).src t, fun i =>
          (W i).isPath,
        fun i => (W i).disjoint, fun i j h => (o i j h).left, fun i j h => (o i j h).right⟩),
      ?_, fun i =>
      unhindered_remainder_of_greatest_roof (l i) (a i).left.right.right
        ((a i).left.right.left _ Subset.rfl),
      fun i _ _ sub wave =>
      roof_subset_of_greatest_roof (l i) ((a i).left.right.left _ Subset.rfl) sub wave⟩
  intro i
  -- Read the scheduling rule from the last component of the fixed point.
  change
    (D i).snd.snd =
      next i (fun j => (toTerminalWalks (W j.val), q j.val)) (toTerminalWalks (D i).snd.fst)
  rw [b]
open scoped Ordinal

lemma exists_prod_embedding_gt_fst {I : Type z} [LinearOrder I] [WellFoundedLT I]
    (c : ord #I = typeLT I) (n : Cardinal.aleph0 ≤ #I) :
    ∃ e : I × I ↪ I, ∀ j k, j < e (j, k) := by
  have ⟨b⟩ :=
    Cardinal.eq.mp
      (show #(I × I) = #I by simpa only [mk_prod, Cardinal.lift_id] using mul_eq_self n)
  have d (i : I) (h : Iio i → I) : ∃ t, (b.symm i).fst < t ∧ t ∉ Set.range h := by
    let g := Iic (b.symm i).fst ∪ Set.range h
    have o : #g < #I :=
      (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt n (mk_Iic_lt _ c n)
          (Cardinal.mk_range_le.trans_lt (mk_Iio_lt i c)))
    have ne : g ≠ Set.univ := fun eq => o.ne (by rw [eq, mk_univ])
    grind (splits := 3)
  let f :=
    wellFounded_lt.fix (C := fun _ : I => I) fun i h => (d i (fun j => h j.val j.property)).choose
  have l (i) : (b.symm i).fst < f i ∧ f i ∉ Set.range (fun j : Iio i => f j.val) := by
    have eq : f i = (d i (fun j => f j.val)).choose := wellFounded_lt.fix_eq _ _
    exact eq.symm ▸ (d i (fun j => f j.val)).choose_spec
  have m {i j : I} (lt : i < j) : f i ≠ f j := fun eq => (l j).right ⟨⟨i, lt⟩, eq⟩
  have p : Function.Injective f := fun i j eq =>
    (lt_trichotomy i j).resolve_left (fun lt => m lt eq) |>.resolve_right
      (fun lt => m lt eq.symm)
  exact ⟨b.toEmbedding.trans ⟨f, p⟩, fun j k => by simpa using (l (b (j, k))).left⟩

open scoped Classical in
lemma exists_schedule_of_bounded_sets {I : Type z} [LinearOrder I] [WellFoundedLT I]
    [Nonempty V] (d : ord #I = typeLT I) (m : Cardinal.aleph0 ≤ #I) :
    ∃ n : (i : I) → (Iio i → { S : Set V // #S ≤ #I }) → V,
      ∀ (b : I → { S : Set V // #S ≤ #I }) i v,
        v ∈ (b i).val → ∃ j > i, n j (fun k => b k.val) = v := by
  have ⟨e, lt⟩ := exists_prod_embedding_gt_fst d m
  let f : V := Classical.arbitrary V
  have l (Z : { S : Set V // #S ≤ #I }) := (Cardinal.le_def ..).mp Z.property
  let a (Z) := (l Z).some
  let c (Z : { S : Set V // #S ≤ #I }) (k : I) :=
    if h : ∃ z, a Z z = k then h.choose.val else f
  have g (Z : { S : Set V // #S ≤ #I }) (z) : c Z (a Z z) = z.val := by
    have h : ∃ t, a Z t = a Z z := ⟨z, rfl⟩
    exact (dite_eq_left h).trans (congrArg val ((a Z).injective h.choose_spec))
  let n (i : I) (o : Iio i → { S : Set V // #S ≤ #I }) :=
    if h : ∃ p, e p = i then
      c (o ⟨h.choose.fst, (lt h.choose.fst h.choose.snd).trans_le h.choose_spec.le⟩) h.choose.snd
    else f
  refine ⟨n, ?_⟩
  intro b i v q
  let z : (b i).val := ⟨v, q⟩
  let p := (i, a (b i) z)
  have h : ∃ t, e t = e p := ⟨p, rfl⟩
  refine ⟨e p, lt .., ?_⟩
  dsimp only [n]
  rw [dite_eq_left h]
  -- Unfold the selected schedule entry before identifying its unique index.
  change c (b h.choose.fst) h.choose.snd = v
  rw [e.injective h.choose_spec]
  exact g _ z

open scoped Classical in
lemma exists_ladder_with_closed_range {I : Type z} [LinearOrder I] [WellFoundedLT I]
    [IsRegularCardinalOrder I] [NoMaxOrder I] [OrderBot I] [Nonempty V]
    (c : Cardinal.aleph0 < cof I) (G : SimpleGraph V) (A B d : Set V) (n : #d ≤ cof I)
    (a : TerminalWalks G → TerminalWalks G → Set V → Set V)
    (f : ∀ r t (D : Set V), #D < cof I → #(a r t D) ≤ cof I) :
    ∃ (y : I → V) (L : Ladder G A B y) (Z : Set V) (D : I → Set V),
      d ⊆ Z ∧
        #Z ≤ cof I ∧
          Set.range y = Z ∧
            Monotone D ∧
              (∀ i, #(D i) < cof I ∧ D i ⊆ Z) ∧
                (∀ U ⊆ Z, #U < cof I → ∃ i, U ⊆ D i) ∧
                  (∀ i j k, a (L.rung i) (L.rung j) (D k) ⊆ Z) ∧
                    (∀ i,
                        IsFree (G.induce (L.remainderAt i)) (L.boundaryAt i)
                          (Set.preimage val B)) ∧
                      ∀ i C K,
                        C ⊆ roofSet G B (L.ends i) →
                          IsWave G C B K → roofSet G B K ⊆ roofSet G B (L.ends i) := by
  let e (r t : TerminalWalks G) (U : Set V) := if #U < cof I then a r t U else ∅
  have l (r t U) : #(e r t U) ≤ cof I := by
    dsimp [e]
    split
    next h => exact f _ _ _ h
    next => simp
  -- Use only earlier diagonal batches so the recursion depends on previous stages.
  let batch (i : I) (h : Iio i → TerminalWalks G × BoundedSet I V) (k : Iio i) :=
    diagonalUnion k.val (fun j => (h ⟨j.val, j.property.trans k.property⟩).snd)
  let v (i : I) (h : Iio i → TerminalWalks G × BoundedSet I V) (_ : TerminalWalks G) :
    BoundedSet I V :=
    ⟨(d ∪ {Classical.arbitrary V}) ∪
        ⋃ r : Iio i, ⋃ t : Iio i, ⋃ k : Iio i, e (h r).fst (h t).fst (batch i h k),
      by
      have sm :=
        (Cardinal.mk_set_le (Iio i)).trans_eq (Order.cof_eq_cardinalMk (α := I)).symm
      exact
        mk_union_le_of_bounded c.le
          (mk_union_le_of_bounded c.le n
            ((Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_singleton _)).trans
              c.le))
          (mk_iUnion_le_of_bounded c.le sm _ fun _ =>
            mk_iUnion_le_of_bounded c.le sm _ fun _ =>
              mk_iUnion_le_of_bounded c.le sm _ fun _ => l ..)⟩
  have ⟨y, L, F, p, o, rangeY, s, w⟩ :=
    (show
      ∃ (y : I → V) (L : Ladder G A B y) (Z : I → BoundedSet I V),
        (∀ i, Z i = v i (fun j => (L.rung j.val, Z j.val)) (L.rung i)) ∧
          (∀ i v, v ∈ (Z i).val → ∃ j > i, y j = v) ∧
            (∀ i, y i = Classical.arbitrary V ∨ ∃ k, y i ∈ (Z k).val) ∧
              (∀ i,
                  IsFree (G.induce (L.remainderAt i)) (L.boundaryAt i)
                    (Set.preimage val B)) ∧
                ∀ i C K,
                  C ⊆ roofSet G B (L.ends i) →
                    IsWave G C B K → roofSet G B K ⊆ roofSet G B (L.ends i)
      from
      by
      have ⟨d, a⟩ :=
        exists_schedule_of_bounded_sets (V := V) (ord_cardinalMk (α := I))
          (c.le.trans_eq Order.cof_eq_cardinalMk)
      let c (Z : BoundedSet I V) : { S : Set V // #S ≤ #I } :=
        ⟨Z.val, Z.property.trans_eq Order.cof_eq_cardinalMk⟩
      let raw (i : I) (n : Iio i → BoundedSet I V) := d i (fun j => c (n j))
      let b (i : I) (n : Iio i → BoundedSet I V) :=
        if ∃ j, raw i n ∈ (n j).val then raw i n else Classical.arbitrary V
      let next (i : I) (n : Iio i → TerminalWalks G × (BoundedSet I V × V)) (t) :=
        (v i (fun j => ((n j).fst, (n j).snd.fst)) t, b i (fun j => (n j).snd.fst))
      have ⟨q, L, f, g, l⟩ := exists_ladder_of_recursion G A B Prod.snd next
      refine ⟨_, L, _, fun i => congrArg Prod.fst (f i), ?_, ?_, g, l⟩
      · intro i v o
        have ⟨j, lt, h⟩ := a (fun k => c (q k).fst) i v o
        -- Unfold the schedule and verify that its chosen vertex passes the membership test.
        change raw j (fun k => (q k.val).fst) = v at h
        have hit : ∃ k : Iio j, raw j (fun k => (q k.val).fst) ∈ (q k.val).fst.val :=
          ⟨⟨i, lt⟩, h.symm ▸ o⟩
        exact ⟨j, lt, (congrArg Prod.snd (f j)).trans ((ite_eq_left hit).trans h)⟩
      · intro i
        -- The second coordinate is either the default or a member of an earlier batch.
        change (q i).snd = Classical.arbitrary V ∨ ∃ k, (q i).snd ∈ (q k).fst.val
        rw [show (q i).snd = b i (fun k => (q k.val).fst) from congrArg Prod.snd (f i)]
        unfold b
        split
        next h =>
          have ⟨k, h⟩ := h
          exact Or.inr ⟨k.val, h⟩
        next => exact Or.inl rfl)
  let Z := ⋃ i, (F i).val
  let D (i) := diagonalUnion i (fun j => F j.val)
  have ⟨q, b, g, _⟩ := diagonalUnion_properties c _ (fun i => (F i).property)
  refine
    ⟨y, L, ⋃ i, (F i).val, D, ?_,
      mk_iUnion_le_of_bounded c.le Order.cof_eq_cardinalMk.ge _ (fun i => (F i).property), ?_, q,
      fun i =>
      ⟨(b i).left,
        (b i).right.trans (iUnion₂_subset fun j _ => Set.subset_iUnion (fun i => (F i).val) j)⟩,
      g, ?_, s, w⟩
  · intro z x
    apply Set.mem_iUnion.mpr ⟨Classical.arbitrary I, ?_⟩
    rw [p]
    exact Or.inl (Or.inl x)
  · apply Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      rcases rangeY i with eq | ⟨k, h⟩
      · apply Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [p]
        exact Or.inl (Or.inr eq)
      · exact Set.mem_iUnion.mpr ⟨k, h⟩
    · intro z x
      have ⟨i, hi⟩ := Set.mem_iUnion.mp x
      have ⟨j, _, J⟩ := o i z hi
      exact ⟨j, J⟩
  · intro i j k z x
    have ⟨m, E⟩ := exists_gt (max (max i j) k)
    apply Set.mem_iUnion.mpr ⟨m, ?_⟩
    rw [p]
    refine
      Or.inr
        (Set.mem_iUnion.mpr
          ⟨⟨i, ((le_max_left ..).trans (le_max_left ..)).trans_lt E⟩,
            Set.mem_iUnion.mpr
              ⟨⟨j, ((le_max_right ..).trans (le_max_left ..)).trans_lt E⟩,
                Set.mem_iUnion.mpr ⟨⟨k, (le_max_right ..).trans_lt E⟩, ?_⟩⟩⟩)
    -- All three indices are below the chosen stage, so the bounded operation applies.
    change z ∈ e (L.rung i) (L.rung j) (D k)
    exact (show e (L.rung i) (L.rung j) (D k) = _ from ite_eq_left (b k).left) ▸ x

/-- The vertices of the boundary whose underlying vertices belong to the given set. -/
private abbrev boundarySlice (G : SimpleGraph V) (B T D : Set V) : Set (boundary G B T) :=
  (fun a => a.val.val) ⁻¹' D

private lemma mk_boundarySlice_le (G : SimpleGraph V) (B T D : Set V) :
    #(boundarySlice G B T D) ≤ #D :=
  Cardinal.mk_le_of_injective (f := fun a => (⟨_, a.property⟩ : D))
    (fun _ _ e => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun x : D => x.val) e))))

/-- Disjoint paths between rungs with a small set of exceptional starting vertices. -/
private structure RungExtension (B : Set V) (κ : Cardinal.{z}) (r t : TerminalWalks G)
    (D : Set V) where
  /-- The boundary points exempt from the path extension requirement. -/
  exceptions : Set (boundary G B r.terminals)
  /-- The endpoint assigned to each vertex of the first boundary. -/
  endpoint : boundary G B r.terminals → remainder G B r.terminals
  /-- The connecting walk in the remainder of the first rung. -/
  walk : ∀ a, (G.induce (remainder G B r.terminals)).Walk a.val (endpoint a)
  small : #exceptions < κ
  ends :
    ∀ a, (endpoint a).val ∈ t.terminals ∧ (a.val.val ∈ D → (endpoint a).val ∈ B) ∧ (walk a).IsPath
  disjoint : (DisjointWalks walk)
  roof : ∀ a z, z ∈ SimpleGraph.Walk.support (walk a) → z.val ∈ roofSet G B t.terminals
  keep :
    ∀ a ∉ exceptions,
      ∃ f : t.terminals,
        (endpoint a).val = f.val ∧
          t.start f = r.start ⟨a.val.val, a.property⟩ ∧
            (SimpleGraph.Walk.support (t.walk f)) =
              (SimpleGraph.Walk.support (r.walk ⟨_, a.property⟩)) ++
                (SimpleGraph.Walk.support (walk a)).tail.map val

/-- The union of the supports of the exceptional connecting paths. -/
private def RungExtension.exceptionalSupport {D : Set V} {κ : Cardinal} {r t : TerminalWalks G}
    (w : RungExtension B κ r t D) : Set V :=
  ⋃ a : w.exceptions, {z | z ∈ (SimpleGraph.Walk.support (w.walk a.val)).map val}

open scoped Classical in
private lemma RungExtension.mk_exceptionalSupport_lt {D : Set V} {κ : Cardinal}
    {r t : TerminalWalks G} (w : RungExtension B κ r t D) (b : Cardinal.aleph0 < κ) :
    #w.exceptionalSupport < κ := by
  simpa [exceptionalSupport] using
    mk_iUnion_finset_lt b w.small
      (fun a : w.exceptions => ((SimpleGraph.Walk.support (w.walk a.val)).map val).toFinset)

open scoped Classical in
/-- The exceptional support of a chosen extension, or the empty set if none exists. -/
private def chosenExceptions (B : Set V) (κ : Cardinal) (r t : TerminalWalks G) (D : Set V) :
    Set V := by
  exact
    if h : Nonempty (RungExtension B κ r t D) then (Classical.choice h).exceptionalSupport
    else ∅

open scoped Classical in
private lemma mk_chosenExceptions_lt (B : Set V) {κ : Cardinal} (a : Cardinal.aleph0 < κ)
    (r t : TerminalWalks G) (D : Set V) : #(chosenExceptions B κ r t D) < κ := by
  unfold chosenExceptions
  split
  next h => exact (Classical.choice h).mk_exceptionalSupport_lt a
  next => simpa using Cardinal.aleph0_pos.trans a

/-- The union of the path supports that meet a specified vertex set. -/
@[expose] def pathsMeeting {J : Type z} (paths : J → Set V) (D : Set V) : Set V :=
  ⋃ z : D, ⋃ q : { j // z.val ∈ paths j }, paths q.val

lemma mk_pathsMeeting_le {J : Type z} {κ : Cardinal} (b : Cardinal.aleph0 ≤ κ) {D : Set V}
    (d : #D ≤ κ) {paths : J → Set V} (a : ∀ j, #(paths j) ≤ κ)
    (c : Pairwise fun i j => Disjoint (paths i) (paths j)) : #(pathsMeeting paths D) ≤ κ := by
  apply mk_iUnion_le_of_bounded b d
  intro z
  have e : ({j | z.val ∈ paths j}).Subsingleton := fun _ ha _ hb =>
    Classical.byContradiction fun ne => Set.disjoint_left.mp (c ne) ha hb
  exact
    mk_iUnion_le_of_bounded b ((Cardinal.le_aleph0_iff_set_countable.mpr e.countable).trans b)
      _ fun j => a j.val

lemma subset_pathsMeeting_of_mem {J : Type z} {paths : J → Set V} {D : Set V} {z : V}
    (a : z ∈ D) {j} (b : z ∈ paths j) : paths j ⊆ pathsMeeting paths D := fun _ h =>
  Set.mem_iUnion.mpr ⟨⟨z, a⟩, Set.mem_iUnion.mpr ⟨⟨j, b⟩, h⟩⟩

private lemma exists_ladder_with_rung_extensions {I J : Type z} [LinearOrder I] [WellFoundedLT I]
    [IsRegularCardinalOrder I] [OrderBot I] [NoMaxOrder I] [Nonempty V] (S : IsFree G A B)
    (e : Cardinal.aleph0 < cof I)
    (ih : ∀ ν, Cardinal.aleph0 ≤ ν → ν < cof I → BatchRepair ν ∧ HalfwayExistence ν)
    (M : Set V) (size : #M ≤ cof I) (H : J → Set V) (finite : ∀ j, (H j).Countable)
    (Ae : Pairwise fun i j => Disjoint (H i) (H j)) :
    ∃ (y : I → V) (L : Ladder G A B y) (Z : Set V) (C : Set I),
      M ⊆ Z ∧
        #Z ≤ cof I ∧
          (∀ z ∈ Z, ∃ i, y i = z) ∧
            IsClub C ∧
              (∀ i ∈ C,
                  ∀ u : V,
                    (∃ j < i, u ∈ Set.range (L.start j)) →
                      (∀ j < i, ∃ k, j ≤ k ∧ k < i ∧ u ∈ Set.range (L.start k)) →
                        u ∈ Set.range (L.start i)) ∧
                (∀ j z, z ∈ H j → z ∈ Z → H j ⊆ Z) ∧
                  (∀ u z, z ∈ L.track u → z ∈ Z → L.track u ⊆ Z) ∧
                    ∀ i U,
                      U ⊆ Z →
                        #U < cof I →
                          ∃ j ∈ C,
                            i < j ∧
                              ∃ w : RungExtension B (cof I) (L.rung i) (L.rung j) U,
                                w.exceptionalSupport ⊆ Z := by
  let K := cof I
  let paths (r : TerminalWalks G) (k : r.terminals) :=
    {z | z ∈ SimpleGraph.Walk.support (r.walk k)}
  let f (r : TerminalWalks G) (D : Set V) :=
    if #(pathsMeeting (paths r) D) ≤ K then (pathsMeeting (paths r) D) else ∅
  let alt (r : TerminalWalks G) (D : Set V) :=
    altitudeSet G B r.terminals (boundarySlice G B r.terminals D)
  -- Close the range under paths meeting a batch and under the boundary construction.
  have ⟨y, L, Z, D, base, X, rangeY, _, q, N, o, res, dom⟩ :=
    exists_ladder_with_closed_range e G A B M size
      (fun (r t : TerminalWalks G) (D : Set V) =>
        (pathsMeeting H D ∪ f r D) ∪ (alt r D ∪ chosenExceptions B K r t D))
      (fun r t (D : Set V) (sm : #D < K) =>
        by
        have h : #(f r D) ≤ K := by
          dsimp only [f]
          split <;> simp_all
        exact
          mk_union_le_of_bounded e.le
            (mk_union_le_of_bounded e.le
              (mk_pathsMeeting_le e.le sm.le
                (fun j => (Cardinal.le_aleph0_iff_set_countable.mpr (finite j)).trans e.le)
                Ae)
              h)
            (mk_union_le_of_bounded e.le
              ((mk_altitudeSet_le ..).trans
                (max_le e.le ((mk_boundarySlice_le ..).trans sm.le)))
              (mk_chosenExceptions_lt B e r t D).le))
  -- Restrict to club many stages where cofinal starts persist.
  have ⟨C, club, cont⟩ :=
    L.exists_club_of_cofinal_starts e (L.noStationaryOmission_of_unhindered S e)
  have single {z : V} (hz : z ∈ Z) : ∃ k, z ∈ D k := by
    have ⟨k, h⟩ :=
      N { z } (Set.singleton_subset_iff.mpr hz)
        ((Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_singleton z)).trans_lt e)
    exact ⟨k, h (mem_singleton _)⟩
  have g (i : I) (t) {z} (hit : z ∈ SimpleGraph.Walk.support (L.path i t)) (hz : z ∈ Z) :
    paths (L.rung i) t ⊆ Z := by
    have ⟨k, hk⟩ := single hz
    intro v hv
    apply o i i k (Or.inl (Or.inr ?_))
    rw [show f (L.rung i) (D k) = pathsMeeting (paths (L.rung i)) (D k) from
        ite_eq_left
          (mk_pathsMeeting_le e.le (q k).left.le
            (fun t =>
              (Cardinal.le_aleph0_iff_set_countable.mpr
                    (SimpleGraph.Walk.support (L.path i t)).finite_toSet.countable).trans
                e.le)
            (L.disjoint i))]
    exact subset_pathsMeeting_of_mem (paths := paths (L.rung i)) hk hit hv
  refine ⟨y, L, Z, C, base, X, fun z (hz : z ∈ Z) => rangeY.ge hz, club, cont, ?_, ?_, ?_⟩
  · intro j z hit hz v hv
    have ⟨k, hk⟩ := single hz
    exact o ⊥ ⊥ k (Or.inl (Or.inl (subset_pathsMeeting_of_mem hk hit hv)))
  · rintro u z ⟨i, t, rfl, hit⟩ hz v ⟨j, k, eq, hv⟩
    exact
      g j k (L.path j k).start_mem_support
        (eq ▸ g i t hit hz (L.path i t).start_mem_support) hv
  -- Capture the small set in one batch and advance past all its boundary labels.
  · intro i U sub sm
    have ⟨k, inc⟩ := N U sub sm
    let T := L.rung i
    let R := boundarySlice G B T.terminals (D k)
    have small := (mk_boundarySlice_le G B T.terminals (D k)).trans_lt (q k).left
    have ins : alt T (D k) ⊆ Z := fun _ h => o i i k (Or.inr (Or.inl h))
    choose Q hit using fun x : alt T (D k) => rangeY.ge (ins x.property)
    have nc : ¬IsCofinal (Set.range Q) := fun c =>
      (Order.cof_le c).not_gt
        (Cardinal.mk_range_le.trans_lt
          ((mk_altitudeSet_le G B T.terminals R).trans_lt (max_lt e small)))
    have ⟨b, bound⟩ := not_isCofinal_iff.mp nc
    have ⟨n, hn⟩ := exists_gt i
    have ⟨j, hj, le⟩ := club.isCofinal (max b n)
    have lt := hn.trans_le ((le_max_right ..).trans le)
    have ⟨E, d, p, P, W, dis, roof, keep⟩ :=
      L.hasRungExtension_of_altitudeSet_subset_roof S e ih i (res i) R small j lt.le
        (fun x hx =>
          (L.wave j).sources_subset_roof
            (Or.inr
              ⟨Q ⟨x, hx⟩, (bound _ ⟨⟨x, hx⟩, rfl⟩).trans_le ((le_max_left ..).trans le),
                hit _⟩))
        (dom j)
    have h : Nonempty (RungExtension B K (L.rung i) (L.rung j) (D k)) :=
      ⟨⟨E, d, p, P, W, dis, roof, keep⟩⟩
    let w := Classical.choice h
    exact
      ⟨j, hj, lt,
        { w with
          ends := fun a =>
            ⟨(w.ends a).left, fun ha => (w.ends a).right.left (inc ha), (w.ends a).right.right⟩ },
        (fun _ x => o i j k (Or.inr (Or.inr (by rwa [chosenExceptions, dite_eq_left h]))))⟩
end

namespace Ladder
open Set Cardinal Order
variable {I J : Type z} [LinearOrder I] {Z : Set V} {y : I → V}
variable {L : Ladder G A B y} {src : J ↪ V}

/-- Disjoint walks in a ladder roof with a small set of exceptional endpoints. -/
private structure PartialRouting (L : Ladder G A B y) (src : J ↪ V) (Z : Set V) where
  /-- The current level of the ladder. -/
  level : I
  /-- The current endpoint of the walk from each source. -/
  endpoint : J → V
  /-- The walk from each source to its current endpoint. -/
  walk : ∀ a, SimpleGraph.Walk G (src a) (endpoint a)
  disjoint : (DisjointWalks walk)
  ins :
    ∀ a v, v ∈ SimpleGraph.Walk.support (walk a) → v ∈ Z ∧ v ∈ roofSet G B (L.ends level)
  endpoint_mem : ∀ a, endpoint a ∉ B → endpoint a ∈ L.ends level
  /-- The small set of vertices whose pending routes must next reach the target. -/
  debt : Set V
  small : #debt < cof I
  paid : debt ⊆ Z
  track :
    ∀ a,
      endpoint a ∉ B →
        endpoint a ∉ debt →
          ∃ t : L.ends level,
            L.start level t = src a ∧
              t.val = endpoint a ∧
                ∀ z,
                  z ∈ SimpleGraph.Walk.support (walk a) ↔
                    z ∈ SimpleGraph.Walk.support (L.path _ t)

namespace PartialRouting

/-- A higher stage extends the walks, fixes completed routes and settles old debts. -/
private structure Advances (P Q : PartialRouting L src Z) : Prop where
  level_lt : P.level < Q.level
  support_subset : ∀ a, SimpleGraph.Walk.support (P.walk a) ⊆ SimpleGraph.Walk.support (Q.walk a)
  mem_of_mem_roof :
    ∀ a v, v ∈ SimpleGraph.Walk.support (Q.walk a) →
      v ∈ roofSet G B (L.ends P.level) → v ∈ SimpleGraph.Walk.support (P.walk a)
  finished :
    ∀ a, P.endpoint a ∈ B →
      Q.endpoint a = P.endpoint a ∧
        SimpleGraph.Walk.support (Q.walk a) = SimpleGraph.Walk.support (P.walk a)
  pays_debt : ∀ a, P.endpoint a ∈ P.debt → Q.endpoint a ∈ B

private lemma Advances.mem_target {P Q : PartialRouting L src Z} (h : P.Advances Q)
    (a : J) (ha : P.endpoint a ∈ B) : Q.endpoint a ∈ B :=
  (h.finished a ha).left ▸ ha

private lemma Advances.trans {P Q R : PartialRouting L src Z} (h : P.Advances Q)
    (k : Q.Advances R) : P.Advances R where
  level_lt := h.level_lt.trans k.level_lt
  support_subset := fun a _ hz => k.support_subset a (h.support_subset a hz)
  mem_of_mem_roof a v hv roof :=
    h.mem_of_mem_roof a v (k.mem_of_mem_roof a v hv (L.mono h.level_lt.le roof)) roof
  finished a hb := by
    obtain ⟨e, p⟩ := h.finished a hb
    obtain ⟨f, q⟩ := k.finished a (e ▸ hb)
    exact ⟨f.trans e, q.trans p⟩
  pays_debt a d := k.mem_target a (h.pays_debt a d)

private lemma exists_level_bot [OrderBot I] (g : Cardinal.aleph0 < cof I) (f : IsFree G A B)
    (start : ∀ a, src a ∈ A ∧ src a ∈ Z)
    (d : ∀ u z, z ∈ L.track u → z ∈ Z → L.track u ⊆ Z) :
    ∃ P : PartialRouting L src Z, P.level = ⊥ := by
  choose t eq using fun a => L.sources_subset_range_start_bot f (start a).left
  let p (a) := (L.path ⊥ (t a)).copy (eq a) rfl
  have c (a) : SimpleGraph.Walk.support (p a) = SimpleGraph.Walk.support (L.path ⊥ (t a)) :=
    SimpleGraph.Walk.support_copy ..
  have inj : Function.Injective t := fun a b e =>
    src.injective ((eq a).symm.trans ((congrArg _ e).trans (eq b)))
  refine
    ⟨⟨⊥, _, p, ?_, ?_, fun a _ => (t a).property, ∅, by simpa using Cardinal.aleph0_pos.trans g,
        Set.empty_subset _, fun a _ _ => ⟨t a, eq a, rfl, fun z => by rw [c]⟩⟩,
      rfl⟩
  · intro a b ne
    simp only [c]
    exact L.disjoint ⊥ (inj.ne ne)
  · intro a v h
    rw [c] at h
    exact
      ⟨d _ _ ⟨⊥, t a, eq a, eq a ▸ (L.path ⊥ (t a)).start_mem_support⟩ (start a).right
          ⟨⊥, t a, eq a, h⟩,
        L.mem_roof_of_mem_path _ _ h⟩

open scoped Classical in
private lemma exists_advance_to_target (Y : Cardinal.aleph0 < cof I) (P : PartialRouting L src Z)
    (m : J) (K : ∀ u z, z ∈ L.track u → z ∈ Z → L.track u ⊆ Z) {C : Set I}
    (H :
      ∀ i U,
        U ⊆ Z →
          #U < cof I →
            ∃ j ∈ C,
              i < j ∧
                ∃ w : RungExtension B (cof I) (L.rung i) (L.rung j) U,
                  w.exceptionalSupport ⊆ Z) :
    ∃ Q : PartialRouting L src Z, P.Advances Q ∧ Q.level ∈ C ∧ Q.endpoint m ∈ B := by
  -- Include the requested endpoint with the outstanding ones in the next extension.
  let U := P.debt ∪ {P.endpoint m}
  have M a := (P.ins a _ (P.walk a).end_mem_support).left
  have ⟨j, hj, lt, w, ex⟩ :=
    H P.level U (Set.union_subset P.paid (Set.singleton_subset_iff.mpr (M _)))
      ((Cardinal.mk_union_le ..).trans_lt
        (Cardinal.add_lt_of_lt Y.le P.small
          ((Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_singleton _)).trans_lt
            Y)))
  let k (a : J) (h : P.endpoint a ∉ B) : boundary G B (L.ends P.level) :=
    ⟨⟨P.endpoint a, fun no => no.right (P.endpoint_mem a h)⟩, P.endpoint_mem a h⟩
  let D := (SimpleGraph.Embedding.induce (G := G) (remainder G B (L.ends P.level))).toHom
  let tail (a : J) (h : P.endpoint a ∉ B) := (w.walk (k a h)).map D
  have mem {a h z} :
    z ∈ SimpleGraph.Walk.support (tail a h) ↔
      ∃ v, v ∈ SimpleGraph.Walk.support (w.walk (k a h)) ∧ v.val = z := by
    rw [show SimpleGraph.Walk.support (tail a h) = _ from
        SimpleGraph.Walk.support_map D (w.walk (k a h)),
      List.mem_map]
    rfl
  have F {a h v} (hv : v ∈ SimpleGraph.Walk.support (w.walk (k a h)))
    (hr : v.val ∈ roofSet G B (L.ends P.level)) : v.val = P.endpoint a := by
    have e :=
      Classical.byContradiction fun ne =>
        Set.disjoint_left.mp (w.disjoint ne)
          (w.walk ⟨v, Classical.byContradiction fun no => v.property ⟨hr, no⟩⟩).start_mem_support
          hv
    exact congrArg (fun t : boundary G B (L.ends P.level) => t.val.val) e
  have S {a b} {ha hb} (eq : k a ha = k b hb) : a = b := by
    have e : P.endpoint a = P.endpoint b :=
      congrArg (fun t : boundary G B (L.ends P.level) => t.val.val) eq
    exact
      Classical.byContradiction fun ne =>
        Set.disjoint_left.mp (P.disjoint ne) (P.walk a).end_mem_support
          (by
            rw [e]
            exact (P.walk b).end_mem_support)
  -- Keep finished walks fixed and append a tail only at unfinished endpoints.
  let d (a : J) := if h : P.endpoint a ∈ B then P.endpoint a else (w.endpoint (k a h)).val
  let g (a : J) : SimpleGraph.Walk G (src a) (d a) :=
    if h : P.endpoint a ∈ B then (P.walk a).copy rfl (by simp [d, h])
    else
      ((P.walk a).append (tail a h)).copy rfl
        (by
          -- The mapped walk ends at the underlying vertex of its boundary endpoint.
          change (w.endpoint (k a h)).val = d a
          simp only [d, dite_eq_right h])
  have W (a) (h : P.endpoint a ∉ B) : d a = (w.endpoint (k a h)).val := dite_eq_right h
  have c (a) (h : P.endpoint a ∈ B) :
    d a = P.endpoint a ∧
      SimpleGraph.Walk.support (g a) = SimpleGraph.Walk.support (P.walk a) :=
    by simp [g, d, h]
  have o (a) (h : P.endpoint a ∉ B) (z) :
    z ∈ SimpleGraph.Walk.support (g a) ↔
      z ∈ SimpleGraph.Walk.support (P.walk a) ∨ z ∈ SimpleGraph.Walk.support (tail a h) := by
    simp only [g, dite_eq_right h, SimpleGraph.Walk.support_copy]
    exact SimpleGraph.Walk.mem_support_append_iff ..
  have l {a z} (hz : z ∈ SimpleGraph.Walk.support (g a)) :
    z ∈ SimpleGraph.Walk.support (P.walk a) ∨
      ∃ h, z ∈ SimpleGraph.Walk.support (tail a h) := by
    by_cases h : P.endpoint a ∈ B
    · exact Or.inl ((c a h).right ▸ hz)
    · grind
  have V (a) : SimpleGraph.Walk.support (P.walk a) ⊆ SimpleGraph.Walk.support (g a) := by
    by_cases h : P.endpoint a ∈ B
    · grind
    · grind
  have n (a z) (hz : z ∈ SimpleGraph.Walk.support (g a))
    (hr : z ∈ roofSet G B (L.ends P.level)) : z ∈ SimpleGraph.Walk.support (P.walk a) := by
    rcases l (a := a) hz with x | ⟨h, hz⟩
    · exact x
    · obtain ⟨v, hv, rfl⟩ := (mem (a := a) (h := h)).mp hz
      rw [F (a := a) (h := h) hv hr]
      exact (P.walk a).end_mem_support
  have A (a) (u : P.endpoint a ∈ U) : d a ∈ B := by
    by_cases h : P.endpoint a ∈ B
    · exact (c a h).left ▸ h
    · simpa [d, h] using (w.ends (k a h)).right.left u
  refine
    ⟨⟨j, d, g, ?_, ?_, ?_, (fun b : w.exceptions => (w.endpoint b.val).val) '' univ,
        Cardinal.mk_image_le.trans_lt ((Cardinal.mk_set_le _).trans_lt w.small),
        (by
          rintro _ ⟨b, _, rfl⟩
          exact
            ex
              (Set.mem_iUnion.mpr
                ⟨b, List.mem_map.mpr ⟨_, (w.walk b.val).end_mem_support, rfl⟩⟩)),
        ?_⟩,
      ⟨lt, V, n, c, fun a h => A a (Or.inl h)⟩, hj, A m (Or.inr (mem_singleton _))⟩
  -- A new tail can meet the old roof only at the endpoint where it was attached.
  · intro a b ne
    apply Set.disjoint_left.mpr
    intro z ha hb
    by_cases hr : z ∈ roofSet G B (L.ends P.level)
    · exact Set.disjoint_left.mp (P.disjoint ne) (n _ _ ha hr) (n _ _ hb hr)
    have ⟨r, ta⟩ := (l (a := a) ha).resolve_left (fun h => hr (P.ins _ _ h).right)
    have ⟨q, tb⟩ := (l (a := b) hb).resolve_left (fun h => hr (P.ins _ _ h).right)
    obtain ⟨v, hv, rfl⟩ := (mem (a := a) (h := r)).mp ta
    have ⟨u, hu, eq⟩ := (mem (a := b) (h := q)).mp tb
    exact
      Set.disjoint_left.mp
        (w.disjoint (i := k a r) (j := k b q) (fun e => ne (S (ha := r) (hb := q) e))) hv
        (Subtype.ext eq ▸ hu)
  · intro a z hz
    rcases l (a := a) hz with x | ⟨h, ht⟩
    · exact ⟨(P.ins _ _ x).left, L.mono lt.le (P.ins _ _ x).right⟩
    obtain ⟨v, hv, rfl⟩ := (mem (a := a) (h := h)).mp ht
    refine ⟨?_, w.roof (k a h) v hv⟩
    by_cases e : k a h ∈ w.exceptions
    · exact ex (Set.mem_iUnion.mpr ⟨⟨_, e⟩, List.mem_map.mpr ⟨v, hv, rfl⟩⟩)
    have ⟨f, _, _, eq⟩ := w.keep (k a h) e
    have start : P.endpoint a ∈ L.track (L.start j f) :=
      ⟨j, f, rfl, eq ▸ List.mem_append_left _ (L.path _ _).end_mem_support⟩
    apply K _ _ start (M _)
    refine ⟨j, f, rfl, ?_⟩
    rw [eq]
    rw [← (w.walk (k a h)).cons_tail_support] at hv
    rcases List.mem_cons.mp hv with rfl | hh
    · exact List.mem_append_left _ (L.path _ _).end_mem_support
    · grind
  · intro a Bp
    have h : P.endpoint a ∉ B := fun hb => Bp ((c a hb).left ▸ hb)
    simpa [d, h] using (w.ends (k a h)).left
  · intro a Bp no
    have h : P.endpoint a ∉ B := fun hb => Bp ((c a hb).left ▸ hb)
    have ⟨t, eq, Aa, x⟩ := P.track a h (fun X => Bp (A a (Or.inl X)))
    have ⟨f, O, y, ext⟩ :=
      w.keep (k a h) (fun e => no (by exact ⟨⟨k a h, e⟩, mem_univ _, (W a h).symm⟩))
    have kt : (⟨(k a h).val.val, (k a h).property⟩ : L.ends P.level) = t := Subtype.ext Aa.symm
    rw [kt] at y ext
    refine ⟨f, y.trans eq, O.symm.trans (W a h).symm, fun z => ?_⟩
    rw [o _ h, x, ext, List.mem_append]
    by_cases N : z ∈ SimpleGraph.Walk.support (L.path P.level t)
    · simp [N]
    simp only [N, false_or]
    -- Expand the mapped tail to isolate the join vertex, already on the old path.
    change z ∈ SimpleGraph.Walk.support ((w.walk (k a h)).map D) ↔ _
    rw [SimpleGraph.Walk.support_map, ← (w.walk (k a h)).cons_tail_support, List.tail_cons,
      List.map_cons, List.mem_cons]
    apply or_iff_right
    intro e
    apply N
    -- The initial vertex of the tail is the previous endpoint.
    change z = P.endpoint a at e
    rw [e, ← Aa]
    exact (L.path _ t).end_mem_support
end PartialRouting
end Ladder

namespace Ladder.PartialRouting
open Set Order Cardinal
variable {I J : Type z} [LinearOrder I] {Z : Set V} {y : I → V}
variable {L : Ladder G A B y} {src : J ↪ V}

open scoped Classical in
private lemma exists_upper_bound_of_cofinal_advances {K : Type z} [LinearOrder K] [NoMaxOrder K]
    [Nonempty K] (Y : Cardinal.aleph0 < cof I) (P : K → PartialRouting L src Z)
    (n : ∀ j k, j < k → (P j).Advances (P k)) (m : I) (y : ∀ k, (P k).level < m)
    (F : ∀ j < m, ∃ k, j ≤ (P k).level)
    (U :
      ∀ u : V,
        (∃ j < m, u ∈ Set.range (L.start j)) →
          (∀ j < m, ∃ k, j ≤ k ∧ k < m ∧ u ∈ Set.range (L.start k)) →
            u ∈ Set.range (L.start m))
    (H : ∀ u z, z ∈ L.track u → z ∈ Z → L.track u ⊆ Z) :
    ∃ Q : PartialRouting L src Z, Q.level = m ∧ ∀ k, (P k).Advances Q := by
  let q (a : J) := ∃ k, (P k).endpoint a ∈ B
  -- An unfinished source must still follow the ladder at every earlier stage.
  have ref (a) (ha : ¬q a) (k) :
    ∃ t : L.ends (P k).level,
      L.start _ t = src a ∧
        t.val = (P k).endpoint a ∧
          ∀ z,
            z ∈ SimpleGraph.Walk.support ((P k).walk a) ↔
              z ∈ SimpleGraph.Walk.support (L.path _ t) := by
    have ⟨j, lt⟩ := exists_gt k
    exact (P k).track a (fun hb => ha ⟨k, hb⟩) (fun d => ha ⟨j, (n k j lt).pays_debt a d⟩)
  have i (a) (ha : ¬q a) : ∃ t, L.start m t = src a := by
    have D k : src a ∈ Set.range (L.start (P k).level) := (ref a ha k).imp fun _ h => h.left
    let k := Classical.arbitrary K
    exact
      U _ ⟨_, y k, D k⟩ fun j hj => by
        have ⟨w, hw⟩ := F j hj
        exact ⟨_, hw, y w, D w⟩
  -- Keep a completed walk, or use the path at the limit rung for an unfinished source.
  let A (a : J) : Σ t, SimpleGraph.Walk G (src a) t :=
    if h : q a then ⟨_, (P h.choose).walk a⟩
    else
      let f := (i a h).choose
      ⟨f.val, (L.path m f).copy (i a h).choose_spec rfl⟩
  let d (a) := (A a).fst
  let p (a) := (A a).snd
  have g (a k) (hk : (P k).endpoint a ∈ B) :
    d a = (P k).endpoint a ∧
      SimpleGraph.Walk.support (p a) = SimpleGraph.Walk.support ((P k).walk a) := by
    have h : q a := ⟨k, hk⟩
    have eq : A a = ⟨_, (P h.choose).walk a⟩ := dite_eq_left h
    have ed : d a = (P h.choose).endpoint a := congrArg Sigma.fst eq
    have ep :
      SimpleGraph.Walk.support (p a) = SimpleGraph.Walk.support ((P h.choose).walk a) :=
      congrArg (fun t : Σ z, SimpleGraph.Walk G (src a) z => SimpleGraph.Walk.support t.snd)
        eq
    rw [ed, ep]
    rcases lt_trichotomy h.choose k with lt | eq | lt
    · have ⟨e, ep⟩ := (n _ _ lt).finished a h.choose_spec
      exact ⟨e.symm, ep.symm⟩
    · rw [eq]
      exact ⟨rfl, rfl⟩
    · exact (n _ _ lt).finished a hk
  have c (a) (h : ¬q a) :
    ∃ t : L.ends m,
      L.start m t = src a ∧
        t.val = d a ∧
          SimpleGraph.Walk.support (p a) = SimpleGraph.Walk.support (L.path m t) := by
    let f := (i a h).choose
    have eq : A a = ⟨f.val, (L.path m f).copy (i a h).choose_spec rfl⟩ := dite_eq_right h
    exact
      ⟨f, (i a h).choose_spec, (congrArg Sigma.fst eq).symm,
        (congrArg
              (fun t : Σ z, SimpleGraph.Walk G (src a) z => SimpleGraph.Walk.support t.snd)
              eq).trans
          (SimpleGraph.Walk.support_copy _ _ rfl)⟩
  -- Compare supports on each earlier roof to control intersections at the limit.
  have o (k a z) (hz : z ∈ roofSet G B (L.ends (P k).level)) :
    z ∈ SimpleGraph.Walk.support (p a) ↔ z ∈ SimpleGraph.Walk.support ((P k).walk a) := by
    by_cases C : q a
    · have ⟨t, ht⟩ := C
      rw [(g a t ht).right]
      rcases lt_trichotomy t k with lt | rfl | lt
      · rw [((n _ _ lt).finished a ht).right]
      · rfl
      · exact ⟨fun h => (n _ _ lt).mem_of_mem_roof a z h hz,
          fun h => (n _ _ lt).support_subset a h⟩
    have ⟨t, M, _, S⟩ := ref a C k
    have ⟨f, N, _, x⟩ := c a C
    have ⟨t', l, ext, R⟩ :=
      (L.extends_path _ _ (y k).le f).resolve_left
        (fun no =>
          no _ (L.path m f).start_mem_support (N.trans M.symm ▸ L.start_mem_roof _ t))
    have eq : t' = t :=
      Classical.byContradiction fun ne =>
        Set.disjoint_left.mp (L.disjoint _ ne) (L.path _ t').start_mem_support
          (by
            rw [(L.start_eq_of_support_append ext).symm.trans (N.trans M.symm)]
            exact (L.path _ t).start_mem_support)
    rw [x, S z, ext, eq, List.mem_append]
    exact or_iff_left (fun h => R _ h hz)
  have r (a) (h : q a) : d a ∈ B := (g a _ h.choose_spec).left ▸ h.choose_spec
  refine
    ⟨⟨m, d, p, ?_,
        (fun a z (hz : z ∈ SimpleGraph.Walk.support (p a)) =>
          by
          by_cases h : q a
          · have ⟨k, hk⟩ := h
            have ⟨X, hr⟩ := (P k).ins a _ ((g a k hk).right ▸ hz)
            exact ⟨X, L.mono (y k).le hr⟩
          have ⟨f, eq, _, x⟩ := c a h
          rw [x] at hz
          exact
            ⟨H _ _ ⟨m, f, eq, eq ▸ (L.path _ f).start_mem_support⟩
                ((P (Classical.arbitrary K)).ins a _ ((P _).walk a).start_mem_support).left
                ⟨m, f, eq, hz⟩,
              L.mem_roof_of_mem_path _ _ hz⟩),
        ?_, ∅, by simpa using Cardinal.aleph0_pos.trans Y, Set.empty_subset _, ?_⟩,
      rfl, ?_⟩
  · intro a b ne
    apply Set.disjoint_left.mpr
    intro z ha hb
    by_cases E : ∃ k, z ∈ roofSet G B (L.ends (P k).level)
    · have ⟨k, hk⟩ := E
      exact Set.disjoint_left.mp ((P k).disjoint ne) ((o k a z hk).mp ha) ((o k b z hk).mp hb)
    have O (v) (hv : z ∈ SimpleGraph.Walk.support (p v)) : ¬q v := by
      rintro ⟨k, hk⟩
      exact E ⟨k, ((P k).ins v z ((g _ _ hk).right ▸ hv)).right⟩
    have ⟨t, st, _, ht⟩ := c a (O a ha)
    have ⟨f, sf, _, hf⟩ := c b (O b hb)
    exact
      Set.disjoint_left.mp
        (L.disjoint m
          (fun e => ne (src.injective (st.symm.trans ((congrArg _ e).trans sf)))))
        (ht ▸ ha) (hf ▸ hb)
  · grind
  · intro a hb _
    have ⟨t, h, eq, s⟩ := c a (fun h => hb (r _ h))
    exact ⟨t, h, eq, fun z => by rw [s]⟩
  · intro k
    refine
      ⟨y k, fun a z hz => (o k a z ((P k).ins a z hz).right).mpr hz, fun a z hz hr =>
        (o k a z hr).mp hz, fun a h => g a k h, fun a d => ?_⟩
    have ⟨j, lt⟩ := exists_gt k
    exact r _ ⟨j, (n _ _ lt).pays_debt a d⟩
end Ladder.PartialRouting

namespace Ladder.PartialRouting
open Set Cardinal Order
variable {I J : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  [OrderBot I] [NoMaxOrder I]
variable {Z : Set V} {y : I → V} {L : Ladder G A B y} {src : J ↪ V}

open scoped Classical in
private lemma exists_disjoint_walks_to_target (S : Cardinal.aleph0 < cof I) (free : IsFree G A B)
    (N : ∀ a, src a ∈ A ∧ src a ∈ Z) (n : ∀ u z, z ∈ L.track u → z ∈ Z → L.track u ⊆ Z)
    (y : I → J) (X : Surjective y) {C : Set I} (club : IsClub C)
    (cont :
      ∀ i ∈ C,
        ∀ u : V,
          (∃ j < i, u ∈ Set.range (L.start j)) →
            (∀ j < i, ∃ k, j ≤ k ∧ k < i ∧ u ∈ Set.range (L.start k)) →
              u ∈ Set.range (L.start i))
    (F :
      ∀ i U,
        U ⊆ Z →
          #U < cof I →
            ∃ j ∈ C,
              i < j ∧
                ∃ w : RungExtension B (cof I) (L.rung i) (L.rung j) U,
                  w.exceptionalSupport ⊆ Z) :
    ∃ (b : J → V) (p : ∀ a, SimpleGraph.Walk G (src a) (b a)),
      (∀ a, b a ∈ B) ∧
        (∀ a z, z ∈ SimpleGraph.Walk.support (p a) → z ∈ Z) ∧ DisjointWalks p := by
  let e := PartialRouting L src Z
  let C' := Iic (⊥ : I) ∪ C
  have O : IsClub C' :=
    ⟨(DirSupClosed.Iic (⊥ : I)).union club.dirSupClosed, fun i =>
      by
      have ⟨j, h, le⟩ := club.isCofinal i
      exact ⟨j, Or.inr h, le⟩⟩
  have ⟨M, T⟩ := exists_level_bot S free N n
  -- Each stage must finish the sources scheduled strictly before it.
  let o (i : I) (h : Iio i → e) (P : e) :=
    P.level ∈ C' ∧ ∀ k : Iio i, (h k).Advances P ∧ P.endpoint (y k.val) ∈ B
  have R (i : I) (h : Iio i → e)
    (prior : ∀ k, o k.val (fun j => h ⟨j.val, j.property.trans k.property⟩) (h k)) : ∃ P,
      o i h P := by
    cases isEmpty_or_nonempty (Iio i) with
    | inl hempty => exact ⟨M, Or.inl (T ▸ le_rfl), fun k => isEmptyElim k⟩
    | inr ne =>
      -- A last predecessor allows one advance. Otherwise take the supremum of the levels.
      by_cases W : ∃ t : Iio i, ∀ k, k ≤ t
      · have ⟨t, hi⟩ := W
        have ⟨P, ext, hC, x⟩ := exists_advance_to_target S (h t) (y t.val) n F
        refine ⟨P, Or.inr hC, fun k => ?_⟩
        rcases (hi k).eq_or_lt with rfl | lt
        · exact ⟨ext, x⟩
        have ⟨old, g⟩ := (prior t).right ⟨k.val, lt⟩
        exact ⟨old.trans ext, ext.mem_target _ g⟩
      · have : NoMaxOrder (Iio i) :=
          ⟨fun k =>
            Classical.byContradiction fun no =>
              W ⟨k, fun j => le_of_not_gt (fun gt => no ⟨j, gt⟩)⟩⟩
        let := WellFoundedLT.conditionallyCompleteLinearOrderBot I
        let d (k) := (h k).level
        let m := sSup (Set.range d)
        have Y :=
          isLUB_csSup (Set.range_nonempty d)
            (.of_not_isCofinal fun c =>
              (Order.cof_le c).not_gt
                (Cardinal.mk_range_le.trans_lt
                  ((mk_Iio_lt i (ord_cardinalMk (α := I))).trans_eq
                    Order.cof_eq_cardinalMk.symm)))
        have hC :=
          O.isLUB_mem
            (by
              rintro _ ⟨k, rfl⟩
              exact (prior k).left)
            (Set.range_nonempty d) Y
        have D (k j : Iio i) (lt : k < j) := ((prior j).right ⟨k.val, lt⟩).left
        have E (k) : d k < m := by
          have ⟨j, lt⟩ := exists_gt k
          exact (D k j lt).level_lt.trans_le (Y.left ⟨j, rfl⟩)
        have ⟨P, eq, ext⟩ :=
          exists_upper_bound_of_cofinal_advances S h D m E
            (fun j hj =>
              by
              obtain ⟨_, ⟨k, rfl⟩, lt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty d) hj
              exact ⟨k, lt.le⟩)
            (cont _
              (hC.resolve_left
                (fun le => (E (Classical.arbitrary (Iio i))).not_ge (le.trans bot_le))))
            n
        refine ⟨P, eq ▸ hC, fun k => ?_⟩
        have ⟨j, lt⟩ := exists_gt k
        have g := ((prior j).right ⟨k.val, lt⟩).right
        exact ⟨ext k, (ext j).mem_target _ g⟩
  -- Iterate the stage construction by well-founded recursion.
  let r (i : I) (f : ∀ j, j < i → e) : e :=
    if h : ∃ P, o i (fun j => f j.val j.property) P then h.choose else M
  let P := wellFounded_lt.fix (C := fun _ : I => e) r
  have q (i) : o i (fun j => P j.val) (P i) := by
    induction i using (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).induction with
    | h i ih =>
      have Q := R i _ (fun j => ih _ j.property)
      have eq : P i = r i (fun j _ => P j) := wellFounded_lt.fix_eq _ _
      rw [eq, show r i (fun j _ => P j) = Q.choose from dite_eq_left Q]
      exact Q.choose_spec
  have x (a : J) : ∃ k, (P k).endpoint a ∈ B := by
    obtain ⟨j, rfl⟩ := X a
    have ⟨k, lt⟩ := exists_gt j
    exact ⟨k, ((q k).right ⟨j, lt⟩).right⟩
  choose l hb using x
  refine ⟨_, _, hb, fun a z hz => ((P _).ins a z hz).left, ?_⟩
  intro a b ne
  -- Compare any two completed walks at a stage where both have stabilized.
  let m := max (l a) (l b)
  have K (v) (le : l v ≤ m) :
    SimpleGraph.Walk.support ((P (l v)).walk v) ⊆ SimpleGraph.Walk.support ((P m).walk v) := by
    rcases le.eq_or_lt with eq | lt
    · grind
    · exact ((q m).right ⟨_, lt⟩).left.support_subset v
  exact
    Set.disjoint_left.mpr fun z ha hc =>
      Set.disjoint_left.mp ((P m).disjoint ne) (K a (le_max_left ..) ha)
        (K b (le_max_right ..) hc)
end Ladder.PartialRouting

section
open Set Cardinal Order

open scoped Classical in
lemma regular_batch_repair (κ : Cardinal.{z}) (E : Cardinal.aleph0 < κ) (Q : κ.IsRegular)
    (ih : ∀ ν, Cardinal.aleph0 ≤ ν → ν < κ → BatchRepair ν ∧ HalfwayExistence ν) :
    BatchRepair κ := by
  intro V G A B free S size W
  let o := val '' S
  let X := A \ o
  have ⟨b, p, hb, H⟩ := W
  by_cases empty : IsEmpty S
  · have h : o = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr
        (by
          rintro _ ⟨x, hx, rfl⟩
          exact isEmptyElim (⟨x, hx⟩ : S))
    have eq : A \ o = A := by simp [h]
    exact eq ▸ (show HasLinkage G (A \ o) B from ⟨b, p, hb, H⟩)
  let a₀ : S := Classical.choice (not_isEmpty_iff.mp empty)
  let : Nonempty V := ⟨a₀.val.val⟩
  -- Use the initial ordinal of the regular cardinal to index the ladder.
  let I := κ.ord.ToType
  have U : cof I = κ := (Ordinal.cof_toType _).trans Q.cof_ord
  let : IsRegularCardinalOrder I :=
    ⟨by
      rw [U]
      exact (Ordinal.type_toType _).le⟩
  let : Nonempty I :=
    Cardinal.mk_ne_zero_iff.mp
      (by
        rw [← Order.cof_eq_cardinalMk, U]
        exact (Cardinal.aleph0_pos.trans E).ne')
  let := WellFoundedLT.toOrderBot I
  let : NoMaxOrder I :=
    ⟨fun i =>
      by
      have nc : ¬IsCofinal ({ i } : Set I) := fun c =>
        (Order.cof_le c).not_gt
          ((Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_singleton _)).trans_lt
            (E.trans_eq U.symm))
      have ⟨j, hj⟩ := not_isCofinal_iff.mp nc
      exact ⟨j, hj i (mem_singleton _)⟩⟩
  -- Close the repair region under the old walks that meet it.
  have ⟨y, L, Z, C, q, F, _, P, Y, old, s, D⟩ :=
    exists_ladder_with_rung_extensions free (E.trans_eq U.symm)
      (fun ν large lt => ih ν large (lt.trans_eq U)) o
      (Cardinal.mk_image_le.trans ((le_max_right ..).trans_eq (size.trans U.symm)))
      (fun x : X => {v | v ∈ SimpleGraph.Walk.support (p x)})
      (fun x => (SimpleGraph.Walk.support (p x)).finite_toSet.countable) H
  let J := A ∩ Z
  let : Nonempty J := ⟨⟨_, a₀.val.property, q ⟨_, a₀.property, rfl⟩⟩⟩
  have ⟨O⟩ :=
    (Cardinal.le_def J I).mp
      ((Cardinal.mk_le_mk_of_subset (show J ⊆ Z from inter_subset_right)).trans
        (F.trans_eq Order.cof_eq_cardinalMk))
  have ⟨d, w, hd, R, M⟩ :=
    Ladder.PartialRouting.exists_disjoint_walks_to_target (L := L) (src :=
      ⟨val, val_injective⟩) (E.trans_eq U.symm) free (fun a => a.property) s (Function.invFun O)
      (Function.leftInverse_invFun O.injective).surjective P Y D
  -- Reroute inside the closed region and keep the original walks outside it.
  let x (a : A) (h : a.val ∉ Z) : X := ⟨a.val, a.property, fun hs => h (q hs)⟩
  let f (a : A) : Σ v, SimpleGraph.Walk G a.val v :=
    if h : _ then ⟨_, w ⟨a.val, a.property, h⟩⟩ else ⟨_, p (x a h)⟩
  have l (a : A) (h : a.val ∈ Z) : f a = ⟨_, w ⟨a.val, a.property, h⟩⟩ := dite_eq_left h
  have g (a : A) (h : a.val ∉ Z) : f a = ⟨_, p (x a h)⟩ := dite_eq_right h
  refine ⟨fun a => (f a).fst, fun a => (f a).snd, fun a => ?_, ?_⟩
  · grind
  · intro a c ne
    apply Set.disjoint_left.mpr
    intro z ha T
    have r (u : J) (t : X) (out : t.val ∉ Z) (m : z ∈ SimpleGraph.Walk.support (w u))
      (n : z ∈ SimpleGraph.Walk.support (p t)) :=
      out (old t z n (R u z m) (p t).start_mem_support)
    -- Expose the selected walks so their supports can be compared in the four cases.
    change z ∈ SimpleGraph.Walk.support (f a).snd at ha
    change z ∈ SimpleGraph.Walk.support (f c).snd at T
    by_cases h : a.val ∈ Z <;> by_cases k : c.val ∈ Z
    · rw [l a h] at ha
      rw [l c k] at T
      exact
        Set.disjoint_left.mp (M (fun e => ne (Subtype.ext (congrArg (fun t : J => t.val) e))))
          ha T
    · rw [l a h] at ha
      rw [g c k] at T
      exact r _ (x c k) k ha T
    · rw [g a h] at ha
      rw [l c k] at T
      exact r _ (x a h) h T ha
    · rw [g a h] at ha
      rw [g c k] at T
      exact
        Set.disjoint_left.mp (H (fun e => ne (Subtype.ext (congrArg (fun t : X => t.val) e))))
          ha T
end

end CardinalInduction
end Web
end PaperLib.Menger
end

end
