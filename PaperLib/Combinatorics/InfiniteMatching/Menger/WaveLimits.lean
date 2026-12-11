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

public import PaperLib.Combinatorics.InfiniteMatching.Menger.SingularCardinals
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose

/-!
# Maximal waves and limits of path families

The task is to remove a path from a prescribed source without losing freeness.
Waves in the graphs obtained by deleting vertices control which exits are available
when vertices are restored.

## Main definitions

* `roofAfter`
* `PathFamily.IsDominating`

## Main results

* `IsFree.hasRemovablePath`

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

section
open Set

open scoped Classical in
private lemma IsFree.hasRemovablePath_of_roofed_exits (t : IsFree G A B) (a : A)
    (d :
      ∀ T,
        Maximal (IsSafeRegion G A B a) T →
          Disjoint T B →
            ∃ F ⊆ T,
              a.val ∈ F ∧
                ∀ u ∈ T,
                  ∀ x ∉ T,
                    x ∉ A →
                      G.Adj u x →
                        ∃ (r : x ∉ F) (K : Set ↥(Fᶜ)),
                          IsWave (G.induce Fᶜ) (Set.preimage val A) (Set.preimage val B) K ∧
                            ⟨x, r⟩ ∈ roofSet (G.induce Fᶜ) (Set.preimage val B) K) :
    HasRemovablePath G A B a := by
  obtain safe | ⟨T, hm, hB, _⟩ := t.removablePath_or_maximal_safeRegion a
  · exact safe
  have ⟨F, l, ha, g⟩ := d T hm hB
  have ⟨L, i, o⟩ :=
    exists_waveEnd_greatest_roof (G.induce Fᶜ) (Set.preimage val A) (Set.preimage val B)
  have ⟨s, ⟨b, hb, p, _, v, only⟩, e⟩ :=
    exists_pathOption_avoiding_residual_roof t hB l ha hm.left.reachable hm.left.only i
  have ⟨u, n, x, f, q, m⟩ :=
    exists_exit_of_walk p hm.left.root (fun h => Set.disjoint_left.mp hB h hb)
  have k := v ▸ List.mem_toFinset.mpr m
  have ⟨_, K, w, j⟩ := g u n x f (fun r => f (only x k r ▸ hm.left.root)) q
  have ⟨_, c⟩ := (e x k).resolve_left f
  exact (c (o K w j)).elim

/-- These vertices reach targets only through the separator or the deleted set. -/
@[expose] def roofAfter (G : SimpleGraph V) (B D K : Set V) : Set V :=
  {x |
    ∀ b ∈ B,
      ∀ p : SimpleGraph.Walk G x b,
        (∀ z ∈ SimpleGraph.Walk.support p, z ∉ D) → ∃ z ∈ SimpleGraph.Walk.support p, z ∈ K}

lemma mem_roofAfter_iff {D K : Set V} (x : ↥(Dᶜ)) :
    x.val ∈ roofAfter G B D K ↔
      x ∈ roofSet (G.induce Dᶜ) (Set.preimage val B) (Set.preimage val K) := by
  constructor
  · intro h b hb w
    let e : G.induce Dᶜ ↪g G := SimpleGraph.Embedding.induce _
    have ⟨z, a, f⟩ :=
      h b.val hb (w.map e.toHom)
        (by
          intro z a
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ a)
          exact c.property)
    obtain ⟨v, d, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ a)
    exact ⟨v, d, f⟩
  · intro h b hb w ins
    have ⟨v, d, f⟩ := h _ hb (w.induce Dᶜ ins)
    exact ⟨v.val, val_mem_support_of_mem_induce d, f⟩

/-- A path family has greatest wave roof in the graph after deletion. -/
private structure DominatingWave (G : SimpleGraph V) (A B D : Set V) where
  /-- The paths avoid the deleted vertices and end on a separator. -/
  family : PathFamily G A
  valid : family.ValidAfter B D
  dominates :
    ∀ K,
      IsWave (G.induce Dᶜ) (Set.preimage val A) (Set.preimage val B) K →
        roofSet (G.induce Dᶜ) (Set.preimage val B) K ⊆ val ⁻¹' roofAfter G B D family.ends

open scoped Classical in
/-- Choose a wave whose roof contains every wave roof after deletion. -/
private def chooseDominatingWave (G : SimpleGraph V) (A B D : Set V) : DominatingWave G A B D :=
  Classical.choice
    (by
      -- Choose a wave with greatest roof in the graph after deletion.
      have ⟨K, w, dom⟩ :=
        exists_waveEnd_greatest_roof (G.induce Dᶜ) (Set.preimage val A) (Set.preimage val B)
      -- Lift its paths to G and test separation only on walks that avoid D.
      have ⟨W, a, eq⟩ :=
        (show ∃ W : PathFamily G A, W.ValidAfter B D ∧ W.ends = val '' K from
          by
          have ⟨b, q, hb, E, _, H, k⟩ := w
          let R := Dᶜ
          let L : Set V := val '' K
          have l (i : L) : ∃ j : K, j.val.val = i.val := by
            have ⟨y, t, m⟩ := i.property
            exact ⟨⟨y, t⟩, m⟩
          choose d m using l
          have inj : Function.Injective d := fun i j h =>
            Subtype.ext ((m i).symm.trans ((congrArg (fun y : K => y.val.val) h).trans (m j)))
          let e : G.induce R ↪g G := SimpleGraph.Embedding.induce _
          let p (i : L) := ((q (d i)).map e.toHom).copy rfl (m i)
          have c (i) :
            SimpleGraph.Walk.support (p i) = (SimpleGraph.Walk.support (q _)).map val :=
            (SimpleGraph.Walk.support_copy ..).trans (SimpleGraph.Walk.support_map ..)
          let W : PathFamily G A :=
            { ends := L, start := fun i => (b (d i)).val, walk := p, src := fun _ => hb _
              isPath := fun i =>
                (SimpleGraph.Walk.isPath_copy _ _ _).mpr ((E (d i)).map e.injective)
              disjoint := by
                intro i j o
                apply Set.disjoint_left.mpr
                intro z hi F
                obtain ⟨u, C, rfl⟩ := List.mem_map.mp (c i ▸ hi)
                have ⟨v, x, m⟩ := List.mem_map.mp (c j ▸ F)
                exact Set.disjoint_left.mp (H (inj.ne o)) C (Subtype.ext m ▸ x) }
          refine ⟨W, ⟨?_, ?_⟩, rfl⟩
          · apply Set.disjoint_left.mpr
            rintro z ⟨i, n⟩
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp (c i ▸ n)
            exact v.property
          · intro a ha b hb w avoid
            let r := w.induce R avoid
            have ⟨z, n, I⟩ := k _ ha _ hb _ r.toPath.property
            exact
              ⟨z.val, val_mem_support_of_mem_induce (r.support_toPath_subset_support n), z, I,
                rfl⟩)
      refine ⟨⟨W, a, fun S wave x hx => (mem_roofAfter_iff x).mpr ?_⟩⟩
      have b : (val ⁻¹' W.ends) = K := by rw [eq, Set.preimage_image_eq _ val_injective]
      rw [b]
      exact dom S wave hx)

/-- The roof includes the deleted vertices and those cut off by the endpoints. -/
private abbrev DominatingWave.roof {D : Set V} (r : DominatingWave G A B D) :=
  roofAfter G B D r.family.ends

private lemma DominatingWave.carrier_subset_roof {D : Set V} (r : DominatingWave G A B D) :
    r.family.carrier ⊆ r.roof := by
  intro x a
  let v : ↥(Dᶜ) := ⟨x, Set.disjoint_left.mp r.valid.left a⟩
  exact (mem_roofAfter_iff v).mpr ((PathFamily.isWaveEnd_induce_compl r.valid).right v a)

private lemma DominatingWave.roof_mono_of_disjoint {D E : Set V} (s : DominatingWave G A B D)
    (t : DominatingWave G A B E) (c : D ⊆ E) (d : Disjoint s.family.carrier E) :
    s.roof ⊆ t.roof := by
  intro x f
  by_cases e : x ∈ E
  · exact fun _ _ w avoid => (avoid _ w.start_mem_support e).elim
  exact
    t.dominates _
      (PathFamily.isWaveEnd_induce_compl (PathFamily.validAfter_of_subset s.valid c d)).left
      ((mem_roofAfter_iff ⟨x, e⟩).mp
        (fun b hb p avoid => f b hb p (fun z hz hd => avoid z hz (c hd))))

/-- Deleting a union is equivalent to deleting the two sets in succession. -/
private def deleteUnionIso (G : SimpleGraph V) (D E : Set V) :
    G.induce (D ∪ E)ᶜ ≃g (G.induce Dᶜ).induce (Set.preimage val E)ᶜ := by
  let R := (D ∪ E)ᶜ
  let S := (val ⁻¹' E : Set ↥(Dᶜ))ᶜ
  exact
    ⟨({ toFun := fun v => ⟨⟨v.val, fun h => v.property (Or.inl h)⟩, fun h => v.property (Or.inr h)⟩
        invFun := fun v => ⟨v.val.val, fun h => h.elim v.val.property v.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }), Iff.rfl⟩

private lemma unhinderedAfter_delete_iff_union {D E : Set V} :
    IsFreeAfterDeleting (G.induce Dᶜ) (Set.preimage val A) (Set.preimage val B)
        (Set.preimage val E) ↔
      IsFreeAfterDeleting G A B (D ∪ E) := by
  let a := deleteUnionIso G D E
  exact ⟨fun h => IsFree.preimage_iso h a, fun h => IsFree.preimage_iso h a.symm⟩

private lemma DominatingWave.mem_roof_of_finite_obstruction {D F T : Set V} {a : Set V}
    (c : ∀ E ⊆ T, a ⊆ E → E.Finite → IsFreeAfterDeleting G A B E) (r : Disjoint (T \ a) A)
    (s : DominatingWave G A B D) (n : D ⊆ T) (d : D.Finite) (q : F ⊆ T) (i : F.Finite)
    (ha : a ⊆ F) {x : V} (p : x ∉ T) (o : ¬IsFreeAfterDeleting G A B (insert x F))
    (b : F ⊆ s.roof) : x ∈ s.roof := by
  let H := G.induce Dᶜ
  let X : Set ↥(Dᶜ) := Set.preimage val A
  let E : Set ↥(Dᶜ) := Set.preimage val F
  let v : ↥(Dᶜ) := ⟨x, fun h => p (n h)⟩
  have m : v ∉ E := fun h => p (q h)
  have e :=
    not_unhinderedAfter_union_finite o _ d.sdiff
      (Set.disjoint_left.mpr fun z hz hA =>
        Set.disjoint_left.mp r ⟨n hz.left, fun h => hz.right (ha h)⟩ hA)
  have l : insert x F ∪ (D \ F) = D ∪ insert x F := by
    ext
    simp
    tauto
  rw [l] at e
  have j : ¬IsFreeAfterDeleting H X (Set.preimage val B) (insert v E) := by
    intro h
    apply e
    apply unhinderedAfter_delete_iff_union.mp
    have eq : (val ⁻¹' insert x F) = insert v E := by grind (splits := 4)
    rw [eq]
    exact h
  have ⟨K, k, g⟩ :=
    (unhinderedAfter_delete_iff_union.mpr
          (c _ (Set.union_subset n q) (ha.trans Set.subset_union_right)
            (d.union i))).exists_waveEnd_of_not_removable
      _ (fun h => j ((unhinderedAfter_singleton_iff_insert m).mp h))
  have a := (PathFamily.isWaveEnd_induce_compl s.valid).left
  have f : E ⊆ roofSet H (Set.preimage val B) (val ⁻¹' s.family.ends) := fun z hz =>
    (mem_roofAfter_iff z).mp (b hz)
  have mem : v ∈ val ⁻¹' s.family.ends ∪ (E ∪ val '' K) := Or.inr (Or.inr ⟨_, k, rfl⟩)
  exact
    s.dominates _ (a.join_of_added_sources f (isWaveEnd_union_of_delete g))
      (roof_subset_roof_essential (subset_roof mem))

open scoped Classical in
private lemma exists_wave_covering_obstructions_in_countable_set {T X Q b : Set V}
    (k : ∀ E ⊆ T, b ⊆ E → E.Finite → IsFreeAfterDeleting G A B E) (U : Disjoint (T \ b) A)
    (sub : X ⊆ T) (ha : b ⊆ X) (bf : b.Finite) (hc : X.Countable)
    (u :
      ∀ D ⊆ X,
        D.Finite → b ⊆ D → ∀ W : PathFamily G A, W.ValidAfter B D → Disjoint W.carrier Q) :
    ∃ R ⊆ X,
      b ⊆ R ∧
        ∃ K,
          IsWave (G.induce (Q ∪ R)ᶜ) (Set.preimage val A) (Set.preimage val B) K ∧
            ∀ x ∉ T,
              ∀ (N : x ∉ Q ∪ R),
                ∀ F ⊆ X,
                  F.Finite →
                    b ⊆ F →
                      ¬IsFreeAfterDeleting G A B (insert x F) →
                        ⟨x, N⟩ ∈ roofSet (G.induce (Q ∪ R)ᶜ) (Set.preimage val B) K := by
  rcases X.eq_empty_or_nonempty with eq | ne
  · subst X
    let s := chooseDominatingWave G A B ∅
    let t := chooseDominatingWave G A B (Q ∪ ∅)
    refine
      ⟨∅, Subset.rfl, ha, _, (PathFamily.isWaveEnd_induce_compl t.valid).left,
        fun x N O F hf fin hb L => ?_⟩
    exact
      (mem_roofAfter_iff ⟨x, O⟩).mp
        ((s.roof_mono_of_disjoint t (Set.empty_subset _)
            (Set.disjoint_union_right.mpr
              ⟨u _ Subset.rfl Set.finite_empty ha _ s.valid, s.valid.left⟩))
          (s.mem_roof_of_finite_obstruction k U (Set.empty_subset _) Set.finite_empty
            (hf.trans sub) fin hb N L (hf.trans (Set.empty_subset _))))
  have := hc.to_subtype
  have : Nonempty X := ne.to_subtype
  have ⟨f, C⟩ := exists_surjective_nat X
  -- Delete a vertex only if the current roof does not already cover it.
  let D : ℕ → Set V :=
    Nat.rec b
      (fun n d =>
        if (f n).val ∈ (chooseDominatingWave G A B d).roof then d else insert (f n).val d)
  let a (n) := chooseDominatingWave G A B (D n)
  have c (n) : D (n + 1) = if (f n).val ∈ (a n).roof then D n else insert (f n).val (D n) := rfl
  have v : Monotone D :=
    monotone_nat_of_le_succ
      (fun n => by
        rw [c]
        split <;> simp)
  have ins (n) : D n ⊆ X := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [c]
      split
      · exact ih
      · exact Set.insert_subset (f n).property ih
  have finite (n) : (D n).Finite := by
    induction n with
    | zero => exact bf
    | succ n ih =>
      rw [c]
      split
      · exact ih
      · exact ih.insert _
  have l (n) {z} (J : z ∈ D (n + 1)) (P : z ∈ (a n).roof) : z ∈ D n := by
    rw [c] at J
    split at J
    · exact J
    · grind
  -- New deletions avoid the old paths, so the successive roofs are nested.
  have e :=
    monotone_nat_of_le_succ
      (fun n =>
        (a n).roof_mono_of_disjoint (a (n + 1)) (v n.le_succ)
          (Set.disjoint_left.mpr fun _ M J =>
            Set.disjoint_left.mp (a n).valid.left M (l n J ((a n).carrier_subset_roof M))))
  have o (n m : ℕ) (le : n ≤ m) {z} (P : z ∈ (a n).roof) : z ∈ D m → z ∈ D n := by
    induction m, le using Nat.le_induction with
    | base => exact id
    | succ m h ih => exact fun h' => ih (l m h' (e h P))
  -- At the union of the deletions a single dominating roof contains every earlier roof.
  let R := ⋃ n, D n
  let g := chooseDominatingWave G A B (Q ∪ R)
  have w (n) : (a n).roof ⊆ g.roof := by
    apply
      (a n).roof_mono_of_disjoint g ((Set.subset_iUnion D n).trans Set.subset_union_right)
    apply Set.disjoint_left.mpr
    intro z M J
    rcases J with h | h
    · exact
        Set.disjoint_left.mp (u _ (ins n) (finite n) (v (Nat.zero_le n)) _ (a n).valid) M h
    · have ⟨m, hm⟩ := Set.mem_iUnion.mp h
      exact
        Set.disjoint_left.mp (a n).valid.left M
          (o n _ (le_max_left ..) ((a n).carrier_subset_roof M) (v (le_max_right ..) hm))
  refine
    ⟨R, Set.iUnion_subset ins, Set.subset_iUnion D 0, _,
      (PathFamily.isWaveEnd_induce_compl g.valid).left, ?_⟩
  intro x N O F S ff Z L
  -- Finiteness puts all vertices of the obstruction into one stage of the increasing roofs.
  have r : ∃ n, F ⊆ (a n).roof := by
    have : ∀ z ∈ F, ∃ n, z ∈ (a n).roof := fun z J =>
      (by
        have ⟨n, eq⟩ := C ⟨z, S J⟩
        have Y : (f n).val = z := congrArg val eq
        by_cases h : (f n).val ∈ (a n).roof
        · exact ⟨n, Y ▸ h⟩
        exact
          ⟨n + 1, fun _ _ p avoid =>
            (avoid z p.start_mem_support
                (by
                  rw [c, ite_eq_right h, Y]
                  exact Set.mem_insert _ _)).elim⟩)
    clear L Z S
    induction F, ff using Set.Finite.induction_on with
    | empty => exact ⟨0, Set.empty_subset _⟩
    | @insert z F _ _ ih =>
      have ⟨i, hi⟩ := this z (Set.mem_insert _ _)
      have ⟨j, hj⟩ := ih (fun t ht => this t (Or.inr ht))
      exact ⟨_, Set.insert_subset (e (le_max_left ..) hi) (hj.trans (e (le_max_right ..)))⟩
  have ⟨n, hn⟩ := r
  exact
    (mem_roofAfter_iff ⟨x, O⟩).mp
      (w n
        ((a n).mem_roof_of_finite_obstruction k U ((ins n).trans sub) (finite n)
          (S.trans sub) ff Z N L hn))

private lemma PathFamily.ExtendsOutsideRoof.trans {S T U : Set V} {P : PathFamily G S}
    {W : PathFamily G T} {N : PathFamily G U} (h : P.ExtendsOutsideRoof W B)
    (d : W.ExtendsOutsideRoof N B) (a : roofSet G B P.ends ⊆ roofSet G B W.ends) :
    P.ExtendsOutsideRoof N B := by
  intro j
  rcases d j with all | ⟨k, l, eq, fresh⟩
  · grind
  rcases h k with all | ⟨i, m, old, away⟩
  · grind
  · grind

open scoped Classical in
private lemma PathFamily.exists_extension_by_new_sources {S : Set V} (W : PathFamily G A)
    (g : A ⊆ roofSet G B W.ends) (k : A ⊆ S) :
    ∃ P : PathFamily G S,
      S ⊆ roofSet G B P.ends ∧
        P.ends = W.ends ∪ (S \ roofSet G B W.ends) ∧
          (∀ i : W.ends,
              ∃ h : i.val ∈ P.ends,
                SimpleGraph.Walk.support (P.walk ⟨i.val, h⟩) =
                  SimpleGraph.Walk.support (W.walk i)) ∧
            W.ExtendsOutsideRoof P B := by
  -- Add trivial paths only for new sources outside the old roof.
  let J := W.ends ∪ (S \ roofSet G B W.ends)
  let a (j : J) := if h : j.val ∈ W.ends then W.start ⟨j.val, h⟩ else j.val
  let w (j : J) : SimpleGraph.Walk G (a j) j.val :=
    if h : j.val ∈ W.ends then (W.walk ⟨j.val, h⟩).copy (by simp [a, h]) rfl
    else SimpleGraph.Walk.nil.copy (by simp [a, h]) rfl
  have d (j : J) (h : j.val ∈ W.ends) :
    SimpleGraph.Walk.support (w j) = SimpleGraph.Walk.support (W.walk ⟨j.val, h⟩) := by
    simp [w, h, SimpleGraph.Walk.support_copy]
  have mem (j : J) {z} (l : z ∈ SimpleGraph.Walk.support (w j)) :
    (∃ h : j.val ∈ W.ends, z ∈ SimpleGraph.Walk.support (W.walk ⟨j.val, h⟩)) ∨
      (z = j.val ∧ z ∉ roofSet G B W.ends) := by
    by_cases h : j.val ∈ W.ends
    · exact Or.inl ⟨h, d j h ▸ l⟩
    · have eq : z = j.val := by simpa [w, h, SimpleGraph.Walk.support_copy] using l
      exact Or.inr ⟨eq, eq ▸ (j.property.resolve_left h).right⟩
  refine
    ⟨({ ends := J, start := a, walk := w
        src := fun j => by
          by_cases h : j.val ∈ W.ends
          · simpa [a, h] using k (W.src ⟨j.val, h⟩)
          · grind
        isPath := fun j => by
          by_cases h : j.val ∈ W.ends
          · simpa [w, h] using W.isPath ⟨j.val, h⟩
          · simp [w, h]
        disjoint := by
          intro i j ne
          apply Set.disjoint_left.mpr
          intro z hi n
          rcases mem i hi with ⟨ki, pi⟩ | ⟨ei, ri⟩ <;>
            rcases mem j n with ⟨kj, pj⟩ | ⟨ej, rj⟩
          · exact
              Set.disjoint_left.mp
                (W.disjoint
                  (fun e => ne (Subtype.ext (congrArg (fun z : W.ends => z.val) e))))
                pi pj
          · exact
              rj
                (mem_roof_of_mem_wave_path W.src W.isPath W.disjoint
                  (fun _ h _ hb p _ => g h _ hb p) _ pi)
          · exact
              ri
                (mem_roof_of_mem_wave_path W.src W.isPath W.disjoint
                  (fun _ h _ hb p _ => g h _ hb p) _ pj)
          · exact ne (Subtype.ext (ei.symm.trans ej)) }),
      ?_, rfl, fun i => ⟨Or.inl i.property, d _ i.property⟩,
      (by
        intro j
        by_cases h : j.val ∈ W.ends
        · exact Or.inr ⟨⟨j.val, h⟩, [], (d j h).trans (List.append_nil _).symm, by simp⟩
        · grind)⟩
  -- Each new source is cut either by an old endpoint or by the source itself.
  intro u m b hb r
  by_cases c : u ∈ roofSet G B W.ends
  · have ⟨z, l, o⟩ := c b hb r
    exact ⟨z, l, Or.inl o⟩
  · exact ⟨u, r.start_mem_support, Or.inr ⟨m, c⟩⟩

open scoped Classical in
private lemma IsWave.enlarge_sources {K S : Set V} (a : IsWave G A B K) (d : A ⊆ S) :
    IsWave G S B (K ∪ (S \ roofSet G B K)) := by
  have ⟨s, p, i, j, _, k, e⟩ := a
  let W : PathFamily G A := ⟨K, s, p, i, j, k⟩
  have f : A ⊆ roofSet G B W.ends := by
    intro u h b hb r
    have ⟨z, g, l⟩ := e u h b hb _ r.toPath.property
    exact ⟨z, r.support_toPath_subset_support g, l⟩
  have ⟨P, c, eq, _⟩ := W.exists_extension_by_new_sources f d
  exact eq ▸ P.isWaveEnd c

lemma exists_essential_dominating_wave (G : SimpleGraph V) (S B : Set V) :
    ∃ K,
      IsWave G S B K ∧
        K ⊆ essential G B K ∧
          ∀ A ⊆ S,
            ∀ L,
              IsWave G A B L →
                roofSet G B L ⊆ roofSet G B K ∧ roofSet G B L \ L ⊆ roofSet G B K \ K := by
  have ⟨T, f, d⟩ := exists_waveEnd_greatest_roof G S B
  let K := essential G B (T ∪ T)
  have c : roofSet G B T ⊆ roofSet G B K := by
    intro z e
    exact roof_subset_roof_essential (S := T ∪ T) (by simpa using e)
  refine
    ⟨K, f.join f, fun _ h =>
      ⟨h, h.right.imp (fun b hb => ⟨hb.left, hb.right.choose, fun v m n =>
        hb.right.choose_spec v m n.left⟩)⟩,
      fun A hA L w => ?_⟩
  have a : roofSet G B L ⊆ roofSet G B K := by
    intro z e
    apply c (d _ (w.enlarge_sources hA) ?_)
    intro b hb p
    have ⟨u, g, h⟩ := e b hb p
    exact ⟨u, g, Or.inl h⟩
  exact ⟨a, roof_sdiff_subset_of_essential a⟩

private lemma PathFamily.exists_limit_nat {S : ℕ → Set V} (W : ∀ n, PathFamily G (S n))
    (q : ∀ n, S n ⊆ roofSet G B (W n).ends) (o : Monotone fun n => roofSet G B (W n).ends)
    (l :
      ∀ n z (h : z ∈ (W n).ends) (x : z ∈ (W (n + 1)).ends),
        SimpleGraph.Walk.support ((W n).walk ⟨z, h⟩) =
          SimpleGraph.Walk.support ((W (n + 1)).walk ⟨z, x⟩)) :
    ∃ P : PathFamily G (⋃ n, S n),
      (⋃ n, S n) ⊆ roofSet G B P.ends ∧
        (∀ n, roofSet G B (W n).ends ⊆ roofSet G B P.ends) ∧
          (∀ j : P.ends,
              ∃ n,
                ∀ m ≥ n,
                  ∃ h : j.val ∈ (W m).ends,
                    SimpleGraph.Walk.support (P.walk j) =
                      SimpleGraph.Walk.support ((W m).walk ⟨j.val, h⟩)) ∧
            P.ends = essential G B (⋃ n, (W n).ends) := by
  let K := essential G B (⋃ i, (W i).ends)
  have later {z} (e : z ∈ K) {i j} (hi : z ∈ (W i).ends) (le : i ≤ j) : z ∈ (W j).ends := by
    have ⟨_, b, hb, p, only⟩ := e
    have ⟨x, m, k⟩ := o le (subset_roof hi) b hb p
    exact only x m (Set.mem_iUnion.mpr ⟨j, k⟩) ▸ k
  have ⟨P, c, d, f, _, eq⟩ :=
    PathFamily.exists_limit_family W (· ≤ ·) le_total
      (fun i j => ⟨_, le_max_left .., le_max_right ..⟩) q (fun _ _ h => o h)
      (fun (i j : ℕ) (le : i ≤ j) z (e : z ∈ K) (a : z ∈ (W i).ends) (b : z ∈ (W j).ends) =>
        by
        induction j, le using Nat.le_induction with
        | base => rfl
        | succ j le ih => exact (ih (later e a le)).trans (l j z _ _))
  refine ⟨P, c, d, fun j => ?_, eq⟩
  have e := (congrArg (j.val ∈ ·) eq).mp j.property
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp e.left
  exact ⟨i, fun m le => ⟨later e hi le, (f m j.val _ j.property).symm⟩⟩

/-- These vertices lie on paths meeting the specified vertex set. -/
private def PathFamily.through (W : PathFamily G A) (X : Set V) : Set V :=
  {z |
    ∃ i,
      z ∈ SimpleGraph.Walk.support (W.walk i) ∧
        ∃ x ∈ X, x ∈ SimpleGraph.Walk.support (W.walk i)}

private lemma PathFamily.countable_through {X : Set V} (W : PathFamily G A) (d : X.Countable) :
    (W.through X).Countable := by
  have := d.to_subtype
  have c (x : X) :
    ({i : W.ends | x.val ∈ SimpleGraph.Walk.support (W.walk i)}).Subsingleton :=
    fun i hi j hj =>
    Classical.byContradiction (fun ne => Set.disjoint_left.mp (W.disjoint ne) hi hj)
  apply
    (countable_iUnion
        (fun (x : X) =>
          (c x).countable.biUnion
            (fun i _ => (SimpleGraph.Walk.support (W.walk i)).finite_toSet.countable))).mono
  rintro z ⟨i, hi, x, hx, hxi⟩
  exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_iUnion₂.mpr ⟨i, hxi, hi⟩⟩

/-- A wave dominates waves obtained by adding subsets of a countable source set. -/
private structure CountableExtension (G : SimpleGraph V) (A B T : Set V) where
  /-- The extra sources form a countable subset of the allowed vertices. -/
  added : Set V
  sub : added ⊆ T
  small : added.Countable
  /-- The paths start in the enlarged source set. -/
  family : PathFamily G (A ∪ added)
  cut : A ∪ added ⊆ roofSet G B family.ends
  dominates :
    ∀ D ⊆ added, ∀ L, IsWave G (A ∪ D) B L → roofSet G B L ⊆ roofSet G B family.ends

open scoped Classical in
private lemma CountableExtension.exists_of_countable {T X : Set V} (a : X ⊆ T) (j : X.Countable) :
    ∃ r : CountableExtension G A B T, r.added = X := by
  have ⟨K, w, _, d⟩ := exists_essential_dominating_wave G (A ∪ X) B
  have ⟨s, p, g, h, _, i, c⟩ := w
  refine
    ⟨⟨X, a, j, ⟨K, s, p, g, h, i⟩, ?_, fun _ hD L wL =>
        (d _ (Set.union_subset_union_right _ hD) L wL).left⟩,
      rfl⟩
  intro u f b hb p
  have ⟨z, e, k⟩ := c u f b hb _ p.toPath.property
  exact ⟨z, p.support_toPath_subset_support e, k⟩

private lemma CountableExtension.exists_extension_of_countable {T X : Set V}
    (r : CountableExtension G A B T) (le : r.added ⊆ X) (f : X ⊆ T) (u : X.Countable) :
    ∃ t : CountableExtension G A B T,
      t.added = X ∧
        roofSet G B r.family.ends ⊆ roofSet G B t.family.ends ∧
          ∀ z (h : z ∈ r.family.ends) (l : z ∈ t.family.ends),
            SimpleGraph.Walk.support (r.family.walk ⟨z, h⟩) =
              SimpleGraph.Walk.support (t.family.walk ⟨z, l⟩) := by
  have ⟨P, cut, _, g, _⟩ :=
    r.family.exists_extension_by_new_sources r.cut (Set.union_subset_union_right A le)
  have ⟨L, m, _, i⟩ := exists_essential_dominating_wave G (A ∪ X) B
  have ⟨N, eq, d, _⟩ := P.exists_extension_to_essential_union cut m cut
  have a (D) (x : D ⊆ X) (K) (n : IsWave G (A ∪ D) B K) :
    roofSet G B K ⊆ roofSet G B N.ends :=
    (i _ (Set.union_subset_union_right A x) K n).left.trans
      (by
        rw [eq]
        intro z j
        apply roof_subset_roof_essential
        intro b hb p
        have ⟨v, k, o⟩ := j b hb p
        exact ⟨v, k, Or.inr o⟩)
  refine
    ⟨⟨X, f, u, N,
        (cut.trans
          (by
            rw [eq]
            intro z j
            apply roof_subset_roof_essential
            intro b hb p
            have ⟨v, k, w⟩ := j b hb p
            exact ⟨v, k, Or.inl w⟩)),
        a⟩,
      rfl, a _ le _ (r.family.isWaveEnd r.cut), fun z h l => ?_⟩
  have ⟨q, s⟩ := g ⟨z, h⟩
  exact s.symm.trans (d z q l)

/-- Adding countably many sources puts the vertex in a wave roof off its ends. -/
private def StrictlyRoofed (G : SimpleGraph V) (A B T : Set V) (v : V) : Prop :=
  ∃ X ⊆ T, X.Countable ∧ ∃ K, IsWave G (A ∪ X) B K ∧ v ∈ roofSet G B K \ K

open scoped Classical in
private lemma exists_countable_closed_source_extension {T Y : Set V} (F : V → Set V)
    (C : ∀ y ∈ Y, F y ⊆ T) (f : ∀ y ∈ Y, (F y).Countable)
    (l : ∀ y ∈ Y, ∃ L, IsWave G (A ∪ F y) B L ∧ y ∈ roofSet G B L) {y : V} (U : y ∈ Y) :
    ∃ X ⊆ T,
      X.Countable ∧
        ∃ P : PathFamily G (A ∪ X),
          A ∪ X ⊆ roofSet G B P.ends ∧
            y ∈ roofSet G B P.ends ∧
              (∀ z ∈ P.through X, z ∈ Y → F z ⊆ X) ∧
                (∀ z ∈ P.through X, z ∈ T → z ∈ X) ∧
                  ∀ t ∈ X, StrictlyRoofed G A B T t → t ∈ roofSet G B P.ends \ P.ends := by
  let a := StrictlyRoofed G A B T
  let O (t : V) := if h : a t then h.choose else ∅
  have x (t) : O t ⊆ T := by grind (splits := 4)
  let c (r : CountableExtension G A B T) := r.family.through r.added
  -- Close the sources under encountered vertices and the sets witnessing their roof conditions.
  let Q (r : CountableExtension G A B T) :=
    r.added ∪ (c r ∩ T) ∪ (⋃ z ∈ c r ∩ Y, F z) ∪ ⋃ t ∈ r.added, O t
  have g (r) : r.added ⊆ Q r := fun _ h => Or.inl (Or.inl (Or.inl h))
  have ⟨D, w⟩ :=
    CountableExtension.exists_of_countable (G := G) (A := A) (B := B) (C y U) (f y U)
  choose next size grows keeps using fun r : CountableExtension G A B T =>
    r.exists_extension_of_countable (g r)
      ((Set.union_subset
        (Set.union_subset (Set.union_subset r.sub inter_subset_right)
          (iUnion₂_subset (fun z R => C z R.right)))
        (iUnion₂_subset (fun t _ => x t))))
      ((by
        have hc := r.family.countable_through r.small
        exact
          (((r.small.union (hc.mono Set.inter_subset_left)).union
                ((hc.mono Set.inter_subset_left).biUnion (fun z R => f z R.right))).union
            (r.small.biUnion
              (fun t _ =>
                (by
                  by_cases h : a t
                  · simpa [O, h] using h.choose_spec.right.left
                  · simp [O, h]))))))
  -- Iterate countably often, taking the limit of the compatible path families.
  let r : ℕ → CountableExtension G A B T := Nat.rec D (fun _ s => next s)
  have I : Monotone fun n => (r n).added := monotone_nat_of_le_succ (fun n => size _ ▸ g _)
  let X := ⋃ n, (r n).added
  have eq : (⋃ n, A ∪ (r n).added) = A ∪ X := by simp [X, union_iUnion]
  have ⟨P, N, k, u, M⟩ :=
    PathFamily.exists_limit_nat (fun n => (r n).family) (fun n => (r n).cut)
      (monotone_nat_of_le_succ (fun n => grows _)) (fun n => keeps _)
  let W : PathFamily G (A ∪ X) :=
    ⟨P.ends, P.start, P.walk, fun i => eq ▸ P.src i, P.isPath, P.disjoint⟩
  -- Every limit path meeting X already meets an added source at a common finite stage.
  have b {z} (h : z ∈ W.through X) : ∃ n, z ∈ c (r n) := by
    obtain ⟨j, hj, t, ht, J⟩ := h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
    obtain ⟨n, hn⟩ := u j
    let m := max i n
    obtain ⟨hm, he⟩ := hn m (le_max_right ..)
    exact ⟨m, _, he ▸ hj, t, I (le_max_left ..) hi, he ▸ J⟩
  have ⟨L, S, H⟩ := l y U
  refine
    ⟨X, Set.iUnion_subset (fun n => (r n).sub), countable_iUnion (fun n => (r n).small), W,
      fun _ h => N (eq.symm ▸ h), k 0 ((r 0).dominates _ w.ge _ S H), ?_, ?_, ?_⟩
  · intro z R hY v Z
    have ⟨n, h⟩ := b R
    exact Set.mem_iUnion.mpr ⟨n + 1, size _ ▸ Or.inl (Or.inr (mem_iUnion₂.mpr ⟨z, ⟨h, hY⟩, Z⟩))⟩
  · intro z R hT
    have ⟨n, h⟩ := b R
    exact Set.mem_iUnion.mpr ⟨n + 1, size _ ▸ Or.inl (Or.inl (Or.inr ⟨h, hT⟩))⟩
  · intro t ht h
    have ⟨n, hn⟩ := Set.mem_iUnion.mp ht
    have ⟨L, S, hr⟩ := h.choose_spec.right.right
    have dom :=
      ((r (n + 1)).dominates _
            (fun v Z =>
              size _ ▸
                Or.inr
                  (mem_iUnion₂.mpr
                    ⟨t, hn, show v ∈ O t from by simpa [O, show a t from h] using Z⟩))
            _ S).trans
        (k (n + 1))
    -- In the limit family W the endpoints are precisely those inherited from P.
    change t ∈ roofSet G B P.ends \ P.ends
    rw [M] at dom ⊢
    exact roof_sdiff_subset_of_essential dom hr

lemma exists_start_after_delete {D T : Set V} (u : IsFreeAfterDeleting G A B D) (s : T → V)
    (p : ∀ i : T, SimpleGraph.Walk G (s i) i.val) (K : ∀ i, s i ∈ A) (M : ∀ i, (p i).IsPath)
    (clean :
      ∀ i,
        (∀ v ∈ (SimpleGraph.Walk.support (p i)).tail, v ∉ A) ∧
          ∀ v ∈ (SimpleGraph.Walk.support (p i)).dropLast, v ∉ B)
    (Ae : DisjointWalks p)
    (cut :
      ∀ a ∈ A,
        ∀ b ∈ B,
          ∀ q : SimpleGraph.Walk G a b, q.IsPath → ∃ v ∈ SimpleGraph.Walk.support q, v ∈ T)
    (away : ∀ i : T, i.val ∉ D → ∀ z ∈ SimpleGraph.Walk.support (p i), z ∉ D) {x : V}
    (H : x ∈ A) (o : x ∉ D) : ∃ i : T, i.val ∉ D ∧ s i = x := by
  -- Keep only surviving endpoints and induce their entire paths on the complement of D.
  let R := Dᶜ
  let I := (val ⁻¹' T : Set R)
  let c (i : I) : T := ⟨i.val.val, i.property⟩
  let q (i : I) := (p (c i)).induce R (away _ i.val.property)
  have y (i : I) :
    (SimpleGraph.Walk.support (q i)).map val = SimpleGraph.Walk.support (p _) :=
    (SimpleGraph.Walk.support_map (f := (SimpleGraph.Embedding.induce (G := G) R).toHom)
          _).symm.trans
      (congrArg SimpleGraph.Walk.support ((p (c i)).map_induce _))
  -- Freeness in the induced graph gives a surviving path starting at the prescribed source.
  have ⟨i, eq⟩ :=
    (u.exists_start_eq_of_wave _ val q (fun i => K _)
        (fun i => isPath_induce_of_support (M _) _)
        (by
          intro i
          have m := congrArg List.tail (y i)
          have n := congrArg List.dropLast (y i)
          rw [← List.map_tail] at m
          rw [← List.map_dropLast] at n
          exact
            ⟨fun z w => (clean _).left z.val (m ▸ List.mem_map.mpr ⟨z, w, rfl⟩), fun z w =>
              (clean _).right z.val (n ▸ List.mem_map.mpr ⟨z, w, rfl⟩)⟩)
        (by
          intro i j ne
          exact
            Set.disjoint_left.mpr fun z hi hj =>
              Set.disjoint_left.mp
                (Ae
                  (show c i ≠ c j from fun e =>
                    ne (Subtype.ext (Subtype.ext (congrArg (fun t : T => t.val) e)))))
                (val_mem_support_of_mem_induce hi) (val_mem_support_of_mem_induce hj))
        (by
          intro a ha b hb r L
          let e : G.induce R ↪g G := SimpleGraph.Embedding.induce _
          have ⟨z, w, E⟩ := cut _ ha _ hb (r.map e.toHom) (L.map e.injective)
          obtain ⟨v, J, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ w)
          exact ⟨v, J, ⟨v, E⟩, rfl⟩))
      ⟨x, o⟩ H
  exact ⟨c i, i.val.property, congrArg val eq⟩

private lemma IsWave.not_unhinderedAfter_singleton {K : Set V} (w : IsWave G A B K) {x : V}
    (L : x ∈ K) (J : x ∉ A) : ¬IsFreeAfterDeleting G A B { x } := by
  intro o
  have ⟨s, p, E, M, C, F, cut⟩ := w
  let k : K := ⟨x, L⟩
  have ⟨i, off, eq⟩ :=
    exists_start_after_delete o s p E M C F cut
      (fun (i : K) (off : i.val ∉ ({ x } : Set V)) z
          (m : z ∈ SimpleGraph.Walk.support (p i)) =>
        by
        rintro rfl
        exact
          Set.disjoint_left.mp
            (F (show i ≠ k from fun e => off (Set.mem_singleton_iff.mpr (congrArg val e)))) m
            (p k).end_mem_support)
      (E k) (fun e => J (Set.mem_singleton_iff.mp e ▸ E k))
  exact
    Set.disjoint_left.mp
      (F (show i ≠ k from fun e => off (Set.mem_singleton_iff.mpr (congrArg val e))))
      (p i).start_mem_support
      ((congrArg (· ∈ SimpleGraph.Walk.support (p k)) eq).mpr (p k).start_mem_support)

private lemma strictlyRoofed_of_mem_carrier {T D : Set V} (k : Disjoint T A)
    (i : ∀ E ⊆ T, E.Finite → IsFreeAfterDeleting G A B E) (m : D ⊆ T) (j : D.Finite)
    (W : PathFamily G A) (a : W.ValidAfter B D) {v} (n : v ∈ T) (g : v ∈ W.carrier) :
    StrictlyRoofed G A B T v := by
  have e := Set.disjoint_left.mp a.left g
  have ⟨w, f⟩ := PathFamily.isWaveEnd_induce_compl a
  have c : ⟨v, e⟩ ∉ val ⁻¹' W.ends := fun h =>
    w.not_unhinderedAfter_singleton h (Set.disjoint_left.mp k n)
      ((unhinderedAfter_singleton_iff_insert e).mpr
        (i _ (Set.insert_subset n m) (j.insert _)))
  refine ⟨D, m, j.countable, _, isWaveEnd_union_of_delete w, ?_, ?_⟩
  · intro b hb p
    by_cases h : ∃ z ∈ SimpleGraph.Walk.support p, z ∈ D
    · grind
    have ins z (l : z ∈ SimpleGraph.Walk.support p) : z ∈ Dᶜ := fun hd => h ⟨z, l, hd⟩
    have ⟨z, l, o⟩ := f ⟨v, e⟩ g ⟨b, ins _ p.end_mem_support⟩ hb (p.induce Dᶜ ins)
    exact ⟨z.val, val_mem_support_of_mem_induce l, Or.inr ⟨z, o, rfl⟩⟩
  · rintro (d | ⟨z, l, eq⟩)
    · exact e d
    · grind

private lemma isWaveEnd_preimage_iso {U : Type z} {H : SimpleGraph U} (e : G ≃g H) {A B K : Set U}
    (f : IsWave H A B K) : IsWave G (e ⁻¹' A) (e ⁻¹' B) (e ⁻¹' K) := by
  have ⟨s, p, n, _, _, q, k⟩ := f
  let c (i : (e ⁻¹' K)) : K := ⟨e i.val, i.property⟩
  let w (i) := ((p (c i)).map e.symm.toHom).reverse.copy (e.symm_apply_apply _) rfl
  have d (i) {z} (l : z ∈ SimpleGraph.Walk.support (w i)) :
    e z ∈ SimpleGraph.Walk.support (p (c i)) := by
    have h : z ∈ SimpleGraph.Walk.support ((p (c i)).map e.symm.toHom) := by
      simpa [w, SimpleGraph.Walk.support_copy] using l
    obtain ⟨v, m, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ h)
    simpa using m
  apply isWaveEnd_of_reverse_linkage
  · intro a ha b hb r o
    have ⟨z, l, t⟩ := k _ ha _ hb (r.map e.toHom) (o.map e.injective)
    obtain ⟨v, m, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ l)
    exact ⟨v, m, t⟩
  · refine ⟨_, w, fun i => by simpa using n (c i), ?_⟩
    intro i j h
    exact
      Set.disjoint_left.mpr fun z hi hj =>
        Set.disjoint_left.mp (q (fun eq => h (Subtype.ext (e.injective (congrArg val eq)))))
          (d i hi) (d j hj)

private lemma mem_roof_preimage_iso {U : Type z} {H : SimpleGraph U} (e : G ≃g H) {B K : Set U}
    {x : V} (h : e x ∈ roofSet H B K) : x ∈ roofSet G (e ⁻¹' B) (e ⁻¹' K) := by
  intro b hb r
  have ⟨z, a, d⟩ := h _ hb (r.map e.toHom)
  obtain ⟨v, c, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ a)
  exact ⟨v, c, d⟩

open scoped Classical in
lemma roof_image_subset_of_delete {D : Set V} {K J : Set ↥(Dᶜ)}
    (m : D ⊆ roofSet G B (val '' K))
    (e : K ⊆ roofSet (G.induce Dᶜ) (Set.preimage val B) J) :
    roofSet G B (val '' K) ⊆ roofSet G B (val '' J) := by
  intro a ha b hb p
  have ⟨l, x, i⟩ := ha b hb p
  let n := p.reverse
  have d : l ∈ SimpleGraph.Walk.support n := by simpa [n] using x
  let g := n.takeUntil l d
  have ⟨c, o, r, h, only⟩ := exists_first_hit (S := D ∪ val '' K) g (Or.inr i)
  have j : c ∈ val '' K := by
    rcases o with o | o
    · have ⟨v, q, s⟩ := m o b hb r.reverse
      exact only v (by simpa using q) (Or.inr s) ▸ s
    · exact o
  obtain ⟨A, k, rfl⟩ := j
  have f (v) (q : v ∈ SimpleGraph.Walk.support r.reverse) : v ∈ Dᶜ := by
    intro t
    exact A.property (only v (by simpa using q) (Or.inl t) ▸ t)
  have ⟨z, u, y⟩ := e k ⟨b, f _ r.reverse.end_mem_support⟩ hb (r.reverse.induce Dᶜ f)
  exact
    ⟨z.val, by
      simpa [n] using
        n.support_takeUntil_subset_support d
          (h (by simpa using val_mem_support_of_mem_induce u)),
      z, y, rfl⟩

open scoped Classical in
private lemma exists_exit_walk_avoiding_subset {X T : Set V} {u k : V} (p : SimpleGraph.Walk G u k)
    (f : X ⊆ T) (h : ∃ x ∈ X, x ∈ SimpleGraph.Walk.support p) (a : k ∉ T) :
    ∃ z ∉ T,
      (∃ t ∈ T, G.Adj t z) ∧
        ∃ w : SimpleGraph.Walk G k z,
          SimpleGraph.Walk.support w ⊆ SimpleGraph.Walk.support p ∧
            ∀ v ∈ SimpleGraph.Walk.support w, v ∉ X := by
  have ⟨x, s, B⟩ := h
  let l := p.reverse
  have d : x ∈ SimpleGraph.Walk.support l := by simpa [l] using B
  have ⟨c, o, r, A, only⟩ := exists_first_hit (l.takeUntil x d) s
  let q := r.toPath
  have ⟨t, y, z, n, j, g⟩ := exists_exit_of_walk q.val.reverse (f o) a
  have mem : z ∈ SimpleGraph.Walk.support q.val := by simpa using g
  let w := q.val.takeUntil z mem
  have b {v} (m : v ∈ SimpleGraph.Walk.support w) :=
    r.support_toPath_subset_support (q.val.support_takeUntil_subset_support mem m)
  refine ⟨z, n, ⟨t, y, j⟩, w, fun v m => ?_, fun v m hX => ?_⟩
  · simpa [l] using l.support_takeUntil_subset_support d (A (b m))
  · have i := only v (b m) hX ▸ m
    exact Walk.endpoint_notMem_support_takeUntil q.property mem (fun eq => n (eq ▸ f o)) i

open scoped Classical in
private lemma exists_wave_roof_after_partial_restoration {T X Q Y : Set V} {y : V}
    (P : PathFamily G (A ∪ X)) (cut : A ∪ X ⊆ roofSet G B P.ends)
    (hy : y ∈ roofSet G B P.ends) (S : X ⊆ T) (U : X.Countable)
    (g : Q = {t ∈ T | ¬StrictlyRoofed G A B T t}) (M : ∀ v ∈ P.through X, v ∈ T → v ∈ X)
    (F : ∀ t ∈ X, StrictlyRoofed G A B T t → t ∈ roofSet G B P.ends \ P.ends)
    (r : ∀ z ∉ T, (∃ u ∈ T, G.Adj u z) → z ∈ A ∨ z ∈ Y) {R : Set V} (hR : R ⊆ X)
    {K : Set ↥((Q ∪ R)ᶜ)}
    (o : IsWave (G.induce (Q ∪ R)ᶜ) (Set.preimage val A) (Set.preimage val B) K)
    (W :
      ∀ z ∈ P.through X,
        z ∈ Y →
          ∀ (hz : z ∉ Q ∪ R), ⟨z, hz⟩ ∈ roofSet (G.induce (Q ∪ R)ᶜ) (Set.preimage val B) K)
    (yQ : y ∉ Q) :
    ∃ L,
      IsWave (G.induce Qᶜ) (Set.preimage val A) (Set.preimage val B) L ∧
        ⟨y, yQ⟩ ∈ roofSet (G.induce Qᶜ) (Set.preimage val B) L := by
  -- View deletion of the union as first deleting Q and then deleting the surviving part of R.
  let H := G.induce Qᶜ
  let A' : Set ↥(Qᶜ) := Set.preimage val A
  let B' : Set ↥(Qᶜ) := Set.preimage val B
  let D : Set ↥(Qᶜ) := Set.preimage val R
  let e := deleteUnionIso G Q R
  let K' := e.symm ⁻¹' K
  let L : Set ↥(Dᶜ) := (fun z => z.val.val) ⁻¹' P.ends
  have C (j) {v} (hv : v ∈ SimpleGraph.Walk.support (P.walk j)) :=
    mem_roof_of_mem_wave_path P.src P.isPath P.disjoint (fun _ h _ hb p _ => cut h _ hb p) _
      hv
  -- A path ending outside Q cannot meet Q internally, as such a vertex is strictly roofed.
  have noQ (j) (hj : j.val ∉ Q) {v} (hv : v ∈ SimpleGraph.Walk.support (P.walk j)) : v ∉ Q := by
    rintro hvQ
    have ⟨_, un⟩ := g ▸ hvQ
    by_cases hK : v ∈ P.ends
    · have ej : j = ⟨v, hK⟩ := by
        by_contra ne
        exact Set.disjoint_left.mp (P.disjoint ne) hv (P.walk ⟨v, hK⟩).end_mem_support
      exact hj ((congrArg val ej).symm ▸ hvQ)
    · exact un ⟨X, S, U, P.ends, P.isWaveEnd cut, C j hv, hK⟩
  have l (j) (hj : j.val ∉ Q) (m : ∃ x ∈ X, x ∈ SimpleGraph.Walk.support (P.walk j)) :
    j.val ∉ T := by
    intro ht
    have hx := M _ ⟨j, (P.walk j).end_mem_support, m⟩ ht
    grind (splits := 3)
  have I (j : P.ends) (hj : j.val ∉ Q) : j.val ∉ R := fun h =>
    l j hj ⟨j.val, hR h, (P.walk j).end_mem_support⟩ (S (hR h))
  have eqL : val '' L = (val ⁻¹' P.ends) := by
    ext z
    exact ⟨fun ⟨v, hv, eq⟩ => eq ▸ hv, fun h => ⟨⟨z, I ⟨z.val, h⟩ z.property⟩, h, rfl⟩⟩
  have c (z : ↥(Qᶜ)) (hr : z.val ∈ roofSet G B P.ends) : z ∈ roofSet H B' (val '' L) := by
    rw [eqL]
    intro b hb p
    have ⟨v, hv, hK⟩ := hr _ hb (p.map (SimpleGraph.Embedding.induce _).toHom)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ((SimpleGraph.Walk.support_map ..) ▸ hv)
    exact ⟨u, hu, hK⟩
  have O : D ⊆ roofSet H B' (val '' L) := fun z hz => c z (cut (Or.inr (hR hz)))
  have q (j : L) :
    ∃ (z : ↥((Q ∪ R)ᶜ)) (w : SimpleGraph.Walk G j.val.val.val z.val),
      SimpleGraph.Walk.support w ⊆ SimpleGraph.Walk.support (P.walk ⟨j.val.val.val, j.property⟩) ∧
        (∀ v ∈ SimpleGraph.Walk.support w, v ∉ Q ∪ R) ∧
          z ∈ roofSet (G.induce (Q ∪ R)ᶜ) (Set.preimage val B) K := by
    let k : P.ends := ⟨j.val.val.val, j.property⟩
    have n {z} (w : SimpleGraph.Walk G k.val z)
      (d : SimpleGraph.Walk.support w ⊆ SimpleGraph.Walk.support (P.walk k))
      (s : ∀ v ∈ SimpleGraph.Walk.support w, v ∉ X)
      (start : z ∈ A ∨ (z ∈ P.through X ∧ z ∈ Y)) :
      ∃ (z : ↥((Q ∪ R)ᶜ)) (w : SimpleGraph.Walk G k.val z.val),
        SimpleGraph.Walk.support w ⊆ SimpleGraph.Walk.support (P.walk k) ∧
          (∀ v ∈ SimpleGraph.Walk.support w, v ∉ Q ∪ R) ∧
            z ∈ roofSet (G.induce (Q ∪ R)ᶜ) (Set.preimage val B) K := by
      have out v (hv : v ∈ SimpleGraph.Walk.support w) : v ∉ Q ∪ R := fun h =>
        h.elim (noQ k j.val.val.property (d hv)) (fun hr => s v hv (hR hr))
      refine ⟨⟨z, out z w.end_mem_support⟩, w, d, out, ?_⟩
      rcases start with ha | ⟨touch, hy⟩
      · intro b hb p
        obtain ⟨_, _, _, _, separates⟩ := o.choose_spec.choose_spec
        obtain ⟨v, hv, hK⟩ := separates _ ha _ hb _ p.toPath.property
        exact ⟨v, p.support_toPath_subset_support hv, hK⟩
      · exact W _ touch hy _
    -- Use an exit after meeting X, or reverse the whole path if it avoids X.
    by_cases m : ∃ x ∈ X, x ∈ SimpleGraph.Walk.support (P.walk k)
    · have ⟨z, hz, adj, w, d, s⟩ :=
        exists_exit_walk_avoiding_subset (P.walk k) S m (l k j.val.val.property m)
      exact n w d s ((r z hz adj).imp_right fun h => ⟨⟨k, d w.end_mem_support, m⟩, h⟩)
    · apply n (P.walk k).reverse (by simp) (fun v hv h => m ⟨v, h, by simpa using hv⟩)
      exact
        Or.inl ((P.src k).resolve_right (fun h => m ⟨_, h, (P.walk k).start_mem_support⟩))
  choose z w d s roof using q
  let N (i : L) := ((w i).induce (Q ∪ R)ᶜ (s i)).map e.toHom
  have proj (i : L) {v} (hv : v ∈ SimpleGraph.Walk.support (N i)) :
    v.val.val ∈ SimpleGraph.Walk.support (P.walk ⟨i.val.val.val, i.property⟩) := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ hv)
    exact d i (val_mem_support_of_mem_induce (R := (Q ∪ R)ᶜ) (p := w i) hu)
  -- The linkage to the common roof allows the essential union to be lifted back across R.
  refine
    ⟨val '' (essential (H.induce Dᶜ) (Set.preimage val B') (K' ∪ L)),
      (isWaveEnd_preimage_iso e.symm o).ground_of_linkable_inter (fun a ha b hb p _ => ?_)
        (by
          refine
            ⟨fun i => e (z i), N, fun i =>
              ⟨mem_roof_preimage_iso e.symm (B := Set.preimage val B) (K := K) (x :=
                  e (z i))
                  (by
                    rw [e.symm_apply_apply]
                    exact roof i),
                ?_⟩,
              ?_⟩
          · intro b hb p
            have ⟨v, hv, hK⟩ :=
              C ⟨_, i.property⟩ (d i (w i).end_mem_support) _ hb
                (p.map
                  ((SimpleGraph.Embedding.induce (G := G) Qᶜ).comp
                      (SimpleGraph.Embedding.induce (G := H) Dᶜ)).toHom)
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ hv)
            exact ⟨u, hu, hK⟩
          · intro i j ne
            exact
              Set.disjoint_left.mpr fun _ hi hj =>
                Set.disjoint_left.mp
                  (P.disjoint
                    (fun h =>
                      ne
                        (Subtype.ext
                          (Subtype.ext
                            (Subtype.ext (congrArg (fun k : P.ends => k.val) h))))))
                  (proj i hi) (proj j hj)),
      ?_⟩
  · exact ha.elim (fun h => c a (cut (Or.inl h)) b hb p) (fun h => O h b hb p)
  · exact
      roof_image_subset_of_delete O
        (fun _ h => roof_subset_roof_essential (subset_roof (Or.inr h))) (c ⟨y, yQ⟩ hy)

open scoped Classical in
private lemma exists_deletion_roofing_exits {T Y : Set V} (m : Disjoint T A)
    (g : ∀ E ⊆ T, E.Finite → IsFreeAfterDeleting G A B E) (n : ∀ y ∈ Y, y ∉ T)
    (a : ∀ z ∉ T, (∃ u ∈ T, G.Adj u z) → z ∈ A ∨ z ∈ Y)
    (v : ∀ y ∈ Y, ∃ F ⊆ T, F.Finite ∧ ¬IsFreeAfterDeleting G A B (insert y F)) :
    ∃ Q ⊆ T,
      ∀ y ∈ Y,
        ∃ (x : y ∉ Q) (K : Set ↥(Qᶜ)),
          IsWave (G.induce Qᶜ) (Set.preimage val A) (Set.preimage val B) K ∧
            ⟨y, x⟩ ∈ roofSet (G.induce Qᶜ) (Set.preimage val B) K := by
  choose b sub C fail using v
  let F (y : V) := if h : _ then b y h else ∅
  have d y (h : y ∈ Y) : F y ⊆ T := by simpa [F, h] using sub y h
  have e y (h : y ∈ Y) : (F y).Finite := by simpa [F, h] using C y h
  have l y (h : y ∈ Y) : ¬IsFreeAfterDeleting G A B (insert y (F y)) := by
    simpa [F, h] using fail y h
  have o y (h : y ∈ Y) : ∃ L, IsWave G (A ∪ F y) B L ∧ y ∈ roofSet G B L := by
    have ⟨K, r, w⟩ :=
      (g _ (d y h) (e y h)).exists_waveEnd_of_not_removable _
        (fun un =>
          l _ h ((unhinderedAfter_singleton_iff_insert (fun f => n y h (d y h f))).mp un))
    exact ⟨_, isWaveEnd_union_of_delete w, subset_roof (Or.inr ⟨_, r, rfl⟩)⟩
  let Q := {t ∈ T | ¬StrictlyRoofed G A B T t}
  refine ⟨Q, fun _ h => h.left, fun y x => ?_⟩
  have ⟨X, c, H, P, s, roof, j, ins, i⟩ :=
    exists_countable_closed_source_extension F d (fun z h => (e z h).countable) o x
  have q D (sub : D ⊆ X) (C : D.Finite) (_ : (∅) ⊆ D) (W : PathFamily G A)
    (valid : W.ValidAfter B D) : Disjoint W.carrier Q :=
    Set.disjoint_left.mpr fun _ hw hQ =>
      hQ.right (strictlyRoofed_of_mem_carrier m g (sub.trans c) C W valid hQ.left hw)
  have ⟨R, I, _, K, w, p⟩ :=
    exists_wave_covering_obstructions_in_countable_set (fun E h _ => g E h)
      (by simpa using m) c (Set.empty_subset _) Set.finite_empty H q
  have k : y ∉ Q := fun h => n y x h.left
  exact
    ⟨k,
      exists_wave_roof_after_partial_restoration P s roof c H (Q := Q) rfl ins i a I w
        (fun z hz x hn => p z (n z x) hn _ (j z hz x) (e z x) (Set.empty_subset _) (l z x))
        k⟩

/-- Deleting a residual subset agrees with deleting its image along with the first set. -/
@[expose] def deleteImageIso (G : SimpleGraph V) (D : Set V) (E : Set ↥(Dᶜ)) :
    G.induce (D ∪ val '' E)ᶜ ≃g (G.induce Dᶜ).induce Eᶜ := by
  let S := (D ∪ val '' E)ᶜ
  exact
    ⟨({ toFun := fun v =>
          ⟨⟨v.val, fun h => v.property (Or.inl h)⟩, fun h => v.property (Or.inr ⟨_, h, rfl⟩)⟩
        invFun := fun v =>
          ⟨v.val.val, fun h => h.elim v.val.property (fun ⟨z, hz, eq⟩ =>
            v.property (Subtype.ext eq ▸ hz))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }), Iff.rfl⟩

lemma IsFree.hasRemovablePath (C : IsFree G A B) (a : A) : HasRemovablePath G A B a := by
  apply C.hasRemovablePath_of_roofed_exits a
  intro T r _
  -- Delete the specified source first so that the remaining region contains no sources.
  let D : Set V := { a.val }
  let H := G.induce Dᶜ
  let q : Set ↥(Dᶜ) := Set.preimage val A
  let L : Set ↥(Dᶜ) := Set.preimage val B
  let p : Set ↥(Dᶜ) := Set.preimage val T
  let Y := {x : ↥(Dᶜ) | x.val ∉ T ∧ x.val ∉ A ∧ ∃ u ∈ T, G.Adj u x.val}
  have J : D ⊆ T := Set.singleton_subset_iff.mpr r.left.root
  have i E (d : E ⊆ p) (I : E.Finite) : IsFreeAfterDeleting H q L E := by
    exact
      IsFree.preimage_iso
        (r.left.free (D ∪ val '' E) (Set.union_subset J (image_subset_iff.mpr d)) (Or.inl rfl)
          ((finite_singleton _).union (I.image _)))
        (deleteImageIso G D E).symm
  -- Choose a further deletion that puts every eligible exit under a wave roof.
  have ⟨Q, M, f⟩ :=
    exists_deletion_roofing_exits (Y := Y) (T := p)
      (Set.disjoint_left.mpr fun z n ha => z.property (r.left.only z.val n ha)) i (fun z h =>
        h.left)
      (fun z (n : z ∉ p) (adj : ∃ u ∈ p, H.Adj u z) =>
        by
        by_cases ha : z ∈ q
        · exact Or.inl ha
        have ⟨u, h, c⟩ := adj
        exact Or.inr ⟨n, ha, u.val, h, c⟩)
      (fun z (N : z ∈ Y) => by
        have ⟨n, s, u, C, c⟩ := N
        have ⟨F, d, ff, P, m⟩ := IsSafeRegion.exists_finite_obstruction_of_adj r C c n s
        let E : Set ↥(Dᶜ) := Set.preimage val F
        refine ⟨E, preimage_mono d, ff.preimage val_injective.injOn, fun h => m ?_⟩
        have eq : D ∪ val '' (insert z E) = insert z.val F := by
          ext v
          constructor
          · rintro (rfl | ⟨t, rfl | n, rfl⟩)
            · exact Or.inr P
            · exact Or.inl rfl
            · exact Or.inr n
          · rintro (rfl | hv)
            · exact Or.inr ⟨z, Or.inl rfl, rfl⟩
            · by_cases h : v ∈ D
              · exact Or.inl h
              · exact Or.inr ⟨⟨v, h⟩, Or.inr hv, rfl⟩
        exact eq ▸ (IsFree.preimage_iso h (deleteImageIso G D _)))
  -- Transfer the waves back along the isomorphism for the two successive deletions.
  refine ⟨D ∪ val '' Q, Set.union_subset J (image_subset_iff.mpr M), Or.inl rfl, ?_⟩
  intro u y x o s adj
  let z : ↥(Dᶜ) := ⟨x, fun h => o (J h)⟩
  have ⟨O, K, w, roof⟩ := f z ⟨o, s, u, y, adj⟩
  have g : x ∉ D ∪ val '' Q := fun h =>
    h.elim z.property (fun ⟨t, n, eq⟩ => O ((show t = z from Subtype.ext eq) ▸ n))
  let e := deleteImageIso G D Q
  exact ⟨g, _, isWaveEnd_preimage_iso e w, mem_roof_preimage_iso e (x := ⟨x, g⟩) roof⟩

/-- The wave has essential ends and dominates waves on all source subsets. -/
@[expose] def PathFamily.IsDominating {S : Set V} (W : PathFamily G S) (B : Set V) :=
  S ⊆ roofSet G B W.ends ∧
    (∀ A ⊆ S, ∀ L, IsWave G A B L → roofSet G B L ⊆ roofSet G B W.ends) ∧
      W.ends ⊆ essential G B W.ends

lemma PathFamily.exists_dominating_extension_of_chain {J : Type z} [LinearOrder J]
    {S : J → Set V} (P : ∀ j, PathFamily G (S j)) (u : Monotone S) (sub : ∀ j, S j ⊆ A)
    (c : ∀ j, (P j).IsDominating B)
    (f : ∀ i j, i ≤ j → (P i).AgreesOnEnds (P j) ∧ (P i).ExtendsOutsideRoof (P j) B) :
    ∃ W : PathFamily G A,
      W.IsDominating B ∧ ∀ j, (P j).AgreesOnEnds W ∧ (P j).ExtendsOutsideRoof W B := by
  have ⟨U, O, d, s, a, _⟩ :=
    PathFamily.exists_limit_family P (· ≤ ·) le_total
      (fun i j => ⟨max i j, le_max_left .., le_max_right ..⟩) (fun j => (c j).left)
      (fun j k le => (c k).right.left _ (u le) _ ((P j).isWaveEnd (c j).left))
      (fun j k le z _ => (f j k le).left z)
  have ⟨E, N, r, l, n⟩ :=
    U.exists_extension_by_new_sources O (Set.iUnion_subset fun j => sub j)
  have ⟨L, Q, _, D⟩ := exists_essential_dominating_wave G A B
  have ⟨W, eq, m, o⟩ := E.exists_extension_to_essential_union N Q N
  have g {K : Set V} (sub : K ⊆ E.ends ∪ L) : roofSet G B K ⊆ roofSet G B W.ends := by
    rw [eq]
    intro z F
    apply roof_subset_roof_essential
    intro b hb p
    have ⟨v, I, M⟩ := F b hb p
    exact ⟨v, I, sub M⟩
  have H : W.IsDominating B :=
    ⟨N.trans (g Set.subset_union_left), fun A h L' w =>
      (D A h L' w).left.trans (g Set.subset_union_right),
      by
      rw [eq]
      intro z F
      exact ⟨F, F.right.imp (fun b hb => ⟨hb.left, _, fun v I h =>
        hb.right.choose_spec v I h.left⟩)⟩⟩
  refine
    ⟨W, H, fun j =>
      ⟨fun z F hzW => ?_,
        (a (fun i k le => (f i k le).right) j).trans
          (n.trans o
            (by
              intro z F b hb q
              have ⟨v, I, M⟩ := F b hb q
              exact ⟨v, I, r ▸ Or.inl M⟩))
          (d j)⟩⟩
  have e := H.right.left _ (Set.iUnion_subset sub) _ (U.isWaveEnd O)
  have x : z ∈ U.ends := by
    by_contra h
    rw [eq] at e hzW
    exact (roof_sdiff_subset_of_essential e ⟨d j (subset_roof F), h⟩).right hzW
  have ⟨C, r⟩ := l ⟨z, x⟩
  exact (s j z F x).trans (r.symm.trans (m z C hzW))
end

end Web
end PaperLib.Menger
end

end
