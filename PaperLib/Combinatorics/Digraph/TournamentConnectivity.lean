module

public import PaperLib.Combinatorics.Digraph.Tournament
public import TauCeti.Combinatorics.Digraph.Connectivity

import TauCeti.Combinatorics.Network.Connectivity.Monotone
import TauCeti.Combinatorics.Network.Connectivity.VertexDeletion
import TauCeti.Combinatorics.Network.Menger.SetToSet

/-!
# Tournament Connectivity, Multi-Vertex Extension, Avoiding Menger Packings, and Dominating Subsets

This module develops vertex-strong connectivity, connectivity-preserving multi-vertex extension,
avoiding set-to-set Menger path extraction, and greedy transitive dominating subsets on digraphs
and tournaments (`Digraph V`, `Digraph.IsTournament`), building on
`PaperLib.Combinatorics.Digraph.Tournament`, `TauCeti.Combinatorics.Digraph.Connectivity`, and
`TauCeti`'s network connectivity and Menger APIs:

1. **Symmetries, semidegree lower bounds, and vertex deletion**:
   converse invariance (`Digraph.isVertexStrong_reverse_iff`) and isomorphism invariance
   (`Digraph.Iso.isVertexStrong_iff`) of `TauCeti.IsVertexStrong D.AdjHom k` on arbitrary vertex
   types; vertex-cardinality (`Digraph.IsVertexStrong.lt_card`) and loopless outdegree/indegree
   lower bounds (`Digraph.IsVertexStrong.le_outDegree`, `Digraph.IsVertexStrong.le_inDegree`, and
   tournament specializations); and vertex deletion on induced complements
   (`Digraph.IsVertexStrong.induce_compl`, `Digraph.IsVertexStrong.induce_compl_of_add_le`) via
   `TauCeti.IsVertexStrong.inducedHom_compl`.
2. **Connectivity-preserving multi-vertex extension**:
   extending a `k`-vertex-strong induced subdigraph `D.induce U` by a finite vertex set `Y` in which
   every new vertex `y ∈ Y \ U` has at least `k` out-neighbors and at least `k` in-neighbors in `U`
   (`Digraph.IsVertexStrong.induce_union`, and its `[Finite V]` specialization
   `Digraph.IsVertexStrong.induce_union_of_card_le`).
3. **Avoiding set-to-set Menger packings and minimum-total-vertex linkages**:
   extracting `m` pairwise vertex-disjoint directed paths from `A \ F` to `B \ F` avoiding a
   forbidden set `F` inside a `k`-vertex-strong finite digraph with `#F + m ≤ k`
   (`Digraph.exists_disjoint_paths_avoiding_of_isVertexStrong`), and upgrading to a family
   minimizing total visited vertex count over all avoiding disjoint walk families
   (`Digraph.exists_minimal_disjoint_paths_avoiding_of_isVertexStrong`).
4. **Maximum-degree density and greedy transitive dominating subsets in tournaments**:
   the averaging bound giving a vertex in any finite nonempty subset `U` losing to at most `|U| / 2`
   vertices of `U` (`Digraph.IsTournament.exists_mem_not_adj_le`,
   `Digraph.IsTournament.exists_mem_not_adj_rev_le`), and the greedy inductive construction of
   transitive subtournaments of size at most `r` with prescribed unique sink or unique source that
   halve the undominated pool in `U` at each step
   (`Digraph.IsTournament.exists_transitive_sink_subset`,
   `Digraph.IsTournament.exists_transitive_source_subset`).
5. **Nontrivial sharpness witnesses**:
   explicit witnesses on `Fin 3` (`cycTournamentFinThree` is `1`-vertex-strong but not
   `2`-vertex-strong) and `Fin 4` (adjoining a source or sink to `cycTournamentFinThree` fails
   `1`-vertex-strongness despite meeting the one-sided degree bound).

### Boundary regimes
When `k = 0`, `TauCeti.IsVertexStrong D.AdjHom 0` is equivalent to `Nonempty V`, which holds
automatically for `D.induce (U ∪ Y)` whenever `D.induce U` is `0`-vertex-strong. For `k ≥ 1`,
both outdegree and indegree thresholds on every `y ∈ Y \ U` are essential in
`Digraph.IsVertexStrong.induce_union`, as witnessed on `Fin 4`.

## Main declarations

- `Digraph.isVertexStrong_reverse_iff`, `Digraph.Iso.isVertexStrong_iff`
- `Digraph.IsVertexStrong.lt_card`, `Digraph.IsVertexStrong.le_outDegree`,
  `Digraph.IsVertexStrong.le_inDegree`, `Digraph.IsTournament.le_outDegree_of_isVertexStrong`,
  `Digraph.IsTournament.le_inDegree_of_isVertexStrong`
- `Digraph.IsVertexStrong.induce_compl`, `Digraph.IsVertexStrong.induce_compl_of_add_le`
- `Digraph.IsVertexStrong.induce_union`, `Digraph.IsVertexStrong.induce_union_of_card_le`
- `Digraph.exists_disjoint_paths_avoiding_of_isVertexStrong`,
  `Digraph.exists_minimal_disjoint_paths_avoiding_of_isVertexStrong`
- `Digraph.IsTournament.exists_mem_not_adj_le`, `Digraph.IsTournament.exists_mem_not_adj_rev_le`,
  `Digraph.IsTournament.exists_transitive_sink_subset`,
  `Digraph.IsTournament.exists_transitive_source_subset`
- `Digraph.exists_fin_three_isVertexStrong_one_not_two`,
  `Digraph.exists_fin_four_one_sided_extension_not_isVertexStrong`

## References

* António Girão, Shoham Letzter, *Partitioning a tournament into sub-tournaments of high
  connectivity*, arXiv:2210.17371 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### 1. Symmetries, Semidegree Bounds, and Vertex Deletion -/

section VertexStrongSymmetriesAndDegrees
variable {V W : Type*}

private lemma vertices_cons_arrowWalk {Q : V → V → Type*} {a b c : V}
    (q : TauCeti.ArrowWalk Q a b) (e : Q b c) :
    @Quiver.Path.vertices V ⟨Q⟩ a c (TauCeti.ArrowWalk.cons q e) =
      (@Quiver.Path.vertices V ⟨Q⟩ a b q).concat c :=
  @Quiver.Path.vertices_cons V ⟨Q⟩ a b c q e

private lemma reachableAvoiding_reverse_iff {D : Digraph V} {X : Set V} {s t : V} :
    TauCeti.ReachableAvoiding D.reverse.AdjHom X s t ↔
      TauCeti.ReachableAvoiding D.AdjHom X t s := by
  simp only [TauCeti.reachableAvoiding_def]
  constructor
  · rintro ⟨p, hp⟩
    suffices h : ∀ {a b : V} (q : TauCeti.ArrowWalk D.reverse.AdjHom a b),
        (∀ v ∈ @Quiver.Path.vertices V ⟨D.reverse.AdjHom⟩ a b q, v ∉ X) →
        ∃ r : TauCeti.ArrowWalk D.AdjHom b a,
          ∀ v ∈ @Quiver.Path.vertices V ⟨D.AdjHom⟩ b a r, v ∉ X from h p hp
    intro a b q hq
    induction q with
    | nil => exact ⟨TauCeti.ArrowWalk.nil a, hq⟩
    | @cons c d q e ih =>
      have hq' : ∀ v ∈ @Quiver.Path.vertices V ⟨D.reverse.AdjHom⟩ a c q, v ∉ X := fun v hv ↦
        hq v <| by
          change v ∈ @Quiver.Path.vertices V ⟨D.reverse.AdjHom⟩ a d (TauCeti.ArrowWalk.cons q e)
          rw [vertices_cons_arrowWalk, List.concat_eq_append, List.mem_append]
          exact .inl hv
      obtain ⟨r, hr⟩ := ih hq'
      have hdX : d ∉ X := hq d <| by
        change d ∈ @Quiver.Path.vertices V ⟨D.reverse.AdjHom⟩ a d (TauCeti.ArrowWalk.cons q e)
        rw [vertices_cons_arrowWalk, List.concat_eq_append, List.mem_append, List.mem_singleton]
        exact .inr rfl
      have hstep : TauCeti.ReachableAvoiding D.AdjHom X d c :=
        (TauCeti.ReachableAvoiding.refl hdX).tail ⟨e.down⟩
          (hq' c (@Quiver.Path.end_mem_vertices V ⟨D.reverse.AdjHom⟩ a c q))
      exact TauCeti.reachableAvoiding_def.mp
        (hstep.trans (TauCeti.reachableAvoiding_def.mpr ⟨r, hr⟩))
  · rintro ⟨p, hp⟩
    suffices h : ∀ {a b : V} (q : TauCeti.ArrowWalk D.AdjHom a b),
        (∀ v ∈ @Quiver.Path.vertices V ⟨D.AdjHom⟩ a b q, v ∉ X) →
        ∃ r : TauCeti.ArrowWalk D.reverse.AdjHom b a,
          ∀ v ∈ @Quiver.Path.vertices V ⟨D.reverse.AdjHom⟩ b a r, v ∉ X from h p hp
    intro a b q hq
    induction q with
    | nil => exact ⟨TauCeti.ArrowWalk.nil a, hq⟩
    | @cons c d q e ih =>
      have hq' : ∀ v ∈ @Quiver.Path.vertices V ⟨D.AdjHom⟩ a c q, v ∉ X := fun v hv ↦
        hq v <| by
          change v ∈ @Quiver.Path.vertices V ⟨D.AdjHom⟩ a d (TauCeti.ArrowWalk.cons q e)
          rw [vertices_cons_arrowWalk, List.concat_eq_append, List.mem_append]
          exact .inl hv
      obtain ⟨r, hr⟩ := ih hq'
      have hdX : d ∉ X := hq d <| by
        change d ∈ @Quiver.Path.vertices V ⟨D.AdjHom⟩ a d (TauCeti.ArrowWalk.cons q e)
        rw [vertices_cons_arrowWalk, List.concat_eq_append, List.mem_append, List.mem_singleton]
        exact .inr rfl
      have hstep : TauCeti.ReachableAvoiding D.reverse.AdjHom X d c :=
        (TauCeti.ReachableAvoiding.refl hdX).tail ⟨e.down⟩
          (hq' c (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ a c q))
      exact TauCeti.reachableAvoiding_def.mp
        (hstep.trans (TauCeti.reachableAvoiding_def.mpr ⟨r, hr⟩))

/-- Arc reversal preserves and reflects `k`-vertex-strong connectivity on an arbitrary vertex type.
-/
@[simp] theorem isVertexStrong_reverse_iff {D : Digraph V} {k : ℕ} :
    TauCeti.IsVertexStrong D.reverse.AdjHom k ↔ TauCeti.IsVertexStrong D.AdjHom k := by
  rw [TauCeti.isVertexStrong_def, TauCeti.isVertexStrong_def]
  refine and_congr_right' ⟨fun h X hX s hs t ht ↦ ?_, fun h X hX s hs t ht ↦ ?_⟩
  · exact reachableAvoiding_reverse_iff.mp (h X hX ht hs)
  · exact reachableAvoiding_reverse_iff.mpr (h X hX ht hs)

private lemma isVertexStrong_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ}
    (h : TauCeti.IsVertexStrong D.AdjHom k) : TauCeti.IsVertexStrong E.AdjHom k := by
  classical
  rw [TauCeti.isVertexStrong_def] at h ⊢
  refine ⟨?_, fun Y hY s' hs' t' ht' ↦ ?_⟩
  · rw [← ENat.card_congr φ.toEquiv]
    exact h.1
  · let X : Finset V := Y.preimage φ φ.injective.injOn
    have hX : #X < k := by
      have hle : #X ≤ #Y := by
        calc
          #X = #(X.image φ) := (Finset.card_image_of_injective X φ.injective).symm
          _ ≤ #Y := Finset.card_le_card fun y hy ↦ by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_preimage.mp hx
      exact hle.trans_lt hY
    have hs : φ.symm s' ∉ X := by
      simpa [X] using hs'
    have ht : φ.symm t' ∉ X := by
      simpa [X] using ht'
    obtain ⟨p, hp⟩ := TauCeti.reachableAvoiding_def.mp (h.2 X hX hs ht)
    let φhom : D.Hom E := φ
    let s₀ : V := φ.symm s'
    let t₀ : V := φ.symm t'
    have hs_eq : φhom s₀ = s' := φ.apply_symm_apply s'
    have ht_eq : φhom t₀ = t' := φ.apply_symm_apply t'
    have hreach_im : TauCeti.ReachableAvoiding E.AdjHom (Y : Set W) (φhom s₀) (φhom t₀) := by
      refine TauCeti.reachableAvoiding_def.mpr ⟨φhom.mapArrowWalk p, fun w hw ↦ ?_⟩
      change w ∈ (φhom.mapArrowWalk p).vertices at hw
      rw [Hom.vertices_mapArrowWalk, List.mem_map] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      have huX : u ∉ X := hp u hu
      simpa [X, φhom] using huX
    rwa [hs_eq, ht_eq] at hreach_im

/-- Digraph isomorphisms preserve and reflect `k`-vertex-strong connectivity on arbitrary vertex
types. -/
theorem Iso.isVertexStrong_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ} :
    TauCeti.IsVertexStrong D.AdjHom k ↔ TauCeti.IsVertexStrong E.AdjHom k :=
  ⟨isVertexStrong_of_iso φ, isVertexStrong_of_iso φ.symm⟩

/-- On a finite vertex type `V`, a `k`-vertex-strong digraph has strictly more than `k` vertices. -/
theorem IsVertexStrong.lt_card [Fintype V] {D : Digraph V} {k : ℕ}
    (h : TauCeti.IsVertexStrong D.AdjHom k) : k < Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using h.lt_natCard

/-- In a finite loopless `k`-vertex-strong digraph `D`, every vertex `v` has outdegree at least `k`.
-/
theorem IsVertexStrong.le_outDegree [Fintype V] {D : Digraph V} {k : ℕ}
    (h : TauCeti.IsVertexStrong D.AdjHom k) (hloop : D.IsLoopless) (v : V) :
    k ≤ D.outDegree v := by
  classical
  by_contra! hlt
  let X : Finset V := Finset.univ.filter fun w ↦ D.Adj v w
  have hXcard : #X < k := by
    simpa [X, D.outDegree_eq_card_filter v] using hlt
  have hvX : v ∉ X := by
    simp [X, hloop.not_adj_self v]
  have hcard_ins : #(insert v X) < Fintype.card V := by
    rw [Finset.card_insert_of_notMem hvX]
    exact Nat.lt_of_le_of_lt hXcard (IsVertexStrong.lt_card h)
  have hex : ∃ t : V, t ∉ insert v X := by
    by_contra! hall
    have huniv : Finset.univ ⊆ insert v X := fun t _ ↦ hall t
    have hle := (Finset.card_le_card huniv).trans_lt hcard_ins
    simp at hle
  obtain ⟨t, ht⟩ := hex
  simp only [Finset.mem_insert, not_or] at ht
  obtain ⟨htv, htX⟩ := ht
  obtain ⟨p, hp⟩ := TauCeti.reachableAvoiding_def.mp (h.reachableAvoiding hXcard hvX htX)
  obtain ⟨u, w, e, he, hvu, _⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem (Q := D.AdjHom) (C := {v}) p rfl
      (by simpa [Ne.symm htv])
  change u = v at hvu
  subst hvu
  have hwX : w ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ w, e.down⟩
  have hwp : w ∈ (p : TauCeti.ArrowWalk D.AdjHom u t).vertices := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun a ↦ a.2.1) he)
  exact hp w hwp hwX

/-- In a finite loopless `k`-vertex-strong digraph `D`, every vertex `v` has indegree at least `k`.
-/
theorem IsVertexStrong.le_inDegree [Fintype V] {D : Digraph V} {k : ℕ}
    (h : TauCeti.IsVertexStrong D.AdjHom k) (hloop : D.IsLoopless) (v : V) :
    k ≤ D.inDegree v := by
  rw [← outDegree_reverse]
  exact IsVertexStrong.le_outDegree (isVertexStrong_reverse_iff.mpr h)
    (isLoopless_reverse_iff.mpr hloop) v

/-- In a finite `k`-vertex-strong tournament `D`, every vertex `v` has outdegree at least `k`. -/
theorem IsTournament.le_outDegree_of_isVertexStrong [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {k : ℕ} (h : TauCeti.IsVertexStrong D.AdjHom k) (v : V) :
    k ≤ D.outDegree v :=
  IsVertexStrong.le_outDegree h hD.isLoopless v

/-- In a finite `k`-vertex-strong tournament `D`, every vertex `v` has indegree at least `k`. -/
theorem IsTournament.le_inDegree_of_isVertexStrong [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {k : ℕ} (h : TauCeti.IsVertexStrong D.AdjHom k) (v : V) :
    k ≤ D.inDegree v :=
  IsVertexStrong.le_inDegree h hD.isLoopless v

/-- Deleting a finite vertex set `X` from an `(#X + k)`-vertex-strong digraph `D` leaves
`D.induce (X : Set V)ᶜ` `k`-vertex-strong. -/
theorem IsVertexStrong.induce_compl {D : Digraph V} {X : Finset V} {k : ℕ}
    (h : TauCeti.IsVertexStrong D.AdjHom (#X + k)) :
    TauCeti.IsVertexStrong (D.induce (X : Set V)ᶜ).AdjHom k := by
  have hind := h.inducedHom_compl
  refine (TauCeti.isVertexStrong_congr fun x y ↦ ?_).mp hind
  exact
    { toFun := fun e ↦ ⟨induce_adj.mpr e.down⟩
      invFun := fun e ↦ ⟨induce_adj.mp e.down⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Deleting a finite vertex set `X` from an `m`-vertex-strong digraph `D` with `#X + k ≤ m` leaves
`D.induce (X : Set V)ᶜ` `k`-vertex-strong. -/
theorem IsVertexStrong.induce_compl_of_add_le {D : Digraph V} {X : Finset V} {k m : ℕ}
    (h : TauCeti.IsVertexStrong D.AdjHom m) (hkm : #X + k ≤ m) :
    TauCeti.IsVertexStrong (D.induce (X : Set V)ᶜ).AdjHom k :=
  IsVertexStrong.induce_compl (h.anti hkm)

end VertexStrongSymmetriesAndDegrees

/-! ### 2. Connectivity-Preserving Multi-Vertex Extension -/

section MultiVertexExtension
variable {V : Type*}

/-- Extending a `k`-vertex-strong induced subdigraph `D.induce U` by a finite set `Y` preserves
`k`-vertex-strongness whenever every `y ∈ Y \ U` has at least `k` out-neighbors in `U` and at least
`k` in-neighbors in `U`. Works uniformly for all `k : ℕ`, including `k = 0`. -/
theorem IsVertexStrong.induce_union {D : Digraph V} {U Y : Finset V} {k : ℕ}
    [DecidableEq V] [DecidableRel D.Adj]
    (hU : TauCeti.IsVertexStrong (D.induce (U : Set V)).AdjHom k)
    (hout : ∀ y ∈ Y, y ∉ U → k ≤ #{u ∈ U | D.Adj y u})
    (hin : ∀ y ∈ Y, y ∉ U → k ≤ #{u ∈ U | D.Adj u y}) :
    TauCeti.IsVertexStrong (D.induce ((U ∪ Y : Finset V) : Set V)).AdjHom k := by
  classical
  rw [TauCeti.isVertexStrong_def] at hU ⊢
  refine ⟨?_, fun Z hZ s hs t ht ↦ ?_⟩
  · have hsub : (U : Set V) ⊆ ((U ∪ Y : Finset V) : Set V) := by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_union_left Y hx)
    let ιV : ↥(U : Set V) → ↥((U ∪ Y : Finset V) : Set V) := fun x ↦ ⟨x.val, hsub x.property⟩
    have hinj : Function.Injective ιV := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : ↥((U ∪ Y : Finset V) : Set V) → V) h)
    exact lt_of_lt_of_le hU.1 (ENat.card_le_card_of_injective hinj)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd hZ (Nat.not_lt_zero _)
    · let ιV : ↥(U : Set V) → ↥((U ∪ Y : Finset V) : Set V) :=
        fun u ↦ ⟨u.val, Finset.mem_coe.mpr (Finset.mem_union_left Y (Finset.mem_coe.mp u.property))⟩
      have hinj : Function.Injective ιV := fun _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : ↥((U ∪ Y : Finset V) : Set V) → V) h)
      let ZU : Finset (U : Set V) := Finset.univ.filter fun u ↦ ιV u ∈ Z
      have hZUcard : #ZU ≤ #Z := by
        let e : ↥(U : Set V) ↪ ↥((U ∪ Y : Finset V) : Set V) := ⟨ιV, hinj⟩
        refine (Finset.card_map (f := e) (s := ZU)).symm.trans_le (Finset.card_le_card ?_)
        intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
        exact (Finset.mem_filter.mp hu).2
      have hZUlt : #ZU < k := hZUcard.trans_lt hZ
      have hex_start : ∃ s' : (U : Set V), s' ∉ ZU ∧
          TauCeti.ReachableAvoiding (D.induce ((U ∪ Y : Finset V) : Set V)).AdjHom
            (Z : Set ((U ∪ Y : Finset V) : Set V)) s
            ⟨s'.val, Finset.mem_coe.mpr (Finset.mem_union_left Y
                (Finset.mem_coe.mp s'.property))⟩ := by
        by_cases hsU : s.val ∈ U
        · refine ⟨⟨s.val, Finset.mem_coe.mpr hsU⟩, ?_, TauCeti.ReachableAvoiding.refl hs⟩
          simpa [ZU] using hs
        · have hsY : s.val ∈ Y :=
            (Finset.mem_union.mp (Finset.mem_coe.mp s.property)).resolve_left hsU
          let Nout : Finset (U : Set V) := Finset.univ.filter fun u ↦ D.Adj s.val u.val
          have hNout : k ≤ #Nout := by
            have hbij : #Nout = #{u ∈ U | D.Adj s.val u} := by
              refine Finset.card_bij (fun u _ ↦ u.val)
                (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_coe.mp u.property,
                  (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun u hu ↦ ⟨⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mp hu).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
            rw [hbij]
            exact hout s.val hsY hsU
          have hdiff : (Nout \ ZU).Nonempty :=
            Finset.card_pos.mp (by
              have hcard := Finset.card_sdiff_add_card_inter Nout ZU
              have hinter : #(Nout ∩ ZU) ≤ #ZU := Finset.card_le_card Finset.inter_subset_right
              omega)
          obtain ⟨s', hs'⟩ := hdiff
          rw [Finset.mem_sdiff, Finset.mem_filter] at hs'
          let s'' : ((U ∪ Y : Finset V) : Set V) :=
            ⟨s'.val, Finset.mem_coe.mpr (Finset.mem_union_left Y (Finset.mem_coe.mp s'.property))⟩
          have hs''Z : s'' ∉ Z := fun hmem ↦ hs'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
          refine ⟨s', hs'.2, (TauCeti.ReachableAvoiding.refl hs).tail ?_ hs''Z⟩
          exact ⟨induce_adj.mpr hs'.1.2⟩
      have hex_end : ∃ t' : (U : Set V), t' ∉ ZU ∧
          TauCeti.ReachableAvoiding (D.induce ((U ∪ Y : Finset V) : Set V)).AdjHom
            (Z : Set ((U ∪ Y : Finset V) : Set V))
            ⟨t'.val, Finset.mem_coe.mpr (Finset.mem_union_left Y
                (Finset.mem_coe.mp t'.property))⟩ t := by
        by_cases htU : t.val ∈ U
        · refine ⟨⟨t.val, Finset.mem_coe.mpr htU⟩, ?_, TauCeti.ReachableAvoiding.refl ht⟩
          simpa [ZU] using ht
        · have htY : t.val ∈ Y :=
            (Finset.mem_union.mp (Finset.mem_coe.mp t.property)).resolve_left htU
          let Nin : Finset (U : Set V) := Finset.univ.filter fun u ↦ D.Adj u.val t.val
          have hNin : k ≤ #Nin := by
            have hbij : #Nin = #{u ∈ U | D.Adj u t.val} := by
              refine Finset.card_bij (fun u _ ↦ u.val)
                (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_coe.mp u.property,
                  (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun u hu ↦ ⟨⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mp hu).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
            rw [hbij]
            exact hin t.val htY htU
          have hdiff : (Nin \ ZU).Nonempty :=
            Finset.card_pos.mp (by
              have hcard := Finset.card_sdiff_add_card_inter Nin ZU
              have hinter : #(Nin ∩ ZU) ≤ #ZU := Finset.card_le_card Finset.inter_subset_right
              omega)
          obtain ⟨t', ht'⟩ := hdiff
          rw [Finset.mem_sdiff, Finset.mem_filter] at ht'
          let t'' : ((U ∪ Y : Finset V) : Set V) :=
            ⟨t'.val, Finset.mem_coe.mpr (Finset.mem_union_left Y (Finset.mem_coe.mp t'.property))⟩
          have ht''Z : t'' ∉ Z := fun hmem ↦ ht'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
          refine ⟨t', ht'.2, (TauCeti.ReachableAvoiding.refl ht''Z).tail ?_ ht⟩
          exact ⟨induce_adj.mpr ht'.1.2⟩
      obtain ⟨s', hs'ZU, hs_reach⟩ := hex_start
      obtain ⟨t', ht'ZU, ht_reach⟩ := hex_end
      obtain ⟨p, hp⟩ := TauCeti.reachableAvoiding_def.mp (hU.2 ZU hZUlt hs'ZU ht'ZU)
      let ι : (D.induce (U : Set V)).Hom (D.induce ((U ∪ Y : Finset V) : Set V)) :=
        ⟨fun u ↦ ⟨u.val, Finset.mem_coe.mpr (Finset.mem_union_left Y
            (Finset.mem_coe.mp u.property))⟩,
          fun {a b} hadj ↦ by
            have hadj' : D.Adj a.val b.val :=
              (induce_adj (D := D) (S := (U : Set V))).mp hadj
            exact (induce_adj (D := D) (S := ((U ∪ Y : Finset V) : Set V))).mpr hadj'⟩
      have hmid : TauCeti.ReachableAvoiding (D.induce ((U ∪ Y : Finset V) : Set V)).AdjHom
          (Z : Set ((U ∪ Y : Finset V) : Set V))
          ⟨s'.val, Finset.mem_coe.mpr (Finset.mem_union_left Y (Finset.mem_coe.mp s'.property))⟩
          ⟨t'.val, Finset.mem_coe.mpr (Finset.mem_union_left Y
              (Finset.mem_coe.mp t'.property))⟩ := by
        refine TauCeti.reachableAvoiding_def.mpr ⟨ι.mapArrowWalk p, fun w hw hwZ ↦ ?_⟩
        have hw' : w ∈ (ι.mapArrowWalk p).vertices := hw
        rw [Hom.vertices_mapArrowWalk, List.mem_map] at hw'
        obtain ⟨u, hu, rfl⟩ := hw'
        exact hp u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwZ⟩)
      exact (hs_reach.trans hmid).trans ht_reach

/-- Set-based specialization of `IsVertexStrong.induce_union` on a finite vertex type `V`, stated
directly with `Set.ncard` and `D.outNeighborSet` / `D.inNeighborSet`. -/
theorem IsVertexStrong.induce_union_of_card_le [Finite V] {D : Digraph V} {U Y : Set V} {k : ℕ}
    (hU : TauCeti.IsVertexStrong (D.induce U).AdjHom k)
    (hout : ∀ y ∈ Y, y ∉ U → k ≤ (U ∩ D.outNeighborSet y).ncard)
    (hin : ∀ y ∈ Y, y ∉ U → k ≤ (U ∩ D.inNeighborSet y).ncard) :
    TauCeti.IsVertexStrong (D.induce (U ∪ Y)).AdjHom k := by
  classical
  let _ := Fintype.ofFinite V
  let Uf : Finset V := U.toFinset
  let Yf : Finset V := Y.toFinset
  have hUf : (Uf : Set V) = U := Set.coe_toFinset U
  have hUY : ((Uf ∪ Yf : Finset V) : Set V) = U ∪ Y := by
    simp [Uf, Yf]
  have hU' : TauCeti.IsVertexStrong (D.induce (Uf : Set V)).AdjHom k := by
    rwa [hUf]
  have hout' : ∀ y ∈ Yf, y ∉ Uf → k ≤ #{u ∈ Uf | D.Adj y u} := by
    intro y hyY hyU
    have hyY' : y ∈ Y := (Set.mem_toFinset).mp hyY
    have hyU' : y ∉ U := fun h ↦ hyU ((Set.mem_toFinset).mpr h)
    have hcard : #{u ∈ Uf | D.Adj y u} = (U ∩ D.outNeighborSet y).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext u
      simp [Uf, mem_outNeighborSet_iff]
    rw [hcard]
    exact hout y hyY' hyU'
  have hin' : ∀ y ∈ Yf, y ∉ Uf → k ≤ #{u ∈ Uf | D.Adj u y} := by
    intro y hyY hyU
    have hyY' : y ∈ Y := (Set.mem_toFinset).mp hyY
    have hyU' : y ∉ U := fun h ↦ hyU ((Set.mem_toFinset).mpr h)
    have hcard : #{u ∈ Uf | D.Adj u y} = (U ∩ D.inNeighborSet y).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext u
      simp [Uf, mem_inNeighborSet_iff]
    rw [hcard]
    exact hin y hyY' hyU'
  have hres := IsVertexStrong.induce_union hU' hout' hin'
  rwa [hUY] at hres

end MultiVertexExtension

/-! ### 3. Avoiding Set-to-Set Menger Extraction and Minimal Linkages -/

section AvoidingMenger
variable {V : Type*}

/-- **Avoiding set-to-set Menger extraction**: in a `k`-vertex-strong digraph `D` on a finite vertex
type `V`, for any subsets `A B F : Finset V` and `m : ℕ` satisfying `#F + m ≤ k`, `m ≤ #(A \ F)`,
and `m ≤ #(B \ F)`, there exist `m` pairwise vertex-disjoint directed paths from `A \ F` to
`B \ F` avoiding `F`. -/
theorem exists_disjoint_paths_avoiding_of_isVertexStrong [Finite V] [DecidableEq V]
    {D : Digraph V} {k m : ℕ} (h : TauCeti.IsVertexStrong D.AdjHom k)
    (A B F : Finset V) (hFm : #F + m ≤ k) (hA : m ≤ #(A \ F)) (hB : m ≤ #(B \ F)) :
    ∃ (a b : Fin m → V) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
      (∀ i, a i ∈ A \ F) ∧
      (∀ i, b i ∈ B \ F) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).vertices, v ∉ F) ∧
      Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices := by
  classical
  let _ := Fintype.ofFinite V
  let Fc : Set V := (F : Set V)ᶜ
  let D' : Digraph Fc := D.induce Fc
  have hD' : TauCeti.IsVertexStrong D'.AdjHom m := IsVertexStrong.induce_compl_of_add_le h hFm
  let A' : Finset Fc := Finset.univ.filter fun u ↦ u.val ∈ A
  let B' : Finset Fc := Finset.univ.filter fun u ↦ u.val ∈ B
  have hA'card : #A' = #(A \ F) := by
    refine Finset.card_bij (fun u _ ↦ u.val)
      (fun u hu ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).2, u.property⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun v hv ↦ by
        obtain ⟨hvA, hvF⟩ := Finset.mem_sdiff.mp hv
        exact ⟨⟨v, hvF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩, rfl⟩)
  have hB'card : #B' = #(B \ F) := by
    refine Finset.card_bij (fun u _ ↦ u.val)
      (fun u hu ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).2, u.property⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun v hv ↦ by
        obtain ⟨hvB, hvF⟩ := Finset.mem_sdiff.mp hv
        exact ⟨⟨v, hvF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩, rfl⟩)
  have hsep : ∀ S : Finset Fc, #S < m →
      ∃ a ∈ A', ∃ b ∈ B', TauCeti.ReachableAvoiding D'.AdjHom (S : Set Fc) a b := by
    intro S hSm
    have hexA : (A' \ S).Nonempty := Finset.card_pos.mp (by
      have hcard := Finset.card_sdiff_add_card_inter A' S
      have hinter : #(A' ∩ S) ≤ #S := Finset.card_le_card Finset.inter_subset_right
      omega)
    have hexB : (B' \ S).Nonempty := Finset.card_pos.mp (by
      have hcard := Finset.card_sdiff_add_card_inter B' S
      have hinter : #(B' ∩ S) ≤ #S := Finset.card_le_card Finset.inter_subset_right
      omega)
    obtain ⟨a, ha⟩ := hexA
    obtain ⟨b, hb⟩ := hexB
    rw [Finset.mem_sdiff] at ha hb
    exact ⟨a, ha.1, b, hb.1, hD'.reachableAvoiding hSm ha.2 hb.2⟩
  obtain ⟨a', b', P', ha', hb', hP', _, hdisj'⟩ :=
    (TauCeti.forall_exists_reachableAvoiding_iff_exists_paths (Q := D'.AdjHom) A' B' m).mp hsep
  let ι : D'.Hom D := ⟨Subtype.val, fun {x y} hadj ↦
    (induce_adj (D := D) (S := Fc)).mp hadj⟩
  refine ⟨fun i ↦ (a' i).val, fun i ↦ (b' i).val, fun i ↦ ι.mapArrowWalk (P' i),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (ha' i)).2, (a' i).property⟩
  · intro i
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (hb' i)).2, (b' i).property⟩
  · intro i
    rw [TauCeti.ArrowWalk.isPath_def, Hom.vertices_mapArrowWalk]
    exact ((TauCeti.ArrowWalk.isPath_def _).mp (hP' i)).map Subtype.val_injective
  · intro i v hv
    have hv' : v ∈ (ι.mapArrowWalk (P' i)).vertices := hv
    rw [Hom.vertices_mapArrowWalk, List.mem_map] at hv'
    obtain ⟨u, -, rfl⟩ := hv'
    exact u.property
  · intro i j hij v hvi hvj
    have hvi' : v ∈ (ι.mapArrowWalk (P' i)).vertices := hvi
    have hvj' : v ∈ (ι.mapArrowWalk (P' j)).vertices := hvj
    rw [Hom.vertices_mapArrowWalk, List.mem_map] at hvi' hvj'
    obtain ⟨u, hu, rfl⟩ := hvi'
    obtain ⟨w, hw, hwu⟩ := hvj'
    exact hdisj' hij hu ((Subtype.ext hwu.symm) ▸ hw)

/-- **Minimal avoiding set-to-set Menger linkage**: under the hypotheses of
`exists_disjoint_paths_avoiding_of_isVertexStrong`, there exists a family of `m` pairwise
vertex-disjoint directed paths from `A \ F` to `B \ F` avoiding `F` that simultaneously minimizes
the total vertex count `∑ i, (P i).vertices.length` over all avoiding pairwise vertex-disjoint
walk families from `A \ F` to `B \ F`. -/
theorem exists_minimal_disjoint_paths_avoiding_of_isVertexStrong [Finite V] [DecidableEq V]
    {D : Digraph V} {k m : ℕ} (h : TauCeti.IsVertexStrong D.AdjHom k)
    (A B F : Finset V) (hFm : #F + m ≤ k) (hA : m ≤ #(A \ F)) (hB : m ≤ #(B \ F)) :
    ∃ (a b : Fin m → V) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
      (∀ i, a i ∈ A \ F) ∧
      (∀ i, b i ∈ B \ F) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).vertices, v ∉ F) ∧
      (Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices) ∧
      ∀ (a' b' : Fin m → V) (P' : ∀ i, TauCeti.ArrowWalk D.AdjHom (a' i) (b' i)),
        (∀ i, a' i ∈ A \ F) →
        (∀ i, b' i ∈ B \ F) →
        (∀ i, ∀ v ∈ (P' i).vertices, v ∉ F) →
        (Pairwise fun i j ↦ (P' i).vertices.Disjoint (P' j).vertices) →
        ∑ i, (P i).vertices.length ≤ ∑ i, (P' i).vertices.length := by
  let Valid (w : Σ a : Fin m → V, Σ b : Fin m → V,
      ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)) : Prop :=
    (∀ i, w.1 i ∈ A \ F) ∧
    (∀ i, w.2.1 i ∈ B \ F) ∧
    (∀ i, ∀ v ∈ (w.2.2 i).vertices, v ∉ F) ∧
    Pairwise fun i j ↦ (w.2.2 i).vertices.Disjoint (w.2.2 j).vertices
  let L : Set ℕ := {n | ∃ w, Valid w ∧ ∑ i, (w.2.2 i).vertices.length = n}
  obtain ⟨a₀, b₀, P₀, ha₀, hb₀, _, hF₀, hdisj₀⟩ :=
    exists_disjoint_paths_avoiding_of_isVertexStrong h A B F hFm hA hB
  have hLne : L.Nonempty := ⟨_, ⟨⟨a₀, b₀, P₀⟩, ⟨ha₀, hb₀, hF₀, hdisj₀⟩, rfl⟩⟩
  let μ := sInf L
  have hμ_mem : μ ∈ L := Nat.sInf_mem hLne
  obtain ⟨⟨a, b, Q⟩, ⟨ha, hb, hF, hdisj⟩, hsumQ⟩ := hμ_mem
  choose P hP hPsub using fun i ↦ TauCeti.ArrowWalk.exists_isPath_vertices_subset (Q i)
  refine ⟨a, b, P, ha, hb, hP, fun i v hv ↦ hF i v (hPsub i hv), ?_,
    fun a' b' P' ha' hb' hF' hdisj' ↦ ?_⟩
  · intro i j hij v hvi hvj
    exact hdisj hij (hPsub i hvi) (hPsub j hvj)
  · have hle_sum : ∑ i, (P i).vertices.length ≤ ∑ i, (Q i).vertices.length := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hnodup : (P i).vertices.Nodup := (TauCeti.ArrowWalk.isPath_def (P i)).mp (hP i)
      have hsub_fin : (P i).vertices.toFinset ⊆ (Q i).vertices.toFinset :=
        fun x hx ↦ List.mem_toFinset.mpr (hPsub i (List.mem_toFinset.mp hx))
      simpa only [List.toFinset_card_of_nodup hnodup] using
        (Finset.card_le_card hsub_fin).trans (List.toFinset_card_le _)
    have hμ_le : μ ≤ ∑ i, (P' i).vertices.length :=
      Nat.sInf_le ⟨⟨a', b', P'⟩, ⟨ha', hb', hF', hdisj'⟩, rfl⟩
    exact hle_sum.trans (hsumQ.symm ▸ hμ_le)

end AvoidingMenger

/-! ### 4. Maximum-Degree Density and Greedy Dominating Subsets in Tournaments -/

section GreedyDominatingSubsets
variable {V : Type*}

/-- In any tournament `D` and any finite nonempty vertex subset `U`, some vertex `v ∈ U` fails to
beat at most `|U| / 2` other vertices of `U` (moreover
`2 * #{u ∈ U | u ≠ v ∧ ¬ D.Adj v u} ≤ #U - 1`). -/
theorem IsTournament.exists_mem_not_adj_le [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsTournament) {U : Finset V} (hU : U.Nonempty) :
    ∃ v ∈ U, 2 * #{u ∈ U | u ≠ v ∧ ¬ D.Adj v u} ≤ #U - 1 ∧
      #{u ∈ U | u ≠ v ∧ ¬ D.Adj v u} ≤ #U / 2 := by
  classical
  let D' : Digraph (U : Set V) := D.induce (U : Set V)
  have hD' : D'.IsTournament := hD.induce (U : Set V)
  have : Nonempty (U : Set V) := hU.to_subtype
  obtain ⟨v', -, hv'⟩ := Finset.exists_min_image (Finset.univ : Finset (U : Set V))
    (fun w ↦ D'.inDegree w) Finset.univ_nonempty
  have hsum_in : ∑ w : (U : Set V), D'.inDegree w = (#U).choose 2 := by
    rw [D'.sum_inDegree_eq_arcCount, hD'.arcCount_eq_choose_two]
    simp
  have hmul : #U * D'.inDegree v' ≤ (#U).choose 2 := by
    calc
      #U * D'.inDegree v' = ∑ _w : (U : Set V), D'.inDegree v' := by simp
      _ ≤ ∑ w : (U : Set V), D'.inDegree w :=
        Finset.sum_le_sum fun w _ ↦ hv' w (Finset.mem_univ w)
      _ = (#U).choose 2 := hsum_in
  have hchoose : 2 * (#U).choose 2 = #U * (#U - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self #U).two_dvd
  have hcard_pos : 0 < #U := Finset.card_pos.mpr hU
  have h2_le : 2 * D'.inDegree v' ≤ #U - 1 := by
    have hmul2 : #U * (2 * D'.inDegree v') ≤ #U * (#U - 1) := by
      calc
        #U * (2 * D'.inDegree v') = 2 * (#U * D'.inDegree v') := by ring
        _ ≤ 2 * (#U).choose 2 := Nat.mul_le_mul_left 2 hmul
        _ = #U * (#U - 1) := hchoose
    exact Nat.le_of_mul_le_mul_left hmul2 hcard_pos
  have hbij : #{u ∈ U | u ≠ v'.val ∧ ¬ D.Adj v'.val u} = D'.inDegree v' := by
    rw [D'.inDegree_eq_card_filter]
    refine Finset.card_bij (fun u hu ↦ ⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mp hu).1⟩)
      (fun u hu ↦ ?_) (fun _ _ _ _ heq ↦ congrArg Subtype.val heq) (fun w hw ↦ ?_)
    · obtain ⟨_, huv, hnot⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, induce_adj.mpr ((hD.adj_iff_not_adj huv).mpr hnot)⟩
    · refine ⟨w.val, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp w.property, ?_, ?_⟩, rfl⟩
      · exact fun heq ↦ hD'.isLoopless.ne_of_adj (Finset.mem_filter.mp hw).2 (Subtype.ext heq)
      · exact hD.isOriented.not_adj_symm (induce_adj.mp (Finset.mem_filter.mp hw).2)
  exact ⟨v'.val, Finset.mem_coe.mp v'.property, by rw [hbij]; exact h2_le, by rw [hbij]; omega⟩

/-- Dual maximum-degree density lemma in a tournament `D`: in any finite nonempty vertex subset `U`,
some vertex `v ∈ U` fails to be beaten by at most `|U| / 2` other vertices of `U`. -/
theorem IsTournament.exists_mem_not_adj_rev_le [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsTournament) {U : Finset V} (hU : U.Nonempty) :
    ∃ v ∈ U, 2 * #{u ∈ U | u ≠ v ∧ ¬ D.Adj u v} ≤ #U - 1 ∧
      #{u ∈ U | u ≠ v ∧ ¬ D.Adj u v} ≤ #U / 2 := by
  let decRev : DecidableRel D.reverse.Adj := fun x y ↦ ‹DecidableRel D.Adj› y x
  simpa only [reverse_adj] using
    @IsTournament.exists_mem_not_adj_le V _ D.reverse decRev (isTournament_reverse_iff.mpr hD) U hU

/-- **Greedy transitive sink-dominating subset**: in a tournament `D`, given `a : V`, a finite
subset `U : Finset V` with `a ∉ U`, and `r ≥ 1`, there exist `S : Finset V` and a source `s ∈ S`
such that `a ∈ S ⊆ insert a U`, `#S ≤ r`, `D.induce S` is transitive with unique sink `a` and
unique source `s`, and at most `#{w ∈ U | ¬ D.Adj a w} / 2^(r - 1)` vertices in `U \ S` have no
incoming arc from `S`. -/
theorem IsTournament.exists_transitive_sink_subset [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsTournament) (a : V) {U : Finset V} (haU : a ∉ U) {r : ℕ}
    (hr : 1 ≤ r) :
    ∃ (S : Finset V) (s : V), s ∈ S ∧ a ∈ S ∧ S ⊆ insert a U ∧ #S ≤ r ∧
      IsTrans (S : Set V) (D.induce (S : Set V)).Adj ∧
      (∀ x ∈ S, x ≠ a → D.Adj x a) ∧
      (∀ x ∈ S, x ≠ s → D.Adj s x) ∧
      #{w ∈ U \ S | ∀ x ∈ S, ¬ D.Adj x w} ≤ #{w ∈ U | ¬ D.Adj a w} / 2 ^ (r - 1) := by
  classical
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  simp only [Nat.add_sub_cancel]
  induction t with
  | zero =>
    refine ⟨{a}, a, Finset.mem_singleton_self a, Finset.mem_singleton_self a,
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a U), by simp, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun x y z hxy _ ↦ ?_⟩
      exact absurd (induce_adj.mp hxy) (by
        have hxa : x.val = a := Finset.mem_singleton.mp (Finset.mem_coe.mp x.property)
        have hya : y.val = a := Finset.mem_singleton.mp (Finset.mem_coe.mp y.property)
        rw [hxa, hya]
        exact hD.isLoopless.not_adj_self a)
    · intro x hx hxa
      exact absurd (Finset.mem_singleton.mp hx) hxa
    · intro x hx hxa
      exact absurd (Finset.mem_singleton.mp hx) hxa
    · have hEq : {w ∈ U \ {a} | ∀ x ∈ ({a} : Finset V), ¬ D.Adj x w} =
          {w ∈ U | ¬ D.Adj a w} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun ⟨⟨hwU, _⟩, hall⟩ ↦ ⟨hwU, hall a rfl⟩,
          fun ⟨hwU, hnot⟩ ↦ ⟨⟨hwU, fun heq ↦ haU (heq ▸ hwU)⟩, fun x hx ↦ hx ▸ hnot⟩⟩
      simp only [pow_zero, Nat.div_one]
      rw [hEq]
  | succ t ih =>
    obtain ⟨S, s, hsS, haS, hSU, hScard, hStrans, hSsink, hSsrc, hR⟩ := ih
    let R : Finset V := {w ∈ U \ S | ∀ x ∈ S, ¬ D.Adj x w}
    by_cases hRne : R.Nonempty
    · obtain ⟨v, hvR, _, hv_half⟩ := hD.exists_mem_not_adj_le hRne
      have hvR' := Finset.mem_filter.mp hvR
      have hvU : v ∈ U := (Finset.mem_sdiff.mp hvR'.1).1
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hvR'.1).2
      have hv_beats : ∀ x ∈ S, D.Adj v x := fun x hxS ↦
        (hD.adj_iff_not_adj (fun heq ↦ hvS (heq ▸ hxS) : v ≠ x)).mpr (hvR'.2 x hxS)
      refine ⟨insert v S, v, Finset.mem_insert_self v S, Finset.mem_insert_of_mem haS,
        Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem hvU, hSU⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hvS]
        omega
      · refine ⟨fun x y z hxy hyz ↦ ?_⟩
        have hxy' : D.Adj x.val y.val := induce_adj.mp hxy
        have hyz' : D.Adj y.val z.val := induce_adj.mp hyz
        have hx_mem : x.val = v ∨ x.val ∈ S := Finset.mem_insert.mp (Finset.mem_coe.mp x.property)
        have hy_mem : y.val = v ∨ y.val ∈ S := Finset.mem_insert.mp (Finset.mem_coe.mp y.property)
        have hz_mem : z.val = v ∨ z.val ∈ S := Finset.mem_insert.mp (Finset.mem_coe.mp z.property)
        have hy_ne_v : y.val ≠ v := by
          intro hyv
          rw [hyv] at hxy'
          rcases hx_mem with hxv | hxS
          · rw [hxv] at hxy'
            exact hD.isLoopless.not_adj_self v hxy'
          · exact hD.isOriented.not_adj_symm (hv_beats x.val hxS) hxy'
        have hyS : y.val ∈ S := hy_mem.resolve_left hy_ne_v
        have hz_ne_v : z.val ≠ v := by
          intro hzv
          rw [hzv] at hyz'
          exact hD.isOriented.not_adj_symm (hv_beats y.val hyS) hyz'
        have hzS : z.val ∈ S := hz_mem.resolve_left hz_ne_v
        rcases hx_mem with hxv | hxS
        · exact induce_adj.mpr (by rw [hxv]; exact hv_beats z.val hzS)
        · have hxz' : D.Adj x.val z.val := by
            have h1 : (D.induce (S : Set V)).Adj ⟨x.val, Finset.mem_coe.mpr hxS⟩
                ⟨y.val, Finset.mem_coe.mpr hyS⟩ :=
              (induce_adj (D := D) (S := (S : Set V))).mpr hxy'
            have h2 : (D.induce (S : Set V)).Adj ⟨y.val, Finset.mem_coe.mpr hyS⟩
                ⟨z.val, Finset.mem_coe.mpr hzS⟩ :=
              (induce_adj (D := D) (S := (S : Set V))).mpr hyz'
            exact (induce_adj (D := D) (S := (S : Set V))).mp (hStrans.trans _ _ _ h1 h2)
          exact (induce_adj (D := D) (S := ((insert v S : Finset V) : Set V))).mpr hxz'
      · intro x hx hxa
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hv_beats a haS
        · exact hSsink x hxS hxa
      · intro x hx hxv
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact absurd rfl hxv
        · exact hv_beats x hxS
      · have hR'_sub : {w ∈ U \ insert v S | ∀ x ∈ insert v S, ¬ D.Adj x w} ⊆
            {w ∈ R | w ≠ v ∧ ¬ D.Adj v w} := by
          intro w hw
          rw [Finset.mem_filter, Finset.mem_sdiff] at hw
          have hw_not_S : w ∉ S := fun hwS ↦ hw.1.2 (Finset.mem_insert_of_mem hwS)
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1.1, hw_not_S⟩,
              fun x hxS ↦ hw.2 x (Finset.mem_insert_of_mem hxS)⟩,
              fun hwv ↦ hw.1.2 (hwv ▸ Finset.mem_insert_self v S),
              hw.2 v (Finset.mem_insert_self v S)⟩
        calc
          #{w ∈ U \ insert v S | ∀ x ∈ insert v S, ¬ D.Adj x w}
              ≤ #{w ∈ R | w ≠ v ∧ ¬ D.Adj v w} := Finset.card_le_card hR'_sub
          _ ≤ #R / 2 := hv_half
          _ ≤ (#{w ∈ U | ¬ D.Adj a w} / 2 ^ t) / 2 := Nat.div_le_div_right hR
          _ = #{w ∈ U | ¬ D.Adj a w} / 2 ^ (t + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ]
    · have hR0 : #R = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hRne)
      exact ⟨S, s, hsS, haS, hSU, by omega, hStrans, hSsink, hSsrc, hR0.symm ▸ Nat.zero_le _⟩

/-- **Greedy transitive source-dominating subset** (dual to
`IsTournament.exists_transitive_sink_subset`): in a tournament `D`, given `a : V`, a finite subset
`U : Finset V` with `a ∉ U`, and `r ≥ 1`, there exist `S : Finset V` and a sink `s ∈ S` such that
`a ∈ S ⊆ insert a U`, `#S ≤ r`, `D.induce S` is transitive with unique source `a` and unique sink
`s`, and at most `#{w ∈ U | ¬ D.Adj w a} / 2^(r - 1)` vertices in `U \ S` have no outgoing arc to
`S`. -/
theorem IsTournament.exists_transitive_source_subset [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsTournament) (a : V) {U : Finset V} (haU : a ∉ U) {r : ℕ}
    (hr : 1 ≤ r) :
    ∃ (S : Finset V) (s : V), s ∈ S ∧ a ∈ S ∧ S ⊆ insert a U ∧ #S ≤ r ∧
      IsTrans (S : Set V) (D.induce (S : Set V)).Adj ∧
      (∀ x ∈ S, x ≠ a → D.Adj a x) ∧
      (∀ x ∈ S, x ≠ s → D.Adj x s) ∧
      #{w ∈ U \ S | ∀ x ∈ S, ¬ D.Adj w x} ≤ #{w ∈ U | ¬ D.Adj w a} / 2 ^ (r - 1) := by
  let decRev : DecidableRel D.reverse.Adj := fun x y ↦ ‹DecidableRel D.Adj› y x
  obtain ⟨S, s, hsS, haS, hSU, hScard, hStrans, hSsink, hSsrc, hR⟩ :=
    @IsTournament.exists_transitive_sink_subset V _ D.reverse decRev
      (isTournament_reverse_iff.mpr hD) a U haU r hr
  refine ⟨S, s, hsS, haS, hSU, hScard, ⟨fun x y z hxy hyz ↦ ?_⟩, hSsink, hSsrc, hR⟩
  have hyz' : (D.reverse.induce (S : Set V)).Adj z y :=
    (induce_adj (D := D.reverse)).mpr ((induce_adj (D := D)).mp hyz)
  have hxy' : (D.reverse.induce (S : Set V)).Adj y x :=
    (induce_adj (D := D.reverse)).mpr ((induce_adj (D := D)).mp hxy)
  exact (induce_adj (D := D)).mpr ((induce_adj (D := D.reverse)).mp (hStrans.trans z y x hyz' hxy'))

end GreedyDominatingSubsets

/-! ### 5. Nontrivial Sharpness Witnesses -/

section Witnesses

/-- Positive and negative threshold witness on `Fin 3`: `cycTournamentFinThree` is
`1`-vertex-strong, yet fails to be `2`-vertex-strong (every vertex has outdegree `1`). -/
theorem exists_fin_three_isVertexStrong_one_not_two :
    TauCeti.IsVertexStrong cycTournamentFinThree.AdjHom 1 ∧
      ¬ TauCeti.IsVertexStrong cycTournamentFinThree.AdjHom 2 := by
  refine ⟨isVertexStrong_one_iff.mpr ⟨inferInstance, ?_⟩, fun h2 ↦ ?_⟩
  · rw [← cycTournamentFinThree.isStronglyConnected_iff]
    exact isStronglyConnected_cycTournamentFinThree
  · have hdeg := isTournament_cycTournamentFinThree.le_outDegree_of_isVertexStrong h2 0
    have hout1 : cycTournamentFinThree.outDegree 0 = 1 := by
      rw [cycTournamentFinThree.outDegree_eq_card_filter]
      decide
    omega

/-- Sharpness witness on `Fin 4` for `IsVertexStrong.induce_union`: adjoining vertex `3` with arcs
to all of `{0, 1, 2}` makes `D.induce {0, 1, 2}` isomorphic to `cycTournamentFinThree` (hence
`1`-vertex-strong) and gives `3` three out-neighbors in `{0, 1, 2}` yet zero in-neighbors, so
`D.induce ({0, 1, 2} ∪ {3})` fails to be `1`-vertex-strong. -/
theorem exists_fin_four_one_sided_extension_not_isVertexStrong :
    ∃ (D : Digraph (Fin 4)) (_ : DecidableRel D.Adj), D.IsTournament ∧
      TauCeti.IsVertexStrong (D.induce (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))).AdjHom 1 ∧
      1 ≤ #{u ∈ ({0, 1, 2} : Finset (Fin 4)) | D.Adj 3 u} ∧
      #{u ∈ ({0, 1, 2} : Finset (Fin 4)) | D.Adj u 3} = 0 ∧
      ¬ TauCeti.IsVertexStrong
        (D.induce (({0, 1, 2} ∪ {3} : Finset (Fin 4)) : Set (Fin 4))).AdjHom 1 := by
  let D : Digraph (Fin 4) :=
    ⟨fun u v ↦
      (u = 3 ∧ v ≠ 3) ∨
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)⟩
  let decD : DecidableRel D.Adj := fun u v ↦ inferInstanceAs
    (Decidable ((u = 3 ∧ v ≠ 3) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))
  have hD : D.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    refine ⟨by decide, fun u v hne ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [D]
  let U : Finset (Fin 4) := {0, 1, 2}
  let φ : cycTournamentFinThree.Iso (D.induce (U : Set (Fin 4))) :=
    { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by
        fin_cases i <;> simp [U]⟩
      invFun := fun x ↦ ⟨x.val.val, by
        have hx : x.val ∈ U := Finset.mem_coe.mp x.property
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h <;> simp [h]⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by
        apply Subtype.ext
        have hx : x.val ∈ U := Finset.mem_coe.mp x.property
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h <;> simp [h]
      map_rel_iff' := by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [D, cycTournamentFinThree_adj] }
  have hUvs : TauCeti.IsVertexStrong (D.induce (U : Set (Fin 4))).AdjHom 1 :=
    (φ.isVertexStrong_iff).mp exists_fin_three_isVertexStrong_one_not_two.1
  have hnot : ¬ TauCeti.IsVertexStrong (D.induce ((U ∪ {3} : Finset (Fin 4)) : Set (Fin 4))).AdjHom
      1 := by
    classical
    intro hvs
    have hin : 1 ≤ (D.induce ((U ∪ {3} : Finset (Fin 4)) : Set (Fin 4))).inDegree
        ⟨3, Finset.mem_coe.mpr (by simp [U])⟩ :=
      IsVertexStrong.le_inDegree hvs (hD.isLoopless.induce _) _
    rw [inDegree_eq_card_filter] at hin
    have hzero : #{u : ((U ∪ {3} : Finset (Fin 4)) : Set (Fin 4)) |
        (D.induce _).Adj u ⟨3, Finset.mem_coe.mpr (by simp [U])⟩} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨u, hu⟩ _ hadj
      have hadj' : D.Adj u 3 := induce_adj.mp hadj
      rcases hadj' with ⟨_, hne⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h0⟩ <;> simp_all
    rw [hzero] at hin
    exact Nat.not_succ_le_zero 0 hin
  refine ⟨D, decD, hD, hUvs, ?_, ?_, hnot⟩
  · decide
  · decide

end Witnesses

end Digraph
