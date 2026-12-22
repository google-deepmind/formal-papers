module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.Basic
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays

/-!
# Bounded-Length Closed-Walk Algebra and Connected-Component Reduction

This module provides algebraic tools for `SimpleGraph.ClosedWalkGenerated` used in the proof of
Hamann's planar closed-walk generation theorem:

* `SimpleGraph.HasBoundedClosedWalkGenerator`: uniform length-bound formulation equivalent to
  `SimpleGraph.HasFiniteOrbitClosedWalkGenerator` for locally finite quasi-transitive actions.
* Path-detour, spur-chain, edge-replacement, vertex-repeat splitting, and simple-cycle generation
  lemmas for `SimpleGraph.ClosedWalkGenerated`.
* Realization homomorphisms lifting bounded-length closed-walk generation from auxiliary graphs
  (such as torsos and star-torsos) back to `G`.
* Reduction of `SimpleGraph.HasBoundedClosedWalkGenerator` to connected components, and the
  `SimpleGraph.HasAtMostOneEnd` predicate.
-/

@[expose] public section

namespace SimpleGraph

section BoundedGenerators

variable {V W : Type*}

/-- A graph $G$ has a *bounded-length closed-walk generator* if closed walks of length at most some
uniform bound $N$ generate `SimpleGraph.closedSeqWalks`. -/
def HasBoundedClosedWalkGenerator (G : SimpleGraph V) : Prop :=
  ∃ N : ℕ, G.GeneratesClosedWalks {L ∈ G.closedSeqWalks | L.length ≤ N} G.closedSeqWalks

/-- Definitional unfolding of `SimpleGraph.HasBoundedClosedWalkGenerator`. -/
@[simp] lemma hasBoundedClosedWalkGenerator_iff (G : SimpleGraph V) :
    G.HasBoundedClosedWalkGenerator ↔
      ∃ N : ℕ, G.GeneratesClosedWalks {L ∈ G.closedSeqWalks | L.length ≤ N} G.closedSeqWalks :=
  Iff.rfl

/-- A graph $G$ has *at most one end* if removing any finite vertex set leaves at most one infinite
connected component. -/
def HasAtMostOneEnd (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, S.Finite →
    ∀ C₁ C₂ : (G.induce Sᶜ).ConnectedComponent,
      C₁.supp.Infinite → C₂.supp.Infinite → C₁ = C₂

/-- Definitional unfolding of `SimpleGraph.HasAtMostOneEnd`. -/
@[simp] lemma hasAtMostOneEnd_iff (G : SimpleGraph V) :
    G.HasAtMostOneEnd ↔
      ∀ S : Set V, S.Finite →
        ∀ C₁ C₂ : (G.induce Sᶜ).ConnectedComponent,
          C₁.supp.Infinite → C₂.supp.Infinite → C₁ = C₂ :=
  Iff.rfl

/-- Every finite graph has at most one end. -/
theorem hasAtMostOneEnd_of_finite [Finite V] (G : SimpleGraph V) : G.HasAtMostOneEnd := by
  intro S _ C₁ _ hinf
  exact (hinf (Set.toFinite _)).elim

private theorem Iso.hasBoundedClosedWalkGenerator_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (hG : G.HasBoundedClosedWalkGenerator) : H.HasBoundedClosedWalkGenerator := by
  obtain ⟨N, hgen⟩ := hG
  refine ⟨N, fun L hL ↦ ?_⟩
  have hpre : G.IsClosedSeqWalk (L.map f.symm) := f.symm.isClosedSeqWalk_map hL
  have hg := f.closedWalkGenerated_map (hgen hpre)
  have hmap_id : (L.map f.symm).map f = L := by
    rw [List.map_map]; simp [Function.comp_def]
  rw [hmap_id] at hg
  refine hg.mono ?_
  rintro _ ⟨M, ⟨hMcl, hMlen⟩, rfl⟩
  exact ⟨f.isClosedSeqWalk_map hMcl, by simpa using hMlen⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasBoundedClosedWalkGenerator`. -/
theorem Iso.hasBoundedClosedWalkGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.HasBoundedClosedWalkGenerator ↔ H.HasBoundedClosedWalkGenerator :=
  ⟨e.hasBoundedClosedWalkGenerator_of_iso, e.symm.hasBoundedClosedWalkGenerator_of_iso⟩

private theorem Iso.hasAtMostOneEnd_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (hA : G.HasAtMostOneEnd) : H.HasAtMostOneEnd := by
  intro S hS C₁ C₂ hinf₁ hinf₂
  let S' : Set V := f ⁻¹' S
  have hS' : S'.Finite := hS.preimage f.injective.injOn
  let e' : G.induce S'ᶜ ≃g H.induce Sᶜ :=
    { toFun := fun x ↦ ⟨f x.val, x.property⟩
      invFun := fun y ↦ ⟨f.symm y.val, by
        intro hmem; exact y.property (by simpa [S'] using hmem)⟩
      left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.val)
      map_rel_iff' := fun {x y} ↦ f.map_rel_iff }
  let C₁' : (G.induce S'ᶜ).ConnectedComponent := C₁.map e'.symm.toHom
  let C₂' : (G.induce S'ᶜ).ConnectedComponent := C₂.map e'.symm.toHom
  have hmap_supp : ∀ C : (H.induce Sᶜ).ConnectedComponent,
      (C.map e'.symm.toHom).supp = e'.symm '' C.supp := by
    intro C
    ext x
    constructor
    · intro hx
      refine ⟨e' x, ?_, e'.symm_apply_apply x⟩
      change (H.induce Sᶜ).connectedComponentMk (e' x) = C
      induction C using ConnectedComponent.ind with
      | _ y =>
        change (G.induce S'ᶜ).connectedComponentMk x =
          (G.induce S'ᶜ).connectedComponentMk (e'.symm y) at hx
        have hr := ConnectedComponent.exact hx
        have hr' := hr.map e'.toHom
        simpa using ConnectedComponent.sound hr'
    · rintro ⟨y, hy, rfl⟩
      change (G.induce S'ᶜ).connectedComponentMk (e'.symm y) = C.map e'.symm.toHom
      have hy' : (H.induce Sᶜ).connectedComponentMk y = C := hy
      rw [← hy']; rfl
  have hinf₁' : C₁'.supp.Infinite := by
    rw [hmap_supp]; exact hinf₁.image e'.symm.injective.injOn
  have hinf₂' : C₂'.supp.Infinite := by
    rw [hmap_supp]; exact hinf₂.image e'.symm.injective.injOn
  have heq' : C₁' = C₂' := hA S' hS' C₁' C₂' hinf₁' hinf₂'
  have hback : ∀ C : (H.induce Sᶜ).ConnectedComponent,
      (C.map e'.symm.toHom).map e'.toHom = C := by
    intro C
    induction C using ConnectedComponent.ind with
    | _ y =>
      change (H.induce Sᶜ).connectedComponentMk (e' (e'.symm y)) = _
      simp
  rw [← hback C₁, ← hback C₂, show C₁.map e'.symm.toHom = C₂.map e'.symm.toHom from heq']

/-- Graph isomorphism invariance of `SimpleGraph.HasAtMostOneEnd`. -/
theorem Iso.hasAtMostOneEnd_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasAtMostOneEnd ↔ H.HasAtMostOneEnd :=
  ⟨e.hasAtMostOneEnd_of_iso, e.symm.hasAtMostOneEnd_of_iso⟩

/-- In a locally finite graph, the set of `IsSeqWalk`s of length at most `k` starting at `v` is
finite. -/
theorem finite_isSeqWalk_head_eq_length_le (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    ∀ k : ℕ, {L : List V | G.IsSeqWalk L ∧ L.length ≤ k ∧ L.head? = some v}.Finite
  | 0 => by
    refine Set.finite_empty.subset ?_
    rintro L ⟨⟨hne, _⟩, hlen, _⟩
    exact (hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))).elim
  | k + 1 => by
    let stepVerts : Set V := insert v (G.neighborSet v)
    have hstepFin : stepVerts.Finite := by
      simpa [stepVerts] using (G.neighborFinset v).finite_toSet.insert v
    have hsub :
        {L : List V | G.IsSeqWalk L ∧ L.length ≤ k + 1 ∧ L.head? = some v} ⊆
        {[v]} ∪ ⋃ w ∈ stepVerts, (List.cons v) ''
          {M : List V | G.IsSeqWalk M ∧ M.length ≤ k ∧ M.head? = some w} := by
      rintro L ⟨⟨hne, hch⟩, hlen, hhd⟩
      rcases L with _ | ⟨x, rest⟩
      · exact (hne rfl).elim
      · simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rcases rest with _ | ⟨w, tail⟩
        · exact Or.inl rfl
        · refine Or.inr (Set.mem_biUnion (x := w) ?_ ⟨w :: tail, ?_, rfl⟩)
          · rcases (List.isChain_cons_cons.mp hch).1 with rfl | hadj
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ hadj
          · exact ⟨⟨List.cons_ne_nil w tail, (List.isChain_cons_cons.mp hch).2⟩,
              by simpa using hlen, rfl⟩
    refine (Set.finite_singleton [v] |>.union (hstepFin.biUnion fun w _ ↦ ?_)).subset hsub
    exact (finite_isSeqWalk_head_eq_length_le G w k).image _

/-- For a locally finite graph with a quasi-transitive isometric action, a uniform closed-walk
length bound implies `SimpleGraph.HasFiniteOrbitClosedWalkGenerator`. -/
theorem hasFiniteOrbitClosedWalkGenerator_of_bounded {G : SimpleGraph V} [G.LocallyFinite]
    {Γ : Type*} [Group Γ] [MulAction Γ V] (hqt : G.IsQuasiTransitiveAction Γ)
    (hbdd : G.HasBoundedClosedWalkGenerator) :
    G.HasFiniteOrbitClosedWalkGenerator Γ := by
  have : Finite (MulAction.orbitRel.Quotient Γ V) := hqt.1
  have : G.IsIsometricAction Γ := hqt.2
  obtain ⟨N, hgen⟩ := hbdd
  let reps : Set V := Set.range (fun q : MulAction.orbitRel.Quotient Γ V ↦ Quotient.out q)
  have hrepsFin : reps.Finite := Set.finite_range _
  let 𝒲₀ : Set (List V) :=
    ⋃ r ∈ reps, {L ∈ G.closedSeqWalks | L.length ≤ N ∧ L.head? = some r}
  have h𝒲₀Fin : 𝒲₀.Finite := hrepsFin.biUnion fun r _ ↦
    (finite_isSeqWalk_head_eq_length_le G r N).subset fun L ⟨hcl, hlen, hhd⟩ ↦
      ⟨hcl.isSeqWalk, hlen, hhd⟩
  have h𝒲₀Sub : 𝒲₀ ⊆ G.closedSeqWalks := by
    rintro L hL
    rcases Set.mem_iUnion₂.mp hL with ⟨_, _, hcl, _, _⟩
    exact hcl
  refine ⟨𝒲₀, h𝒲₀Fin, h𝒲₀Sub, GeneratesClosedWalks.trans ?_ hgen⟩
  rintro L ⟨hcl, hlen⟩
  rcases L with _ | ⟨v, rest⟩
  · exact (hcl.1 rfl).elim
  · let q : MulAction.orbitRel.Quotient Γ V := ⟦v⟧
    have hrel : MulAction.orbitRel Γ V (Quotient.out q) v := Quotient.exact (Quotient.out_eq q)
    obtain ⟨g, hg⟩ := hrel
    let L₀ : List V := (v :: rest).map (g • ·)
    have hL₀cl : G.IsClosedSeqWalk L₀ := hcl.map_smul g
    have hL₀hd : L₀.head? = some (Quotient.out q) := by
      simp only [L₀, List.map_cons, List.head?_cons, Option.some.injEq]
      exact hg
    have hL₀mem : L₀ ∈ 𝒲₀ :=
      Set.mem_biUnion ⟨q, rfl⟩ ⟨hL₀cl, by simpa [L₀] using hlen, hL₀hd⟩
    have hLeq : v :: rest = L₀.map (g⁻¹ • ·) := by
      simp [L₀, List.map_map, Function.comp_def, inv_smul_smul]
    exact .base ⟨g⁻¹, L₀, hL₀mem, hLeq⟩ hcl

end BoundedGenerators

section WalkAlgebra

variable {V W : Type*}

/-- Every closed walk `W` generated from `𝒲` remains generated after inserting a repetition of its
head at the end and removing it; helper for chaining two closed walks sharing a vertex. -/
theorem ClosedWalkGenerated.sum_at_head {G : SimpleGraph V} {𝒲 : Set (List V)}
    {x : V} {P Q : List V}
    (h₁ : G.ClosedWalkGenerated 𝒲 (x :: P))
    (h₂ : G.ClosedWalkGenerated 𝒲 (x :: Q)) :
    G.ClosedWalkGenerated 𝒲 (x :: (P ++ x :: Q)) := by
  have h₁' := h₁.append_head (List.cons_ne_nil x P)
  have h₂' := h₂.append_head (List.cons_ne_nil x Q)
  have hsum := ClosedWalkGenerated.sum (G := G) (𝒲 := 𝒲)
    (W₁ := (x :: P) ++ [x]) (W₂ := (x :: Q) ++ [x])
    (by simp) (by simp)
    (by simp [List.getLast_append_of_ne_nil])
    (by simp [List.getLast_append_of_ne_nil])
    (by simp [List.getLast_append_of_ne_nil])
    h₁' h₂'
  have heq : sumSeqWalk ((x :: P) ++ [x]) ((x :: Q) ++ [x]) =
      (x :: (P ++ x :: Q)) ++ [x] := by
    simp [sumSeqWalk_def]
  rw [heq] at hsum
  exact hsum.of_append_head (List.cons_ne_nil x _)

/-- Inserting a consecutive repetition `[v, v]` (reverse of `delRep`) works when `v` is the
first element. -/
theorem ClosedWalkGenerated.cons_dup {G : SimpleGraph V} {𝒲 : Set (List V)} {v : V} {rest : List V}
    (h : G.ClosedWalkGenerated 𝒲 (v :: rest)) :
    G.ClosedWalkGenerated 𝒲 (v :: v :: rest) := by
  simpa using ClosedWalkGenerated.addRep [] v rest (by simpa using h)

/-- Deleting a consecutive repetition at the head preserves `ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.of_cons_dup {G : SimpleGraph V} {𝒲 : Set (List V)}
    {v : V} {rest : List V} (h : G.ClosedWalkGenerated 𝒲 (v :: v :: rest)) :
    G.ClosedWalkGenerated 𝒲 (v :: rest) := by
  simpa using ClosedWalkGenerated.delRep [] v rest (by simpa using h)

/-- Inserting a `WalkStep`-spur `[u, w, u]` between `[u]` and `B` preserves
`ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.addWalkStepSpur {G : SimpleGraph V} {𝒲 : Set (List V)}
    (A : List V) {u w : V} (B : List V) (hs : G.WalkStep u w)
    (h : G.ClosedWalkGenerated 𝒲 (A ++ [u] ++ B)) :
    G.ClosedWalkGenerated 𝒲 (A ++ [u, w, u] ++ B) := by
  have hrep : G.ClosedWalkGenerated 𝒲 (A ++ [u, u] ++ B) := .addRep A u B h
  rcases hs with rfl | hadj
  · have hrep2 : G.ClosedWalkGenerated 𝒲 ((A ++ [u]) ++ [u, u] ++ B) :=
      .addRep (A ++ [u]) u B (by simpa [List.append_assoc] using hrep)
    simpa [List.append_assoc] using hrep2
  · exact .addSpur A B hadj hrep

/-- Deleting a `WalkStep`-spur `[u, w, u]` down to `[u]` preserves `ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.delWalkStepSpur {G : SimpleGraph V} {𝒲 : Set (List V)}
    (A : List V) (u w : V) (B : List V)
    (h : G.ClosedWalkGenerated 𝒲 (A ++ [u, w, u] ++ B)) :
    G.ClosedWalkGenerated 𝒲 (A ++ [u] ++ B) :=
  .delRep A u B (.delSpur A u w B h)

/-- Inserting a backtracking path `(u :: P) ++ [t] ++ P.reverse ++ [u]` at `u` preserves
`SimpleGraph.ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.addPathSpur {G : SimpleGraph V} {𝒲 : Set (List V)}
    (A B : List V) :
    ∀ {u t : V} (P : List V), ((u :: P) ++ [t]).IsChain G.WalkStep →
      G.ClosedWalkGenerated 𝒲 (A ++ [u] ++ B) →
      G.ClosedWalkGenerated 𝒲 (A ++ (u :: P) ++ [t] ++ P.reverse ++ [u] ++ B)
  | u, t, [], hch, h => by
    have hut : G.WalkStep u t := (List.isChain_cons_cons.mp hch).1
    simpa [List.append_assoc] using h.addWalkStepSpur A B hut
  | u, t, w :: rest, hch, h => by
    obtain ⟨huw, hrest⟩ := List.isChain_cons_cons.mp hch
    have h1 : G.ClosedWalkGenerated 𝒲 ((A ++ [u]) ++ [w] ++ (u :: B)) := by
      simpa [List.append_assoc] using h.addWalkStepSpur A B huw
    have h2 := ClosedWalkGenerated.addPathSpur (A ++ [u]) (u :: B) rest hrest h1
    simpa [List.append_assoc] using h2

/-- Deleting a backtracking path `(u :: P) ++ [t] ++ P.reverse ++ [u]` down to `[u]` preserves
`SimpleGraph.ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.delPathSpur {G : SimpleGraph V} {𝒲 : Set (List V)}
    (A B : List V) :
    ∀ {u t : V} (P : List V),
      G.ClosedWalkGenerated 𝒲 (A ++ (u :: P) ++ [t] ++ P.reverse ++ [u] ++ B) →
      G.ClosedWalkGenerated 𝒲 (A ++ [u] ++ B)
  | u, t, [], h =>
    (by simpa [List.append_assoc] using h :
      G.ClosedWalkGenerated 𝒲 (A ++ [u, t, u] ++ B)).delWalkStepSpur A u t B
  | u, t, w :: rest, h => by
    have h' : G.ClosedWalkGenerated 𝒲
        ((A ++ [u]) ++ (w :: rest) ++ [t] ++ rest.reverse ++ [w] ++ (u :: B)) := by
      simpa [List.append_assoc] using h
    have h1 := ClosedWalkGenerated.delPathSpur (A ++ [u]) (u :: B) rest h'
    exact (by simpa [List.append_assoc] using h1 :
      G.ClosedWalkGenerated 𝒲 (A ++ [u, w, u] ++ B)).delWalkStepSpur A u w B

/-- Transport of a singleton `[u]` along a `WalkStep` to `[v]`. -/
theorem ClosedWalkGenerated.singleton_of_walkStep {G : SimpleGraph V} {𝒲 : Set (List V)}
    {u v : V} (hu : G.ClosedWalkGenerated 𝒲 [u]) (hs : G.WalkStep u v) :
    G.ClosedWalkGenerated 𝒲 [v] := by
  rcases hs with rfl | hadj
  · exact hu
  · have h1 : G.ClosedWalkGenerated 𝒲 [u, v, u] := hu.addWalkStepSpur [] [] (Or.inr hadj)
    have h2 : G.ClosedWalkGenerated 𝒲 [v, u, u] := by simpa using h1.rotate
    have h3 : G.ClosedWalkGenerated 𝒲 [v, u] := ClosedWalkGenerated.delRep [v] u [] h2
    have h4 : G.ClosedWalkGenerated 𝒲 [v, u, v] := by
      simpa using h3.append_head (by simp)
    exact ClosedWalkGenerated.delWalkStepSpur [] v u [] (by simpa using h4)

/-- Transport of a singleton `[u]` to `[v]` along any `G.Reachable u v`. -/
theorem ClosedWalkGenerated.singleton_of_reachable {G : SimpleGraph V} {𝒲 : Set (List V)}
    {u v : V} (hu : G.ClosedWalkGenerated 𝒲 [u]) (hr : G.Reachable u v) :
    G.ClosedWalkGenerated 𝒲 [v] := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hu.singleton_of_walkStep (Or.inr hadj))

/-- Replacing a single step `[u, v]` inside a closed walk by a path `u :: P ++ [v]` using a
generated closed walk `u :: P ++ [v]` preserves `ClosedWalkGenerated`. -/
theorem ClosedWalkGenerated.replace_step_by_path {G : SimpleGraph V} {𝒲 : Set (List V)}
    {u v : V} {A B P : List V}
    (hW : G.ClosedWalkGenerated 𝒲 (A ++ [u, v] ++ B))
    (hC : G.ClosedWalkGenerated 𝒲 (u :: P ++ [v])) :
    G.ClosedWalkGenerated 𝒲 (A ++ (u :: P ++ [v]) ++ B) := by
  have h1 : G.ClosedWalkGenerated 𝒲 (u :: (v :: (B ++ A))) := by
    have hW' : G.ClosedWalkGenerated 𝒲 (A ++ ([u, v] ++ B)) := by
      simpa [List.append_assoc] using hW
    have hrot := hW'.append_comm
    simpa [List.append_assoc] using hrot
  have hC_u : G.ClosedWalkGenerated 𝒲 (u :: (P ++ [v])) := by simpa using hC
  have hsum : G.ClosedWalkGenerated 𝒲 (u :: (P ++ [v]) ++ (u :: v :: (B ++ A))) := by
    simpa [List.append_assoc] using ClosedWalkGenerated.sum_at_head hC_u h1
  have hsp : G.ClosedWalkGenerated 𝒲 ((u :: P) ++ [v, u, v] ++ (B ++ A)) := by
    simpa [List.append_assoc] using hsum
  have hdel : G.ClosedWalkGenerated 𝒲 ((u :: P) ++ [v] ++ (B ++ A)) :=
    hsp.delWalkStepSpur (u :: P) v u (B ++ A)
  have hdel' : G.ClosedWalkGenerated 𝒲 (((u :: P ++ [v]) ++ B) ++ A) := by
    simpa [List.append_assoc] using hdel
  simpa [List.append_assoc] using hdel'.append_comm

/-- Splitting a closed walk `L` at a repeated vertex `L[i] = L[j]` (`i < j`) expresses `L` via
`ClosedWalkGenerated` from two strictly shorter walks (or one shorter walk if `j = i + 1`). -/
theorem closedWalkGenerated_of_split_repeat {G : SimpleGraph V} {𝒲 : Set (List V)}
    {L : List V} (hcl : G.IsClosedSeqWalk L)
    {i j : ℕ} (hij : i < j) (hj : j < L.length)
    (hLij : L[i]'(Nat.lt_trans hij hj) = L[j]'hj)
    (hgen_lt : ∀ M : List V, M.length < L.length → G.IsClosedSeqWalk M →
      G.ClosedWalkGenerated 𝒲 M) :
    G.ClosedWalkGenerated 𝒲 L := by
  set x : V := L[i]'(Nat.lt_trans hij hj)
  let A : List V := L.take i
  let R : List V := L.drop i
  have hLA : A ++ R = L := List.take_append_drop i L
  have hW'_cl : G.IsClosedSeqWalk (R ++ A) := (hLA.symm ▸ hcl).append_comm
  let k : ℕ := j - i
  have hR_len : R.length = L.length - i := by simp [R]
  have hk_lt_R : k < R.length := by omega
  have hR0 : R[0]'(by omega) = x := by simp [R, x]
  have hRk : R[k]'hk_lt_R = x := by
    have hidx : i + k = j := by omega
    simp only [R, List.getElem_drop, hidx]; exact hLij.symm
  generalize hP_def : (R.take k).tail = P
  have htake_k : R.take k = x :: P := by
    have htk_pos : 0 < (R.take k).length := by rw [List.length_take]; omega
    have hne_tk : R.take k ≠ [] := List.ne_nil_of_length_pos htk_pos
    have hhd : (R.take k).head hne_tk = x := by
      rw [← List.getElem_zero htk_pos, List.getElem_take, hR0]
    rw [← hP_def, ← hhd]; exact (List.cons_head_tail hne_tk).symm
  generalize hQ_def : (R.drop k).tail ++ A = Q
  have hdrop_k : R.drop k ++ A = x :: Q := by
    have hcons : R.drop k = R[k]'hk_lt_R :: R.drop (k + 1) := List.drop_eq_getElem_cons hk_lt_R
    rw [← hQ_def, hcons, hRk]; rfl
  have hRA_eq : R ++ A = (x :: P) ++ (x :: Q) := by
    rw [← List.take_append_drop k R, List.append_assoc, htake_k, hdrop_k]
  have hlen_XP : (x :: P).length = k := by
    rw [← htake_k, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk_lt_R)]
  have hlen_RA : (R ++ A).length = L.length := by
    have hLA_len := congrArg List.length hLA
    simp only [List.length_append] at hLA_len ⊢; omega
  have hlen_XQ : (x :: Q).length = L.length - k := by
    have htot : ((x :: P) ++ (x :: Q)).length = L.length := hRA_eq ▸ hlen_RA
    rw [List.length_append, hlen_XP] at htot; omega
  suffices hgen_RA : G.ClosedWalkGenerated 𝒲 (R ++ A) by rw [← hLA]; exact hgen_RA.append_comm
  rw [hRA_eq] at hW'_cl ⊢
  cases P with
  | nil =>
    have hXQ_cl : G.IsClosedSeqWalk (x :: Q) :=
      (isClosedSeqWalk_addRep_iff [] x Q).mp (by simpa using hW'_cl)
    have hXQ_gen := hgen_lt (x :: Q) (by simp at hlen_XP; omega) hXQ_cl
    simpa using ClosedWalkGenerated.addRep [] x Q (by simpa using hXQ_gen)
  | cons p ps =>
    have hk2 : 2 ≤ k := by simp only [List.length_cons] at hlen_XP; omega
    cases Q with
    | nil =>
      have hXP_cl : G.IsClosedSeqWalk (x :: p :: ps) := by
        have hrot := hW'_cl.append_comm
        exact (isClosedSeqWalk_addRep_iff [] x (p :: ps)).mp (by simpa using hrot)
      have hXP_gen := hgen_lt (x :: p :: ps) (by simp at hlen_XQ; omega) hXP_cl
      have hdup := ClosedWalkGenerated.addRep [] x (p :: ps) (by simpa using hXP_gen)
      have hrot := hdup.append_comm (L₁ := [x]) (L₂ := x :: p :: ps)
      simpa using hrot
    | cons q qs =>
      obtain ⟨hneW', hcW', hclW'⟩ := hW'_cl
      have hXP_cl : G.IsClosedSeqWalk (x :: p :: ps) := by
        refine ⟨List.cons_ne_nil _ _, (List.isChain_append.mp hcW').1, ?_⟩
        have hjoin := (List.isChain_append.mp hcW').2.2
        have hlast := hjoin ((x :: p :: ps).getLast (List.cons_ne_nil _ _))
          (by rw [List.getLast?_eq_some_getLast]; rfl) x (by simp)
        exact hlast.symm
      have hXQ_cl : G.IsClosedSeqWalk (x :: q :: qs) := by
        refine ⟨List.cons_ne_nil _ _, (List.isChain_append.mp hcW').2.1, ?_⟩
        have hhW' : ((x :: p :: ps) ++ (x :: q :: qs)).head hneW' = x := rfl
        have hlW' : ((x :: p :: ps) ++ (x :: q :: qs)).getLast hneW' =
            (x :: q :: qs).getLast (List.cons_ne_nil x (q :: qs)) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil x (q :: qs))
        rw [hhW', hlW'] at hclW'
        exact hclW'
      have hgen₁ := hgen_lt (x :: p :: ps) (by simp at hlen_XQ; omega) hXP_cl
      have hgen₂ := hgen_lt (x :: q :: qs) (by omega) hXQ_cl
      simpa [List.append_assoc] using ClosedWalkGenerated.sum_at_head hgen₁ hgen₂

/-- If `𝒲` generates every singleton `[v]` and every simple cycle (`L.Nodup ∧ 3 ≤ L.length`)
of `G`, then `𝒲` generates all of `G.closedSeqWalks`. -/
theorem generatesClosedWalks_of_simpleCycles {G : SimpleGraph V} {𝒲 : Set (List V)}
    (hsing : ∀ v : V, G.ClosedWalkGenerated 𝒲 [v])
    (hcyc : ∀ L : List V, G.IsClosedSeqWalk L → L.Nodup → 3 ≤ L.length →
      G.ClosedWalkGenerated 𝒲 L) :
    G.GeneratesClosedWalks 𝒲 G.closedSeqWalks := by
  suffices hstrong : ∀ (n : ℕ) (L : List V), L.length = n → G.IsClosedSeqWalk L →
      G.ClosedWalkGenerated 𝒲 L from fun L hL ↦ hstrong L.length L rfl hL
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hn hcl
    rcases L with _ | ⟨u, _ | ⟨v, _ | ⟨w, tail⟩⟩⟩
    · exact (hcl.1 rfl).elim
    · exact hsing u
    · rcases (List.isChain_cons_cons.mp hcl.isSeqWalk.2).1 with rfl | hadj
      · exact (hsing u).cons_dup
      · have h1 : G.ClosedWalkGenerated 𝒲 [u, v, u] :=
          (hsing u).addWalkStepSpur [] [] (Or.inr hadj)
        have h2 : G.ClosedWalkGenerated 𝒲 [v, u, u] := by simpa using h1.rotate
        exact (ClosedWalkGenerated.delRep [v] u [] h2).reflect
    · let L₀ : List V := u :: v :: w :: tail
      by_cases hnd : L₀.Nodup
      · exact hcyc L₀ hcl hnd (by simp [L₀])
      · have hnotinj : ¬ Function.Injective (fun idx : Fin L₀.length ↦ L₀[idx.val]) := by
          intro hinj
          exact hnd (List.nodup_iff_injective_getElem.mpr hinj)
        obtain ⟨a, b, hab_eq, hab_ne⟩ := Function.not_injective_iff.mp hnotinj
        rcases lt_trichotomy a.val b.val with hlt | heq | hgt
        · exact closedWalkGenerated_of_split_repeat hcl hlt b.isLt hab_eq
            (fun M hM hMcl ↦ ih M.length (hn ▸ hM) M rfl hMcl)
        · exact (hab_ne (Fin.ext heq)).elim
        · exact closedWalkGenerated_of_split_repeat hcl hgt a.isLt hab_eq.symm
            (fun M hM hMcl ↦ ih M.length (hn ▸ hM) M rfl hMcl)

/-- Any finite graph has a bounded-length closed-walk generator (bound `Nat.card V + 1`, proved via
`generatesClosedWalks_of_simpleCycles`). -/
theorem hasBoundedClosedWalkGenerator_of_finite [Finite V] (G : SimpleGraph V) :
    G.HasBoundedClosedWalkGenerator := by
  refine ⟨Nat.card V + 1, generatesClosedWalks_of_simpleCycles ?_ ?_⟩
  · intro v
    exact .base ⟨isClosedSeqWalk_singleton G v, by simp⟩ (isClosedSeqWalk_singleton G v)
  · intro L hcl hnd _
    have hle : L.length ≤ Nat.card V := by
      have hinj : Function.Injective (fun i : Fin L.length ↦ L[i.val]) :=
        List.nodup_iff_injective_getElem.mp hnd
      simpa using Nat.card_le_card_of_injective _ hinj
    exact .base ⟨hcl, by omega⟩ hcl

/-- Lifting `SimpleGraph.ClosedWalkGenerated` from an induced subgraph `G.induce S` to `G`. -/
theorem ClosedWalkGenerated.map_induce {G : SimpleGraph V} {S : Set V}
    {𝒲 : Set (List S)} {L : List S} (h : (G.induce S).ClosedWalkGenerated 𝒲 L) :
    G.ClosedWalkGenerated ((List.map Subtype.val) '' 𝒲) (L.map Subtype.val) := by
  have hstep : ∀ {a b : S}, (G.induce S).WalkStep a b → G.WalkStep a.val b.val :=
    fun hs ↦ hs.elim (fun heq ↦ Or.inl (congrArg Subtype.val heq)) Or.inr
  have hclMap : ∀ {M : List S}, (G.induce S).IsClosedSeqWalk M →
      G.IsClosedSeqWalk (M.map Subtype.val) := by
    rintro M ⟨hM, hc, hlast⟩
    refine ⟨List.map_eq_nil_iff.not.mpr hM,
      (List.isChain_map Subtype.val).mpr (hc.imp fun _ _ ↦ hstep), ?_⟩
    rw [List.head_map, List.getLast_map]; exact hstep hlast
  induction h with
  | @base L₀ hm hcl => exact .base ⟨L₀, hm, rfl⟩ (hclMap hcl)
  | rotate _ ih => rw [← rotateSeqWalk_map]; exact ih.rotate
  | reflect _ ih => rw [List.map_reverse]; exact ih.reflect
  | addRep A v B _ ih =>
    simpa using ClosedWalkGenerated.addRep (A.map Subtype.val) v.val (B.map Subtype.val)
      (by simpa using ih)
  | delRep A v B _ ih =>
    simpa using ClosedWalkGenerated.delRep (A.map Subtype.val) v.val (B.map Subtype.val)
      (by simpa using ih)
  | addSpur A B hadj _ ih =>
    simpa using ClosedWalkGenerated.addSpur (A.map Subtype.val) (B.map Subtype.val) hadj
      (by simpa using ih)
  | delSpur A v w B _ ih =>
    simpa using ClosedWalkGenerated.delSpur (A.map Subtype.val) v.val w.val (B.map Subtype.val)
      (by simpa using ih)
  | @sum W₁ W₂ h₁ h₂ hb₁ hb₂ hglue _ _ ih₁ ih₂ =>
    rw [map_sumSeqWalk]
    refine .sum (List.map_eq_nil_iff.not.mpr h₁) (List.map_eq_nil_iff.not.mpr h₂) ?_ ?_ ?_ ih₁ ih₂
    · simp only [List.head_map, List.getLast_map, hb₁]
    · simp only [List.head_map, List.getLast_map, hb₂]
    · simp only [List.head_map, List.getLast_map, hglue]

end WalkAlgebra

section WalkRealization

variable {V W : Type*}

/-- A *walk realization* from an auxiliary graph `H` on `W` into `G` on `V` assigns to each vertex
`x : W` a vertex `φ x : V` and to each step `(x, y)` in `H` an internal vertex list `mid x y`
forming a `G`-walk `φ x :: mid x y ++ [φ y]` that is symmetric (`mid y x = (mid x y).reverse`),
trivial on equal vertices (`mid x x = []`), and of uniformly bounded length `≤ D`. -/
structure WalkRealization (H : SimpleGraph W) (G : SimpleGraph V) where
  /-- Vertex map from `H` to `G`. -/
  toFun : W → V
  /-- Internal vertices of the realizing path in `G` between `toFun x` and `toFun y`. -/
  mid : W → W → List V
  /-- Length bound on `mid x y`. -/
  bound : ℕ
  /-- `mid x x = []`. -/
  mid_self : ∀ x, mid x x = []
  /-- Symmetry of realizing paths. -/
  mid_symm : ∀ x y, mid y x = (mid x y).reverse
  /-- Validity of realizing paths for every `H.WalkStep`. -/
  isChain_mid : ∀ {x y}, H.WalkStep x y → ((toFun x :: mid x y) ++ [toFun y]).IsChain G.WalkStep
  /-- Uniform length bound on internal vertices. -/
  length_mid_le : ∀ {x y}, H.WalkStep x y → (mid x y).length ≤ bound

/-- Realization of a non-closed chain `[x₀, x₁, ..., xₖ]` ending at `y`. -/
def WalkRealization.realizeChain {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) : List W → W → List V
  | [], _ => []
  | [x], y => ρ.toFun x :: ρ.mid x y
  | x :: y :: rest, z => (ρ.toFun x :: ρ.mid x y) ++ ρ.realizeChain (y :: rest) z

/-- Realization of a closed walk `L` in `H` as a closed walk in `G`. -/
def WalkRealization.realize {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) : List W → List V
  | [] => []
  | x :: rest => ρ.realizeChain (x :: rest) x

@[simp] lemma WalkRealization.realizeChain_nil {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) (y : W) : ρ.realizeChain [] y = [] := rfl

@[simp] lemma WalkRealization.realizeChain_singleton {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) (x y : W) :
    ρ.realizeChain [x] y = ρ.toFun x :: ρ.mid x y := rfl

@[simp] lemma WalkRealization.realizeChain_cons_cons {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) (x y : W) (rest : List W) (z : W) :
    ρ.realizeChain (x :: y :: rest) z = (ρ.toFun x :: ρ.mid x y) ++ ρ.realizeChain (y :: rest) z :=
  rfl

lemma WalkRealization.realizeChain_append {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) :
    ∀ (L₁ : List W) (y : W) (L₂ : List W) (z : W),
      ρ.realizeChain (L₁ ++ y :: L₂) z = ρ.realizeChain L₁ y ++ ρ.realizeChain (y :: L₂) z
  | [], _, _, _ => rfl
  | [x], y, L₂, z => rfl
  | x :: w :: rest, y, L₂, z => by
    simp only [List.cons_append, realizeChain_cons_cons, List.append_assoc]
    have ih := ρ.realizeChain_append (w :: rest) y L₂ z
    rw [List.cons_append] at ih
    rw [ih]

lemma WalkRealization.realizeChain_ne_nil {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) {L : List W} (hL : L ≠ []) (z : W) :
    ρ.realizeChain L z ≠ [] := by
  rcases L with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · exact (hL rfl).elim
  · simp
  · simp

lemma WalkRealization.head_realizeChain {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) {L : List W} (hL : L ≠ []) (z : W) :
    (ρ.realizeChain L z).head (ρ.realizeChain_ne_nil hL z) = ρ.toFun (L.head hL) := by
  rcases L with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · exact (hL rfl).elim
  · rfl
  · rfl

lemma WalkRealization.realizeChain_isChain {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) :
    ∀ (L : List W) (hL : L ≠ []) (z : W),
      L.IsChain H.WalkStep → H.WalkStep (L.getLast hL) z →
      (ρ.realizeChain L z ++ [ρ.toFun z]).IsChain G.WalkStep
  | [], hL, _, _, _ => (hL rfl).elim
  | [x], _, z, _, hxz => by simpa using ρ.isChain_mid hxz
  | x :: y :: rest, _, z, hch, hlast => by
    obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hch
    have h1 := ρ.isChain_mid hxy
    have h2 := ρ.realizeChain_isChain (y :: rest) (List.cons_ne_nil _ _) z hrest hlast
    rw [realizeChain_cons_cons, List.append_assoc]
    have h1_chain : (ρ.toFun x :: ρ.mid x y).IsChain G.WalkStep :=
      (List.isChain_append.mp h1).1
    have h1_join : ∀ a ∈ (ρ.toFun x :: ρ.mid x y).getLast?, G.WalkStep a (ρ.toFun y) := by
      intro a ha
      exact (List.isChain_append.mp h1).2.2 a ha (ρ.toFun y) (by simp)
    refine List.isChain_append.mpr ⟨h1_chain, h2, ?_⟩
    intro a ha b hb
    have hne : ρ.realizeChain (y :: rest) z ++ [ρ.toFun z] ≠ [] := by simp
    have hhd : (ρ.realizeChain (y :: rest) z ++ [ρ.toFun z]).head hne = ρ.toFun y := by
      rw [List.head_append_of_ne_nil (ρ.realizeChain_ne_nil (List.cons_ne_nil _ _) z),
        ρ.head_realizeChain (List.cons_ne_nil y rest) z]
      rfl
    rw [List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq, hhd] at hb
    subst hb
    exact h1_join a ha

lemma WalkRealization.realize_isClosedSeqWalk {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) {L : List W} (hcl : H.IsClosedSeqWalk L) :
    G.IsClosedSeqWalk (ρ.realize L) := by
  rcases L with _ | ⟨x, rest⟩
  · exact (hcl.1 rfl).elim
  · obtain ⟨hL, hch, hlast⟩ := hcl
    have hbig := ρ.realizeChain_isChain (x :: rest) hL x hch hlast.symm
    have hne := ρ.realizeChain_ne_nil hL x
    refine ⟨hne, (List.isChain_append.mp hbig).1, ?_⟩
    have hjoin := (List.isChain_append.mp hbig).2.2
    have hstep := hjoin ((ρ.realizeChain (x :: rest) x).getLast hne)
      (by rw [List.getLast?_eq_some_getLast]; rfl) (ρ.toFun x) (by simp)
    change G.WalkStep ((ρ.realizeChain (x :: rest) x).head hne)
      ((ρ.realizeChain (x :: rest) x).getLast hne)
    rw [ρ.head_realizeChain hL x]
    exact hstep.symm

lemma WalkRealization.length_realizeChain_le {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) :
    ∀ (L : List W) (hL : L ≠ []) (z : W),
      L.IsChain H.WalkStep → H.WalkStep (L.getLast hL) z →
      (ρ.realizeChain L z).length ≤ L.length * (ρ.bound + 1)
  | [], hL, _, _, _ => (hL rfl).elim
  | [x], _, z, _, hxz => by
    simp only [List.getLast_singleton] at hxz
    have hm := ρ.length_mid_le hxz
    simp; omega
  | x :: y :: rest, _, z, hch, hlast => by
    obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hch
    have hm := ρ.length_mid_le hxy
    have ih := ρ.length_realizeChain_le (y :: rest) (List.cons_ne_nil _ _) z hrest hlast
    simp only [realizeChain_cons_cons, List.length_append, List.length_cons] at ih ⊢
    nlinarith

lemma WalkRealization.length_realize_le {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) {L : List W} (hcl : H.IsClosedSeqWalk L) :
    (ρ.realize L).length ≤ L.length * (ρ.bound + 1) := by
  rcases L with _ | ⟨x, rest⟩
  · exact (hcl.1 rfl).elim
  · exact ρ.length_realizeChain_le (x :: rest) hcl.1 x hcl.2.1 hcl.2.2.symm

private lemma WalkRealization.realizeChain_reverse {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) :
    ∀ (L : List W) (x z : W),
      (ρ.realizeChain (x :: L) z).reverse =
        ρ.mid z ((x :: L).getLast (List.cons_ne_nil x L)) ++
          (match L.reverse with
          | [] => [ρ.toFun x]
          | w :: ws => ρ.realizeChain (w :: ws) x ++ [ρ.toFun x])
  | [], x, z => by
    simp only [realizeChain_singleton, List.reverse_cons, List.reverse_nil,
      List.getLast_singleton]
    rw [← ρ.mid_symm x z]
  | [y], x, z => by
    simp only [realizeChain_cons_cons, realizeChain_singleton, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.getLast_cons_cons,
      List.getLast_singleton, List.append_assoc]
    rw [← ρ.mid_symm y z, ← ρ.mid_symm x y]
    simp
  | y :: w :: rest, x, z => by
    have ih := ρ.realizeChain_reverse (w :: rest) y z
    rw [realizeChain_cons_cons, List.reverse_append, ih]
    have hrev_ne : (w :: rest).reverse ≠ [] := by simp
    rcases hrev : (w :: rest).reverse with _ | ⟨u, us⟩
    · exact (hrev_ne hrev).elim
    · have hrev' : (y :: w :: rest).reverse = u :: (us ++ [y]) := by
        rw [List.reverse_cons, hrev, List.cons_append]
      rw [hrev']
      simp only [List.getLast_cons_cons, List.append_assoc]
      have hmid : (ρ.toFun x :: ρ.mid x y).reverse = ρ.mid y x ++ [ρ.toFun x] := by
        rw [List.reverse_cons, ← ρ.mid_symm x y]
      rw [hmid]
      have hcat : ρ.realizeChain (u :: (us ++ [y])) x =
          ρ.realizeChain (u :: us) y ++ (ρ.toFun y :: ρ.mid y x) := by
        have := ρ.realizeChain_append (u :: us) y [] x
        simpa [List.cons_append] using this
      rw [hcat]
      simp [List.append_assoc]

lemma WalkRealization.realize_rotate {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) {L : List W} {𝒲 : Set (List V)}
    (h : G.ClosedWalkGenerated 𝒲 (ρ.realize L)) :
    G.ClosedWalkGenerated 𝒲 (ρ.realize (rotateSeqWalk L)) := by
  rcases L with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · exact h
  · simpa using h
  · have h1 : ρ.realize (x :: y :: rest) =
        (ρ.toFun x :: ρ.mid x y) ++ ρ.realizeChain (y :: rest) x := rfl
    have h2 : ρ.realize (rotateSeqWalk (x :: y :: rest)) =
        ρ.realizeChain (y :: rest) x ++ (ρ.toFun x :: ρ.mid x y) := by
      simp only [rotateSeqWalk_cons, realize]
      have := ρ.realizeChain_append (y :: rest) x [] y
      simpa [List.cons_append] using this
    rw [h1] at h
    rw [h2]
    exact h.append_comm

lemma WalkRealization.realize_reflect {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) {L : List W} {𝒲 : Set (List V)}
    (h : G.ClosedWalkGenerated 𝒲 (ρ.realize L)) :
    G.ClosedWalkGenerated 𝒲 (ρ.realize L.reverse) := by
  rcases L with _ | ⟨x, rest⟩
  · exact h
  · have hr := h.reflect
    dsimp only [realize] at hr
    rw [ρ.realizeChain_reverse rest x x] at hr
    rcases hrev : rest.reverse with _ | ⟨w, ws⟩
    · have hrest : rest = [] := List.reverse_eq_nil_iff.mp hrev
      subst hrest
      simpa [ρ.mid_self] using h
    · rw [hrev] at hr
      have hlast : (x :: rest).getLast (List.cons_ne_nil x rest) = w := by
        have hhd : rest.reverse.head (by simp [hrev]) = w := by simp [hrev]
        rw [List.head_reverse] at hhd
        have hne : rest ≠ [] := fun hn ↦ by simp [hn] at hrev
        rw [List.getLast_cons hne]; exact hhd
      rw [hlast] at hr
      have hgoal : ρ.realize (x :: rest).reverse =
          ρ.realizeChain (w :: ws) x ++ (ρ.toFun x :: ρ.mid x w) := by
        simp only [List.reverse_cons, hrev, realize]
        have := ρ.realizeChain_append (w :: ws) x [] w
        simpa [List.cons_append] using this
      rw [hgoal]
      have hswap := hr.append_comm
      simpa [List.append_assoc] using hswap

private lemma WalkRealization.realize_mid_congr {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) {A B : List W} {M₁ M₂ : List W}
    (hM₁ : M₁ ≠ []) (hM₂ : M₂ ≠ [])
    (hhd : M₁.head hM₁ = M₂.head hM₂)
    (hlst : M₁.getLast hM₁ = M₂.getLast hM₂) :
    ∃ P Q : List V, ∃ z : W,
      ρ.realize (A ++ M₁ ++ B) = P ++ ρ.realizeChain M₁ z ++ Q ∧
      ρ.realize (A ++ M₂ ++ B) = P ++ ρ.realizeChain M₂ z ++ Q := by
  rcases M₁ with _ | ⟨u₁, m₁⟩
  · exact (hM₁ rfl).elim
  rcases M₂ with _ | ⟨u₂, m₂⟩
  · exact (hM₂ rfl).elim
  dsimp at hhd
  subst hhd
  cases A with
  | nil =>
    cases B with
    | nil =>
      exact ⟨[], [], u₁, by simp [realize], by simp [realize]⟩
    | cons b bs =>
      refine ⟨[], ρ.realizeChain (b :: bs) u₁, b, ?_, ?_⟩
      · simpa [realize] using ρ.realizeChain_append (u₁ :: m₁) b bs u₁
      · simpa [realize] using ρ.realizeChain_append (u₁ :: m₂) b bs u₁
  | cons a as =>
    cases B with
    | nil =>
      refine ⟨ρ.realizeChain (a :: as) u₁, [], a, ?_, ?_⟩
      · simpa [realize, List.append_assoc] using ρ.realizeChain_append (a :: as) u₁ m₁ a
      · simpa [realize, List.append_assoc] using ρ.realizeChain_append (a :: as) u₁ m₂ a
    | cons b bs =>
      refine ⟨ρ.realizeChain (a :: as) u₁, ρ.realizeChain (b :: bs) a, b, ?_, ?_⟩
      · have h1 := ρ.realizeChain_append (a :: as) u₁ (m₁ ++ b :: bs) a
        have h2 := ρ.realizeChain_append (u₁ :: m₁) b bs a
        simpa [realize, List.append_assoc] using h1.trans (congrArg _ h2)
      · have h1 := ρ.realizeChain_append (a :: as) u₁ (m₂ ++ b :: bs) a
        have h2 := ρ.realizeChain_append (u₁ :: m₂) b bs a
        simpa [realize, List.append_assoc] using h1.trans (congrArg _ h2)

/-- Lifting `SimpleGraph.ClosedWalkGenerated` along a `WalkRealization`. -/
theorem WalkRealization.closedWalkGenerated {H : SimpleGraph W} {G : SimpleGraph V}
    (ρ : WalkRealization H G) {𝒲 : Set (List W)} {L : List W}
    (h : H.ClosedWalkGenerated 𝒲 L) :
    G.ClosedWalkGenerated (ρ.realize '' (𝒲 ∩ H.closedSeqWalks)) (ρ.realize L) := by
  induction h with
  | @base L₀ hm hcl =>
    exact .base ⟨L₀, ⟨hm, hcl⟩, rfl⟩ (ρ.realize_isClosedSeqWalk hcl)
  | rotate _ ih => exact ρ.realize_rotate ih
  | reflect _ ih => exact ρ.realize_reflect ih
  | addRep A v B _ ih =>
    obtain ⟨P, Q, z, h₁, h₂⟩ := ρ.realize_mid_congr (A := A) (B := B)
      (M₁ := [v]) (M₂ := [v, v]) (by simp) (by simp) rfl rfl
    rw [h₁] at ih; rw [h₂]
    simp only [realizeChain_cons_cons, realizeChain_singleton,
      ρ.mid_self, List.append_assoc] at ih ⊢
    have hrep := ClosedWalkGenerated.addRep P (ρ.toFun v) (ρ.mid v z ++ Q)
      (by simpa [List.append_assoc] using ih)
    simpa [List.append_assoc] using hrep
  | delRep A v B _ ih =>
    obtain ⟨P, Q, z, h₁, h₂⟩ := ρ.realize_mid_congr (A := A) (B := B)
      (M₁ := [v, v]) (M₂ := [v]) (by simp) (by simp) rfl rfl
    rw [h₁] at ih; rw [h₂]
    simp only [realizeChain_cons_cons, realizeChain_singleton,
      ρ.mid_self, List.append_assoc] at ih ⊢
    have hdel := ClosedWalkGenerated.delRep P (ρ.toFun v) (ρ.mid v z ++ Q)
      (by simpa [List.append_assoc] using ih)
    simpa [List.append_assoc] using hdel
  | @addSpur A v w B hadj _ ih =>
    obtain ⟨P, Q, z, h₁, h₂⟩ := ρ.realize_mid_congr (A := A) (B := B)
      (M₁ := [v, v]) (M₂ := [v, w, v]) (by simp) (by simp) rfl rfl
    rw [h₁] at ih; rw [h₂]
    simp only [realizeChain_cons_cons, realizeChain_singleton,
      ρ.mid_self, List.append_assoc] at ih ⊢
    have hdel := ClosedWalkGenerated.delRep P (ρ.toFun v) (ρ.mid v z ++ Q)
      (by simpa [List.append_assoc] using ih)
    have hadd := hdel.addPathSpur P (ρ.mid v z ++ Q) (ρ.mid v w) (ρ.isChain_mid (Or.inr hadj))
    rw [← ρ.mid_symm v w] at hadd
    simpa [List.append_assoc] using hadd
  | delSpur A v w B _ ih =>
    obtain ⟨P, Q, z, h₁, h₂⟩ := ρ.realize_mid_congr (A := A) (B := B)
      (M₁ := [v, w, v]) (M₂ := [v, v]) (by simp) (by simp) rfl rfl
    rw [h₁] at ih; rw [h₂]
    simp only [realizeChain_cons_cons, realizeChain_singleton,
      ρ.mid_self, List.append_assoc] at ih ⊢
    rw [ρ.mid_symm v w] at ih
    have hdel := ClosedWalkGenerated.delPathSpur P (ρ.mid v z ++ Q) (ρ.mid v w)
      (by simpa [List.append_assoc] using ih)
    have hrep := ClosedWalkGenerated.addRep P (ρ.toFun v) (ρ.mid v z ++ Q) hdel
    simpa [List.append_assoc] using hrep
  | @sum W₁ W₂ h₁ h₂ hb₁ hb₂ hglue _ _ ih₁ ih₂ =>
    rcases W₁ with _ | ⟨x, r₁⟩
    · exact (h₁ rfl).elim
    rcases W₂ with _ | ⟨y, r₂⟩
    · exact (h₂ rfl).elim
    dsimp at hb₁ hb₂ hglue
    have hxy : x = y := hb₁.trans hglue
    subst hxy
    have hreal₁ : ρ.realize (x :: r₁) = ρ.realizeChain (x :: r₁) x := rfl
    have hreal₂ : ρ.realize (x :: r₂) = ρ.realizeChain (x :: r₂) x := rfl
    have hne₁ : ρ.realize (x :: r₁) ≠ [] := ρ.realizeChain_ne_nil h₁ x
    have hne₂ : ρ.realize (x :: r₂) ≠ [] := ρ.realizeChain_ne_nil h₂ x
    have hhead₁ : (ρ.realize (x :: r₁)).head hne₁ = ρ.toFun x := ρ.head_realizeChain h₁ x
    have hhead₂ : (ρ.realize (x :: r₂)).head hne₂ = ρ.toFun x := ρ.head_realizeChain h₂ x
    have hrc₁ : ∃ A₁, ρ.realize (x :: r₁) = ρ.toFun x :: A₁ := by
      cases h : ρ.realize (x :: r₁) with
      | nil => exact (hne₁ h).elim
      | cons a as =>
        have ha : a = ρ.toFun x := by simpa [h] using hhead₁
        exact ⟨as, ha ▸ rfl⟩
    have hrc₂ : ∃ A₂, ρ.realize (x :: r₂) = ρ.toFun x :: A₂ := by
      cases h : ρ.realize (x :: r₂) with
      | nil => exact (hne₂ h).elim
      | cons a as =>
        have ha : a = ρ.toFun x := by simpa [h] using hhead₂
        exact ⟨as, ha ▸ rfl⟩
    obtain ⟨A₁, hA₁⟩ := hrc₁
    obtain ⟨A₂, hA₂⟩ := hrc₂
    have hsum_raw := ClosedWalkGenerated.sum_at_head (hA₁ ▸ ih₁) (hA₂ ▸ ih₂)
    rcases r₂ with _ | ⟨z, rz⟩
    · simpa [sumSeqWalk_cons] using ih₁
    · have hr₁_last : ∃ P₁, x :: r₁ = P₁ ++ [x] := by
        refine ⟨(x :: r₁).dropLast, ?_⟩
        have hdrop := List.dropLast_append_getLast h₁
        rw [← hb₁] at hdrop
        exact hdrop.symm
      obtain ⟨P₁, hP₁⟩ := hr₁_last
      have hreal₁_split : ρ.realize (x :: r₁) = ρ.realizeChain P₁ x ++ [ρ.toFun x] := by
        rw [hreal₁, hP₁, ρ.realizeChain_append P₁ x [] x]
        simp [ρ.mid_self]
      have hsum_goal : ρ.realize (sumSeqWalk (x :: r₁) (x :: z :: rz)) =
          ρ.realizeChain P₁ x ++ ρ.realize (x :: z :: rz) := by
        simp only [sumSeqWalk_cons, realize]
        have heq : (x :: r₁) ++ z :: rz = P₁ ++ (x :: z :: rz) := by
          rw [hP₁, List.append_assoc]; rfl
        cases P₁ with
        | nil =>
          have hr₁_nil : r₁ = [] := by
            simpa using congrArg List.length hP₁
          subst hr₁_nil
          rfl
        | cons p ps =>
          have hpx : p = x := by
            have := congrArg (fun L ↦ L.head?) hP₁
            simpa using this.symm
          rw [hpx] at heq ⊢
          rw [heq]
          change ρ.realizeChain ((x :: ps) ++ x :: z :: rz) x =
            ρ.realizeChain (x :: ps) x ++ ρ.realizeChain (x :: z :: rz) x
          exact ρ.realizeChain_append (x :: ps) x (z :: rz) x
      have hsum_eq : (ρ.toFun x :: (A₁ ++ ρ.toFun x :: A₂)) =
          ρ.realizeChain P₁ x ++ [ρ.toFun x, ρ.toFun x] ++ A₂ := by
        have h1' : ρ.toFun x :: A₁ = ρ.realizeChain P₁ x ++ [ρ.toFun x] :=
          hA₁.symm.trans hreal₁_split
        calc ρ.toFun x :: (A₁ ++ ρ.toFun x :: A₂)
            = (ρ.toFun x :: A₁) ++ (ρ.toFun x :: A₂) := rfl
          _ = (ρ.realizeChain P₁ x ++ [ρ.toFun x]) ++ (ρ.toFun x :: A₂) := by rw [h1']
          _ = ρ.realizeChain P₁ x ++ [ρ.toFun x, ρ.toFun x] ++ A₂ := by simp [List.append_assoc]
      rw [hsum_eq] at hsum_raw
      have hdel := ClosedWalkGenerated.delRep (ρ.realizeChain P₁ x) (ρ.toFun x) A₂ hsum_raw
      rw [hsum_goal, hA₂]
      simpa [List.append_assoc] using hdel

end WalkRealization

section ConnectedReduction

variable {V : Type*}

/-- Every closed walk `L` in `G` has all its vertices in the connected component of its head. -/
theorem mem_connectedComponent_of_isClosedSeqWalk {G : SimpleGraph V} {L : List V}
    (hcl : G.IsClosedSeqWalk L) {v : V} (hv : v ∈ L) :
    G.connectedComponentMk v = G.connectedComponentMk (L.head hcl.1) := by
  obtain ⟨hL, hch, _⟩ := hcl
  rcases L with _ | ⟨x, rest⟩
  · exact (hL rfl).elim
  · change G.connectedComponentMk v = G.connectedComponentMk x
    suffices ∀ (a : V) (M : List V), (a :: M).IsChain G.WalkStep →
        ∀ w ∈ a :: M, G.connectedComponentMk w = G.connectedComponentMk a from
      this x rest hch v hv
    intro a M
    induction M generalizing a with
    | nil =>
      intro _ w hw
      simp only [List.mem_singleton] at hw
      rw [hw]
    | cons b bs ih =>
      intro hc w hw
      obtain ⟨hab, hbs⟩ := List.isChain_cons_cons.mp hc
      have hba : G.connectedComponentMk b = G.connectedComponentMk a := by
        rcases hab with rfl | hadj
        · rfl
        · exact ConnectedComponent.sound hadj.symm.reachable
      rcases List.mem_cons.mp hw with rfl | hwb
      · rfl
      · exact (ih b hbs w hwb).trans hba

/-- Induced subgraph on a subset of a locally finite graph is locally finite. -/
@[instance_reducible]
noncomputable def locallyFiniteInduce (G : SimpleGraph V) [G.LocallyFinite] (S : Set V) :
    (G.induce S).LocallyFinite := fun v ↦ by
  have : Finite ((G.induce S).neighborSet v) :=
    Finite.of_injective (fun w ↦ (⟨w.val.val, w.property⟩ : G.neighborSet v.val))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
  exact Fintype.ofFinite _

/-- Induced subgraph on a connected component of a quasi-transitive graph is quasi-transitive. -/
theorem isQuasiTransitive_induce_connectedComponent {G : SimpleGraph V}
    (hqt : G.IsQuasiTransitive) (C : G.ConnectedComponent) :
    (G.induce C.supp).IsQuasiTransitive := by
  rw [isQuasiTransitive_iff] at hqt ⊢
  let φ : {q : MulAction.orbitRel.Quotient (G ≃g G) V // ∃ x : C.supp, (⟦x.val⟧ : _) = q} →
      MulAction.orbitRel.Quotient (G.induce C.supp ≃g G.induce C.supp) C.supp :=
    fun q ↦ ⟦Classical.choose q.property⟧
  have hsurj : Function.Surjective φ := by
    intro c
    rcases Quotient.exists_rep c with ⟨y, rfl⟩
    let q : MulAction.orbitRel.Quotient (G ≃g G) V := ⟦y.val⟧
    have hq : ∃ x : C.supp, (⟦x.val⟧ : MulAction.orbitRel.Quotient (G ≃g G) V) = q := ⟨y, rfl⟩
    refine ⟨⟨q, hq⟩, Quotient.sound ?_⟩
    set x : C.supp := Classical.choose hq
    have hx : (⟦x.val⟧ : MulAction.orbitRel.Quotient (G ≃g G) V) = ⟦y.val⟧ :=
        Classical.choose_spec hq
    obtain ⟨g, hg⟩ := Quotient.exact hx
    have hgx : ∀ z : V, z ∈ C.supp ↔ g z ∈ C.supp := by
      intro z
      change G.connectedComponentMk z = C ↔ G.connectedComponentMk (g z) = C
      have hyC : G.connectedComponentMk y.val = C := y.property
      have hxC : G.connectedComponentMk x.val = C := x.property
      have hgy : g y.val = x.val := hg
      constructor
      · intro hz
        have hzy : G.Reachable z y.val := ConnectedComponent.exact (hz.trans hyC.symm)
        have hgz : G.Reachable (g z) (g y.val) := hzy.map g.toHom
        rw [hgy] at hgz
        exact (ConnectedComponent.sound hgz).trans hxC
      · intro hgz
        have hgzx : G.Reachable (g z) x.val := ConnectedComponent.exact (hgz.trans hxC.symm)
        rw [← hgy] at hgzx
        have hzy : G.Reachable z y.val := by simpa using hgzx.map g.symm.toHom
        exact (ConnectedComponent.sound hzy).trans hyC
    let e : G.induce C.supp ≃g G.induce C.supp :=
      { toFun := fun z ↦ ⟨g z.val, (hgx z.val).mp z.property⟩
        invFun := fun z ↦ ⟨g.symm z.val, (hgx (g.symm z.val)).mpr (by simp [z.property])⟩
        left_inv := fun z ↦ Subtype.ext (g.symm_apply_apply z.val)
        right_inv := fun z ↦ Subtype.ext (g.apply_symm_apply z.val)
        map_rel_iff' := fun {a b} ↦ g.map_rel_iff }
    exact ⟨e, Subtype.ext hg⟩
  exact Finite.of_surjective φ hsurj

/-- Reduction of `HasBoundedClosedWalkGenerator` to connected components for a quasi-transitive
graph: if every connected component induced subgraph `G.induce C.supp` has a bounded-length
closed-walk generator, then `G` does. -/
theorem hasBoundedClosedWalkGenerator_of_connectedComponents {G : SimpleGraph V}
    (hqt : G.IsQuasiTransitive)
    (hcomp : ∀ C : G.ConnectedComponent, (G.induce C.supp).HasBoundedClosedWalkGenerator) :
    G.HasBoundedClosedWalkGenerator := by
  have hfinQ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let reps : Set V := Set.range (fun q : MulAction.orbitRel.Quotient (G ≃g G) V ↦ Quotient.out q)
  have hrepsFin : reps.Finite := Set.finite_range _
  have hbound : ∀ r ∈ reps, ∃ N : ℕ,
      (G.induce (G.connectedComponentMk r).supp).GeneratesClosedWalks
        {L ∈ (G.induce (G.connectedComponentMk r).supp).closedSeqWalks | L.length ≤ N}
        (G.induce (G.connectedComponentMk r).supp).closedSeqWalks :=
    fun r _ ↦ hcomp (G.connectedComponentMk r)
  choose N_of hN_of using hbound
  let finN : Finset ℕ :=
    hrepsFin.toFinset.attach.image (fun r ↦ N_of r.val (hrepsFin.mem_toFinset.mp r.property))
  let N : ℕ := finN.sup id
  refine ⟨N, fun L hL ↦ ?_⟩
  let v₀ : V := L.head hL.1
  let q : MulAction.orbitRel.Quotient (G ≃g G) V := ⟦v₀⟧
  let r : V := Quotient.out q
  have hr_mem : r ∈ reps := ⟨q, rfl⟩
  have hrel : MulAction.orbitRel (G ≃g G) V v₀ r :=
    Quotient.exact (Quotient.out_eq q).symm
  obtain ⟨g, hg⟩ := hrel
  have hsupp_eq : ∀ x : V, x ∈ (G.connectedComponentMk r).supp ↔
      g x ∈ (G.connectedComponentMk v₀).supp := by
    intro x
    change G.connectedComponentMk x = G.connectedComponentMk r ↔
      G.connectedComponentMk (g x) = G.connectedComponentMk v₀
    rw [← (show g r = v₀ from hg)]
    constructor
    · intro hx
      exact ConnectedComponent.sound ((ConnectedComponent.exact hx).map g.toHom)
    · intro hgx
      have := (ConnectedComponent.exact hgx).map g.symm.toHom
      simpa using ConnectedComponent.sound this
  let eg : G.induce (G.connectedComponentMk r).supp ≃g
      G.induce (G.connectedComponentMk v₀).supp :=
    { toFun := fun x ↦ ⟨g x.val, (hsupp_eq x.val).mp x.property⟩
      invFun := fun y ↦ ⟨g.symm y.val, (hsupp_eq (g.symm y.val)).mpr (by simp [y.property])⟩
      left_inv := fun x ↦ Subtype.ext (g.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (g.apply_symm_apply y.val)
      map_rel_iff' := fun {x y} ↦ g.map_rel_iff }
  have hN_le : N_of r hr_mem ≤ N :=
    Finset.le_sup (f := id) (Finset.mem_image.mpr
      ⟨⟨r, hrepsFin.mem_toFinset.mpr hr_mem⟩, Finset.mem_attach _ _, rfl⟩)
  have hL_in : ∀ w ∈ L, w ∈ (G.connectedComponentMk v₀).supp :=
    fun w hw ↦ mem_connectedComponent_of_isClosedSeqWalk hL hw
  let L' : List (G.connectedComponentMk v₀).supp := L.pmap (fun w hw ↦ ⟨w, hw⟩) hL_in
  have hL'_map : L'.map Subtype.val = L := by
    simp [L', List.map_pmap]
  have hL'_cl : (G.induce (G.connectedComponentMk v₀).supp).IsClosedSeqWalk L' := by
    obtain ⟨hne, hch, hlast⟩ := hL
    have hne' : L' ≠ [] := fun hn ↦ hne (by simpa [hn] using hL'_map.symm)
    refine ⟨hne', ?_, ?_⟩
    · have hch' : (L'.map Subtype.val).IsChain G.WalkStep := hL'_map.symm ▸ hch
      rw [List.isChain_map] at hch'
      exact hch'.imp fun a b hs ↦ hs.elim (fun h ↦ Or.inl (Subtype.ext h)) Or.inr
    · have hh : (L'.head hne').val = L.head hne := by
        have := congrArg (fun M ↦ M.head?) hL'_map
        rw [List.head?_map, List.head?_eq_some_head hne', List.head?_eq_some_head hne] at this
        simpa using this
      have hl : (L'.getLast hne').val = L.getLast hne := by
        have := congrArg (fun M ↦ M.getLast?) hL'_map
        rw [List.getLast?_map, List.getLast?_eq_some_getLast hne',
          List.getLast?_eq_some_getLast hne] at this
        simpa using this
      rw [← hh, ← hl] at hlast
      exact hlast.elim (fun h ↦ Or.inl (Subtype.ext h)) Or.inr
  have hpre : (G.induce (G.connectedComponentMk r).supp).IsClosedSeqWalk (L'.map eg.symm) :=
    eg.symm.isClosedSeqWalk_map hL'_cl
  have hgen_r := hN_of r hr_mem hpre
  have hgen_v₀ := eg.closedWalkGenerated_map hgen_r
  have hid : (L'.map eg.symm).map eg = L' := by
    rw [List.map_map]; simp [Function.comp_def]
  rw [hid] at hgen_v₀
  have hgen_G := hgen_v₀.map_induce
  rw [hL'_map] at hgen_G
  refine hgen_G.mono ?_
  rintro _ ⟨M, ⟨M₀, ⟨hM₀cl, hM₀len⟩, rfl⟩, rfl⟩
  refine ⟨?_, by simpa using le_trans hM₀len hN_le⟩
  have hcl_v₀ : (G.induce (G.connectedComponentMk v₀).supp).IsClosedSeqWalk (M₀.map eg) :=
    eg.isClosedSeqWalk_map hM₀cl
  obtain ⟨hneM, hcM, hlM⟩ := hcl_v₀
  refine ⟨List.map_eq_nil_iff.not.mpr hneM,
    (List.isChain_map Subtype.val).mpr
      (hcM.imp fun _ _ hs ↦ hs.elim (fun h ↦ Or.inl (congrArg Subtype.val h)) Or.inr), ?_⟩
  rw [List.head_map, List.getLast_map]
  exact hlM.elim (fun h ↦ Or.inl (congrArg Subtype.val h)) Or.inr

end ConnectedReduction

end SimpleGraph

