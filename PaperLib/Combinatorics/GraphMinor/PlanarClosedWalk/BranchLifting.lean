module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.BranchTree

/-!
# Partition-Tree Branch-Contraction Lifting for Closed Walks

This module proves the uniform branch-contraction lifting theorem
`IsCanonicalPartitionTree.hasBoundedClosedWalkGenerator`: if `(T, R)` is an `Aut(H)`-canonical
partition tree of a locally finite, quasi-transitive graph `H`, and every single-node branch
contraction `branchContract H T R t` has a bounded-length closed-walk generator, then `H` itself
has a bounded-length closed-walk generator.

1. **Uniform `WalkRealization`**: `subtreeWalkRealization` assigns to every finite subtree
   contraction `subtreeContract H T R F` a realizing map into `H` whose vertex anchors and
   shortest intermediate paths depend only on the branch set `subtreeBranch T R F x`, with uniform
   step bound `2 * D + 2` independent of `F`.
2. **Abstract bounded-cut leaf-peeling**: `closedWalkGenerated_of_bounded_cut_bridge` reduces any
   closed walk across a single-bridge cut to short cross-cycles of length `≤ 2 * D + 4` and walks
   lying entirely on one side of the cut.
3. **Subtree induction**: induction on `F.ncard` peels leaves off any finite connected subtree `F`
   covering a closed walk `L` in `H`, lifting bounded generators from `branchContract H T R t` to
   `H`.
-/

@[expose] public section

namespace SimpleGraph

section UniformRealization

variable {V I : Type*}

private lemma reachable_of_isChain_walkStep {H : SimpleGraph V} :
    ∀ {u v : V} (L : List V), (u :: L ++ [v]).IsChain H.WalkStep → H.Reachable u v
  | u, v, [], h => by
    rcases (List.isChain_cons_cons.mp h).1 with rfl | hadj
    · exact Reachable.refl _
    · exact hadj.reachable
  | u, v, w :: rest, h => by
    obtain ⟨huw, hrest⟩ := List.isChain_cons_cons.mp h
    have hr1 : H.Reachable u w := huw.elim (fun e ↦ e ▸ Reachable.refl _) Adj.reachable
    exact hr1.trans (reachable_of_isChain_walkStep rest hrest)

private lemma isChain_walkStep_reverse {H : SimpleGraph V} {u v : V} {L : List V}
    (h : (u :: L ++ [v]).IsChain H.WalkStep) :
    (v :: L.reverse ++ [u]).IsChain H.WalkStep := by
  have hsym : (u :: L ++ [v]).reverse.IsChain H.WalkStep :=
    List.isChain_reverse.mpr (h.imp fun _ _ hxy ↦ hxy.symm)
  simpa [List.reverse_append, List.append_assoc] using hsym

private noncomputable def anchorOf (H : SimpleGraph V) (v₀ : V) (S : Set V) : V := by
  classical
  exact if h1 : ∃ v : V, S = {v} then h1.choose
    else if h2 : {u ∈ S | ∃ w ∉ S, H.Adj u w}.Nonempty then h2.choose
    else v₀

private lemma anchorOf_singleton (H : SimpleGraph V) (v₀ v : V) :
    anchorOf H v₀ {v} = v := by
  classical
  have h1 : ∃ u : V, ({v} : Set V) = {u} := ⟨v, rfl⟩
  simp only [anchorOf, h1, ↓reduceDIte]
  exact (Set.singleton_eq_singleton_iff.mp h1.choose_spec).symm

private lemma anchorOf_branchSide_mem_cut {H : SimpleGraph V} {T : SimpleGraph I} {R : I → Set V}
    (hPT : H.IsPartitionTree T R) (v₀ : V) {a c : I} (hac : T.Adj a c) :
    anchorOf H v₀ (branchSide T R a c) ∈ Prod.fst '' cutEdges H T R a c := by
  classical
  by_cases h1 : ∃ v : V, branchSide T R a c = {v}
  · simp only [anchorOf, h1, ↓reduceDIte]
    obtain ⟨⟨u, w⟩, huw, hu, hw⟩ := hPT.nonempty_cut hac
    have huv : u = h1.choose := Set.mem_singleton_iff.mp (h1.choose_spec ▸ hu)
    exact ⟨(u, w), ⟨huw, hu, hw⟩, huv⟩
  · have hbdry : {u ∈ branchSide T R a c | ∃ w ∉ branchSide T R a c, H.Adj u w}.Nonempty := by
      obtain ⟨⟨u, w⟩, huw, hu, hw⟩ := hPT.nonempty_cut hac
      exact ⟨u, hu, w, fun h0 ↦ Set.disjoint_left.mp (hPT.disjoint_branchSide hac) h0 hw, huw⟩
    simp only [anchorOf, h1, hbdry, ↓reduceDIte]
    obtain ⟨hu, w, hw_not, huw⟩ := hbdry.choose_spec
    have hw : w ∈ branchSide T R c a :=
      (hPT.branchSide_union_eq_univ hac ▸ Set.mem_univ w).elim (fun h0 ↦ (hw_not h0).elim) id
    exact ⟨(hbdry.choose, w), ⟨huw, hu, hw⟩, rfl⟩

private lemma exists_chain_of_reachable {H : SimpleGraph V} {u v : V} (hr : H.Reachable u v) :
    ∃ n : ℕ, ∃ L : List V, (u :: L ++ [v]).IsChain H.WalkStep ∧ L.length = n := by
  obtain ⟨w⟩ := hr
  have hmap : ∀ {x y : V} (q : H.Walk x y),
      (q.induce Set.univ (fun _ _ ↦ Set.mem_univ _)).support.map Subtype.val = q.support := by
    intro x y q
    induction q with
    | nil => rfl
    | cons _ _ _ => simp [Walk.induce]
  have hw_ch : (u :: w.support ++ [v]).IsChain H.WalkStep := by
    have h1 := isChain_walkStep_of_induce_walk (H := H) (S := Set.univ)
      (w.induce Set.univ (fun _ _ ↦ Set.mem_univ _))
    simpa [hmap w] using h1.1
  exact ⟨w.support.length, w.support, hw_ch, rfl⟩

private lemma reachable_out_sym2 {H : SimpleGraph V} {u v : V} (hr : H.Reachable u v) :
    H.Reachable (Quot.out s(u, v)).1 (Quot.out s(u, v)).2 := by
  have hrep_eq : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
  rcases Sym2.eq_iff.mp hrep_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hr
  · rw [h1, h2]; exact hr.symm

private noncomputable def shortestMidPair (H : SimpleGraph V) (p : Sym2 V) : List V := by
  classical
  exact if hr : H.Reachable (Quot.out p).1 (Quot.out p).2 then
    (Nat.find_spec (exists_chain_of_reachable hr)).choose
  else []

private lemma shortestMidPair_spec {H : SimpleGraph V} {p : Sym2 V}
    (hr : H.Reachable (Quot.out p).1 (Quot.out p).2) :
    ((Quot.out p).1 :: shortestMidPair H p ++ [(Quot.out p).2]).IsChain H.WalkStep ∧
    ∀ L : List V, ((Quot.out p).1 :: L ++ [(Quot.out p).2]).IsChain H.WalkStep →
      (shortestMidPair H p).length ≤ L.length := by
  classical
  have heq : shortestMidPair H p = (Nat.find_spec (exists_chain_of_reachable hr)).choose := by
    unfold shortestMidPair
    simp [hr]
  have hspec := (Nat.find_spec (exists_chain_of_reachable hr)).choose_spec
  rw [heq]
  refine ⟨hspec.1, fun L hL ↦ ?_⟩
  rw [hspec.2]
  exact Nat.find_min' (exists_chain_of_reachable hr) ⟨L, hL, rfl⟩

private noncomputable def shortestMid (H : SimpleGraph V) (u v : V) : List V := by
  classical
  exact if u = v ∨ H.Adj u v then []
    else if u = (Quot.out s(u, v)).1 then shortestMidPair H s(u, v)
    else (shortestMidPair H s(u, v)).reverse

private lemma shortestMid_self (H : SimpleGraph V) (u : V) : shortestMid H u u = [] := by
  unfold shortestMid
  simp

private lemma shortestMid_of_adj {H : SimpleGraph V} {u v : V} (h : H.Adj u v) :
    shortestMid H u v = [] := by
  unfold shortestMid
  simp [h]

private lemma shortestMid_symm (H : SimpleGraph V) (u v : V) :
    shortestMid H v u = (shortestMid H u v).reverse := by
  classical
  by_cases h0 : u = v ∨ H.Adj u v
  · have h0' : v = u ∨ H.Adj v u := h0.elim (fun e ↦ .inl e.symm) (fun a ↦ .inr a.symm)
    unfold shortestMid; simp [h0', h0]
  · have h0' : ¬ (v = u ∨ H.Adj v u) := fun h ↦
      h0 (h.elim (fun e ↦ .inl e.symm) (fun a ↦ .inr a.symm))
    have hne : u ≠ v := fun e ↦ h0 (.inl e)
    have hswap : s(v, u) = s(u, v) := Sym2.eq_swap
    unfold shortestMid
    have hrep_eq : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
    generalize hq : Quot.out s(u, v) = q at hrep_eq
    simp only [h0', h0, ↓reduceIte, hswap, hq]
    rcases Sym2.eq_iff.mp hrep_eq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hvne : v ≠ q.1 := by rw [h1]; exact hne.symm
      simp [hvne, h1.symm]
    · have hune : u ≠ q.1 := by rw [h1]; exact hne
      simp [hune, h1.symm]

private lemma isChain_shortestMid {H : SimpleGraph V} {u v : V} (hr : H.Reachable u v) :
    (u :: shortestMid H u v ++ [v]).IsChain H.WalkStep := by
  classical
  by_cases h0 : u = v ∨ H.Adj u v
  · unfold shortestMid; simp only [h0, ↓reduceIte]
    exact List.isChain_cons_cons.mpr ⟨h0, List.isChain_singleton v⟩
  · have hne : u ≠ v := fun e ↦ h0 (.inl e)
    have hrep_eq : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
    have hspec := (shortestMidPair_spec (reachable_out_sym2 hr)).1
    generalize hq : Quot.out s(u, v) = q at hrep_eq hspec
    unfold shortestMid; simp only [h0, ↓reduceIte, hq]
    rcases Sym2.eq_iff.mp hrep_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · split_ifs with hc
      · rwa [h1, h2] at hspec
      · exact (hc h1.symm).elim
    · have hune : u ≠ q.1 := by rw [h1]; exact hne
      split_ifs with hc
      · exact (hune hc).elim
      · rw [h1, h2] at hspec
        exact isChain_walkStep_reverse hspec

private lemma length_shortestMid_le {H : SimpleGraph V} {u v : V} {L : List V}
    (hch : (u :: L ++ [v]).IsChain H.WalkStep) :
    (shortestMid H u v).length ≤ L.length := by
  classical
  by_cases h0 : u = v ∨ H.Adj u v
  · unfold shortestMid; simp [h0]
  · have hr : H.Reachable u v := reachable_of_isChain_walkStep L hch
    have hrep_eq : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
    have hmin := (shortestMidPair_spec (reachable_out_sym2 hr)).2
    generalize hq : Quot.out s(u, v) = q at hrep_eq hmin
    unfold shortestMid; simp only [h0, ↓reduceIte, hq]
    rcases Sym2.eq_iff.mp hrep_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · split_ifs with hc
      · rw [h1, h2] at hmin
        exact hmin L hch
      · exact (hc h1.symm).elim
    · have hune : u ≠ q.1 := by rw [h1]; exact fun e ↦ h0 (.inl e)
      split_ifs with hc
      · exact (hune hc).elim
      · rw [h1, h2] at hmin
        simpa using hmin L.reverse (isChain_walkStep_reverse hch)

/-- Uniform `WalkRealization` from `subtreeContract H T R F` into `H` whose vertex images and
realizing paths depend ONLY on `subtreeBranch T R F x`, not on `F`. -/
private noncomputable def subtreeWalkRealization {H : SimpleGraph V} {T : SimpleGraph I}
    {R : I → Set V} (hPT : H.IsPartitionTree T R) (v₀ : V) (D : ℕ)
    (hdiam : ∀ {a c : I}, T.Adj a c →
      ∀ {u₁ u₂ : V}, u₁ ∈ Prod.fst '' cutEdges H T R a c →
        u₂ ∈ Prod.fst '' cutEdges H T R a c →
        ∃ L : List V, (u₁ :: L ++ [u₂]).IsChain H.WalkStep ∧
          (∀ z ∈ L, z ∈ branchSide T R a c) ∧ L.length ≤ D)
    {F : Set I} (hTF : (T.induce F).IsTree) :
    WalkRealization (subtreeContract H T R F) H := by
  classical
  have hpart := hPT.subtreeBranch_partition hTF
  have hside_chain : ∀ {a b : SubtreeVertex T R F} {u v : V}, a ≠ b →
      u ∈ subtreeBranch T R F a → v ∈ subtreeBranch T R F b → H.Adj u v →
      ∃ L₁ : List V,
        (anchorOf H v₀ (subtreeBranch T R F a) :: L₁ ++ [u]).IsChain H.WalkStep ∧
        L₁.length ≤ D := by
    intro a b u v hne hu hv huv
    cases a with
    | inl x =>
      have hux : u = x.val := hu
      refine ⟨[], ?_, Nat.zero_le _⟩
      rw [subtreeBranch_inl, anchorOf_singleton, hux]
      exact List.isChain_cons_cons.mpr ⟨.inl rfl, List.isChain_singleton _⟩
    | inr e =>
      rw [subtreeBranch_inr] at hu ⊢
      have hv_not : v ∉ branchSide T R e.val.2 e.val.1 :=
        fun h0 ↦ Set.disjoint_left.mp (hpart.2.2.1 hne) (by rwa [subtreeBranch_inr]) hv
      have hv_other : v ∈ branchSide T R e.val.1 e.val.2 :=
        (hPT.branchSide_union_eq_univ e.property.2.2.symm ▸ Set.mem_univ v).elim
          (fun h0 ↦ (hv_not h0).elim) id
      have hu_cut : u ∈ Prod.fst '' cutEdges H T R e.val.2 e.val.1 :=
        ⟨(u, v), ⟨huv, hu, hv_other⟩, rfl⟩
      have ha_cut := anchorOf_branchSide_mem_cut hPT v₀ e.property.2.2.symm
      obtain ⟨L₁, hL₁, _, hlen₁⟩ := hdiam e.property.2.2.symm ha_cut hu_cut
      exact ⟨L₁, hL₁, hlen₁⟩
  have hchain : ∀ {a b : SubtreeVertex T R F}, (subtreeContract H T R F).WalkStep a b →
      ∃ L : List V,
        (anchorOf H v₀ (subtreeBranch T R F a) :: L ++
          [anchorOf H v₀ (subtreeBranch T R F b)]).IsChain H.WalkStep ∧
        L.length ≤ 2 * D + 2 := by
    intro a b hab
    rcases hab with rfl | ⟨hne, u, hu, v, hv, huv⟩
    · exact ⟨[], List.isChain_cons_cons.mpr ⟨.inl rfl, List.isChain_singleton _⟩, Nat.zero_le _⟩
    · obtain ⟨L₁, hL₁, hlen₁⟩ := hside_chain hne hu hv huv
      obtain ⟨L₂, hL₂, hlen₂⟩ := hside_chain hne.symm hv hu huv.symm
      refine ⟨L₁ ++ [u, v] ++ L₂.reverse, ?_, by simp; omega⟩
      have hL₂' := isChain_walkStep_reverse hL₂
      have hglue : ((anchorOf H v₀ (subtreeBranch T R F a) :: L₁ ++ [u]) ++
          (v :: L₂.reverse ++ [anchorOf H v₀ (subtreeBranch T R F b)])).IsChain H.WalkStep := by
        refine List.isChain_append.mpr ⟨hL₁, hL₂', fun x hx y hy ↦ ?_⟩
        rw [List.getLast?_eq_some_getLast (by simp), List.getLast_append_of_ne_nil _ (by simp),
          List.getLast_singleton, Option.mem_def, Option.some.injEq] at hx
        rw [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy]; exact .inr huv
      simpa [List.append_assoc] using hglue
  exact
    { toFun := fun x ↦ anchorOf H v₀ (subtreeBranch T R F x)
      mid := fun x y ↦ shortestMid H (anchorOf H v₀ (subtreeBranch T R F x))
        (anchorOf H v₀ (subtreeBranch T R F y))
      bound := 2 * D + 2
      mid_self := fun _ ↦ shortestMid_self H _
      mid_symm := fun _ _ ↦ shortestMid_symm H _ _
      isChain_mid := fun hs ↦ by
        obtain ⟨L, hL, _⟩ := hchain hs
        exact isChain_shortestMid (reachable_of_isChain_walkStep L hL)
      length_mid_le := fun hs ↦ by
        obtain ⟨L, hL, hlen⟩ := hchain hs
        exact (length_shortestMid_le hL).trans hlen }

private lemma realizeChain_map_eq {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} (ρ₁ : WalkRealization H₁ G) (ρ₂ : WalkRealization H₂ G)
    (f : W₁ → W₂) :
    ∀ (L : List W₁) (z : W₁),
      (∀ x ∈ z :: L, ρ₁.toFun x = ρ₂.toFun (f x)) →
      (∀ x ∈ z :: L, ∀ y ∈ z :: L, ρ₁.mid x y = ρ₂.mid (f x) (f y)) →
      ρ₁.realizeChain L z = ρ₂.realizeChain (L.map f) (f z)
  | [], _, _, _ => rfl
  | [x], z, hto, hmid => by
    simp only [List.map_singleton, WalkRealization.realizeChain_singleton]
    rw [hto x (by simp), hmid x (by simp) z (by simp)]
  | x :: y :: rest, z, hto, hmid => by
    simp only [List.map_cons, WalkRealization.realizeChain_cons_cons]
    have hmem : ∀ a ∈ z :: y :: rest, a ∈ z :: x :: y :: rest := fun a ha ↦ by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha')
    rw [hto x (by simp), hmid x (by simp) y (by simp),
      realizeChain_map_eq ρ₁ ρ₂ f (y :: rest) z
        (fun a ha ↦ hto a (hmem a ha))
        (fun a ha b hb ↦ hmid a (hmem a ha) b (hmem b hb)),
      List.map_cons]

private lemma realize_map_eq {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} (ρ₁ : WalkRealization H₁ G) (ρ₂ : WalkRealization H₂ G)
    (f : W₁ → W₂) (L : List W₁)
    (hto : ∀ x ∈ L, ρ₁.toFun x = ρ₂.toFun (f x))
    (hmid : ∀ x ∈ L, ∀ y ∈ L, ρ₁.mid x y = ρ₂.mid (f x) (f y)) :
    ρ₁.realize L = ρ₂.realize (L.map f) := by
  cases L with
  | nil => rfl
  | cons x rest =>
    have hmem : ∀ a ∈ x :: x :: rest, a ∈ x :: rest := fun a ha ↦ by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact List.mem_cons_self
      · exact ha'
    exact realizeChain_map_eq ρ₁ ρ₂ f (x :: rest) x
      (fun a ha ↦ hto a (hmem a ha))
      (fun a ha b hb ↦ hmid a (hmem a ha) b (hmem b hb))

private lemma realizeChain_eq_id_of_mid_nil {W : Type*} {K : SimpleGraph W} {H : SimpleGraph V}
    (ρ : WalkRealization K H) :
    ∀ (L : List W) (z : W), (L ++ [z]).IsChain (fun a b ↦ ρ.mid a b = []) →
      ρ.realizeChain L z = L.map ρ.toFun
  | [], _, _ => rfl
  | [x], z, h => by
    simp only [WalkRealization.realizeChain_singleton, List.map_singleton]
    rw [(List.isChain_cons_cons.mp h).1]
  | x :: y :: rest, z, h => by
    obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp h
    simp only [WalkRealization.realizeChain_cons_cons, List.map_cons, hxy, List.singleton_append]
    exact congrArg (ρ.toFun x :: ·) (realizeChain_eq_id_of_mid_nil ρ (y :: rest) z hrest)

end UniformRealization

section BranchLiftingProof

variable {V I W : Type*}

private lemma closedWalkGenerated_trans {G : SimpleGraph V} {𝒮₁ 𝒮₂ : Set (List V)}
    (hsub : ∀ L ∈ 𝒮₁, G.IsClosedSeqWalk L → G.ClosedWalkGenerated 𝒮₂ L)
    {L : List V} (h : G.ClosedWalkGenerated 𝒮₁ L) :
    G.ClosedWalkGenerated 𝒮₂ L := by
  induction h with
  | base hm hcl => exact hsub _ hm hcl
  | rotate _ ih => exact ih.rotate
  | reflect _ ih => exact ih.reflect
  | addRep A v B _ ih => exact ih.addRep A v B
  | delRep A v B _ ih => exact ih.delRep A v B
  | addSpur A B hadj _ ih => exact .addSpur A B hadj ih
  | delSpur A v w B _ ih => exact ih.delSpur A v w B
  | sum h₁ h₂ hb₁ hb₂ hglue _ _ ih₁ ih₂ => exact .sum h₁ h₂ hb₁ hb₂ hglue ih₁ ih₂

private lemma shortcut_path_by_step {G : SimpleGraph V} {𝒲 : Set (List V)}
    {u v : V} {A B P : List V}
    (hW : G.ClosedWalkGenerated 𝒲 (A ++ (u :: P ++ [v]) ++ B))
    (hC : G.ClosedWalkGenerated 𝒲 (u :: P ++ [v])) :
    G.ClosedWalkGenerated 𝒲 (A ++ [u, v] ++ B) := by
  have hW1 : G.ClosedWalkGenerated 𝒲 (u :: (P ++ [v] ++ (B ++ A))) := by
    have hW' : G.ClosedWalkGenerated 𝒲 (A ++ ((u :: P ++ [v]) ++ B)) := by
      simpa [List.append_assoc] using hW
    simpa [List.append_assoc] using hW'.append_comm
  have hC_rev : G.ClosedWalkGenerated 𝒲 (u :: (v :: P.reverse)) := by
    have h1 : G.ClosedWalkGenerated 𝒲 ((v :: P.reverse) ++ [u]) := by
      simpa [List.reverse_append, List.append_assoc] using hC.reflect
    simpa [List.append_assoc] using h1.append_comm
  have hsum := ClosedWalkGenerated.sum_at_head hC_rev hW1
  have hsp : G.ClosedWalkGenerated 𝒲
      ([u] ++ (v :: P.reverse) ++ [u] ++ P.reverse.reverse ++ [v] ++ (B ++ A)) := by
    simpa [List.append_assoc] using hsum
  have hdel := hsp.delPathSpur [u] (B ++ A) P.reverse
  have hrot : G.ClosedWalkGenerated 𝒲 (([u, v] ++ B) ++ A) := by
    simpa [List.append_assoc] using hdel
  simpa [List.append_assoc] using hrot.append_comm

private lemma peel_bridge_excursion {K : SimpleGraph W} {𝒲 : Set (List W)}
    {u₀ w₀ : W} (hbr : K.Adj u₀ w₀) {M : List W} (hMne : M ≠ [])
    (hMhd : M.head hMne = w₀) (hMlt : M.getLast hMne = w₀)
    (hMgen : K.ClosedWalkGenerated 𝒲 M)
    (hTri : K.ClosedWalkGenerated 𝒲 [u₀, w₀, u₀]) :
    K.ClosedWalkGenerated 𝒲 (u₀ :: M ++ [u₀]) := by
  cases M with
  | nil => exact (hMne rfl).elim
  | cons x rest =>
    have hxw : x = w₀ := hMhd
    subst x
    cases rest with
    | nil => simpa using hTri
    | cons y rest' =>
      have hne_r : y :: rest' ≠ [] := List.cons_ne_nil _ _
      have hlast_r : (y :: rest').getLast hne_r = w₀ := by
        simpa [List.getLast_cons hne_r] using hMlt
      let M'' : List W := (y :: rest').dropLast
      have hr_eq : y :: rest' = M'' ++ [w₀] := by
        rw [← hlast_r]; exact (List.dropLast_append_getLast hne_r).symm
      have h1 : K.ClosedWalkGenerated 𝒲 ((w₀ :: M'') ++ [w₀]) := by
        simpa [hr_eq, List.append_assoc] using hMgen
      have h2 : K.ClosedWalkGenerated 𝒲 (w₀ :: w₀ :: M'') := by simpa using h1.append_comm
      have h3 : K.ClosedWalkGenerated 𝒲 (w₀ :: M'') := by simpa using h2.delRep [] w₀ M''
      have h4 : K.ClosedWalkGenerated 𝒲 ([w₀] ++ (u₀ :: w₀ :: M'')) := by
        simpa [List.append_assoc] using h3.addWalkStepSpur [] M'' (.inr hbr.symm)
      have h5 : K.ClosedWalkGenerated 𝒲 (u₀ :: (w₀ :: y :: rest')) := by
        simpa [hr_eq, List.append_assoc] using h4.append_comm
      have h6 : K.ClosedWalkGenerated 𝒲 ([u₀] ++ (u₀ :: w₀ :: y :: rest')) := by
        simpa using h5.addRep [] u₀ (w₀ :: y :: rest')
      simpa [List.append_assoc] using h6.append_comm

private def stepPairs : List W → List (W × W)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: stepPairs (b :: rest)

private def cyclicPairs : List W → List (W × W)
  | [] => []
  | x :: rest => stepPairs (x :: rest ++ [x])

private lemma stepPairs_append (A : List W) (b : W) (B : List W) :
    stepPairs (A ++ b :: B) = stepPairs (A ++ [b]) ++ stepPairs (b :: B) := by
  induction A with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons a' rest' =>
      simp only [List.cons_append, stepPairs]
      rw [← List.cons_append, ih]
      rfl

private lemma mem_stepPairs_iff_isChain {R : W → W → Prop} :
    ∀ L : List W, (∀ p ∈ stepPairs L, R p.1 p.2) ↔ L.IsChain R
  | [] => by simp [stepPairs]
  | [_] => by simp [stepPairs]
  | a :: b :: rest => by
    simp only [stepPairs, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons]
    exact and_congr Iff.rfl (mem_stepPairs_iff_isChain (b :: rest))

private lemma count_cyclicPairs_append_comm (f : W × W → Bool) (A B : List W) :
    ((cyclicPairs (A ++ B)).filter f).length = ((cyclicPairs (B ++ A)).filter f).length := by
  cases A with
  | nil => simp
  | cons a as =>
    cases B with
    | nil => simp
    | cons b bs =>
      have h1 : cyclicPairs ((a :: as) ++ (b :: bs)) =
          stepPairs ((a :: as) ++ [b]) ++ stepPairs ((b :: bs) ++ [a]) := by
        simp only [cyclicPairs, List.cons_append, List.append_assoc]
        exact stepPairs_append (a :: as) b (bs ++ [a])
      have h2 : cyclicPairs ((b :: bs) ++ (a :: as)) =
          stepPairs ((b :: bs) ++ [a]) ++ stepPairs ((a :: as) ++ [b]) := by
        simp only [cyclicPairs, List.cons_append, List.append_assoc]
        exact stepPairs_append (b :: bs) a (as ++ [b])
      rw [h1, h2, List.filter_append, List.filter_append, List.length_append, List.length_append,
        Nat.add_comm]

private lemma exists_rot_ne_of_mem_cyclicPairs {L : List W} {p : W × W}
    (hp : p ∈ cyclicPairs L) (hne : p.1 ≠ p.2) :
    ∃ (A B R : List W), L = A ++ B ∧ B ++ A = p.1 :: p.2 :: R := by
  cases L with
  | nil => simp [cyclicPairs] at hp
  | cons x rest =>
    have hsplit : ∀ (M : List W) (z : W), p ∈ stepPairs (M ++ [z]) →
        (∃ U V : List W, M = U ++ p.1 :: p.2 :: V) ∨
        (∃ U : List W, M = U ++ [p.1] ∧ z = p.2) := by
      intro M z hm
      induction M with
      | nil => simp [stepPairs] at hm
      | cons a as ih =>
        cases as with
        | nil =>
          simp only [List.singleton_append, stepPairs, List.mem_singleton] at hm
          exact .inr ⟨[], by simp [hm]⟩
        | cons b bs =>
          simp only [List.cons_append, stepPairs, List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact .inl ⟨[], bs, rfl⟩
          · rcases ih hm' with ⟨U, V, heq⟩ | ⟨U, heq, hz⟩
            · exact .inl ⟨a :: U, V, by simp [heq]⟩
            · exact .inr ⟨a :: U, by simp [heq], hz⟩
    rcases hsplit (x :: rest) x hp with ⟨U, V, heq⟩ | ⟨U, heq, hzx⟩
    · exact ⟨U, p.1 :: p.2 :: V, V ++ U, heq, by simp⟩
    · cases U with
      | nil =>
        have hpx : x = p.1 := by simpa using congrArg List.head? heq
        exact (hne (hpx.symm.trans hzx)).elim
      | cons u us =>
        have hux : u = x := (by simpa using congrArg List.head? heq : x = u).symm
        subst hux; subst hzx
        exact ⟨p.2 :: us, [p.1], us, by simpa using heq, rfl⟩

private lemma split_excursion_branch {P : W → Prop} :
    ∀ {L : List W} (hne : L ≠ []), ¬ P (L.head hne) → ¬ P (L.getLast hne) →
      (∃ z ∈ L, P z) →
      ∃ (A : List W) (u : W) (M : List W) (w : W) (B : List W),
        L = A ++ u :: M ++ w :: B ∧ ¬ P u ∧ ¬ P w ∧ M ≠ [] ∧ ∀ z ∈ M, P z := by
  classical
  intro L hne hhd hlt hex
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  have hex_idx : ∃ k : ℕ, ∃ hk : k < L.length, P (L[k]'hk) := by
    obtain ⟨z, hzL, hzP⟩ := hex
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hzL
    exact ⟨k, hk, hzP⟩
  let k := Nat.find hex_idx
  obtain ⟨hk_lt, hkP⟩ := Nat.find_spec hex_idx
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
    have hhead : L[k]'hk_lt = L.head hne := by simp [hk0, List.head_eq_getElem_zero]
    exact hhd (hhead ▸ hkP)
  have hex_after : ∃ j : ℕ, ∃ hj : k + j < L.length, ¬ P (L[k + j]'hj) := by
    refine ⟨L.length - 1 - k, by omega, ?_⟩
    have heq : k + (L.length - 1 - k) = L.length - 1 := by omega
    have hgl : L[k + (L.length - 1 - k)]'(by omega) = L.getLast hne := by
      simp [heq, List.getLast_eq_getElem]
    exact hgl ▸ hlt
  let j := Nat.find hex_after
  obtain ⟨hj_lt, hj_notP⟩ := Nat.find_spec hex_after
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
    have heq : L[k + j]'hj_lt = L[k]'hk_lt := by congr 1; omega
    exact hj_notP (heq ▸ hkP)
  let A := L.take (k - 1)
  let u := L[k - 1]'(by omega)
  let M := (L.drop k).take j
  let w := L[k + j]'hj_lt
  let B := L.drop (k + j + 1)
  have hu_notP : ¬ P u := fun hP ↦ Nat.find_min hex_idx (by omega) ⟨by omega, hP⟩
  have hMne : M ≠ [] := by
    intro h0; have : M.length = 0 := by simp [h0]
    simp [M] at this; omega
  have hM_P : ∀ z ∈ M, P z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hi_j : i < j := lt_of_lt_of_le (by simpa [M] using hi) (Nat.min_le_left _ _)
    have hki : k + i < L.length := by omega
    have hget : M[i]'hi = L[k + i]'hki := by simp [M]
    rw [hget]
    by_contra hnotP
    exact Nat.find_min hex_after hi_j ⟨hki, hnotP⟩
  have hL_eq : L = A ++ u :: M ++ w :: B := by
    have h1 : L = A ++ L.drop (k - 1) := (List.take_append_drop (k - 1) L).symm
    have h2 : L.drop (k - 1) = u :: L.drop k := by
      have := List.cons_getElem_drop_succ (l := L) (n := k - 1) (h := by omega)
      have hsucc : k - 1 + 1 = k := by omega
      simpa [u, hsucc] using this.symm
    have h3 : L.drop k = M ++ L.drop (k + j) := by
      rw [show L.drop (k + j) = (L.drop k).drop j by simp [List.drop_drop]]
      exact (List.take_append_drop j (L.drop k)).symm
    have h4 : L.drop (k + j) = w :: B := by
      simp [w, B]
    rw [h1, h2, h3, h4]; simp [List.append_assoc]
  exact ⟨A, u, M, w, B, hL_eq, hu_notP, hj_notP, hMne, hM_P⟩

private lemma isChain_shortcut_loop {R : W → W → Prop} {P M Q : List W} {u₀ : W}
    (h : (P ++ (u₀ :: M ++ [u₀]) ++ Q).IsChain R) (huu : R u₀ u₀) :
    (P ++ [u₀, u₀] ++ Q).IsChain R := by
  have h1 := List.isChain_append.mp h
  have h2 := List.isChain_append.mp h1.1
  refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨h2.1,
    List.isChain_cons_cons.mpr ⟨huu, List.isChain_singleton u₀⟩,
    fun x hx y hy ↦ by
      have hyu : u₀ = y := by simpa using hy
      subst y; exact h2.2.2 x hx u₀ (by simp)⟩, h1.2.1, fun x hx y hy ↦ by
    have hxu : u₀ = x := by
      rw [List.getLast?_eq_some_getLast (by simp),
        List.getLast_append_of_ne_nil _ (by simp)] at hx
      simpa using hx
    subst x
    exact h1.2.2 u₀ (by
      rw [List.getLast?_eq_some_getLast (by simp),
        List.getLast_append_of_ne_nil _ (by simp),
        List.getLast_append_of_ne_nil _ (by simp)]; simp) y hy⟩

private lemma head_getLast_shortcut_loop {P M Q : List W} {u₀ : W}
    (hne₁ : P ++ [u₀, u₀] ++ Q ≠ []) (hne₂ : P ++ u₀ :: M ++ u₀ :: Q ≠ []) :
    (P ++ [u₀, u₀] ++ Q).head hne₁ = (P ++ u₀ :: M ++ u₀ :: Q).head hne₂ ∧
    (P ++ [u₀, u₀] ++ Q).getLast hne₁ = (P ++ u₀ :: M ++ u₀ :: Q).getLast hne₂ := by
  constructor
  · cases P <;> simp
  · cases Q with
    | nil =>
      simp only [List.append_nil]
      rw [List.getLast_append_of_ne_nil _ (by simp),
        List.getLast_append_of_ne_nil _ (by simp)]
      simp
    | cons q qs =>
      have h1 : P ++ u₀ :: M ++ u₀ :: q :: qs = (P ++ u₀ :: M ++ [u₀]) ++ (q :: qs) := by
        simp [List.append_assoc]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil q qs)]
      simp only [h1, List.getLast_append_of_ne_nil _ (List.cons_ne_nil q qs)]

private lemma isChain_glue_const {R : W → W → Prop} {A B : List W} {u v : W}
    (hA : (A ++ [u]).IsChain R) (hB : (v :: B).IsChain R) (huv : R u v) :
    ((A ++ [u]) ++ (v :: B)).IsChain R := by
  refine List.isChain_append.mpr ⟨hA, hB, fun x hx y hy ↦ ?_⟩
  rw [List.getLast?_eq_some_getLast (by simp), List.getLast_append_of_ne_nil _ (by simp),
    List.getLast_singleton, Option.mem_def, Option.some.injEq] at hx
  rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hx, ← hy]; exact huv

private lemma isChain_of_forall_same {R : W → W → Prop} {P : W → Prop} {L : List W}
    (hP : ∀ x y : W, (P x ↔ P y) → R x y)
    (hall : (∀ z ∈ L, P z) ∨ (∀ z ∈ L, ¬ P z)) : L.IsChain R := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      refine List.isChain_cons_cons.mpr ⟨hall.elim
        (fun h ↦ hP a b (iff_of_true (h a (by simp)) (h b (by simp))))
        (fun h ↦ hP a b (iff_of_false (h a (by simp)) (h b (by simp)))),
        ih (hall.elim (fun h ↦ .inl fun z hz ↦ h z (List.mem_cons_of_mem _ hz))
          (fun h ↦ .inr fun z hz ↦ h z (List.mem_cons_of_mem _ hz)))⟩

/-- Abstract leaf-peeling closed-walk generation theorem for a graph partitioned into `¬ inR`
and `inR` with a single bridge `(u₀, w₀)` such that every cross-edge closes to `(u₀, w₀)` within
side-paths of length `≤ D`. -/
private theorem closedWalkGenerated_of_bounded_cut_bridge {K : SimpleGraph W}
    (inR : W → Prop) {u₀ w₀ : W}
    (hu₀ : ¬ inR u₀) (hw₀ : inR w₀) (hbr : K.Adj u₀ w₀) (D : ℕ)
    (hring : ∀ {u w : W}, K.Adj u w → ¬ inR u → inR w →
      ∃ P₁ P₂ : List W,
        (u :: P₁ ++ [u₀]).IsChain K.WalkStep ∧ (∀ z ∈ P₁, ¬ inR z) ∧ P₁.length ≤ D ∧
        (w₀ :: P₂ ++ [w]).IsChain K.WalkStep ∧ (∀ z ∈ P₂, inR z) ∧ P₂.length ≤ D) :
    ∀ L : List W, K.IsClosedSeqWalk L →
      K.ClosedWalkGenerated
        {X : List W | X.length ≤ 2 * D + 4 ∨ (∀ z ∈ X, ¬ inR z) ∨ (∀ z ∈ X, inR z)} L := by
  classical
  let 𝒲 : Set (List W) :=
    {X : List W | X.length ≤ 2 * D + 4 ∨ (∀ z ∈ X, ¬ inR z) ∨ (∀ z ∈ X, inR z)}
  let isBad (p : W × W) : Bool :=
    (decide (inR p.1) != decide (inR p.2)) &&
      !(decide ((p.1 = u₀ ∧ p.2 = w₀) ∨ (p.1 = w₀ ∧ p.2 = u₀)))
  let badCount (X : List W) : ℕ := ((cyclicPairs X).filter isBad).length
  have hisBad_same : ∀ a b : W, (inR a ↔ inR b) → isBad (a, b) = false := fun a b hiff ↦ by
    simp only [isBad, Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_decide]
    exact .inl hiff
  have hisBad_bridge1 : isBad (u₀, w₀) = false := by simp [isBad]
  have hisBad_bridge2 : isBad (w₀, u₀) = false := by simp [isBad]
  have hisBad_ne : ∀ {p : W × W}, isBad p = true → p.1 ≠ p.2 := by
    rintro ⟨a, b⟩ hp heq
    dsimp at heq; subst heq; simp [isBad] at hp
  have hisBad_cross_bridge : ∀ {a b : W}, isBad (a, b) = false → ¬ inR a → inR b →
      a = u₀ ∧ b = w₀ := fun hfalse ha hb ↦ by
    simp only [isBad, Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false',
      decide_eq_decide] at hfalse
    rcases hfalse with hiff | hpair
    · exact (ha (hiff.mpr hb)).elim
    · rw [decide_eq_true_iff] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact (ha hw₀).elim
  have hisBad_cross_bridge_rev : ∀ {a b : W}, isBad (a, b) = false → inR a → ¬ inR b →
      a = w₀ ∧ b = u₀ := fun hfalse ha hb ↦ by
    simp only [isBad, Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false',
      decide_eq_decide] at hfalse
    rcases hfalse with hiff | hpair
    · exact (hb (hiff.mp ha)).elim
    · rw [decide_eq_true_iff] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hu₀ ha).elim
      · exact ⟨rfl, rfl⟩
  have hTri : K.ClosedWalkGenerated 𝒲 [u₀, w₀, u₀] :=
    .base (.inl (by simp)) ⟨by simp, List.isChain_cons_cons.mpr ⟨.inr hbr,
      List.isChain_cons_cons.mpr ⟨.inr hbr.symm, List.isChain_singleton u₀⟩⟩, by simp⟩
  -- Stage 2: bridge-only walks (`badCount L = 0`).
  have hstage2 : ∀ m : ℕ, ∀ U : List W,
      (U.filter (fun z ↦ decide (inR z))).length = m →
      badCount U = 0 → K.IsClosedSeqWalk U → K.ClosedWalkGenerated 𝒲 U := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro U hm hbad0 hUcl
      by_cases hallL : ∀ z ∈ U, ¬ inR z
      · exact .base (.inr (.inl hallL)) hUcl
      by_cases hallR : ∀ z ∈ U, inR z
      · exact .base (.inr (.inr hallR)) hUcl
      push Not at hallL hallR
      obtain ⟨b, hbU, hbR⟩ := hallL
      obtain ⟨a, haU, haL⟩ := hallR
      obtain ⟨W₁, W₂, hU_eq⟩ := List.append_of_mem haU
      let Wrot0 : List W := a :: (W₂ ++ W₁)
      have hWrot0_cl : K.IsClosedSeqWalk Wrot0 := (hU_eq ▸ hUcl).append_comm
      have hWrot0_bad : badCount Wrot0 = 0 := by
        have h1 := count_cyclicPairs_append_comm isBad W₁ (a :: W₂)
        rw [← hU_eq] at h1
        exact h1.symm.trans hbad0
      have hWrot0_cnt : (Wrot0.filter (fun z ↦ decide (inR z))).length = m := by
        have h1 : (U.filter (fun z ↦ decide (inR z))).length =
            ((a :: W₂).filter (fun z ↦ decide (inR z))).length +
            (W₁.filter (fun z ↦ decide (inR z))).length := by
          rw [hU_eq, List.filter_append, List.length_append, Nat.add_comm]
        dsimp only [Wrot0]
        rw [← List.cons_append, List.filter_append, List.length_append]
        exact h1.symm.trans hm
      have hb_rot0 : b ∈ Wrot0 := by
        have : b ∈ W₁ ++ a :: W₂ := hU_eq ▸ hbU
        simp only [List.mem_append, List.mem_cons] at this
        simp only [Wrot0, List.mem_cons, List.mem_append]; tauto
      suffices hrot0_gen : K.ClosedWalkGenerated 𝒲 Wrot0 by
        exact hU_eq.symm ▸ (by simpa [Wrot0, List.append_assoc] using hrot0_gen :
          K.ClosedWalkGenerated 𝒲 ((a :: W₂) ++ W₁)).append_comm
      have hpeel : ∀ X : List W, (hne : X ≠ []) → ¬ inR (X.head hne) → ¬ inR (X.getLast hne) →
          (∃ z ∈ X, inR z) → (X.filter (fun z ↦ decide (inR z))).length = m →
          badCount X = 0 → K.IsClosedSeqWalk X → K.ClosedWalkGenerated 𝒲 X := by
        intro X hXne hXhd hXlt hXex hXcnt hXbad hXcl
        obtain ⟨P, u, M, w, Q, hXeq, huL, hwL, hMne, hMR⟩ :=
          split_excursion_branch hXne hXhd hXlt hXex
        have hno_bad : ∀ p ∈ cyclicPairs X, isBad p = false := fun p hp ↦ by
          by_contra hne_f
          have hmem : p ∈ (cyclicPairs X).filter isBad :=
            List.mem_filter.mpr ⟨hp, Bool.eq_true_of_not_eq_false hne_f⟩
          have : 0 < badCount X := List.length_pos_of_mem hmem
          omega
        have hstep_in : ∀ p ∈ stepPairs X, p ∈ cyclicPairs X := by
          cases X with
          | nil => exact (hXne rfl).elim
          | cons x xs =>
            intro p hp
            have h1 : cyclicPairs (x :: xs) =
                stepPairs ((x :: xs).dropLast ++ [(x :: xs).getLast hXne]) ++
                stepPairs [(x :: xs).getLast hXne, x] := by
              have hdl := List.dropLast_append_getLast hXne
              conv_lhs => rw [cyclicPairs, ← hdl, List.append_assoc]
              exact stepPairs_append (x :: xs).dropLast ((x :: xs).getLast hXne) [x]
            rw [h1, List.dropLast_append_getLast hXne]
            exact List.mem_append_left _ hp
        have hch_ok : X.IsChain (fun a b ↦ isBad (a, b) = false) :=
          (mem_stepPairs_iff_isChain X).mp fun p hp ↦ hno_bad p (hstep_in p hp)
        have hXeq' : X = (P ++ [u]) ++ (M ++ w :: Q) := by simpa [List.append_assoc] using hXeq
        have hstep1 : isBad (u, M.head hMne) = false :=
          (List.isChain_append.mp (hXeq' ▸ hch_ok)).2.2 u (by simp) (M.head hMne) (by
            cases M with
            | nil => exact (hMne rfl).elim
            | cons _ _ => simp)
        have hXeq'' : X = (P ++ u :: M) ++ (w :: Q) := by simpa [List.append_assoc] using hXeq
        have hstep2 : isBad (M.getLast hMne, w) = false :=
          (List.isChain_append.mp (hXeq'' ▸ hch_ok)).2.2 (M.getLast hMne) (by
            rw [List.getLast?_eq_some_getLast (by simp),
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hMne]; rfl)
            w (by simp)
        obtain ⟨hu_eq, hMhd⟩ := hisBad_cross_bridge hstep1 huL (hMR _ (List.head_mem hMne))
        obtain ⟨hMlt, hw_eq⟩ := hisBad_cross_bridge_rev hstep2 (hMR _ (List.getLast_mem hMne)) hwL
        subst u; subst w
        have hM_cl : K.IsClosedSeqWalk M :=
          ⟨hMne, (List.isChain_append.mp (List.isChain_append.mp (hXeq' ▸ hXcl.2.1)).2.1).1,
            by rw [hMlt, hMhd]; exact .inl rfl⟩
        have hExc_gen : K.ClosedWalkGenerated 𝒲 (u₀ :: M ++ [u₀]) :=
          peel_bridge_excursion hbr hMne hMhd hMlt (.base (.inr (.inr hMR)) hM_cl) hTri
        let Wshort : List W := P ++ [u₀, u₀] ++ Q
        have hXeq_s : X = P ++ (u₀ :: M ++ [u₀]) ++ Q := by simpa [List.append_assoc] using hXeq
        have hne_s : Wshort ≠ [] := by simp [Wshort]
        have hhd_eq := (head_getLast_shortcut_loop (P := P) (M := M) (Q := Q) (u₀ := u₀)
          hne_s (hXeq ▸ hXne)).1
        have hhd_s : Wshort.head hne_s = X.head hXne := by
          simpa [Wshort, hXeq] using hhd_eq
        have hlt_s : Wshort.getLast hne_s = X.getLast hXne := by
          simp [Wshort, hXeq]
        have hWshort_cl : K.IsClosedSeqWalk Wshort :=
          ⟨hne_s, isChain_shortcut_loop (hXeq_s ▸ hXcl.2.1) (.inl rfl),
            by rw [hlt_s, hhd_s]; exact hXcl.2.2⟩
        have hWshort_bad : badCount Wshort = 0 := by
          have hch_s := isChain_shortcut_loop (hXeq_s ▸ hch_ok) (hisBad_same u₀ u₀ Iff.rfl)
          have hwrap : isBad (Wshort.getLast hne_s, Wshort.head hne_s) = false := by
            rw [hlt_s, hhd_s]; exact hisBad_same _ _ (iff_of_false hXlt hXhd)
          have hcyc_all : ∀ p ∈ cyclicPairs Wshort, isBad p = false := by
            cases hW_def : Wshort with
            | nil => exact (hne_s hW_def).elim
            | cons x xs =>
              intro p hp
              have hch_all : ((x :: xs) ++ [x]).IsChain (fun a b ↦ isBad (a, b) = false) := by
                refine List.isChain_append.mpr ⟨hW_def ▸ hch_s, List.isChain_singleton x,
                  fun a ha b hb ↦ ?_⟩
                rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_def,
                  Option.some.injEq] at ha
                rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
                rw [← ha, ← hb]; simpa [hW_def] using hwrap
              exact (mem_stepPairs_iff_isChain _).mpr hch_all p (by simpa [cyclicPairs] using hp)
          exact List.length_eq_zero_iff.mpr
            (List.filter_eq_nil_iff.mpr fun p hp ↦ by rw [hcyc_all p hp]; decide)
        have hcnt_lt : (Wshort.filter (fun z ↦ decide (inR z))).length < m := by
          have hM_pos : 0 < (M.filter (fun z ↦ decide (inR z))).length :=
            List.length_pos_of_mem (List.mem_filter.mpr
              ⟨List.head_mem hMne, decide_eq_true (hMR _ (List.head_mem hMne))⟩)
          have hu₀_f : decide (inR u₀) = false := decide_eq_false hu₀
          have hX_len : (X.filter (fun z ↦ decide (inR z))).length =
              (Wshort.filter (fun z ↦ decide (inR z))).length +
              (M.filter (fun z ↦ decide (inR z))).length := by
            rw [hXeq]
            simp only [Wshort, List.filter_append, List.filter_cons, hu₀_f, Bool.false_eq_true,
              ↓reduceIte, List.filter_nil, List.length_append, List.length_nil]
            omega
          omega
        have hWshort_gen := ihm _ hcnt_lt Wshort rfl hWshort_bad hWshort_cl
        simpa [hXeq, List.append_assoc] using hWshort_gen.replace_step_by_path hExc_gen
      by_cases hlt_L : ¬ inR (Wrot0.getLast (List.cons_ne_nil _ _))
      · exact hpeel Wrot0 (List.cons_ne_nil _ _) haL hlt_L ⟨b, hb_rot0, hbR⟩ hWrot0_cnt
          hWrot0_bad hWrot0_cl
      · let X : List W := Wrot0 ++ [a]
        have hXne : X ≠ [] := by simp [X]
        have hXbad : badCount X = 0 := by
          have h1 : cyclicPairs X = cyclicPairs Wrot0 ++ [(a, a)] := by
            simp only [X, Wrot0, cyclicPairs, List.cons_append, List.append_assoc]
            simpa [List.append_assoc, stepPairs] using stepPairs_append (a :: (W₂ ++ W₁)) a [a]
          have haa : isBad (a, a) = false := hisBad_same a a Iff.rfl
          dsimp only [badCount]
          rw [h1, List.filter_append, List.filter_cons, haa]
          simp [hWrot0_bad, badCount]
        have hXcl : K.IsClosedSeqWalk X := by
          have h2 : K.IsClosedSeqWalk ([a] ++ Wrot0) :=
            (isClosedSeqWalk_addRep_iff [] a (W₂ ++ W₁)).mpr hWrot0_cl
          simpa [X] using h2.append_comm
        have hXgen := hpeel X hXne (by simp [X, Wrot0, haL]) (by simp [X, haL])
          ⟨b, List.mem_append_left _ hb_rot0, hbR⟩
          (by simp [X, List.filter_append, decide_eq_false haL, hWrot0_cnt]) hXbad hXcl
        have hdup : K.ClosedWalkGenerated 𝒲 (a :: a :: (W₂ ++ W₁)) := by
          simpa [X, Wrot0] using hXgen.append_comm
        simpa [Wrot0] using hdup.delRep [] a (W₂ ++ W₁)
  -- Stage 1: strong induction on `badCount L`.
  intro L hLcl
  suffices hmain : ∀ k : ℕ, ∀ U : List W, badCount U = k → K.IsClosedSeqWalk U →
      K.ClosedWalkGenerated 𝒲 U from hmain (badCount L) L rfl hLcl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro U hk hUcl
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hstage2 _ U rfl hk hUcl
    · have hne_bad : (cyclicPairs U).filter isBad ≠ [] := by
        intro h0
        have : badCount U = 0 := by simp [badCount, h0]
        omega
      let p := ((cyclicPairs U).filter isBad).head hne_bad
      obtain ⟨hp_cyc, hp_bad⟩ := List.mem_filter.mp (List.head_mem hne_bad)
      obtain ⟨A, B, R, hU_eq, hBA_eq⟩ := exists_rot_ne_of_mem_cyclicPairs hp_cyc (hisBad_ne hp_bad)
      let Wrot : List W := p.1 :: p.2 :: R
      have hWrot_cl : K.IsClosedSeqWalk Wrot := by
        dsimp only [Wrot]; rw [← hBA_eq]; exact (hU_eq ▸ hUcl).append_comm
      have hWrot_bad : badCount Wrot = k := by
        dsimp only [Wrot, badCount]
        rw [← hBA_eq, ← count_cyclicPairs_append_comm isBad A B, ← hU_eq]
        exact hk
      suffices hrot_gen : K.ClosedWalkGenerated 𝒲 Wrot by
        have hBA_gen : K.ClosedWalkGenerated 𝒲 (B ++ A) := by rw [hBA_eq]; exact hrot_gen
        exact hU_eq.symm ▸ hBA_gen.append_comm
      have hp_step : K.Adj p.1 p.2 :=
        ((List.isChain_cons_cons.mp hWrot_cl.2.1).1).elim (fun e ↦ (hisBad_ne hp_bad e).elim) id
      have hdetour : ∃ M : List W,
          (p.1 :: M ++ [p.2]).IsChain K.WalkStep ∧ M.length ≤ 2 * D + 2 ∧
          (p.1 :: M ++ [p.2]).IsChain (fun a b ↦ isBad (a, b) = false) := by
        have hcross : decide (inR p.1) ≠ decide (inR p.2) :=
          bne_iff_ne.mp ((Bool.and_eq_true _ _).mp hp_bad).1
        by_cases h1 : inR p.1
        · have h2 : ¬ inR p.2 := fun h2' ↦ hcross (by simp [h1, h2'])
          obtain ⟨P₁, P₂, hP₁ch, hP₁L, hP₁len, hP₂ch, hP₂R, hP₂len⟩ := hring hp_step.symm h2 h1
          refine ⟨P₂.reverse ++ [w₀, u₀] ++ P₁.reverse, ?_, by simp; omega, ?_⟩
          · simpa [List.append_assoc] using isChain_glue_const (isChain_walkStep_reverse hP₂ch)
              (isChain_walkStep_reverse hP₁ch) (.inr hbr.symm)
          · have hA : ((p.1 :: P₂.reverse) ++ [w₀]).IsChain (fun a b ↦ isBad (a, b) = false) :=
              isChain_of_forall_same hisBad_same (.inl fun z hz ↦ by
                simp only [List.mem_append, List.mem_cons, List.mem_reverse,
                  List.not_mem_nil, or_false] at hz
                rcases hz with (rfl | hz) | rfl <;> [exact h1; exact hP₂R z hz; exact hw₀])
            have hB : (u₀ :: P₁.reverse ++ [p.2]).IsChain (fun a b ↦ isBad (a, b) = false) :=
              isChain_of_forall_same hisBad_same (.inr fun z hz ↦ by
                simp only [List.mem_append, List.mem_cons, List.mem_reverse,
                  List.not_mem_nil, or_false] at hz
                rcases hz with (rfl | hz) | rfl <;> [exact hu₀; exact hP₁L z hz; exact h2])
            simpa [List.append_assoc] using isChain_glue_const hA hB hisBad_bridge2
        · have h2 : inR p.2 := by by_contra h2'; exact hcross (by simp [h1, h2'])
          obtain ⟨P₁, P₂, hP₁ch, hP₁L, hP₁len, hP₂ch, hP₂R, hP₂len⟩ := hring hp_step h1 h2
          refine ⟨P₁ ++ [u₀, w₀] ++ P₂, ?_, by simp; omega, ?_⟩
          · simpa [List.append_assoc] using isChain_glue_const hP₁ch hP₂ch (.inr hbr)
          · have hA : ((p.1 :: P₁) ++ [u₀]).IsChain (fun a b ↦ isBad (a, b) = false) :=
              isChain_of_forall_same hisBad_same (.inr fun z hz ↦ by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with (rfl | hz) | rfl <;> [exact h1; exact hP₁L z hz; exact hu₀])
            have hB : (w₀ :: P₂ ++ [p.2]).IsChain (fun a b ↦ isBad (a, b) = false) :=
              isChain_of_forall_same hisBad_same (.inl fun z hz ↦ by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with (rfl | hz) | rfl <;> [exact hw₀; exact hP₂R z hz; exact h2])
            simpa [List.append_assoc] using isChain_glue_const hA hB hisBad_bridge1
      obtain ⟨M, hMch, hMlen, hMok⟩ := hdetour
      have hC_cl : K.IsClosedSeqWalk (p.1 :: M ++ [p.2]) :=
        ⟨List.cons_ne_nil _ _, hMch, by
          rw [show (p.1 :: M ++ [p.2]).head (List.cons_ne_nil _ _) = p.1 by simp,
            show (p.1 :: M ++ [p.2]).getLast (List.cons_ne_nil _ _) = p.2 by simp]
          exact .inr hp_step⟩
      have hC_gen : K.ClosedWalkGenerated 𝒲 (p.1 :: M ++ [p.2]) :=
        .base (.inl (by simp; omega)) hC_cl
      let Wnew : List W := (p.1 :: M ++ [p.2]) ++ R
      have hWnew_cl : K.IsClosedSeqWalk Wnew := by
        have hch_new : Wnew.IsChain K.WalkStep := by
          have h1 : Wnew = (p.1 :: M) ++ (p.2 :: R) := by simp [Wnew, List.append_assoc]
          rw [h1]
          refine List.isChain_append.mpr ⟨(List.isChain_append.mp hMch).1,
            (List.isChain_cons_cons.mp hWrot_cl.2.1).2, fun x hx y hy ↦ ?_⟩
          rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy; exact (List.isChain_append.mp hMch).2.2 x hx p.2 (by simp)
        have hlt_eq : Wnew.getLast (by simp [Wnew]) = Wrot.getLast (List.cons_ne_nil _ _) := by
          cases R with
          | nil => simp [Wnew, Wrot]
          | cons r rs =>
            simp only [Wnew, Wrot, List.append_assoc, List.singleton_append,
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast_cons (List.cons_ne_nil _ _)]
        exact ⟨by simp [Wnew], hch_new, by rw [hlt_eq]; exact hWrot_cl.2.2⟩
      have hWnew_bad : badCount Wnew < k := by
        have h1 : cyclicPairs Wrot = (p.1, p.2) :: stepPairs (p.2 :: R ++ [p.1]) := rfl
        have h2 : cyclicPairs Wnew =
            stepPairs (p.1 :: M ++ [p.2]) ++ stepPairs (p.2 :: R ++ [p.1]) := by
          have h3 : Wnew ++ [p.1] = (p.1 :: M) ++ p.2 :: (R ++ [p.1]) := by
            simp [Wnew, List.append_assoc]
          change stepPairs (Wnew ++ [p.1]) = _
          rw [h3]; exact stepPairs_append (p.1 :: M) p.2 (R ++ [p.1])
        have hnil : (stepPairs (p.1 :: M ++ [p.2])).filter isBad = [] :=
          List.filter_eq_nil_iff.mpr fun q hq ↦ by
            rw [(mem_stepPairs_iff_isChain _).mpr hMok q hq]; decide
        have hcnt_rot : badCount Wrot =
            1 + ((stepPairs (p.2 :: R ++ [p.1])).filter isBad).length := by
          have hp_pair : isBad (p.1, p.2) = true := hp_bad
          dsimp only [badCount]
          rw [h1, List.filter_cons, hp_pair]
          simp [Nat.add_comm]
        have hcnt_new : badCount Wnew =
            ((stepPairs (p.2 :: R ++ [p.1])).filter isBad).length := by
          dsimp only [badCount]
          rw [h2, List.filter_append, hnil]
          simp
        omega
      have hWnew_gen := ihk _ hWnew_bad Wnew rfl hWnew_cl
      simpa [Wrot] using shortcut_path_by_step (A := []) (B := R) (P := M)
        (by simpa [Wnew] using hWnew_gen) hC_gen

private lemma map_branch_closed_and_realize {H : SimpleGraph V} {T : SimpleGraph I} {R : I → Set V}
    (hPT : H.IsPartitionTree T R) (v₀ : V) (D : ℕ)
    (hdiam : ∀ {a c : I}, T.Adj a c →
      ∀ {u₁ u₂ : V}, u₁ ∈ Prod.fst '' cutEdges H T R a c →
        u₂ ∈ Prod.fst '' cutEdges H T R a c →
        ∃ L : List V, (u₁ :: L ++ [u₂]).IsChain H.WalkStep ∧
          (∀ z ∈ L, z ∈ branchSide T R a c) ∧ L.length ≤ D)
    {F₁ F₂ : Set I} (hTF₁ : (T.induce F₁).IsTree) (hTF₂ : (T.induce F₂).IsTree)
    (emb : SubtreeVertex T R F₁ → SubtreeVertex T R F₂) (X : List (SubtreeVertex T R F₁))
    (hXcl : (subtreeContract H T R F₁).IsClosedSeqWalk X)
    (hbr : ∀ x ∈ X, subtreeBranch T R F₂ (emb x) = subtreeBranch T R F₁ x) :
    (subtreeContract H T R F₂).IsClosedSeqWalk (X.map emb) ∧
    (subtreeWalkRealization hPT v₀ D hdiam hTF₁).realize X =
      (subtreeWalkRealization hPT v₀ D hdiam hTF₂).realize (X.map emb) := by
  have hstep : ∀ {a b : SubtreeVertex T R F₁}, a ∈ X → b ∈ X →
      (subtreeContract H T R F₁).WalkStep a b →
      (subtreeContract H T R F₂).WalkStep (emb a) (emb b) := by
    intro a b ha hb hs
    rcases hs with rfl | ⟨_, u, hu, v, hv, huv⟩
    · exact .inl rfl
    · by_cases heq : emb a = emb b
      · exact .inl heq
      · exact .inr ⟨heq, u, (hbr a ha).symm ▸ hu, v, (hbr b hb).symm ▸ hv, huv⟩
  have hch : ∀ {L' : List (SubtreeVertex T R F₁)}, (∀ z ∈ L', z ∈ X) →
      L'.IsChain (subtreeContract H T R F₁).WalkStep →
      (L'.map emb).IsChain (subtreeContract H T R F₂).WalkStep := by
    intro L' hsub hch'
    induction L' with
    | nil => simp
    | cons a rest ih =>
      cases rest with
      | nil => simp
      | cons b rest' =>
        simp only [List.map_cons, List.isChain_cons_cons] at hch' ⊢
        exact ⟨hstep (hsub a (by simp)) (hsub b (by simp)) hch'.1,
          ih (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz)) hch'.2⟩
  refine ⟨⟨by simp [hXcl.1], hch (fun _ h ↦ h) hXcl.2.1, ?_⟩, ?_⟩
  · rw [List.getLast_map, List.head_map]
    exact hstep (List.head_mem hXcl.1) (List.getLast_mem hXcl.1) hXcl.2.2
  · exact realize_map_eq _ _ emb X
      (fun a ha ↦ by change anchorOf H v₀ _ = anchorOf H v₀ _; rw [hbr a ha])
      (fun a ha b hb ↦ by
        change shortestMid H (anchorOf H v₀ _) (anchorOf H v₀ _) =
          shortestMid H (anchorOf H v₀ _) (anchorOf H v₀ _)
        rw [hbr a ha, hbr b hb])

private lemma closedWalkGenerated_realize_of_bound {W : Type*} {K : SimpleGraph W}
    {H : SimpleGraph V} (ρ : WalkRealization K H) {M₀ B N : ℕ}
    (hB : ρ.bound = B) (hN : M₀ * (B + 1) ≤ N)
    {W₀ : List W} (hgen : K.ClosedWalkGenerated {X | X.length ≤ M₀} W₀) :
    H.ClosedWalkGenerated {X : List V | X.length ≤ N} (ρ.realize W₀) := by
  refine closedWalkGenerated_trans (fun Z hZ hZcl ↦ ?_) (ρ.closedWalkGenerated hgen)
  obtain ⟨Y₀, ⟨hY₀len, hY₀cl⟩, rfl⟩ := hZ
  exact .base (((ρ.length_realize_le hY₀cl).trans (by rw [hB])).trans
    ((Nat.mul_le_mul_right _ hY₀len).trans hN)) hZcl

/-- Main branch-contraction lifting theorem: if `(T, R)` is an `Aut(H)`-canonical partition tree
of a locally finite, quasi-transitive graph `H` and every single-node branch contraction
`branchContract H T R t` has a bounded-length closed-walk generator, then `H` itself has a
bounded-length closed-walk generator. -/
theorem IsCanonicalPartitionTree.hasBoundedClosedWalkGenerator {H : SimpleGraph V}
    [H.LocallyFinite] {T : SimpleGraph I} {R : I → Set V}
    (hqt : H.IsQuasiTransitive) (hcan : H.IsCanonicalPartitionTree T R)
    (hbr : ∀ t : I, (branchContract H T R t).HasBoundedClosedWalkGenerator) :
    H.HasBoundedClosedWalkGenerator := by
  classical
  by_cases hV : IsEmpty V
  · refine ⟨0, fun L hL ↦ ?_⟩
    cases L with
    | nil => exact (hL.1 rfl).elim
    | cons v _ => exact (hV.false v).elim
  rw [not_isEmpty_iff] at hV
  obtain ⟨v₀⟩ := hV
  rcases hcan with ⟨hPT, instAct, hisoT, hequiv⟩
  let _ := instAct
  have _ := hisoT
  obtain ⟨D, hdiam⟩ := IsCanonicalPartitionTree.exists_cut_diam_bound hqt hPT hequiv
  have : Finite (MulAction.orbitRel.Quotient (H ≃g H) I) :=
    IsCanonicalPartitionTree.finite_tree_orbits hqt hPT hequiv
  have hfinQ : (Set.univ : Set (MulAction.orbitRel.Quotient (H ≃g H) I)).Finite := Set.finite_univ
  let boundOf (q : MulAction.orbitRel.Quotient (H ≃g H) I) : ℕ :=
    (hbr (Quotient.out q)).choose
  let M₀ : ℕ := hfinQ.toFinset.sup boundOf
  have hbr_unif : ∀ t : I, ∀ L : List (SubtreeVertex T R {t}),
      (branchContract H T R t).IsClosedSeqWalk L →
      (branchContract H T R t).ClosedWalkGenerated {X | X.length ≤ M₀} L := by
    intro t L hL
    let q : MulAction.orbitRel.Quotient (H ≃g H) I := ⟦t⟧
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q)
    have hgt : g • t = Quotient.out q := hg
    let e : branchContract H T R t ≃g branchContract H T R (Quotient.out q) :=
      hgt ▸ IsCanonicalPartitionTree.branchContractIso hequiv g t
    have hgen_M : (branchContract H T R (Quotient.out q)).ClosedWalkGenerated
        {X | X.length ≤ M₀} (L.map e) := by
      refine closedWalkGenerated_trans ?_
        ((hbr (Quotient.out q)).choose_spec (e.isClosedSeqWalk_map hL))
      intro _ hX hXcl
      exact .base (le_trans hX.2
        (Finset.le_sup (f := boundOf) (hfinQ.mem_toFinset.mpr (Set.mem_univ q)))) hXcl
    have hback := e.symm.closedWalkGenerated_map hgen_M
    have hmap_back : (L.map e).map e.symm = L := by rw [List.map_map]; simp
    rw [hmap_back] at hback
    refine closedWalkGenerated_trans (fun _ hX hXcl ↦ ?_) hback
    obtain ⟨Y, hY, rfl⟩ := hX
    exact .base (by simpa using hY) hXcl
  let N : ℕ := max M₀ (2 * D + 4) * (2 * D + 3)
  refine ⟨N, fun L hL ↦ ?_⟩
  let S : Set I := {t : I | ∃ v ∈ L, v ∈ R t}
  have hSfin : S.Finite := by
    let f : V → I := fun v ↦ (hPT.exists_unique_part v).choose
    refine (L.finite_toSet.image f).subset fun t ⟨v, hvL, hvt⟩ ↦
      ⟨v, hvL, (hPT.exists_unique_part v).unique (hPT.exists_unique_part v).choose_spec.1 hvt⟩
  have hSne : S.Nonempty := by
    obtain ⟨t, hvt, _⟩ := hPT.exists_unique_part (L.head hL.1)
    exact ⟨t, L.head hL.1, List.head_mem hL.1, hvt⟩
  obtain ⟨F, hSF, hFfin, hTF⟩ := hPT.isTree.exists_finite_subtree_superset hSfin hSne
  let ρF := subtreeWalkRealization hPT v₀ D hdiam hTF
  let liftV : {v // v ∈ L} → SubtreeVertex T R F := fun x ↦
    .inl ⟨x.val, (hPT.exists_unique_part x.val).choose,
      hSF ⟨x.val, x.property, (hPT.exists_unique_part x.val).choose_spec.1⟩,
      (hPT.exists_unique_part x.val).choose_spec.1⟩
  let LF : List (SubtreeVertex T R F) := L.attach.map liftV
  have hstep_lift : ∀ {a b : {v // v ∈ L}}, H.WalkStep a.val b.val →
      (subtreeContract H T R F).WalkStep (liftV a) (liftV b) := by
    intro a b hs
    rcases hs with heq | hadj
    · exact .inl (congrArg Sum.inl (Subtype.ext heq))
    · exact .inr ⟨fun h ↦ hadj.ne (by
        dsimp [liftV] at h
        exact congrArg (Subtype.val : {v // ∃ t ∈ F, v ∈ R t} → V) (Sum.inl.inj h)),
        a.val, rfl, b.val, rfl, hadj⟩
  have hattach_val : L.attach.map Subtype.val = L := by
    simp
  have hLF_cl : (subtreeContract H T R F).IsClosedSeqWalk LF := by
    have hne : LF ≠ [] := by simp [LF, hL.1]
    have hproj : ∀ {L' : List {v // v ∈ L}}, (L'.map Subtype.val).IsChain H.WalkStep →
        (L'.map liftV).IsChain (subtreeContract H T R F).WalkStep := by
      intro L' hch
      induction L' with
      | nil => simp
      | cons a rest ih =>
        cases rest with
        | nil => simp
        | cons b rest' =>
          simp only [List.map_cons, List.isChain_cons_cons] at hch ⊢
          exact ⟨hstep_lift hch.1, ih hch.2⟩
    refine ⟨hne, hproj (hattach_val.symm ▸ hL.2.1), ?_⟩
    rw [List.getLast_map, List.head_map]
    refine hstep_lift ?_
    have h1 : (L.attach.getLast (by simp [hL.1])).val = L.getLast hL.1 := by
      have hmap := List.getLast_map (f := Subtype.val) (l := L.attach)
        (by rw [hattach_val]; exact hL.1)
      rw [← hmap]; congr 1
    have h2 : (L.attach.head (by simp [hL.1])).val = L.head hL.1 := by
      have hmap := List.head_map (f := Subtype.val) (l := L.attach)
        (by rw [hattach_val]; exact hL.1)
      rw [← hmap]; congr 1
    rw [h1, h2]; exact hL.2.2
  have hreal_LF : ρF.realize LF = L := by
    have hmid_inl : ∀ {x y : SubtreeVertex T R F}, (∃ vx, x = .inl vx) → (∃ vy, y = .inl vy) →
        (subtreeContract H T R F).WalkStep x y → ρF.mid x y = [] := by
      rintro _ _ ⟨vx, rfl⟩ ⟨vy, rfl⟩ hs
      change shortestMid H (anchorOf H v₀ {vx.val}) (anchorOf H v₀ {vy.val}) = []
      rw [anchorOf_singleton, anchorOf_singleton]
      rcases hs with heq | ⟨_, u, hu, v, hv, huv⟩
      · rw [congrArg Subtype.val (Sum.inl.inj heq)]; exact shortestMid_self H _
      · have hux : u = vx.val := hu; have hvy : v = vy.val := hv
        exact shortestMid_of_adj (hux ▸ hvy ▸ huv)
    have hch_mid_aux : ∀ M : List (SubtreeVertex T R F), (∀ a ∈ M, ∃ va, a = .inl va) →
        M.IsChain (subtreeContract H T R F).WalkStep → M.IsChain (fun a b ↦ ρF.mid a b = []) := by
      intro M
      induction M with
      | nil => intro _ _; simp
      | cons a rest ih =>
        cases rest with
        | nil => intro _ _; simp
        | cons b rest' =>
          intro hall hch
          obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
          exact List.isChain_cons_cons.mpr ⟨hmid_inl (hall a (by simp)) (hall b (by simp)) hab,
            ih (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hLF_def : LF with
    | nil => exact (hLF_cl.1 hLF_def).elim
    | cons x₀ xs =>
      have hch_all : ((x₀ :: xs) ++ [x₀]).IsChain (subtreeContract H T R F).WalkStep := by
        refine List.isChain_append.mpr ⟨hLF_def ▸ hLF_cl.2.1, List.isChain_singleton x₀,
          fun a ha b hb ↦ ?_⟩
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_def,
          Option.some.injEq] at ha
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, ← hb]; simpa [hLF_def] using hLF_cl.2.2.symm
      have hall_inl : ∀ a ∈ (x₀ :: xs) ++ [x₀], ∃ va, a = .inl va := by
        intro a ha
        have haLF : a ∈ LF := by
          rcases List.mem_append.mp ha with h1 | h2
          · exact hLF_def.symm ▸ h1
          · rw [List.mem_singleton.mp h2]; rw [hLF_def]; exact List.mem_cons_self
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp haLF
        exact ⟨_, rfl⟩
      have hreal_chain := realizeChain_eq_id_of_mid_nil ρF (x₀ :: xs) x₀
        (hch_mid_aux _ hall_inl hch_all)
      change ρF.realizeChain (x₀ :: xs) x₀ = L
      rw [hreal_chain, ← hLF_def]
      have hmap_id : LF.map ρF.toFun = L.attach.map Subtype.val := by
        rw [List.map_map]
        refine List.map_congr_left fun u _ ↦ ?_
        change anchorOf H v₀ {u.val} = u.val
        exact anchorOf_singleton H v₀ u.val
      rw [hmap_id, hattach_val]
  have hind : ∀ n : ℕ, ∀ (F' : Set I), F'.Finite → ∀ (hTF' : (T.induce F').IsTree),
      F'.ncard = n →
      ∀ W : List (SubtreeVertex T R F'), (subtreeContract H T R F').IsClosedSeqWalk W →
        H.ClosedWalkGenerated {X : List V | X.length ≤ N}
          ((subtreeWalkRealization hPT v₀ D hdiam hTF').realize W) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro F' hF'fin hTF' hcard W hWcl
      let ρ' := subtreeWalkRealization hPT v₀ D hdiam hTF'
      by_cases h2 : 2 ≤ F'.ncard
      · obtain ⟨ℓ, p, hℓF', hpF'', hpℓ, _, hTF'', hcard'', hside⟩ :=
          hPT.isTree.exists_leaf_of_finite_two_le hF'fin hTF' h2
        let F'' := F' \ {ℓ}
        have hF''fin : F''.Finite := hF'fin.subset Set.sdiff_subset
        let inR : SubtreeVertex T R F' → Prop
          | .inl v => v.val ∈ R ℓ
          | .inr e => e.val.1 = ℓ
        have hsub_R : ∀ x : SubtreeVertex T R F', inR x →
            subtreeBranch T R F' x ⊆ branchSide T R ℓ p := by
          intro x hx
          cases x with
          | inl v =>
            intro z hz
            have hzv : z = v.val := hz
            exact mem_branchSide_iff.mpr ⟨ℓ, self_mem_treeSide T ℓ p, hzv ▸ hx⟩
          | inr e =>
            have he1 : e.val.1 = ℓ := hx
            have he2_ne : e.val.2 ≠ p := fun h ↦ e.property.2.1 (h ▸ hpF''.1)
            have hc_in : e.val.2 ∈ treeSide T ℓ p := by
              rw [mem_treeSide_iff]
              refine reachable_deleteEdges_iff_exists_walk.mpr
                ⟨(he1 ▸ e.property.2.2).toWalk, fun hm ↦ ?_⟩
              simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
                Sym2.eq_iff] at hm
              rcases hm with ⟨_, h⟩ | ⟨_, h⟩
              · exact he2_ne h.symm
              · exact hpℓ.ne h
            have hp_in : p ∈ treeSide T ℓ e.val.2 := by
              rw [mem_treeSide_iff]
              refine reachable_deleteEdges_iff_exists_walk.mpr ⟨hpℓ.symm.toWalk, fun hm ↦ ?_⟩
              simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
                Sym2.eq_iff] at hm
              rcases hm with ⟨_, h⟩ | ⟨h, _⟩
              · exact he2_ne h
              · exact hpℓ.ne h.symm
            have htsub := hPT.isTree.treeSide_subset_of_adj hpℓ.symm (he1 ▸ e.property.2.2)
              (self_mem_treeSide T ℓ p) hc_in hp_in
            intro z hz
            rw [subtreeBranch_inr, he1] at hz
            obtain ⟨s, hs, hzs⟩ := mem_branchSide_iff.mp hz
            exact mem_branchSide_iff.mpr ⟨s, htsub hs, hzs⟩
        have hsub_L : ∀ x : SubtreeVertex T R F', ¬ inR x →
            subtreeBranch T R F' x ⊆ branchSide T R p ℓ := by
          intro x hx
          cases x with
          | inl v =>
            intro z hz
            have hzv : z = v.val := hz
            obtain ⟨s, hsF', hvs⟩ := v.property
            exact mem_branchSide_iff.mpr
              ⟨s, hside ⟨hsF', fun h ↦ hx (show v.val ∈ R ℓ from Set.mem_singleton_iff.mp h ▸ hvs)⟩,
                hzv ▸ hvs⟩
          | inr e =>
            have ha_ne : e.val.1 ≠ ℓ := hx
            have ha_in : e.val.1 ∈ treeSide T p ℓ := hside ⟨e.property.1, ha_ne⟩
            have hc_ne : e.val.2 ≠ ℓ := fun h ↦ e.property.2.1 (h ▸ hℓF')
            have hc_in : e.val.2 ∈ treeSide T p ℓ := by
              rw [mem_treeSide_iff] at ha_in ⊢
              refine ha_in.trans (reachable_deleteEdges_iff_exists_walk.mpr
                ⟨e.property.2.2.toWalk, fun hm ↦ ?_⟩)
              simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
                Sym2.eq_iff] at hm
              rcases hm with ⟨_, h⟩ | ⟨_, h⟩
              · exact hc_ne h.symm
              · exact ha_ne h.symm
            have hℓ_in : ℓ ∈ treeSide T e.val.1 e.val.2 := by
              rw [mem_treeSide_iff]
              obtain ⟨w⟩ := hTF'.connected.preconnected ⟨e.val.1, e.property.1⟩ ⟨ℓ, hℓF'⟩
              let ι : T.induce F' →g T := { toFun := Subtype.val, map_rel' := id }
              refine reachable_deleteEdges_iff_exists_walk.mpr ⟨w.map ι, fun hm ↦ ?_⟩
              have hc_supp := Walk.snd_mem_support_of_mem_edges (w.map ι) hm
              rw [Walk.support_map] at hc_supp
              obtain ⟨z, -, hz⟩ := List.mem_map.mp hc_supp
              exact e.property.2.1 (hz ▸ z.property)
            have htsub := hPT.isTree.treeSide_subset_of_adj hpℓ e.property.2.2 ha_in hc_in hℓ_in
            intro z hz
            rw [subtreeBranch_inr] at hz
            obtain ⟨s, hs, hzs⟩ := mem_branchSide_iff.mp hz
            exact mem_branchSide_iff.mpr ⟨s, htsub hs, hzs⟩
        have hpart := hPT.subtreeBranch_partition hTF'
        let partOf (z : V) : SubtreeVertex T R F' :=
          (Set.mem_iUnion.mp (hpart.2.2.2 ▸ Set.mem_univ z)).choose
        have hmem_part : ∀ z : V, z ∈ subtreeBranch T R F' (partOf z) := fun z ↦
          (Set.mem_iUnion.mp (hpart.2.2.2 ▸ Set.mem_univ z)).choose_spec
        have hpart_eq : ∀ {z : V} {x : SubtreeVertex T R F'},
            z ∈ subtreeBranch T R F' x → partOf z = x := fun hz ↦ by
          by_contra hne; exact Set.disjoint_left.mp (hpart.2.2.1 hne) (hmem_part _) hz
        have hpart_L : ∀ {z : V}, z ∈ branchSide T R p ℓ → ¬ inR (partOf z) := by
          intro z hz hR
          exact Set.disjoint_left.mp (hPT.disjoint_branchSide hpℓ) hz (hsub_R _ hR (hmem_part z))
        have hpart_R : ∀ {z : V}, z ∈ branchSide T R ℓ p → inR (partOf z) := by
          intro z hz
          by_contra hL'
          exact Set.disjoint_left.mp (hPT.disjoint_branchSide hpℓ) (hsub_L _ hL' (hmem_part z)) hz
        have hpart_step : ∀ {a b : V}, H.WalkStep a b →
            (subtreeContract H T R F').WalkStep (partOf a) (partOf b) := by
          intro a b hab
          rcases hab with rfl | hadj
          · exact .inl rfl
          · by_cases heq : partOf a = partOf b
            · exact .inl heq
            · exact .inr ⟨heq, a, hmem_part a, b, hmem_part b, hadj⟩
        obtain ⟨⟨x₀, y₀⟩, hx₀y₀, hx₀, hy₀⟩ := hPT.nonempty_cut hpℓ
        have hgen_F' := closedWalkGenerated_of_bounded_cut_bridge
          (K := subtreeContract H T R F') inR (hpart_L hx₀) (hpart_R hy₀)
          ⟨fun h ↦ hpart_L hx₀ (h ▸ hpart_R hy₀), x₀, hmem_part x₀, y₀, hmem_part y₀, hx₀y₀⟩ D
          (fun {u w} huw huL hwR ↦ by
            obtain ⟨_, x, hx, y, hy, hxy⟩ := huw
            obtain ⟨L₁, hL₁ch, hL₁side, hL₁len⟩ := hdiam hpℓ
              ⟨(x, y), ⟨hxy, hsub_L u huL hx, hsub_R w hwR hy⟩, rfl⟩
              ⟨(x₀, y₀), ⟨hx₀y₀, hx₀, hy₀⟩, rfl⟩
            obtain ⟨L₂, hL₂ch, hL₂side, hL₂len⟩ := hdiam hpℓ.symm
              ⟨(y₀, x₀), ⟨hx₀y₀.symm, hy₀, hx₀⟩, rfl⟩
              ⟨(y, x), ⟨hxy.symm, hsub_R w hwR hy, hsub_L u huL hx⟩, rfl⟩
            refine ⟨L₁.map partOf, L₂.map partOf, ?_, ?_, by simpa using hL₁len,
              ?_, ?_, by simpa using hL₂len⟩
            · simpa [List.map_append, hpart_eq hx] using
                isChain_map (f := partOf) (fun {_ _} h ↦ hpart_step h) hL₁ch
            · intro z hz; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz; exact hpart_L (hL₁side a ha)
            · simpa [List.map_append, hpart_eq hy] using
                isChain_map (f := partOf) (fun {_ _} h ↦ hpart_step h) hL₂ch
            · intro z hz; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz; exact hpart_R (hL₂side a ha))
          W hWcl
        refine closedWalkGenerated_trans (fun Y hY hYcl ↦ ?_) (ρ'.closedWalkGenerated hgen_F')
        obtain ⟨X, ⟨hX, hXcl⟩, rfl⟩ := hY
        rcases hX with hXlen | hXL | hXR
        · exact .base (((ρ'.length_realize_le hXcl).trans (by rfl)).trans
            ((Nat.mul_le_mul_right _ hXlen).trans
              (Nat.mul_le_mul_right _ (le_max_right _ _)))) hYcl
        · let embL : SubtreeVertex T R F' → SubtreeVertex T R (F' \ {ℓ}) := fun x ↦
            match x with
            | .inl v =>
              if hx : v.val ∉ R ℓ then
                .inl ⟨v.val, by
                  obtain ⟨s, hsF', hvs⟩ := v.property
                  exact ⟨s, ⟨hsF', fun h ↦ hx (Set.mem_singleton_iff.mp h ▸ hvs)⟩, hvs⟩⟩
              else .inr ⟨(p, ℓ), hpF'', fun h ↦ h.2 (Set.mem_singleton ℓ), hpℓ⟩
            | .inr e =>
              if hx : e.val.1 ≠ ℓ then
                .inr ⟨e.val, ⟨e.property.1, fun h ↦ hx (Set.mem_singleton_iff.mp h)⟩,
                  fun h ↦ e.property.2.1 h.1, e.property.2.2⟩
              else .inr ⟨(p, ℓ), hpF'', fun h ↦ h.2 (Set.mem_singleton ℓ), hpℓ⟩
          have hbr_embL : ∀ x ∈ X, subtreeBranch T R (F' \ {ℓ}) (embL x) =
              subtreeBranch T R F' x := by
            intro x hx; have hnx := hXL x hx
            cases x with
            | inl v =>
              have hv : v.val ∉ R ℓ := hnx
              dsimp only [embL]; rw [dite_eq_left_of_eq_true (eq_true hv)]; rfl
            | inr e =>
              have he : e.val.1 ≠ ℓ := hnx
              dsimp only [embL]; rw [dite_eq_left_of_eq_true (eq_true he)]; rfl
          obtain ⟨hX''_cl, hreal_eq⟩ :=
            map_branch_closed_and_realize hPT v₀ D hdiam hTF' hTF'' embL X hXcl hbr_embL
          rw [hreal_eq]
          exact ihn F''.ncard (show F''.ncard < n by dsimp only [F'']; omega) (F' \ {ℓ})
            hF''fin hTF'' rfl (X.map embL) hX''_cl
        · have hTℓ : (T.induce ({ℓ} : Set I)).IsTree :=
            ⟨(connected_iff _).mpr ⟨fun a b ↦ by
              have : a = b :=
                  Subtype.ext (a.property.trans b.property.symm); rw [this], ⟨⟨ℓ, rfl⟩⟩⟩,
              hPT.isTree.isAcyclic.induce _⟩
          let embR : SubtreeVertex T R F' → SubtreeVertex T R {ℓ} := fun x ↦
            match x with
            | .inl v =>
              if hx : v.val ∈ R ℓ then .inl ⟨v.val, ℓ, Set.mem_singleton ℓ, hx⟩
              else .inr ⟨(ℓ, p), Set.mem_singleton ℓ,
                fun h ↦ hpℓ.ne (Set.mem_singleton_iff.mp h), hpℓ.symm⟩
            | .inr e =>
              if hx : e.val.1 = ℓ then
                .inr ⟨e.val, Set.mem_singleton_iff.mpr hx,
                  fun h ↦ e.property.2.1 (Set.mem_singleton_iff.mp h ▸ hℓF'), e.property.2.2⟩
              else .inr ⟨(ℓ, p), Set.mem_singleton ℓ,
                fun h ↦ hpℓ.ne (Set.mem_singleton_iff.mp h), hpℓ.symm⟩
          have hbr_embR : ∀ x ∈ X, subtreeBranch T R {ℓ} (embR x) = subtreeBranch T R F' x := by
            intro x hx; have hrx := hXR x hx
            cases x with
            | inl v =>
              have hv : v.val ∈ R ℓ := hrx
              simp only [embR, hv, ↓reduceDIte]; rfl
            | inr e =>
              have he : e.val.1 = ℓ := hrx
              simp only [embR, he, ↓reduceDIte]; rfl
          obtain ⟨hXℓ_cl, hreal_eq⟩ :=
            map_branch_closed_and_realize hPT v₀ D hdiam hTF' hTℓ embR X hXcl hbr_embR
          rw [hreal_eq]
          exact closedWalkGenerated_realize_of_bound
            (subtreeWalkRealization hPT v₀ D hdiam hTℓ) rfl
            (Nat.mul_le_mul_right _ (le_max_left _ _)) (hbr_unif ℓ (X.map embR) hXℓ_cl)
      · obtain ⟨⟨t₀, ht₀F'⟩⟩ := hTF'.connected.nonempty
        have hF'_eq : F' = {t₀} := by
          ext t; simp only [Set.mem_singleton_iff]
          refine ⟨fun ht ↦ ?_, fun h ↦ h ▸ ht₀F'⟩
          by_contra hne
          have hpair : ({t₀, t} : Set I) ⊆ F' := by rintro z (rfl | rfl) <;> assumption
          have := Set.ncard_le_ncard hpair hF'fin
          rw [Set.ncard_pair (Ne.symm hne)] at this
          exact h2 this
        subst hF'_eq
        exact closedWalkGenerated_realize_of_bound ρ' rfl
          (Nat.mul_le_mul_right _ (le_max_left _ _)) (hbr_unif t₀ W hWcl)
  rw [← hreal_LF]
  refine closedWalkGenerated_trans ?_ (hind F.ncard F hFfin hTF rfl LF hLF_cl)
  intro _ hlen hcl
  exact .base ⟨hcl, hlen⟩ hcl

end BranchLiftingProof

end SimpleGraph
