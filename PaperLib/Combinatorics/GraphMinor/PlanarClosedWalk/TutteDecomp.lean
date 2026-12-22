module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.TutteSep

/-!
# Canonical Tutte Tree Decomposition and Reduction to 3-Connected Graphs

This module constructs the canonical Tutte tree decomposition of an arbitrary locally finite,
2-vertex-connected simple graph `G` from the totally nested set `tutteSepSet G` of proper
2-separations, and proves the reduction under standard Lean axioms of
`HasBoundedClosedWalkGenerator` from general
locally finite, quasi-transitive, Wagner-planar graphs (optionally with at most one end) to
3-vertex-connected ones:

1. **Totally nested proper 2-separations (`tutteSepSet`)** and local finiteness:
   - `finite_tutteSepSet_between`: only finitely many separations in `tutteSepSet G` strictly
     separate any two vertices `x, y`.
   - `finite_tutteSepSet_mem_inter`: only finitely many separations in `tutteSepSet G` contain a
     given vertex `v` in their separator.
2. **Consistent orientations (`TutteNode`, `tutteTree`, `tutteBag`)**:
   - Clique extension (`exists_tutteNode_subset_bag_of_clique`), connectedness, unique-flip
     rigidity, acyclicity (`tutteTree_isTree`), exact `treeSide` and `edgeSep` identities, and
     `Aut(G)`-canonicity (`isCanonicalTreeDecomposition_tutteTree`).
   - Tight edge-separations and adhesion `≤ 2`.
3. **3-connectivity of infinite adhesion torsos**:
   - Every adhesion torso `adhesionTorso G (tutteTree G) (tutteBag G) O` of an infinite bag is
     2-vertex-connected, lifts proper 2-separations to `G`, restricts crossing separations back to
     the torso, and hence by `finite_of_forall_properTwoSep_crossed` is 3-vertex-connected.
4. **Reduction to 3-vertex-connected graphs**:
   - `hasBoundedClosedWalkGenerator_of_forall_threeConnected` and
     `hasBoundedClosedWalkGenerator_of_forall_threeConnected_oneEnd`.
-/

@[expose] public section

namespace SimpleGraph

universe u

section TotallyNestedSeparations

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The canonical set of oriented proper 2-separations of `G` that are nested with every proper
2-separation of `G`. -/
def tutteSepSet (G : SimpleGraph V) : Set (Set V × Set V) :=
  {s : Set V × Set V | G.IsProperTwoSep s.1 s.2 ∧
    ∀ A B : Set V, G.IsProperTwoSep A B → SepNested s (A, B)}

/-- Unfolding lemma for `SimpleGraph.tutteSepSet`. -/
@[simp] lemma mem_tutteSepSet_iff {s : Set V × Set V} :
    s ∈ tutteSepSet G ↔
      G.IsProperTwoSep s.1 s.2 ∧ ∀ A B : Set V, G.IsProperTwoSep A B → SepNested s (A, B) :=
  Iff.rfl

/-- `tutteSepSet G` is closed under orientation reversal. -/
theorem tutteSepSet_swap {s : Set V × Set V} (hs : s ∈ tutteSepSet G) :
    s.swap ∈ tutteSepSet G :=
  ⟨hs.1.symm, fun A B hAB ↦ (hs.2 A B hAB).swap_left⟩

/-- No proper 2-separation is `SepLE` its own reversal. -/
theorem IsProperTwoSep.not_sepLE_swap {s : Set V × Set V} (hs : G.IsProperTwoSep s.1 s.2) :
    ¬ SepLE s s.swap := fun h ↦ by
  obtain ⟨x, hx1, hx2⟩ := hs.2.2.1
  exact hx2 (h.1 hx1)

/-- No separation in `tutteSepSet G` equals its own reversal. -/
theorem tutteSepSet_ne_swap {s : Set V × Set V} (hs : s ∈ tutteSepSet G) : s ≠ s.swap :=
  fun h ↦ hs.1.not_sepLE_swap (h ▸ SepLE.refl s)

/-- Pushforward of an oriented separation along a map `f : V → W`. -/
def tutteSepMap (f : V → W) (s : Set V × Set V) : Set W × Set W :=
  (f '' s.1, f '' s.2)

/-- Unfolding lemma for `SimpleGraph.tutteSepMap`. -/
@[simp] lemma tutteSepMap_apply (f : V → W) (s : Set V × Set V) :
    tutteSepMap f s = (f '' s.1, f '' s.2) := rfl

lemma tutteSepMap_swap (f : V → W) (s : Set V × Set V) :
    tutteSepMap f s.swap = (tutteSepMap f s).swap := rfl

lemma sepLE_tutteSepMap {f : V → W} {s₁ s₂ : Set V × Set V} (h : SepLE s₁ s₂) :
    SepLE (tutteSepMap f s₁) (tutteSepMap f s₂) :=
  ⟨Set.image_mono h.1, Set.image_mono h.2⟩

lemma sepNested_tutteSepMap {f : V → W} {s₁ s₂ : Set V × Set V} (h : SepNested s₁ s₂) :
    SepNested (tutteSepMap f s₁) (tutteSepMap f s₂) := by
  rcases h with h | h | h | h
  · exact Or.inl (sepLE_tutteSepMap h)
  · exact Or.inr (Or.inl (sepLE_tutteSepMap h))
  · exact Or.inr (Or.inr (Or.inl (sepLE_tutteSepMap h)))
  · exact Or.inr (Or.inr (Or.inr (sepLE_tutteSepMap h)))

private lemma image_iso_symm_eq (e : G ≃g H) (A : Set W) : e '' (e.symm '' A) = A := by
  ext x; simp only [Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
    fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩

private lemma tutteSepMap_apply_symm (e : G ≃g H) (s : Set W × Set W) :
    tutteSepMap e (tutteSepMap e.symm s) = s :=
  Prod.ext (image_iso_symm_eq e s.1) (image_iso_symm_eq e s.2)

private lemma tutteSepMap_symm_apply (e : G ≃g H) (s : Set V × Set V) :
    tutteSepMap e.symm (tutteSepMap e s) = s :=
  tutteSepMap_apply_symm e.symm s

/-- Graph isomorphisms preserve `tutteSepSet`. -/
theorem Iso.tutteSepMap_mem (e : G ≃g H) {s : Set V × Set V} (hs : s ∈ tutteSepSet G) :
    tutteSepMap e s ∈ tutteSepSet H := by
  refine ⟨e.isProperTwoSep_image hs.1, fun A B hAB ↦ ?_⟩
  have hpre : G.IsProperTwoSep (e.symm '' A) (e.symm '' B) := e.symm.isProperTwoSep_image hAB
  have hnest := sepNested_tutteSepMap (f := e) (hs.2 _ _ hpre)
  simpa [tutteSepMap, image_iso_symm_eq e A, image_iso_symm_eq e B] using hnest

/-- In a 2-vertex-connected graph, only finitely many separations in `tutteSepSet G` strictly
separate any two given vertices `x` and `y`. -/
theorem finite_tutteSepSet_between (h2 : G.IsVertexConnected 2) (x y : V) :
    {s ∈ tutteSepSet G | x ∈ s.1 \ s.2 ∧ y ∈ s.2 \ s.1}.Finite := by
  classical
  by_cases hxy : x = y
  · subst hxy
    have hemp : {s ∈ tutteSepSet G | x ∈ s.1 \ s.2 ∧ x ∈ s.2 \ s.1} = ∅ := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
      tauto
    rw [hemp]; exact Set.finite_empty
  · obtain ⟨p₀⟩ := ((isVertexConnected_def.mp h2).2 x y).reachable (by decide)
    let M : Set V := {z : V | z ∈ p₀.support ∧ z ≠ x ∧ z ≠ y}
    have hMfin : M.Finite := (List.finite_toSet p₀.support).subset fun _ h ↦ h.1
    have hq_ex : ∀ z : M, ∃ q : G.Walk x y, z.val ∉ q.support := by
      intro z
      have hlt : ({z.val} : Set V).encard < 2 := by rw [Set.encard_singleton]; decide
      obtain ⟨q, hq⟩ := isVertexReachable_iff_exists_walk.mp ((isVertexConnected_def.mp h2).2 x y)
        hlt (fun h ↦ z.property.2.1 (Set.mem_singleton_iff.mp h).symm)
        (fun h ↦ z.property.2.2 (Set.mem_singleton_iff.mp h).symm)
      exact ⟨q, fun hm ↦ hq z.val hm (Set.mem_singleton z.val)⟩
    choose qOf hqOf using hq_ex
    let F : Set V := {v : V | v ∈ p₀.support} ∪ ⋃ z : M, {v : V | v ∈ (qOf z).support}
    have : Finite M := hMfin.to_subtype
    have hFfin : F.Finite :=
      (List.finite_toSet p₀.support).union (Set.finite_iUnion fun _ ↦ List.finite_toSet _)
    let cand (S : Set V) : Set (Set V × Set V) :=
      if hx : x ∉ S then
        if hy : y ∉ S then
          {((G.componentComplMk hx).supp ∪ S, (G.componentComplMk hx).suppᶜ),
           ((G.componentComplMk hy).suppᶜ, (G.componentComplMk hy).supp ∪ S)}
        else ∅
      else ∅
    have hcandFin : ∀ S : Set V, (cand S).Finite := by
      intro S; dsimp only [cand]; split_ifs <;> exact Set.toFinite _
    let U : Set (Set V × Set V) := ⋃ S ∈ F.powerset, cand S
    have hUfin : U.Finite := hFfin.powerset.biUnion fun S _ ↦ hcandFin S
    refine hUfin.subset fun s ⟨hs, hx, hy⟩ ↦ ?_
    let S := s.1 ∩ s.2
    have hSF : S ⊆ F := by
      obtain ⟨w, hwp, hwS⟩ := hs.1.1.exists_mem_inter_of_walk hx.1 hy.1 p₀
      have hwx : w ≠ x := fun h ↦ hx.2 (h ▸ hwS).2
      have hwy : w ≠ y := fun h ↦ hy.2 (h ▸ hwS).1
      have hwM : w ∈ M := ⟨hwp, hwx, hwy⟩
      obtain ⟨w', hw'q, hw'S⟩ := hs.1.1.exists_mem_inter_of_walk hx.1 hy.1 (qOf ⟨w, hwM⟩)
      have hww' : w ≠ w' := fun h ↦ hqOf ⟨w, hwM⟩ (h ▸ hw'q)
      have hSeq : S = {w, w'} :=
        ((Set.toFinite ({w, w'} : Set V)).eq_of_subset_of_encard_le
          (Set.pair_subset hwS hw'S) (by rw [hs.1.2.1, Set.encard_pair hww'])).symm
      rw [hSeq]
      exact Set.pair_subset (Or.inl hwp) (Or.inr (Set.mem_iUnion.mpr ⟨⟨w, hwM⟩, hw'q⟩))
    have hxS : x ∉ S := fun hm ↦ hx.2 hm.2
    have hyS : y ∉ S := fun hm ↦ hy.2 hm.1
    let Kx := G.componentComplMk hxS
    let Ky := G.componentComplMk hyS
    have hKx_sub : Kx.supp ⊆ s.1 \ s.2 := hs.1.1.componentCompl_subset_diff_left hx
    have hKy_sub : Ky.supp ⊆ s.2 \ s.1 := by
      have hsub := hs.1.1.symm.componentCompl_subset_diff_left hy
      intro v hv
      have hm := ComponentCompl.mem_supp_iff.mp hv
      let φ : G.induce Sᶜ →g G.induce (s.2 ∩ s.1)ᶜ :=
        { toFun := fun z ↦ ⟨z.val, Set.inter_comm s.1 s.2 ▸ z.property⟩, map_rel' := id }
      obtain ⟨p⟩ := ConnectedComponent.exact hm.2
      exact hsub (ComponentCompl.mem_supp_iff.mpr
        ⟨Set.inter_comm s.1 s.2 ▸ hm.1, ConnectedComponent.sound ⟨p.map φ⟩⟩)
    have hcases : s.1 \ s.2 = Kx.supp ∨ s.2 \ s.1 = Ky.supp := by
      by_contra hboth
      push Not at hboth
      have hne1 : ∃ a ∈ s.1 \ s.2, a ∉ Kx.supp := by
        by_contra hall; push Not at hall
        exact hboth.1 (Set.Subset.antisymm hall hKx_sub)
      have hne2 : ∃ b ∈ s.2 \ s.1, b ∉ Ky.supp := by
        by_contra hall; push Not at hall
        exact hboth.2 (Set.Subset.antisymm hall hKy_sub)
      obtain ⟨a, ha1, haKx⟩ := hne1
      obtain ⟨b, hb2, hbKy⟩ := hne2
      let C : Set V := Kx.supp ∪ Ky.supp ∪ S
      let D : Set V := (Kx.supp ∪ Ky.supp)ᶜ
      have hdisjS : Disjoint (Kx.supp ∪ Ky.supp) S := Set.disjoint_left.mpr fun z hz hzS ↦
        hz.elim (fun h ↦ (ComponentCompl.mem_supp_iff.mp h).1 hzS)
          (fun h ↦ (ComponentCompl.mem_supp_iff.mp h).1 hzS)
      have hCDinter : C ∩ D = S := by
        ext z; simp only [C, D, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
        refine ⟨fun ⟨hz, hnot⟩ ↦ hz.resolve_left hnot,
          fun hzS ↦ ⟨Or.inr hzS, fun h ↦ hdisjS.le_bot ⟨h, hzS⟩⟩⟩
      have hCDdiffL : C \ D = Kx.supp ∪ Ky.supp := by
        ext z; simp only [C, D, Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, not_not]; tauto
      have hCDdiffR : D \ C = (Kx.supp ∪ Ky.supp ∪ S)ᶜ := by
        ext z; simp only [C, D, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union, not_or]; tauto
      have haDC : a ∈ D \ C := by
        rw [hCDdiffR]; rintro ((h | h) | h)
        · exact haKx h
        · exact ha1.2 (hKy_sub h).1
        · exact ha1.2 h.2
      have hbDC : b ∈ D \ C := by
        rw [hCDdiffR]; rintro ((h | h) | h)
        · exact hb2.2 (hKx_sub h).1
        · exact hbKy h
        · exact hb2.2 h.1
      have hCDprop : G.IsProperTwoSep C D := by
        refine ⟨⟨?_, ?_⟩, hCDinter ▸ hs.1.2.1,
          ⟨x, hCDdiffL.symm ▸ Or.inl (G.componentComplMk_mem hxS)⟩, ⟨a, haDC⟩⟩
        · ext z; simp only [C, D, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
        · intro u hu v hv hadj
          rw [hCDdiffL] at hu; rw [hCDdiffR] at hv
          have hu_notS : u ∉ S := fun h ↦ hdisjS.le_bot ⟨hu, h⟩
          have hv_notS : v ∉ S := fun h ↦ hv (Or.inr h)
          have hadj' : (G.induce Sᶜ).Adj ⟨u, hu_notS⟩ ⟨v, hv_notS⟩ := hadj
          rcases hu with huK | huK
          · exact hv (Or.inl (Or.inl (ComponentCompl.mem_supp_iff.mpr
              ⟨hv_notS, (ConnectedComponent.sound hadj'.symm.reachable).trans
                (ComponentCompl.mem_supp_iff.mp huK).2⟩)))
          · exact hv (Or.inl (Or.inr (ComponentCompl.mem_supp_iff.mpr
              ⟨hv_notS, (ConnectedComponent.sound hadj'.symm.reachable).trans
                (ComponentCompl.mem_supp_iff.mp huK).2⟩)))
      have hxCD : x ∈ C \ D := hCDdiffL.symm ▸ Or.inl (G.componentComplMk_mem hxS)
      have hyCD : y ∈ C \ D := hCDdiffL.symm ▸ Or.inr (G.componentComplMk_mem hyS)
      rcases hs.2 C D hCDprop with hle | hle | hle | hle
      · exact haDC.2 (hle.1 ha1.1)
      · exact hxCD.2 (hle.1 hx.1)
      · exact hbDC.2 (hle.1 hb2.1)
      · exact hyCD.2 (hle.1 hy.1)
    have hreconstruct : ∀ {A B K : Set V}, A ∪ B = Set.univ → A ∩ B = S → A \ B = K →
        (A, B) = (K ∪ S, Kᶜ) := by
      intro A B K hu hi hd
      refine Prod.ext ?_ ?_
      · rw [← hd, ← hi]; exact (Set.sdiff_union_inter A B).symm
      · ext z; rw [← hd]; simp only [Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not]
        exact ⟨fun hzB _ ↦ hzB, fun h ↦ by
          by_contra hzB
          have hzA : z ∈ A :=
            (Set.mem_union _ _ _ |>.mp (hu.symm ▸ Set.mem_univ z)).resolve_right hzB
          exact hzB (h hzA)⟩
    refine Set.mem_biUnion hSF ?_
    dsimp only [cand]
    simp only [hxS, hyS, not_false_eq_true, ↓reduceDIte, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hcases with h1 | h2'
    · exact Or.inl (hreconstruct hs.1.1.1 rfl h1)
    · have hswap := hreconstruct (Set.union_comm s.1 s.2 ▸ hs.1.1.1) (Set.inter_comm s.2 s.1) h2'
      exact Or.inr (Prod.ext (congrArg Prod.snd hswap) (congrArg Prod.fst hswap))

/-- In a locally finite, 2-vertex-connected graph, only finitely many separations in
`tutteSepSet G` contain a given vertex `v` in their separator. -/
theorem finite_tutteSepSet_mem_inter [G.LocallyFinite] (h2 : G.IsVertexConnected 2) (v : V) :
    {s ∈ tutteSepSet G | v ∈ s.1 ∩ s.2}.Finite := by
  classical
  have hNfin : (G.neighborSet v).Finite := by
    rw [← G.coe_neighborFinset v]; exact (G.neighborFinset v).finite_toSet
  let U : Set (Set V × Set V) :=
    ⋃ a ∈ G.neighborSet v, ⋃ b ∈ G.neighborSet v,
      {s ∈ tutteSepSet G | a ∈ s.1 \ s.2 ∧ b ∈ s.2 \ s.1}
  have hUfin : U.Finite :=
    hNfin.biUnion fun a _ ↦ hNfin.biUnion fun b _ ↦ finite_tutteSepSet_between h2 a b
  refine hUfin.subset fun s ⟨hs, hvS⟩ ↦ ?_
  obtain ⟨-, C₁, C₂, hC₁, hC₂, hn₁, hn₂⟩ := h2.isTightSeparation_of_isProperTwoSep hs.1
  obtain ⟨a, haC, hva⟩ := hn₁ v hvS
  obtain ⟨b, hbC, hvb⟩ := hn₂ v hvS
  exact Set.mem_biUnion hva (Set.mem_biUnion hvb ⟨hs, hC₁ haC, hC₂ hbC⟩)

end TotallyNestedSeparations

section TutteTreeConstruction

variable {V : Type u} {G : SimpleGraph V}

/-- Every finite nonempty set of oriented separations contains a `SepLE`-maximal element. -/
private theorem exists_maximal_sepLE {D : Set (Set V × Set V)}
    (hfin : D.Finite) (hne : D.Nonempty) :
    ∃ m ∈ D, ∀ x ∈ D, SepLE m x → x = m := by
  classical
  induction hcard : D.ncard generalizing D with
  | zero => exact (hne.ne_empty ((Set.ncard_eq_zero hfin).mp hcard)).elim
  | succ n ih =>
    obtain ⟨a, ha⟩ := hne
    by_cases hrem : (D \ {a}).Nonempty
    · have hfin' : (D \ {a}).Finite := hfin.subset Set.sdiff_subset
      have hcard' : (D \ {a}).ncard = n := by
        have h1 := Set.ncard_sdiff_singleton_add_one ha hfin; omega
      obtain ⟨m, hm, hmax⟩ := ih hfin' hrem hcard'
      by_cases hma : SepLE m a
      · refine ⟨a, ha, fun x hx hax ↦ ?_⟩
        by_cases hxa : x = a
        · exact hxa
        · have hxm : x = m := hmax x ⟨hx, hxa⟩ (hma.trans hax)
          exact hxm.trans (hma.antisymm (hxm ▸ hax))
      · refine ⟨m, hm.1, fun x hx hmx ↦ ?_⟩
        by_cases hxa : x = a
        · exact (hma (hxa ▸ hmx)).elim
        · exact hmax x ⟨hx, hxa⟩ hmx
    · have hDeq : D = {a} := by
        ext x; simp only [Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ ha⟩
        by_contra hxa; exact hrem ⟨x, hx, hxa⟩
      exact ⟨a, ha, fun x hx _ ↦ Set.mem_singleton_iff.mp (hDeq ▸ hx)⟩

/-- Every finite nonempty set of oriented separations contains a `SepLE`-minimal element. -/
private theorem exists_minimal_sepLE {D : Set (Set V × Set V)}
    (hfin : D.Finite) (hne : D.Nonempty) :
    ∃ m ∈ D, ∀ x ∈ D, SepLE x m → x = m := by
  obtain ⟨m', hm', hmax⟩ := exists_maximal_sepLE (hfin.image Prod.swap) (hne.image Prod.swap)
  obtain ⟨m, hm, rfl⟩ := hm'
  refine ⟨m, hm, fun x hx hxm ↦ ?_⟩
  have heq : x.swap = m.swap := hmax x.swap ⟨x, hx, rfl⟩ hxm.swap
  simpa using congrArg Prod.swap heq

/-- A *Tutte node* (consistent locally finite orientation of `tutteSepSet G`). -/
def IsTutteNode (G : SimpleGraph V) (O : Set (Set V × Set V)) : Prop :=
  O ⊆ tutteSepSet G ∧
  (∀ s ∈ tutteSepSet G, s ∈ O ↔ s.swap ∉ O) ∧
  (∀ s ∈ tutteSepSet G, ∀ t ∈ O, SepLE s t → s ∈ O) ∧
  (∀ v : V, {s ∈ O | v ∈ s.1 \ s.2}.Finite)

/-- Unfolding lemma for `SimpleGraph.IsTutteNode`. -/
@[simp] lemma isTutteNode_iff {O : Set (Set V × Set V)} :
    IsTutteNode G O ↔
      O ⊆ tutteSepSet G ∧
      (∀ s ∈ tutteSepSet G, s ∈ O ↔ s.swap ∉ O) ∧
      (∀ s ∈ tutteSepSet G, ∀ t ∈ O, SepLE s t → s ∈ O) ∧
      (∀ v : V, {s ∈ O | v ∈ s.1 \ s.2}.Finite) := Iff.rfl

/-- The vertex type of the canonical Tutte tree of `G`. -/
abbrev TutteNode (G : SimpleGraph V) := {O : Set (Set V × Set V) // IsTutteNode G O}

/-- Inclusion between two Tutte nodes forces equality. -/
theorem TutteNode.eq_of_subset {O₁ O₂ : TutteNode G} (h : O₁.val ⊆ O₂.val) : O₁ = O₂ := by
  refine Subtype.ext (Set.Subset.antisymm h fun s hs ↦ ?_)
  have hsT : s ∈ tutteSepSet G := O₂.property.1 hs
  by_contra hnot
  have hswap1 : s.swap ∈ O₁.val :=
      (O₁.property.2.1 s.swap (tutteSepSet_swap hsT)).mpr (by simpa using hnot)
  exact (O₂.property.2.1 s hsT).mp hs (h hswap1)

/-- The canonical Tutte tree on `TutteNode G`: two nodes are adjacent iff they differ by reversing
a single oriented separation. -/
def tutteTree (G : SimpleGraph V) : SimpleGraph (TutteNode G) where
  Adj O₁ O₂ := ∃ s ∈ O₁.val, s.swap ∈ O₂.val ∧ O₁.val \ {s} = O₂.val \ {s.swap}
  symm := ⟨fun _ _ ⟨s, hs1, hs2, heq⟩ ↦ ⟨s.swap, hs2, by simpa using hs1, by simpa using heq.symm⟩⟩
  loopless := ⟨fun O ⟨s, hs1, hs2, _⟩ ↦ (O.property.2.1 s (O.property.1 hs1)).mp hs1 hs2⟩

/-- Unfolding lemma for adjacency in `SimpleGraph.tutteTree`. -/
@[simp] lemma tutteTree_adj {O₁ O₂ : TutteNode G} :
    (tutteTree G).Adj O₁ O₂ ↔
      ∃ s ∈ O₁.val, s.swap ∈ O₂.val ∧ O₁.val \ {s} = O₂.val \ {s.swap} := Iff.rfl

/-- The bag at a Tutte node `O`: vertices on the `s.2`-side of every separation `s ∈ O`. -/
def tutteBag (G : SimpleGraph V) (O : TutteNode G) : Set V :=
  {v : V | ∀ s ∈ O.val, v ∈ s.2}

/-- Unfolding lemma for membership in `SimpleGraph.tutteBag`. -/
@[simp] lemma mem_tutteBag_iff {O : TutteNode G} {v : V} :
    v ∈ tutteBag G O ↔ ∀ s ∈ O.val, v ∈ s.2 := Iff.rfl

/-- Helper for flipping a separation `m ∈ O.1` to obtain an adjacent Tutte node. -/
private lemma isTutteNode_flip {O : TutteNode G} {m : Set V × Set V} (hmO : m ∈ O.val)
    (hdown_swap : ∀ s ∈ tutteSepSet G, SepLE s m.swap → s ∈ insert m.swap (O.val \ {m}))
    (hdown_rest : ∀ s ∈ tutteSepSet G, ∀ t ∈ O.val \ {m}, SepLE s t → s ≠ m) :
    IsTutteNode G (insert m.swap (O.val \ {m})) ∧
      O.val \ {m} = (insert m.swap (O.val \ {m})) \ {m.swap} := by
  have hmT : m ∈ tutteSepSet G := O.property.1 hmO
  have hm_ne : m ≠ m.swap := tutteSepSet_ne_swap hmT
  refine ⟨⟨Set.insert_subset (tutteSepSet_swap hmT)
      (Set.sdiff_subset.trans O.property.1), ?_, ?_, ?_⟩, ?_⟩
  · intro s hsT
    by_cases hsm : s = m
    · subst hsm
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        hm_ne, not_true_eq_false, and_false, or_self, true_or]
    · by_cases hsms : s = m.swap
      · subst hsms
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
          Prod.swap_swap, true_or, hm_ne, not_true_eq_false, and_false, or_self,
          not_false_eq_true]
      · have hss_ne : s.swap ≠ m := fun h ↦ hsms (by simpa using congrArg Prod.swap h)
        have hss_ne' : s.swap ≠ m.swap := fun h ↦ hsm (by simpa using congrArg Prod.swap h)
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
          hsms, hsm, hss_ne, hss_ne', not_false_eq_true, and_true, false_or]
        exact O.property.2.1 s hsT
  · intro s hsT t htO' hle
    rcases htO' with rfl | htO
    · exact hdown_swap s hsT hle
    · exact Or.inr ⟨O.property.2.2.1 s hsT t htO.1 hle, hdown_rest s hsT t htO hle⟩
  · intro v
    exact ((O.property.2.2.2 v).insert m.swap).subset fun s ⟨hsO', hv⟩ ↦ by
      rcases hsO' with rfl | ⟨hsO, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hsO, hv⟩
  · ext s
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hsO, hsm⟩ ↦ ⟨Or.inr ⟨hsO, hsm⟩, fun h ↦ (O.property.2.1 m hmT).mp hmO (h ▸ hsO)⟩,
      fun ⟨hs, hne⟩ ↦ hs.resolve_left hne⟩

/-- Any separation in the intersection `O₁ ∩ O₂` across a flipped edge `s ∈ O₁, s.swap ∈ O₂`
lies below `s` or below `s.swap`. -/
private theorem sepLE_or_sepLE_swap_of_mem_inter {O₁ O₂ : TutteNode G}
    {s t : Set V × Set V} (hs1 : s ∈ O₁.val) (hs2 : s.swap ∈ O₂.val)
    (ht1 : t ∈ O₁.val) (ht2 : t ∈ O₂.val) :
    SepLE t s ∨ SepLE t s.swap := by
  have hsT : s ∈ tutteSepSet G := O₁.property.1 hs1
  have htT : t ∈ tutteSepSet G := O₁.property.1 ht1
  rcases htT.2 s.1 s.2 hsT.1 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact ((O₁.property.2.1 t htT).mp ht1 (O₁.property.2.2.1 t.swap
      (tutteSepSet_swap htT) s hs1 h)).elim
  · exact ((O₂.property.2.1 t htT).mp ht2 (O₂.property.2.2.1 t.swap
      (tutteSepSet_swap htT) s.swap hs2 h)).elim

/-- Flipping a separation `s` uniquely determines both endpoints of the corresponding tree edge. -/
theorem tutteTree_unique_flip {O₁ O₂ O₃ O₄ : TutteNode G} {s : Set V × Set V}
    (hs1 : s ∈ O₁.val) (hs2 : s.swap ∈ O₂.val) (heq12 : O₁.val \ {s} = O₂.val \ {s.swap})
    (hs3 : s ∈ O₃.val) (hs4 : s.swap ∈ O₄.val) (heq34 : O₃.val \ {s} = O₄.val \ {s.swap}) :
    O₁ = O₃ ∧ O₂ = O₄ := by
  have h13 : O₁ = O₃ := TutteNode.eq_of_subset fun t ht1 ↦ by
    by_cases hts : t = s
    · exact hts ▸ hs3
    · have ht2 : t ∈ O₂.val := (heq12.subset ⟨ht1, hts⟩).1
      have htT : t ∈ tutteSepSet G := O₁.property.1 ht1
      rcases sepLE_or_sepLE_swap_of_mem_inter hs1 hs2 ht1 ht2 with hle | hle
      · exact O₃.property.2.2.1 t htT s hs3 hle
      · have ht4 : t ∈ O₄.val := O₄.property.2.2.1 t htT s.swap hs4 hle
        have ht_ne : t ≠ s.swap := fun h ↦ (O₁.property.2.1 s (O₁.property.1 hs1)).mp hs1 (h ▸ ht1)
        exact (heq34.symm.subset ⟨ht4, ht_ne⟩).1
  refine ⟨h13, TutteNode.eq_of_subset fun t ht2 ↦ ?_⟩
  by_cases hts : t = s.swap
  · exact hts ▸ hs4
  · have ht1 : t ∈ O₁.val \ {s} := heq12.symm.subset ⟨ht2, hts⟩
    rw [h13] at ht1
    exact (heq34.subset ht1).1

/-- Every vertex in the separator of a flipped edge lies in both endpoint bags. -/
theorem inter_subset_tutteBag_of_flip {O₁ O₂ : TutteNode G} {s : Set V × Set V}
    (hs1 : s ∈ O₁.val) (hs2 : s.swap ∈ O₂.val) (heq : O₁.val \ {s} = O₂.val \ {s.swap}) :
    s.1 ∩ s.2 ⊆ tutteBag G O₁ ∩ tutteBag G O₂ := by
  have hleft : ∀ {A B : TutteNode G} {r : Set V × Set V},
      r ∈ A.val → r.swap ∈ B.val → A.val \ {r} = B.val \ {r.swap} →
      r.1 ∩ r.2 ⊆ tutteBag G A := by
    intro A B r hrA hrB hAB v hv t htA
    by_cases htr : t = r
    · exact htr ▸ hv.2
    · have htB : t ∈ B.val := (hAB.subset ⟨htA, htr⟩).1
      rcases sepLE_or_sepLE_swap_of_mem_inter hrA hrB htA htB with hle | hle
      · exact hle.2 hv.2
      · exact hle.2 hv.1
  have hs1' : s.swap.swap ∈ O₁.val := by simpa using hs1
  have heq' : O₂.val \ {s.swap} = O₁.val \ {s.swap.swap} := by simpa using heq.symm
  refine Set.subset_inter (hleft hs1 hs2 heq) ?_
  simpa [Set.inter_comm] using hleft hs2 hs1' heq'

/-- Clique extension: every finite nonempty clique `K` of `G` is contained in `tutteBag G O`
for some Tutte node `O`. -/
theorem exists_tutteNode_subset_bag_of_clique [G.LocallyFinite] (h2 : G.IsVertexConnected 2)
    {K : Set V} (hKfin : K.Finite) (hKne : K.Nonempty)
    (hKcl : ∀ ⦃u v : V⦄, u ∈ K → v ∈ K → u ≠ v → G.Adj u v) :
    ∃ O : TutteNode G, K ⊆ tutteBag G O := by
  classical
  have hKside : ∀ s ∈ tutteSepSet G, K ⊆ s.1 ∨ K ⊆ s.2 := by
    intro s hs
    by_contra hboth
    push Not at hboth
    rw [Set.not_subset, Set.not_subset] at hboth
    obtain ⟨⟨a, haK, ha1⟩, ⟨b, hbK, hb2⟩⟩ := hboth
    have ha2 : a ∈ s.2 :=
      (Set.mem_union _ _ _ |>.mp (hs.1.1.1.symm ▸ Set.mem_univ a)).resolve_left ha1
    have hb1 : b ∈ s.1 :=
      (Set.mem_union _ _ _ |>.mp (hs.1.1.1.symm ▸ Set.mem_univ b)).resolve_right hb2
    have hab : a ≠ b := fun h ↦ ha1 (h ▸ hb1)
    exact hs.1.1.2 ⟨hb1, hb2⟩ ⟨ha2, ha1⟩ (hKcl hbK haK hab.symm)
  let O₀ : Set (Set V × Set V) := {s ∈ tutteSepSet G | K ⊆ s.2 ∧ ¬ K ⊆ s.1}
  let SK : Set (Set V × Set V) := {s ∈ tutteSepSet G | K ⊆ s.1 ∩ s.2}
  obtain ⟨k₀, hk₀⟩ := hKne
  have hSKfin : SK.Finite :=
    (finite_tutteSepSet_mem_inter h2 k₀).subset fun s hs ↦ ⟨hs.1, hs.2 hk₀⟩
  have hstep : ∀ (n : ℕ) (R O : Set (Set V × Set V)),
      R.ncard = n → R ⊆ SK → (∀ s ∈ R, s.swap ∈ R) →
      O ⊆ tutteSepSet G → Disjoint O R →
      (∀ s ∈ tutteSepSet G \ R, s ∈ O ↔ s.swap ∉ O) →
      (∀ s ∈ tutteSepSet G, ∀ t ∈ O, SepLE s t → s ∈ O) →
      (∀ s ∈ O, K ⊆ s.2) → O ⊆ O₀ ∪ SK →
      ∃ O_fin : Set (Set V × Set V),
        O_fin ⊆ tutteSepSet G ∧
        (∀ s ∈ tutteSepSet G, s ∈ O_fin ↔ s.swap ∉ O_fin) ∧
        (∀ s ∈ tutteSepSet G, ∀ t ∈ O_fin, SepLE s t → s ∈ O_fin) ∧
        (∀ s ∈ O_fin, K ⊆ s.2) ∧ O_fin ⊆ O₀ ∪ SK := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro R O hn hRSK hRswap hOT hdisj htot hdown hKsub hOsub
      have hRfin : R.Finite := hSKfin.subset hRSK
      by_cases hRemp : R = ∅
      · refine ⟨O, hOT, fun s hs ↦ htot s ⟨hs, hRemp ▸ Set.notMem_empty s⟩, hdown, hKsub, hOsub⟩
      · obtain ⟨m, hmR, hmin⟩ := exists_minimal_sepLE hRfin (Set.ne_empty_iff_nonempty.mp hRemp)
        have hmT : m ∈ tutteSepSet G := (hRSK hmR).1
        have hmswapR : m.swap ∈ R := hRswap m hmR
        have hm_ne : m ≠ m.swap := tutteSepSet_ne_swap hmT
        let R' : Set (Set V × Set V) := R \ {m, m.swap}
        let O' : Set (Set V × Set V) := insert m O
        have hR'sub : R' ⊆ R := Set.sdiff_subset
        have hR'lt : R'.ncard < n := by
          rw [← hn]
          refine Set.ncard_lt_ncard ⟨hR'sub, fun h ↦ ?_⟩ hRfin
          exact (h hmR).2 (Set.mem_insert m _)
        refine ih R'.ncard hR'lt R' O' rfl (hR'sub.trans hRSK) ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro s ⟨hsR, hsnot⟩
          refine ⟨hRswap s hsR, fun hmem ↦ hsnot ?_⟩
          rcases hmem with h | h
          · exact Or.inr (by simpa using congrArg Prod.swap h)
          · exact Or.inl (by simpa using congrArg Prod.swap (Set.mem_singleton_iff.mp h))
        · exact Set.insert_subset hmT hOT
        · rw [Set.disjoint_left]
          rintro s (rfl | hsO) ⟨hsR, hsnot⟩
          · exact hsnot (Or.inl rfl)
          · exact Set.disjoint_left.mp hdisj hsO hsR
        · intro s ⟨hsT, hsnotR'⟩
          by_cases hsm : s = m
          · subst hsm
            simp only [O', Set.mem_insert_iff, true_or, true_iff, not_or]
            exact ⟨hm_ne.symm, fun h ↦ Set.disjoint_left.mp hdisj h hmswapR⟩
          · by_cases hsms : s = m.swap
            · subst hsms
              have hnotO : m.swap ∉ O := fun h ↦ Set.disjoint_left.mp hdisj h hmswapR
              simp only [O', Set.mem_insert_iff, Prod.swap_swap, true_or, not_true_eq_false,
                iff_false, not_or]
              exact ⟨hm_ne.symm, hnotO⟩
            · have hsnotR : s ∉ R := fun hsR ↦ hsnotR' ⟨hsR, by simp [hsm, hsms]⟩
              have hss_ne : s.swap ≠ m := fun h ↦ hsms (by simpa using congrArg Prod.swap h)
              simp only [O', Set.mem_insert_iff, hsm, hss_ne, false_or]
              exact htot s ⟨hsT, hsnotR⟩
        · intro s hsT t htO' hle
          by_cases htm : t = m
          · subst htm
            by_cases hsR : s ∈ R
            · exact Or.inl (hmin s hsR hle)
            · by_cases hsO : s ∈ O
              · exact Or.inr hsO
              · have hssO : s.swap ∈ O :=
                  (htot s.swap ⟨tutteSepSet_swap hsT, fun h ↦ hsR (by simpa using hRswap _ h)⟩).mpr
                    (by simpa using hsO)
                have hmsO : t.swap ∈ O := hdown t.swap (tutteSepSet_swap hmT) s.swap hssO hle.swap
                exact (Set.disjoint_left.mp hdisj hmsO hmswapR).elim
          · exact Or.inr (hdown s hsT t (htO'.resolve_left htm) hle)
        · rintro s (rfl | hsO)
          · exact (hRSK hmR).2.trans Set.inter_subset_right
          · exact hKsub s hsO
        · exact Set.insert_subset (Or.inr (hRSK hmR)) hOsub
  have hO₀sub : O₀ ⊆ tutteSepSet G := fun _ h ↦ h.1
  have hdisj₀ : Disjoint O₀ SK := Set.disjoint_left.mpr fun s hsO hsSK ↦
    hsO.2.2 (hsSK.2.trans Set.inter_subset_left)
  have htot₀ : ∀ s ∈ tutteSepSet G \ SK, s ∈ O₀ ↔ s.swap ∉ O₀ := by
    intro s ⟨hsT, hsnotSK⟩
    have hnotBoth : ¬ (K ⊆ s.1 ∧ K ⊆ s.2) := fun ⟨h1, h2'⟩ ↦
      hsnotSK ⟨hsT, Set.subset_inter h1 h2'⟩
    rcases hKside s hsT with h1 | h2'
    · have hnot2 : ¬ K ⊆ s.2 := fun h2' ↦ hnotBoth ⟨h1, h2'⟩
      simp only [O₀, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
      exact ⟨fun h ↦ (hnot2 h.2.1).elim, fun h ↦ (h ⟨tutteSepSet_swap hsT, h1, hnot2⟩).elim⟩
    · have hnot1 : ¬ K ⊆ s.1 := fun h1 ↦ hnotBoth ⟨h1, h2'⟩
      simp only [O₀, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
      exact ⟨fun _ h ↦ h.2.2 h2', fun _ ↦ ⟨hsT, h2', hnot1⟩⟩
  have hdown₀ : ∀ s ∈ tutteSepSet G, ∀ t ∈ O₀, SepLE s t → s ∈ O₀ := fun s hsT t htO hle ↦
    ⟨hsT, htO.2.1.trans hle.2, fun h1 ↦ htO.2.2 (h1.trans hle.1)⟩
  obtain ⟨O_fin, hOT, htot, hdown, hKsub, hOsub⟩ :=
    hstep SK.ncard SK O₀ rfl Set.Subset.rfl
      (fun s hs ↦ ⟨tutteSepSet_swap hs.1, by simpa [Set.inter_comm] using hs.2⟩)
      hO₀sub hdisj₀ htot₀ hdown₀ (fun _ h ↦ h.2.1) Set.subset_union_left
  have hfin_v : ∀ v : V, {s ∈ O_fin | v ∈ s.1 \ s.2}.Finite := by
    intro v
    let U : Set (Set V × Set V) :=
      SK ∪ ⋃ k ∈ K, {s ∈ tutteSepSet G | v ∈ s.1 \ s.2 ∧ k ∈ s.2 \ s.1}
    have hUfin : U.Finite :=
      hSKfin.union (hKfin.biUnion fun k _ ↦ finite_tutteSepSet_between h2 v k)
    refine hUfin.subset fun s ⟨hsO, hv⟩ ↦ ?_
    rcases hOsub hsO with hsO₀ | hsSK
    · have hnot1 : ¬ K ⊆ s.1 := hsO₀.2.2
      rw [Set.not_subset] at hnot1
      obtain ⟨k, hkK, hk1⟩ := hnot1
      exact Or.inr (Set.mem_biUnion hkK ⟨hsO₀.1, hv, hsO₀.2.1 hkK, hk1⟩)
    · exact Or.inl hsSK
  exact ⟨⟨O_fin, hOT, htot, hdown, hfin_v⟩, fun k hk s hsO ↦ hKsub s hsO hk⟩

private lemma exists_tutteNode_mem_bag [G.LocallyFinite] (h2 : G.IsVertexConnected 2) (v : V) :
    ∃ O : TutteNode G, v ∈ tutteBag G O := by
  obtain ⟨O, hO⟩ := exists_tutteNode_subset_bag_of_clique h2
    (Set.finite_singleton v) (Set.singleton_nonempty v)
    (fun _ _ hu hv hne ↦ (hne (hu.trans hv.symm)).elim)
  exact ⟨O, hO (Set.mem_singleton v)⟩

/-- The canonical Tutte tree is connected. -/
theorem tutteTree_connected [G.LocallyFinite] (h2 : G.IsVertexConnected 2) :
    (tutteTree G).Connected := by
  classical
  obtain ⟨v₀⟩ := h2.nonempty
  obtain ⟨O₀, -⟩ := exists_tutteNode_mem_bag h2 v₀
  have hdiffFin : ∀ O₁ O₂ : TutteNode G, (O₁.val \ O₂.val).Finite := by
    intro O₁ O₂
    let U : Set (Set V × Set V) :=
      {s ∈ O₁.val | v₀ ∈ s.1 \ s.2} ∪
      (Prod.swap '' {s ∈ O₂.val | v₀ ∈ s.1 \ s.2}) ∪
      {s ∈ tutteSepSet G | v₀ ∈ s.1 ∩ s.2}
    have hUfin : U.Finite :=
      ((O₁.property.2.2.2 v₀).union ((O₂.property.2.2.2 v₀).image Prod.swap)).union
        (finite_tutteSepSet_mem_inter h2 v₀)
    refine hUfin.subset fun s ⟨hs1, hs2⟩ ↦ ?_
    have hsT : s ∈ tutteSepSet G := O₁.property.1 hs1
    have hss2 : s.swap ∈ O₂.val :=
        (O₂.property.2.1 s.swap (tutteSepSet_swap hsT)).mpr (by simpa using hs2)
    by_cases hv1 : v₀ ∈ s.1
    · by_cases hv2 : v₀ ∈ s.2
      · exact Or.inr ⟨hsT, hv1, hv2⟩
      · exact Or.inl (Or.inl ⟨hs1, hv1, hv2⟩)
    · have hv2 : v₀ ∈ s.2 :=
        (Set.mem_union _ _ _ |>.mp (hsT.1.1.1.symm ▸ Set.mem_univ v₀)).resolve_left hv1
      exact Or.inl (Or.inr ⟨s.swap, ⟨hss2, hv2, hv1⟩, Prod.swap_swap s⟩)
  have hreach : ∀ (n : ℕ) (O₁ O₂ : TutteNode G),
      (O₁.val \ O₂.val).ncard = n → (tutteTree G).Reachable O₁ O₂ := by
    intro n
    induction n with
    | zero =>
      intro O₁ O₂ h0
      have hsub : O₁.val ⊆ O₂.val :=
          Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (hdiffFin O₁ O₂)).mp h0)
      rw [TutteNode.eq_of_subset hsub]
    | succ n ih =>
      intro O₁ O₂ hn
      have hne : (O₁.val \ O₂.val).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨m, hmD, hmax⟩ := exists_maximal_sepLE (hdiffFin O₁ O₂) hne
      have hm1 : m ∈ O₁.val := hmD.1
      have hm2 : m ∉ O₂.val := hmD.2
      have hmT : m ∈ tutteSepSet G := O₁.property.1 hm1
      have hms2 : m.swap ∈ O₂.val :=
          (O₂.property.2.1 m.swap (tutteSepSet_swap hmT)).mpr (by simpa using hm2)
      obtain ⟨hO', hflipeq⟩ := isTutteNode_flip hm1
        (fun s hsT hle ↦ by
          have hs2 : s ∈ O₂.val := O₂.property.2.2.1 s hsT m.swap hms2 hle
          by_cases hsms : s = m.swap
          · exact Or.inl hsms
          · refine Or.inr ⟨?_, fun h ↦ hm2 (h ▸ hs2)⟩
            by_contra hs1
            have hss1 : s.swap ∈ O₁.val :=
              (O₁.property.2.1 s.swap (tutteSepSet_swap hsT)).mpr (by simpa using hs1)
            have hss2 : s.swap ∉ O₂.val := (O₂.property.2.1 s hsT).mp hs2
            have hms_le : SepLE m s.swap := by simpa using hle.swap
            exact hsms (by simpa using congrArg Prod.swap (hmax s.swap ⟨hss1, hss2⟩ hms_le)))
        (fun s hsT t ⟨ht1, htm⟩ hle hsm ↦ by
          subst hsm
          by_cases ht2 : t ∈ O₂.val
          · exact hm2 (O₂.property.2.2.1 s hsT t ht2 hle)
          · exact htm (hmax t ⟨ht1, ht2⟩ hle))
      let O' : TutteNode G := ⟨insert m.swap (O₁.val \ {m}), hO'⟩
      have hadj : (tutteTree G).Adj O₁ O' := ⟨m, hm1, Or.inl rfl, hflipeq⟩
      have hdiff_eq : O'.val \ O₂.val = (O₁.val \ O₂.val) \ {m} := by
        ext s
        simp only [O', Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hs, hs2⟩ ↦ ?_, fun ⟨⟨hs1, hs2⟩, hsm⟩ ↦ ⟨Or.inr ⟨hs1, hsm⟩, hs2⟩⟩
        rcases hs with rfl | ⟨hs1, hsm⟩
        · exact (hs2 hms2).elim
        · exact ⟨⟨hs1, hs2⟩, hsm⟩
      have hcard' : (O'.val \ O₂.val).ncard = n := by
        have h1 := Set.ncard_sdiff_singleton_add_one hmD (hdiffFin O₁ O₂)
        rw [hdiff_eq]; omega
      exact hadj.reachable.trans (ih O' O₂ hcard')
  exact @SimpleGraph.Connected.mk _ _ (fun O₁ O₂ ↦ hreach _ O₁ O₂ rfl) ⟨O₀⟩

/-- Along any walk in `tutteTree G` avoiding the edge `{O₁, O₂}`, membership of the flipped
separation `s` is preserved. -/
private theorem mem_of_walk_deleteEdges_tutteTree {O₁ O₂ : TutteNode G} {s : Set V × Set V}
    (hs1 : s ∈ O₁.val) (hs2 : s.swap ∈ O₂.val) (heq : O₁.val \ {s} = O₂.val \ {s.swap})
    {A B : TutteNode G} (p : ((tutteTree G).deleteEdges {s(O₁, O₂)}).Walk A B)
    (hsA : s ∈ A.val) : s ∈ B.val := by
  induction p with
  | nil => exact hsA
  | @cons X Y Z hXY q ih =>
    obtain ⟨⟨t, htX, htY, hXYeq⟩, hne⟩ := deleteEdges_adj.mp hXY
    have hst : s ≠ t := by
      rintro rfl
      obtain ⟨rfl, rfl⟩ := tutteTree_unique_flip hs1 hs2 heq htX htY hXYeq
      exact hne rfl
    exact ih (hXYeq.subset ⟨hsA, hst⟩).1

/-- The canonical Tutte tree is acyclic. -/
theorem tutteTree_isAcyclic : (tutteTree G).IsAcyclic := by
  intro O c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ O₂ _ h12 q =>
    obtain ⟨s, hs1, hs2, heq⟩ := tutteTree_adj.mp h12
    have hnot : s(O, O₂) ∉ q.edges := (List.nodup_cons.mp hc.edges_nodup).1
    have hnot_rev : s(O, O₂) ∉ q.reverse.edges := by simpa [Walk.edges_reverse] using hnot
    obtain ⟨w⟩ := reachable_deleteEdges_iff_exists_walk.mpr ⟨q.reverse, hnot_rev⟩
    have hsO₂ : s ∈ O₂.val := mem_of_walk_deleteEdges_tutteTree hs1 hs2 heq w hs1
    exact (O₂.property.2.1 s (O.property.1 hs1)).mp hsO₂ hs2

/-- The canonical Tutte tree is a tree. -/
theorem tutteTree_isTree [G.LocallyFinite] (h2 : G.IsVertexConnected 2) :
    (tutteTree G).IsTree :=
  ⟨tutteTree_connected h2, tutteTree_isAcyclic⟩

/-- Exact characterization of `treeSide` in `tutteTree G`: a node `O` lies on the `O₁`-side of the
tree edge `(O₁, O₂)` with flip `s` iff `s ∈ O.1`. -/
theorem mem_treeSide_tutteTree_iff [G.LocallyFinite] (h2 : G.IsVertexConnected 2)
    {O₁ O₂ : TutteNode G} {s : Set V × Set V}
    (hs1 : s ∈ O₁.val) (hs2 : s.swap ∈ O₂.val) (heq : O₁.val \ {s} = O₂.val \ {s.swap})
    (O : TutteNode G) :
    O ∈ treeSide (tutteTree G) O₁ O₂ ↔ s ∈ O.val := by
  constructor
  · intro hmem
    obtain ⟨p⟩ := mem_treeSide_iff.mp hmem
    exact mem_of_walk_deleteEdges_tutteTree hs1 hs2 heq p hs1
  · intro hsO
    have hadj : (tutteTree G).Adj O₁ O₂ := ⟨s, hs1, hs2, heq⟩
    have hunion := (tutteTree_isTree h2).treeSide_union_eq_univ hadj
    rcases Set.mem_union _ _ _ |>.mp (hunion.symm ▸ Set.mem_univ O) with h1 | h2'
    · exact h1
    · obtain ⟨p⟩ := mem_treeSide_iff.mp h2'
      have hs1' : s.swap.swap ∈ O₁.val := by simpa using hs1
      have heq' : O₂.val \ {s.swap} = O₁.val \ {s.swap.swap} := by simpa using heq.symm
      have hssO : s.swap ∈ O.val := mem_of_walk_deleteEdges_tutteTree hs2 hs1' heq' p hs2
      exact ((O.property.2.1 s (O₁.property.1 hs1)).mp hsO hssO).elim

/-- Every element `s₀ ∈ O.1` of a Tutte node is dominated by a `SepLE`-maximal element `m ∈ O.1`,
which corresponds to an adjacent Tutte node `O'` obtained by flipping `m`. -/
theorem exists_maximal_flip_of_mem {O : TutteNode G} {s₀ : Set V × Set V} (hs₀ : s₀ ∈ O.val) :
    ∃ (m : Set V × Set V) (O' : TutteNode G),
      m ∈ O.val ∧ SepLE s₀ m ∧ m.swap ∈ O'.val ∧ O.val \ {m} = O'.val \ {m.swap} := by
  classical
  have hs₀T : s₀ ∈ tutteSepSet G := O.property.1 hs₀
  obtain ⟨v₀, hv₀⟩ := hs₀T.1.2.2.1
  let D : Set (Set V × Set V) := {t ∈ O.val | SepLE s₀ t}
  have hDfin : D.Finite := (O.property.2.2.2 v₀).subset fun t ⟨htO, hle⟩ ↦
    ⟨htO, hle.1 hv₀.1, fun h ↦ hv₀.2 (hle.2 h)⟩
  obtain ⟨m, ⟨hmO, hs₀m⟩, hmaxD⟩ := exists_maximal_sepLE hDfin ⟨s₀, hs₀, SepLE.refl s₀⟩
  have hmax : ∀ t ∈ O.val, SepLE m t → t = m := fun t htO hmt ↦
    hmaxD t ⟨htO, hs₀m.trans hmt⟩ hmt
  have hmT : m ∈ tutteSepSet G := O.property.1 hmO
  obtain ⟨hO', hflipeq⟩ := isTutteNode_flip hmO
    (fun s hsT hle ↦ by
      by_cases hsms : s = m.swap
      · exact Or.inl hsms
      · refine Or.inr ⟨?_, fun hsm ↦ hmT.1.not_sepLE_swap (hsm ▸ hle)⟩
        by_contra hsnotO
        have hssO : s.swap ∈ O.val :=
          (O.property.2.1 s.swap (tutteSepSet_swap hsT)).mpr (by simpa using hsnotO)
        have hms : SepLE m s.swap := by simpa using hle.swap
        exact hsms (by simpa using congrArg Prod.swap (hmax s.swap hssO hms)))
    (fun s _ t ⟨htO, htm⟩ hle hsm ↦ htm (hmax t htO (hsm ▸ hle)))
  exact ⟨m, ⟨insert m.swap (O.val \ {m}), hO'⟩, hmO, hs₀m, Or.inl rfl, hflipeq⟩

/-- Exact formula for the edge-separation of an edge `(O₁, O₂)` with flip `s` in `tutteTree G`:
`edgeSep (tutteTree G) (tutteBag G) O₁ O₂ = (s.2, s.1)`. -/
theorem edgeSep_tutteTree_eq [G.LocallyFinite] (h2 : G.IsVertexConnected 2)
    {O₁ O₂ : TutteNode G} {s : Set V × Set V}
    (hs1 : s ∈ O₁.val) (hs2 : s.swap ∈ O₂.val) (heq : O₁.val \ {s} = O₂.val \ {s.swap}) :
    edgeSep (tutteTree G) (tutteBag G) O₁ O₂ = (s.2, s.1) := by
  have hside : ∀ {A B : TutteNode G} {r : Set V × Set V},
      r ∈ A.val → r.swap ∈ B.val → A.val \ {r} = B.val \ {r.swap} →
      (⋃ O ∈ treeSide (tutteTree G) A B, tutteBag G O) = r.2 := by
    intro A B r hrA hrB hAB
    ext v
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨O, hOside, hvO⟩
      exact hvO r ((mem_treeSide_tutteTree_iff h2 hrA hrB hAB O).mp hOside)
    · intro hvr2
      by_cases hvr1 : v ∈ r.1
      · exact ⟨A, self_mem_treeSide _ _ _,
          (inter_subset_tutteBag_of_flip hrA hrB hAB ⟨hvr1, hvr2⟩).1⟩
      · obtain ⟨Ov, hvBag⟩ := exists_tutteNode_mem_bag h2 v
        have hrOv : r ∈ Ov.val :=
          (Ov.property.2.1 r (A.property.1 hrA)).mpr fun hrswap ↦ hvr1 (hvBag r.swap hrswap)
        exact ⟨Ov, (mem_treeSide_tutteTree_iff h2 hrA hrB hAB Ov).mpr hrOv, hvBag⟩
  have hs1' : s.swap.swap ∈ O₁.val := by simpa using hs1
  have heq' : O₂.val \ {s.swap} = O₁.val \ {s.swap.swap} := by simpa using heq.symm
  exact Prod.ext (hside hs1 hs2 heq) (hside hs2 hs1' heq')

/-- Every bag of `tutteTree G` is nonempty. -/
theorem tutteBag_nonempty (h2 : G.IsVertexConnected 2) (O : TutteNode G) :
    (tutteBag G O).Nonempty := by
  by_cases hemp : O.val = ∅
  · obtain ⟨v₀⟩ := h2.nonempty
    exact ⟨v₀, fun s hs ↦ (hemp ▸ hs).elim⟩
  · obtain ⟨s₀, hs₀⟩ := Set.ne_empty_iff_nonempty.mp hemp
    obtain ⟨m, O', hmO, -, hmO', heq⟩ := exists_maximal_flip_of_mem hs₀
    obtain ⟨u, _, -, hmu⟩ := (O.property.1 hmO).1.exists_pair_inter
    exact ⟨u, (inter_subset_tutteBag_of_flip hmO hmO' heq (hmu ▸ Set.mem_insert u _)).1⟩

/-- `(tutteTree G, tutteBag G)` is a tree decomposition of `G`. -/
theorem isTreeDecomposition_tutteTree [G.LocallyFinite] (h2 : G.IsVertexConnected 2) :
    G.IsTreeDecomposition (tutteTree G) (tutteBag G) := by
  classical
  have htree := tutteTree_isTree h2
  refine ⟨htree, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact exists_tutteNode_mem_bag h2 v
  · intro u v hadj
    obtain ⟨O, hO⟩ := exists_tutteNode_subset_bag_of_clique h2
      (Set.toFinite ({u, v} : Set V)) ⟨u, Set.mem_insert u {v}⟩
      (fun a b ha hb hab ↦ by
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact (Set.mem_singleton_iff.mp hb) ▸ hadj
        · exact (Set.mem_singleton_iff.mp ha) ▸ hadj.symm
        · exact (hab ((Set.mem_singleton_iff.mp ha).trans
            (Set.mem_singleton_iff.mp hb).symm)).elim)
    exact ⟨O, hO (Set.mem_insert u {v}), hO (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  · intro v
    rw [htree.preconnected_induce_iff_forall_isPath_subset]
    intro O₁ O₂ hv₁ hv₂ p hp O hO
    have hex_edge : ∀ {A B : TutteNode G} (q : (tutteTree G).Walk A B) {s : Set V × Set V},
        s.swap ∈ A.val → s ∈ B.val →
        ∃ (X Y : TutteNode G), s(X, Y) ∈ q.edges ∧
          s.swap ∈ X.val ∧ s ∈ Y.val ∧ X.val \ {s.swap} = Y.val \ {s} := by
      intro A B q s
      induction q with
      | @nil A => intro h1 h2'; exact ((A.property.2.1 s (A.property.1 h2')).mp h2' h1).elim
      | @cons X Y Z hXY q' ih =>
        intro hsX hsZ
        obtain ⟨t, htX, htY, hXYeq⟩ := tutteTree_adj.mp hXY
        by_cases hts : t = s.swap
        · subst hts
          exact ⟨X, Y, List.mem_cons_self, htX, by simpa using htY, by simpa using hXYeq⟩
        · have hsY : s.swap ∈ Y.val := (hXYeq.subset ⟨hsX, Ne.symm hts⟩).1
          obtain ⟨A', B', hm, h1, h2', h3⟩ := ih hsY hsZ
          exact ⟨A', B', List.mem_cons_of_mem _ hm, h1, h2', h3⟩
    intro s hsO
    by_cases hs1 : s ∈ O₁.val
    · exact hv₁ s hs1
    · by_cases hs2 : s ∈ O₂.val
      · exact hv₂ s hs2
      · exfalso
        have hsT : s ∈ tutteSepSet G := O.property.1 hsO
        have hss1 : s.swap ∈ O₁.val :=
          (O₁.property.2.1 s.swap (tutteSepSet_swap hsT)).mpr (by simpa using hs1)
        have hss2 : s.swap ∈ O₂.val :=
          (O₂.property.2.1 s.swap (tutteSepSet_swap hsT)).mpr (by simpa using hs2)
        let p₁ := p.takeUntil O hO
        let p₂ := p.dropUntil O hO
        obtain ⟨X₁, Y₁, he₁, h1a, h1b, h1eq⟩ := hex_edge p₁ hss1 hsO
        obtain ⟨X₂, Y₂, he₂, h2a, h2b, h2eq⟩ := hex_edge p₂.reverse hss2 hsO
        have he₂' : s(X₂, Y₂) ∈ p₂.edges := by simpa [Walk.edges_reverse] using he₂
        obtain ⟨rfl, rfl⟩ := tutteTree_unique_flip h1a (by simpa using h1b) (by simpa using h1eq)
          h2a (by simpa using h2b) (by simpa using h2eq)
        have hed : p.edges = p₁.edges ++ p₂.edges := by
          have := congrArg Walk.edges (Walk.take_spec p hO)
          rw [Walk.edges_append] at this; exact this.symm
        exact List.disjoint_of_nodup_append (hed ▸ hp.edges_nodup) he₁ he₂'

/-- Every edge-separation of `(tutteTree G, tutteBag G)` is tight. -/
theorem hasTightEdgeSeparations_tutteTree [G.LocallyFinite] (h2 : G.IsVertexConnected 2) :
    G.HasTightEdgeSeparations (tutteTree G) (tutteBag G) := by
  intro O₁ O₂ h12
  obtain ⟨s, hs1, hs2, heq⟩ := tutteTree_adj.mp h12
  rw [edgeSep_tutteTree_eq h2 hs1 hs2 heq]
  exact h2.isTightSeparation_of_isProperTwoSep (O₁.property.1 hs1).1.symm

/-- Every adhesion of `(tutteTree G, tutteBag G)` equals the separator of the flipped separation. -/
theorem adhesion_tutteTree_eq [G.LocallyFinite] (h2 : G.IsVertexConnected 2)
    {O₁ O₂ : TutteNode G} {s : Set V × Set V}
    (hs1 : s ∈ O₁.val) (hs2 : s.swap ∈ O₂.val) (heq : O₁.val \ {s} = O₂.val \ {s.swap}) :
    tutteBag G O₁ ∩ tutteBag G O₂ = s.1 ∩ s.2 := by
  have hTD := isTreeDecomposition_tutteTree h2
  have hadj : (tutteTree G).Adj O₁ O₂ := ⟨s, hs1, hs2, heq⟩
  rw [← hTD.edgeSep_inter_eq hadj, edgeSep_tutteTree_eq h2 hs1 hs2 heq, Set.inter_comm]

/-- `(tutteTree G, tutteBag G)` has finite adhesions of size at most `2`. -/
theorem hasAdhesionLe_two_tutteTree [G.LocallyFinite] (h2 : G.IsVertexConnected 2) :
    HasAdhesionLe (tutteTree G) (tutteBag G) 2 := by
  intro O₁ O₂ h12
  obtain ⟨s, hs1, hs2, heq⟩ := tutteTree_adj.mp h12
  rw [adhesion_tutteTree_eq h2 hs1 hs2 heq]
  have hs := (O₁.property.1 hs1).1
  refine ⟨hs.inter_finite, ?_⟩
  rw [← ENat.natCast_le_natCast, hs.inter_finite.cast_ncard_eq, hs.2.1]
  rfl

/-- Natural action of `Aut(G)` on `TutteNode G` by pushing oriented separations forward. -/
@[instance_reducible]
def tutteMulAction (G : SimpleGraph V) : MulAction (G ≃g G) (TutteNode G) where
  smul g O := ⟨tutteSepMap g '' O.val, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩; exact g.tutteSepMap_mem (O.property.1 hs)
    · intro s hsT
      have hiff : ∀ r : Set V × Set V, r ∈ tutteSepMap g '' O.val ↔ tutteSepMap g.symm r ∈ O.val :=
        fun r ↦ ⟨by rintro ⟨t, ht, rfl⟩; rwa [tutteSepMap_symm_apply],
          fun h ↦ ⟨tutteSepMap g.symm r, h, tutteSepMap_apply_symm g r⟩⟩
      rw [hiff s, hiff s.swap, tutteSepMap_swap]
      exact O.property.2.1 (tutteSepMap g.symm s) (g.symm.tutteSepMap_mem hsT)
    · intro s hsT t ht hle
      obtain ⟨t', ht', rfl⟩ := ht
      have hle' : SepLE (tutteSepMap g.symm s) t' := by
        have h := sepLE_tutteSepMap (f := g.symm) hle
        rwa [tutteSepMap_symm_apply] at h
      exact ⟨tutteSepMap g.symm s, O.property.2.2.1 _ (g.symm.tutteSepMap_mem hsT) t' ht' hle',
        tutteSepMap_apply_symm g s⟩
    · intro v
      refine ((O.property.2.2.2 (g.symm v)).image (tutteSepMap g)).subset ?_
      rintro _ ⟨⟨s, hs, rfl⟩, ⟨u, hu, huv⟩, hv2⟩
      have hueq : u = g.symm v := by rw [← huv, g.symm_apply_apply]
      exact ⟨s, ⟨hs, hueq ▸ hu, fun h ↦ hv2 ⟨g.symm v, h, g.apply_symm_apply v⟩⟩, rfl⟩⟩
  one_smul O := Subtype.ext (by
    change tutteSepMap (1 : G ≃g G) '' O.val = O.val
    ext s; simp only [tutteSepMap, Set.mem_image]
    exact ⟨by rintro ⟨t, ht, rfl⟩; simpa using ht, fun hs ↦ ⟨s, hs, by simp⟩⟩)
  mul_smul g₁ g₂ O := Subtype.ext (by
    change tutteSepMap (g₁ * g₂) '' O.val = tutteSepMap g₁ '' (tutteSepMap g₂ '' O.val)
    ext s; simp only [tutteSepMap, Set.mem_image, RelIso.coe_mul, Function.comp_apply]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(g₂ '' t.1, g₂ '' t.2), ⟨t, ht, rfl⟩, by simp [Set.image_image]⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, by simp [Set.image_image]⟩)

/-- `(tutteTree G, tutteBag G)` is an `Aut(G)`-canonical tree decomposition of `G`. -/
theorem isCanonicalTreeDecomposition_tutteTree [G.LocallyFinite] (h2 : G.IsVertexConnected 2) :
    G.IsCanonicalTreeDecomposition (tutteTree G) (tutteBag G) := by
  let _ : MulAction (G ≃g G) (TutteNode G) := tutteMulAction G
  refine ⟨isTreeDecomposition_tutteTree h2, tutteMulAction G, ⟨?_⟩, ?_⟩
  · intro g O₁ O₂
    have hinj : Function.Injective (tutteSepMap g) := fun s₁ s₂ h ↦
      Prod.ext ((Set.image_eq_image g.injective).mp (congrArg Prod.fst h))
        ((Set.image_eq_image g.injective).mp (congrArg Prod.snd h))
    simp only [tutteTree_adj]
    constructor
    · rintro ⟨s, ⟨s', hs'1, rfl⟩, ⟨t', ht'2, hts⟩, heq⟩
      have hteq : t' = s'.swap := hinj (hts.trans (tutteSepMap_swap g s').symm)
      subst hteq
      refine ⟨s', hs'1, ht'2, ?_⟩
      change tutteSepMap g '' O₁.val \ {tutteSepMap g s'} =
        tutteSepMap g '' O₂.val \ {tutteSepMap g s'.swap} at heq
      rw [← Set.image_singleton, ← Set.image_sdiff hinj,
        ← Set.image_singleton, ← Set.image_sdiff hinj] at heq
      exact (Set.image_eq_image hinj).mp heq
    · rintro ⟨s, hs1, hs2, heq⟩
      refine ⟨tutteSepMap g s, ⟨s, hs1, rfl⟩, ⟨s.swap, hs2, rfl⟩, ?_⟩
      change tutteSepMap g '' O₁.val \ {tutteSepMap g s} =
        tutteSepMap g '' O₂.val \ {tutteSepMap g s.swap}
      rw [← Set.image_singleton, ← Set.image_sdiff hinj,
        ← Set.image_singleton, ← Set.image_sdiff hinj, heq]
  · intro g O
    ext v
    simp only [mem_tutteBag_iff, Set.mem_image]
    constructor
    · intro hv
      refine ⟨g.symm v, fun s hs ↦ ?_, g.apply_symm_apply v⟩
      obtain ⟨w, hw, hgw⟩ := hv (tutteSepMap g s) ⟨s, hs, rfl⟩
      exact (show w = g.symm v by rw [← hgw, g.symm_apply_apply]) ▸ hw
    · rintro ⟨u, hu, rfl⟩ _ ⟨s, hs, rfl⟩
      exact ⟨u, hu s hs, rfl⟩

end TutteTreeConstruction

section TutteTorsoThreeConnected

variable {V : Type u} {G : SimpleGraph V}

/-- Every adhesion torso of `tutteTree G` on at least `3` vertices is 2-vertex-connected. -/
theorem isVertexConnected_two_adhesionTorso_tutteTree [G.LocallyFinite]
    (h2 : G.IsVertexConnected 2) (O : TutteNode G) (h3 : (3 : ENat) ≤ (tutteBag G O).encard) :
    (adhesionTorso G (tutteTree G) (tutteBag G) O).IsVertexConnected 2 := by
  classical
  let H := adhesionTorso G (tutteTree G) (tutteBag G) O
  rw [isVertexConnected_def]
  refine ⟨by rw [ENat.card_coe_set_eq]; exact h3, fun u v ↦ ?_⟩
  rw [isVertexReachable_iff_exists_walk]
  intro S hS huS hvS
  let SG : Set V := Subtype.val '' S
  have hSG : SG.encard < 2 := by rwa [Subtype.val_injective.injOn.encard_image]
  have huSG : u.val ∉ SG := fun ⟨x, hxS, hxu⟩ ↦ huS (Subtype.ext hxu ▸ hxS)
  have hvSG : v.val ∉ SG := fun ⟨x, hxS, hxv⟩ ↦ hvS (Subtype.ext hxv ▸ hxS)
  obtain ⟨p₀, hp₀⟩ := isVertexReachable_iff_exists_walk.mp
    ((isVertexConnected_def.mp h2).2 u.val v.val) hSG huSG hvSG
  have hstep : ∀ (n : ℕ) {x y : V} (hx : x ∈ tutteBag G O) (hy : y ∈ tutteBag G O)
      (p : G.Walk x y), p.length ≤ n → (∀ z ∈ p.support, z ∉ SG) →
      ∃ q : H.Walk ⟨x, hx⟩ ⟨y, hy⟩, ∀ z ∈ q.support, z ∉ S := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x y hx hy p hlen hp
      cases p with
      | nil =>
        refine ⟨Walk.nil, fun z hz hzS ↦ ?_⟩
        have hzx : z = ⟨x, hx⟩ := List.mem_singleton.mp hz
        exact hp x (Walk.start_mem_support _) ⟨z, hzS, congrArg Subtype.val hzx⟩
      | @cons _ w _ hxw p' =>
        have hlen' : p'.length < n := by simp at hlen; omega
        have hp' : ∀ z ∈ p'.support, z ∉ SG := fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)
        have hxS : (⟨x, hx⟩ : tutteBag G O) ∉ S :=
          fun hm ↦ hp x (Walk.start_mem_support _) ⟨⟨x, hx⟩, hm, rfl⟩
        by_cases hwB : w ∈ tutteBag G O
        · obtain ⟨q', hq'⟩ := ih p'.length hlen' hwB hy p' le_rfl hp'
          have hadjH : H.Adj ⟨x, hx⟩ ⟨w, hwB⟩ := by rw [adhesionTorso_adj]; exact Or.inl hxw
          refine ⟨Walk.cons hadjH q', fun z hz ↦ ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hxS
          · exact hq' z hz'
        · rw [mem_tutteBag_iff] at hwB; push Not at hwB
          obtain ⟨s₀, hs₀O, hw2⟩ := hwB
          obtain ⟨m, O', hmO, hs₀m, hmO', heq⟩ := exists_maximal_flip_of_mem hs₀O
          have hmsep := (O.property.1 hmO).1.1
          have hwm2 : w ∉ m.2 := fun h ↦ hw2 (hs₀m.2 h)
          have hwm1 : w ∈ m.1 :=
            (Set.mem_union _ _ _ |>.mp (hmsep.1.symm ▸ Set.mem_univ w)).resolve_right hwm2
          have hxm2 : x ∈ m.2 := hx m hmO
          have hxm1 : x ∈ m.1 := by
            by_contra hx1; exact hmsep.2 ⟨hwm1, hwm2⟩ ⟨hxm2, hx1⟩ hxw.symm
          obtain ⟨z, hzp', hzinter⟩ := hmsep.exists_mem_inter_of_walk hwm1 (hy m hmO) p'
          have hadh_eq := adhesion_tutteTree_eq h2 hmO hmO' heq
          have hzB : z ∈ tutteBag G O := (hadh_eq.symm.subset hzinter).1
          have hdrop_lt : (p'.dropUntil z hzp').length < n := by
            have h1 : (p'.takeUntil z hzp').length + (p'.dropUntil z hzp').length = p'.length := by
              have := congrArg Walk.length (Walk.take_spec p' hzp')
              rw [Walk.length_append] at this; exact this
            omega
          have hdrop_av : ∀ t ∈ (p'.dropUntil z hzp').support, t ∉ SG := fun t ht ↦
            hp' t (Walk.support_dropUntil_subset_support p' hzp' ht)
          obtain ⟨q', hq'⟩ := ih _ hdrop_lt hzB hy (p'.dropUntil z hzp') le_rfl hdrop_av
          by_cases hxz : x = z
          · subst hxz; exact ⟨q', hq'⟩
          · have hadjH : H.Adj ⟨x, hx⟩ ⟨z, hzB⟩ := by
              rw [adhesionTorso_adj]
              exact Or.inr ⟨hxz, O, O', ⟨m, hmO, hmO', heq⟩,
                hadh_eq.symm.subset ⟨hxm1, hxm2⟩, hadh_eq.symm.subset hzinter⟩
            refine ⟨Walk.cons hadjH q', fun t ht ↦ ?_⟩
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hxS
            · exact hq' t ht'
  exact hstep p₀.length u.property v.property p₀ le_rfl hp₀

/-- Lifting a proper 2-separation `(A', B')` of the adhesion torso at `O` to a proper
2-separation `(A_G, B_G)` of `G` with the same separator and exact trace on `tutteBag G O`. -/
private theorem lift_properTwoSep_tutteTorso [G.LocallyFinite] (h2 : G.IsVertexConnected 2)
    (O : TutteNode G) {A' B' : Set (tutteBag G O)}
    (hAB : (adhesionTorso G (tutteTree G) (tutteBag G) O).IsProperTwoSep A' B') :
    ∃ A_G B_G : Set V, G.IsProperTwoSep A_G B_G ∧
      A_G ∩ tutteBag G O = Subtype.val '' A' ∧
      B_G ∩ tutteBag G O = Subtype.val '' B' ∧
      A_G ∩ B_G = Subtype.val '' (A' ∩ B') := by
  classical
  let H := adhesionTorso G (tutteTree G) (tutteBag G) O
  let B := tutteBag G O
  let A₀ : Set V := Subtype.val '' A'
  let B₀ : Set V := Subtype.val '' B'
  have hTD := isTreeDecomposition_tutteTree h2
  have hA₀B : A₀ ⊆ B := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
  have hB₀B : B₀ ⊆ B := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
  have hA₀B₀_union : A₀ ∪ B₀ = B := by
    ext v; simp only [A₀, B₀, Set.mem_union, Set.mem_image]
    refine ⟨fun h ↦ h.elim (fun ⟨x, _, hx⟩ ↦ hx ▸ x.property)
        (fun ⟨x, _, hx⟩ ↦ hx ▸ x.property), fun hv ↦ ?_⟩
    have hm : (⟨v, hv⟩ : B) ∈ A' ∪ B' := hAB.1.1.symm ▸ Set.mem_univ _
    exact hm.elim (fun h ↦ Or.inl ⟨⟨v, hv⟩, h, rfl⟩) (fun h ↦ Or.inr ⟨⟨v, hv⟩, h, rfl⟩)
  have hA₀B₀_inter : A₀ ∩ B₀ = Subtype.val '' (A' ∩ B') :=
    (Set.image_inter Subtype.val_injective).symm
  have hadh_side : ∀ O' : TutteNode G, (tutteTree G).Adj O O' →
      B ∩ tutteBag G O' ⊆ A₀ ∨ B ∩ tutteBag G O' ⊆ B₀ := by
    intro O' hOO'
    by_contra hboth; push Not at hboth
    rw [Set.not_subset, Set.not_subset] at hboth
    obtain ⟨⟨a, ha, hanotA⟩, ⟨b, hb, hbnotB⟩⟩ := hboth
    have haB₀ : a ∈ B₀ := (hA₀B₀_union.symm ▸ ha.1).resolve_left hanotA
    have hbA₀ : b ∈ A₀ := (hA₀B₀_union.symm ▸ hb.1).resolve_right hbnotB
    have hab : a ≠ b := fun h ↦ hanotA (h ▸ hbA₀)
    have hadjH : H.Adj ⟨b, hb.1⟩ ⟨a, ha.1⟩ := by
      rw [adhesionTorso_adj]; exact Or.inr ⟨hab.symm, O, O', hOO', hb, ha⟩
    have hb' : (⟨b, hb.1⟩ : B) ∈ A' \ B' := by
      obtain ⟨x, hxA', hxb⟩ := hbA₀
      exact ⟨(show x = ⟨b, hb.1⟩ from Subtype.ext hxb) ▸ hxA',
        fun h ↦ hbnotB ⟨⟨b, hb.1⟩, h, rfl⟩⟩
    have ha' : (⟨a, ha.1⟩ : B) ∈ B' \ A' := by
      obtain ⟨x, hxB', hxa⟩ := haB₀
      exact ⟨(show x = ⟨a, ha.1⟩ from Subtype.ext hxa) ▸ hxB',
        fun h ↦ hanotA ⟨⟨a, ha.1⟩, h, rfl⟩⟩
    exact hAB.1.2 hb' ha' hadjH
  let R (O' : TutteNode G) : Set V := (edgeSep (tutteTree G) (tutteBag G) O O').2 \ B
  let A_G : Set V := A₀ ∪ ⋃ O' ∈ {O' | (tutteTree G).Adj O O' ∧ B ∩ tutteBag G O' ⊆ A₀}, R O'
  let B_G : Set V := B₀ ∪ ⋃ O' ∈ {O' | (tutteTree G).Adj O O' ∧ ¬ B ∩ tutteBag G O' ⊆ A₀}, R O'
  have hR_eq_diff : ∀ {O' : TutteNode G}, (tutteTree G).Adj O O' →
      R O' = (edgeSep (tutteTree G) (tutteBag G) O O').2 \
        (edgeSep (tutteTree G) (tutteBag G) O O').1 := by
    intro O' hOO'
    obtain ⟨m, hmO, hmO', heq⟩ := tutteTree_adj.mp hOO'
    rw [show R O' = (edgeSep (tutteTree G) (tutteBag G) O O').2 \ B from rfl,
      edgeSep_tutteTree_eq h2 hmO hmO' heq]
    ext v; simp only [Set.mem_sdiff]
    exact ⟨fun ⟨hv1, hvB⟩ ↦
        ⟨hv1, fun hv2 ↦ hvB (inter_subset_tutteBag_of_flip hmO hmO' heq ⟨hv1, hv2⟩).1⟩,
      fun ⟨hv1, hv2⟩ ↦ ⟨hv1, fun hvB ↦ hv2 (hvB m hmO)⟩⟩
  have hAG_B : A_G ∩ B = A₀ := by
    ext v; simp only [A_G, R, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, exists_prop,
      Set.mem_sdiff]
    exact ⟨fun ⟨hvA, hvB⟩ ↦ hvA.resolve_right (by rintro ⟨_, _, _, h⟩; exact h hvB),
      fun hv ↦ ⟨Or.inl hv, hA₀B hv⟩⟩
  have hBG_B : B_G ∩ B = B₀ := by
    ext v; simp only [B_G, R, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, exists_prop,
      Set.mem_sdiff]
    exact ⟨fun ⟨hvB', hvB⟩ ↦ hvB'.resolve_right (by rintro ⟨_, _, _, h⟩; exact h hvB),
      fun hv ↦ ⟨Or.inl hv, hB₀B hv⟩⟩
  have hAB_G_inter : A_G ∩ B_G = A₀ ∩ B₀ := by
    ext v; simp only [Set.mem_inter_iff]
    refine ⟨fun ⟨hvA, hvB⟩ ↦ ?_, fun ⟨hv1, hv2⟩ ↦ ⟨Or.inl hv1, Or.inl hv2⟩⟩
    by_cases hv : v ∈ B
    · exact ⟨hAG_B ▸ ⟨hvA, hv⟩, hBG_B ▸ ⟨hvB, hv⟩⟩
    · rcases hvA with h | h
      · exact (hv (hA₀B h)).elim
      · rcases hvB with h' | h'
        · exact (hv (hB₀B h')).elim
        · rcases Set.mem_iUnion₂.mp h with ⟨O₁, ⟨hO₁, hsub₁⟩, hv₁⟩
          rcases Set.mem_iUnion₂.mp h' with ⟨O₂, ⟨hO₂, hnot₂⟩, hv₂⟩
          have hne : O₁ ≠ O₂ := fun heq ↦ hnot₂ (heq ▸ hsub₁)
          exact (Set.disjoint_left.mp (hTD.disjoint_strict_sides hO₁ hO₂ hne) hv₁ hv₂).elim
  have hAG_union : A_G ∪ B_G = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hvB : v ∈ B
    · rcases hA₀B₀_union.symm ▸ hvB with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rw [show B = tutteBag G O from rfl, mem_tutteBag_iff] at hvB; push Not at hvB
      obtain ⟨s₀, hs₀O, hv2⟩ := hvB
      obtain ⟨m, O', hmO, hs₀m, hmO', heq⟩ := exists_maximal_flip_of_mem hs₀O
      have hvm2 : v ∉ m.2 := fun h ↦ hv2 (hs₀m.2 h)
      have hvm1 : v ∈ m.1 :=
        (Set.mem_union _ _ _ |>.mp
            ((O.property.1 hmO).1.1.1.symm ▸ Set.mem_univ v)).resolve_right hvm2
      have hOO' : (tutteTree G).Adj O O' := ⟨m, hmO, hmO', heq⟩
      have hvR : v ∈ R O' := by
        rw [hR_eq_diff hOO', edgeSep_tutteTree_eq h2 hmO hmO' heq]; exact ⟨hvm1, hvm2⟩
      by_cases hsub : B ∩ tutteBag G O' ⊆ A₀
      · exact Or.inl (Or.inr (Set.mem_biUnion ⟨hOO', hsub⟩ hvR))
      · exact Or.inr (Or.inr (Set.mem_biUnion ⟨hOO', hsub⟩ hvR))
  have hno_edge : ∀ ⦃u : V⦄, u ∈ A_G \ B_G → ∀ ⦃v : V⦄, v ∈ B_G \ A_G → ¬ G.Adj u v := by
    intro u ⟨huA, huB⟩ v ⟨hvB, hvA⟩ hadj
    by_cases huIn : u ∈ B
    · by_cases hvIn : v ∈ B
      · obtain ⟨u', hu'A, rfl⟩ := hAG_B.subset ⟨huA, huIn⟩
        obtain ⟨v', hv'B, rfl⟩ := hBG_B.subset ⟨hvB, hvIn⟩
        exact hAB.1.2 ⟨hu'A, fun h ↦ huB (Or.inl ⟨u', h, rfl⟩)⟩
          ⟨hv'B, fun h ↦ hvA (Or.inl ⟨v', h, rfl⟩)⟩ (by rw [adhesionTorso_adj]; exact Or.inl hadj)
      · rcases hvB with h | h
        · exact hvIn (hB₀B h)
        · rcases Set.mem_iUnion₂.mp h with ⟨O', ⟨hOO', hnotA⟩, hvR⟩
          have hsubB : B ∩ tutteBag G O' ⊆ B₀ := (hadh_side O' hOO').resolve_left hnotA
          have hsep := hTD.isSeparation_edgeSep hOO'
          have hv2 := (hR_eq_diff hOO').subset hvR
          have hu2 : u ∈ (edgeSep (tutteTree G) (tutteBag G) O O').2 := by
            by_contra hnot
            have hu1 := (Set.mem_union _ _ _ |>.mp
              (hsep.1.symm ▸ Set.mem_univ u)).resolve_right hnot
            exact hsep.2 ⟨hu1, hnot⟩ hv2 hadj
          have hu_inter : u ∈ B ∩ tutteBag G O' := by
            rw [← hTD.edgeSep_inter_eq hOO']
            exact ⟨Set.mem_biUnion (self_mem_treeSide _ _ _) huIn, hu2⟩
          exact huB (Or.inl (hsubB hu_inter))
    · rcases huA with h | h
      · exact huIn (hA₀B h)
      · rcases Set.mem_iUnion₂.mp h with ⟨O', ⟨hOO', hsubA⟩, huR⟩
        have hsep := hTD.isSeparation_edgeSep hOO'
        have hu2 := (hR_eq_diff hOO').subset huR
        have hv2 : v ∈ (edgeSep (tutteTree G) (tutteBag G) O O').2 := by
          by_contra hnot
          have hv1 := (Set.mem_union _ _ _ |>.mp (hsep.1.symm ▸ Set.mem_univ v)).resolve_right hnot
          exact hsep.2 ⟨hv1, hnot⟩ hu2 hadj.symm
        by_cases hvIn : v ∈ B
        · have hv_inter : v ∈ B ∩ tutteBag G O' := by
            rw [← hTD.edgeSep_inter_eq hOO']
            exact ⟨Set.mem_biUnion (self_mem_treeSide _ _ _) hvIn, hv2⟩
          exact hvA (Or.inl (hsubA hv_inter))
        · exact hvA (Or.inr (Set.mem_biUnion ⟨hOO', hsubA⟩ ⟨hv2, hvIn⟩))
  refine ⟨A_G, B_G, ⟨⟨hAG_union, hno_edge⟩, ?_, ?_, ?_⟩, hAG_B, hBG_B,
    hAB_G_inter.trans hA₀B₀_inter⟩
  · rw [hAB_G_inter, hA₀B₀_inter, Subtype.val_injective.injOn.encard_image]; exact hAB.2.1
  · obtain ⟨a, haA, haB⟩ := hAB.2.2.1
    exact ⟨a.val, Or.inl ⟨a, haA, rfl⟩, fun h ↦ haB (by
      obtain ⟨b, hbB, hba⟩ := hBG_B.subset ⟨h, a.property⟩; exact Subtype.ext hba ▸ hbB)⟩
  · obtain ⟨b, hbB, hbA⟩ := hAB.2.2.2
    exact ⟨b.val, Or.inl ⟨b, hbB, rfl⟩, fun h ↦ hbA (by
      obtain ⟨a, haA, hab⟩ := hAG_B.subset ⟨h, b.property⟩; exact Subtype.ext hab ▸ haA)⟩

/-- Every infinite bag of `tutteTree G` has a 3-vertex-connected adhesion torso. -/
theorem isVertexConnected_three_adhesionTorso_of_infinite [G.LocallyFinite]
    (h2 : G.IsVertexConnected 2) (O : TutteNode G) (hinf : (tutteBag G O).Infinite) :
    (adhesionTorso G (tutteTree G) (tutteBag G) O).IsVertexConnected 3 := by
  classical
  let H := adhesionTorso G (tutteTree G) (tutteBag G) O
  let B := tutteBag G O
  have hTD := isTreeDecomposition_tutteTree h2
  have hcard4 : (4 : ENat) ≤ ENat.card B := by
    rw [ENat.card_coe_set_eq, hinf.encard_eq]; exact le_top
  have h2H : H.IsVertexConnected 2 :=
    isVertexConnected_two_adhesionTorso_tutteTree h2 O (by rw [hinf.encard_eq]; exact le_top)
  have hno_sep : ∀ A' B' : Set B, ¬ H.IsProperTwoSep A' B' := by
    intro A'₀ B'₀ hAB₀
    have hcrossH : ∀ A' B' : Set B, H.IsProperTwoSep A' B' →
        ∃ C' D' : Set B, H.IsProperTwoSep C' D' ∧ ¬ SepNested (A', B') (C', D') := by
      intro A' B' hAB
      obtain ⟨A_G, B_G, hABG, hAGB, hBGB, hABG_inter⟩ := lift_properTwoSep_tutteTorso h2 O hAB
      have hnotTot : (A_G, B_G) ∉ tutteSepSet G := by
        intro hmem
        by_cases hO : (A_G, B_G) ∈ O.val
        · obtain ⟨a, haA, haB⟩ := hAB.2.2.1
          obtain ⟨b, hbB', hba⟩ := hBGB.subset ⟨a.property (A_G, B_G) hO, a.property⟩
          exact haB (Subtype.ext hba ▸ hbB')
        · have hO' : (B_G, A_G) ∈ O.val :=
            (O.property.2.1 (B_G, A_G) (tutteSepSet_swap hmem)).mpr hO
          obtain ⟨b, hbB, hbA⟩ := hAB.2.2.2
          obtain ⟨a, haA', hab⟩ := hAGB.subset ⟨b.property (B_G, A_G) hO', b.property⟩
          exact hbA (Subtype.ext hab ▸ haA')
      have hcr_ex : ∃ C D : Set V, G.IsProperTwoSep C D ∧ ¬ SepNested (A_G, B_G) (C, D) := by
        by_contra h; push Not at h; exact hnotTot ⟨hABG, h⟩
      obtain ⟨C, D, hCD, hcr⟩ := hcr_ex
      have hdisj : Disjoint (A_G ∩ B_G) (C ∩ D) := by
        rcases h2.crossing_disjoint_or_eq hABG hCD hcr with hdj | heq
        · exact hdj
        · exfalso
          obtain ⟨⟨x₁, hx₁A, hx₁C⟩, ⟨x₂, hx₂A, hx₂D⟩, ⟨x₃, hx₃B, hx₃C⟩, -⟩ :=
            crossing_eq_sep_quadrants hABG hCD hcr heq
          have hx₁S : x₁ ∉ A_G ∩ B_G := fun hm ↦ hx₁A.2 hm.2
          have hx₂S : x₂ ∉ A_G ∩ B_G := fun hm ↦ hx₂A.2 hm.2
          have hx₃S : x₃ ∉ A_G ∩ B_G := fun hm ↦ hx₃B.2 hm.1
          let K₁ := G.componentComplMk hx₁S
          let K₂ := G.componentComplMk hx₂S
          let K₃ := G.componentComplMk hx₃S
          have hK₁₂ : K₁ ≠ K₂ := by
            intro h
            obtain ⟨p⟩ := ConnectedComponent.exact h
            let ι : G.induce (A_G ∩ B_G)ᶜ →g G := { toFun := Subtype.val, map_rel' := id }
            obtain ⟨z, hz, hzT⟩ :=
              hCD.1.exists_mem_inter_of_walk hx₁C.1 hx₂D.1 ((p.map ι).copy rfl rfl)
            rw [Walk.support_copy, Walk.support_map] at hz
            obtain ⟨z', -, rfl⟩ := List.mem_map.mp hz
            exact z'.property (heq.symm.subset hzT)
          have hK₁₃ : K₁ ≠ K₃ := fun h ↦ by
            have hx₃K : x₃ ∈ K₁.supp := by rw [h]; exact G.componentComplMk_mem hx₃S
            exact hx₃B.2 (hABG.1.componentCompl_subset_diff_left hx₁A hx₃K).1
          have hK₂₃ : K₂ ≠ K₃ := fun h ↦ by
            have hx₃K : x₃ ∈ K₂.supp := by rw [h]; exact G.componentComplMk_mem hx₃S
            exact hx₃B.2 (hABG.1.componentCompl_subset_diff_left hx₂A hx₃K).1
          have hKtot : ∀ K : G.ComponentCompl (A_G ∩ B_G),
              (K.supp ∪ (A_G ∩ B_G), K.suppᶜ) ∈ tutteSepSet G := fun K ↦
            h2.component_sep_totally_nested hABG.2.1 hK₁₂ hK₁₃ hK₂₃ K
          obtain ⟨a, haA, haB⟩ := hAB.2.2.1
          obtain ⟨b, hbB, hbA⟩ := hAB.2.2.2
          have haAG : a.val ∈ A_G \ B_G :=
            ⟨(hAGB.symm.subset ⟨a, haA, rfl⟩).1, fun h ↦ by
              obtain ⟨x, hxB, hxa⟩ :=
                  hBGB.subset ⟨h, a.property⟩; exact haB (Subtype.ext hxa ▸ hxB)⟩
          have hbBG : b.val ∈ B_G \ A_G :=
            ⟨(hBGB.symm.subset ⟨b, hbB, rfl⟩).1, fun h ↦ by
              obtain ⟨x, hxA, hxb⟩ :=
                  hAGB.subset ⟨h, b.property⟩; exact hbA (Subtype.ext hxb ▸ hxA)⟩
          have haS : a.val ∉ A_G ∩ B_G := fun hm ↦ haAG.2 hm.2
          let Ka := G.componentComplMk haS
          by_cases hKaO : (Ka.supp ∪ (A_G ∩ B_G), Ka.suppᶜ) ∈ O.val
          · exact (a.property _ hKaO) (G.componentComplMk_mem haS)
          · have hKaSwap : (Ka.suppᶜ, Ka.supp ∪ (A_G ∩ B_G)) ∈ O.val :=
              (O.property.2.1 _ (tutteSepSet_swap (hKtot Ka))).mpr hKaO
            have hbIn : b.val ∈ Ka.supp ∪ (A_G ∩ B_G) := b.property _ hKaSwap
            rcases hbIn with hbKa | hbS
            · exact hbBG.2 (hABG.1.componentCompl_subset_diff_left haAG hbKa).1
            · exact hbBG.2 hbS.1
      obtain ⟨⟨u, v, w, y, hSeq, hTeq, huCD, hvDC, hwAG, hyBG, -, -⟩, -⟩ :=
        h2.crossing_disjoint_sep_structure hABG hCD hcr hdisj
      have hSsubB : A_G ∩ B_G ⊆ B := by
        rw [hABG_inter]; rintro _ ⟨x, _, rfl⟩; exact x.property
      have huB : u ∈ B := hSsubB (hSeq ▸ Set.mem_insert u {v})
      have hvB : v ∈ B := hSsubB (hSeq ▸ Set.mem_insert_of_mem u (Set.mem_singleton v))
      have hm_CD : ∀ m ∈ O.val, (m.1 ∩ m.2 ⊆ C ∨ m.1 ∩ m.2 ⊆ D) ∧ C ∩ D ⊆ m.2 := by
        intro m hmO
        rcases (O.property.1 hmO).2 C D hCD with hle | hle | hle | hle
        · exact ⟨Or.inl (Set.inter_subset_left.trans hle.1), Set.inter_subset_right.trans hle.2⟩
        · exact ⟨Or.inr (Set.inter_subset_left.trans hle.1), Set.inter_subset_left.trans hle.2⟩
        · exact (hvDC.2 (hle.1 (hvB m hmO))).elim
        · exact (huCD.2 (hle.1 (huB m hmO))).elim
      have hTsubB : C ∩ D ⊆ B := fun z hz m hmO ↦ (hm_CD m hmO).2 hz
      have hwB : w ∈ B := hTsubB (hTeq ▸ Set.mem_insert w {y})
      have hyB : y ∈ B := hTsubB (hTeq ▸ Set.mem_insert_of_mem w (Set.mem_singleton y))
      let C' : Set B := {x : B | x.val ∈ C}
      let D' : Set B := {x : B | x.val ∈ D}
      have hCD'prop : H.IsProperTwoSep C' D' := by
        refine ⟨⟨?_, ?_⟩, ?_, ⟨⟨u, huB⟩, huCD⟩, ⟨⟨v, hvB⟩, hvDC⟩⟩
        · ext x; simp only [C', D', Set.mem_union, Set.mem_univ, iff_true]
          change x.val ∈ C ∨ x.val ∈ D
          exact Set.mem_union _ _ _ |>.mp (hCD.1.1.symm ▸ Set.mem_univ x.val)
        · intro x hx y' hy' hadj
          rw [adhesionTorso_adj] at hadj
          rcases hadj with hG | ⟨_, a, c, hac, hxac, hyac⟩
          · exact hCD.1.2 hx hy' hG
          · obtain ⟨O', hOO', hxO', hyO'⟩ :=
              hTD.exists_neighbor_adhesion hac x.property y'.property hxac hyac
            obtain ⟨m, hmO, hmO', heq⟩ := tutteTree_adj.mp hOO'
            have hadh_eq := adhesion_tutteTree_eq h2 hmO hmO' heq
            rcases (hm_CD m hmO).1 with hsubC | hsubD
            · exact hy'.2 (hsubC (hadh_eq ▸ hyO'))
            · exact hx.2 (hsubD (hadh_eq ▸ hxO'))
        · have hne_wy : (⟨w, hwB⟩ : B) ≠ ⟨y, hyB⟩ := fun h ↦ by
            have heq : w = y := congrArg Subtype.val h
            exact hyBG.2 (heq ▸ hwAG.1)
          have hinter_eq : C' ∩ D' = {⟨w, hwB⟩, ⟨y, hyB⟩} := by
            ext x; simp only [C', D', Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
              Set.mem_singleton_iff, Subtype.ext_iff]
            have h1 : x.val ∈ C ∩ D ↔ x.val = w ∨ x.val = y := by rw [hTeq]; rfl
            exact h1
          rw [hinter_eq, Set.encard_pair hne_wy]
      have huAB' : (⟨u, huB⟩ : B) ∈ A' ∩ B' := by
        obtain ⟨x, hx, hxu⟩ := hABG_inter.subset (hSeq ▸ Set.mem_insert u {v})
        exact (show x = ⟨u, huB⟩ from Subtype.ext hxu) ▸ hx
      have hvAB' : (⟨v, hvB⟩ : B) ∈ A' ∩ B' := by
        obtain ⟨x, hx, hxv⟩ :=
          hABG_inter.subset (hSeq ▸ Set.mem_insert_of_mem u (Set.mem_singleton v))
        exact (show x = ⟨v, hvB⟩ from Subtype.ext hxv) ▸ hx
      refine ⟨C', D', hCD'prop, fun hnest ↦ ?_⟩
      rcases hnest with hle | hle | hle | hle
      · exact hvDC.2 (hle.1 hvAB'.1)
      · exact huCD.2 (hle.1 huAB'.1)
      · exact hvDC.2 (hle.1 hvAB'.2)
      · exact huCD.2 (hle.1 huAB'.2)
    have hfinB : Finite B :=
      finite_of_forall_properTwoSep_crossed h2H hcard4 ⟨A'₀, B'₀, hAB₀⟩ hcrossH
    exact hinf (Set.finite_coe_iff.mp hfinB)
  rw [isVertexConnected_def]
  refine ⟨hcard4, fun u v ↦ ?_⟩
  rw [isVertexReachable_iff_exists_walk]
  intro S hS huS hvS
  by_cases hS2 : S.encard < 2
  · exact isVertexReachable_iff_exists_walk.mp ((isVertexConnected_def.mp h2H).2 u v) hS2 huS hvS
  · have hSeq2 : S.encard = 2 := by
      have hfinS : S.Finite := Set.encard_lt_top_iff.mp (hS.trans (ENat.natCast_lt_top 3))
      obtain ⟨n, hn⟩ := hfinS.exists_encard_eq_coe
      rw [hn] at hS hS2 ⊢; norm_cast at hS hS2 ⊢; omega
    by_contra hnowalk
    let K : H.ComponentCompl S := H.componentComplMk huS
    have hvnotK : v ∉ K.supp := by
      intro hvK
      obtain ⟨p⟩ := ConnectedComponent.exact (ComponentCompl.mem_supp_iff.mp hvK).2
      let ι : H.induce Sᶜ →g H := { toFun := Subtype.val, map_rel' := id }
      refine hnowalk ⟨(p.reverse.map ι).copy rfl rfl, fun z hz hzS ↦ ?_⟩
      rw [Walk.support_copy, Walk.support_map] at hz
      obtain ⟨z', -, rfl⟩ := List.mem_map.mp hz
      exact z'.property hzS
    have hKdisj : Disjoint K.supp S :=
      Set.disjoint_left.mpr fun x hxK hxS ↦ (ComponentCompl.mem_supp_iff.mp hxK).1 hxS
    have hinter : (K.supp ∪ S) ∩ K.suppᶜ = S := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      exact ⟨fun ⟨hx, hnot⟩ ↦ hx.resolve_left hnot,
        fun hx ↦ ⟨Or.inr hx, fun h ↦ hKdisj.le_bot ⟨h, hx⟩⟩⟩
    have hdiffL : (K.supp ∪ S) \ K.suppᶜ = K.supp := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, not_not]; tauto
    have hdiffR : K.suppᶜ \ (K.supp ∪ S) = (K.supp ∪ S)ᶜ := by
      ext x; simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union, not_or]; tauto
    refine hno_sep (K.supp ∪ S) K.suppᶜ ⟨⟨?_, ?_⟩, by rw [hinter]; exact hSeq2,
      ⟨u, hdiffL.symm ▸ H.componentComplMk_mem huS⟩,
      ⟨v, hdiffR.symm ▸ fun hm ↦ hm.elim hvnotK hvS⟩⟩
    · ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
    · intro x hx y hy hadj
      rw [hdiffL] at hx; rw [hdiffR] at hy
      have hxS : x ∉ S := (ComponentCompl.mem_supp_iff.mp hx).1
      have hyS : y ∉ S := fun hm ↦ hy (Or.inr hm)
      have hadj' : (H.induce Sᶜ).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hadj
      exact hy (Or.inl (ComponentCompl.mem_supp_iff.mpr
        ⟨hyS, (ConnectedComponent.sound hadj'.symm.reachable).trans
          (ComponentCompl.mem_supp_iff.mp hx).2⟩))

end TutteTorsoThreeConnected

section ReductionToThreeConnected

variable {V : Type u}

private lemma hasBoundedClosedWalkGenerator_of_twoConnected_forall_threeConnected_aux
    (G : SimpleGraph V) [G.LocallyFinite] (h2 : G.IsVertexConnected 2)
    (hplan : G.IsWagnerPlanar) (hqt : G.IsQuasiTransitive)
    (P : ∀ {W : Type u}, SimpleGraph W → Prop) (hP : P G)
    (hP_torso : ∀ O : TutteNode G, P G → P (adhesionTorso G (tutteTree G) (tutteBag G) O))
    (h3 : ∀ (W : Type u) (H : SimpleGraph W) [H.LocallyFinite],
      H.IsVertexConnected 3 → H.IsWagnerPlanar → H.IsQuasiTransitive → P H →
      H.HasBoundedClosedWalkGenerator) :
    G.HasBoundedClosedWalkGenerator := by
  classical
  have hconn : G.Connected := h2.connected (by decide)
  have hcan := isCanonicalTreeDecomposition_tutteTree h2
  have htight := hasTightEdgeSeparations_tutteTree h2
  have hadh := hasAdhesionLe_two_tutteTree h2
  have hfinFiber := hcan.1.finite_fiber_of_hasTightEdgeSeparations htight
  have hfinAdh : ∀ ⦃a c : TutteNode G⦄, (tutteTree G).Adj a c →
      (tutteBag G a ∩ tutteBag G c).Finite := fun _ _ h ↦ (hadh h).1
  have hneBag : ∀ O : TutteNode G, (tutteBag G O).Nonempty := tutteBag_nonempty h2
  obtain ⟨hTD, act, hiso, hequiv⟩ := hcan
  let _ : MulAction (G ≃g G) (TutteNode G) := act
  have : (tutteTree G).IsIsometricAction (G ≃g G) := hiso
  refine IsCanonicalTreeDecomposition.hasBoundedClosedWalkGenerator_of_adhesionTorso
    hconn hqt ⟨hTD, act, hiso, hequiv⟩ hfinFiber hfinAdh hneBag fun O ↦ ?_
  by_cases hfin : (tutteBag G O).Finite
  · have : Finite (tutteBag G O) := hfin.to_subtype
    exact hasBoundedClosedWalkGenerator_of_finite _
  · have hinf : (tutteBag G O).Infinite := hfin
    let _ : (adhesionTorso G (tutteTree G) (tutteBag G) O).LocallyFinite :=
      hTD.locallyFiniteAdhesionTorso hfinFiber hfinAdh O
    have h3O : (adhesionTorso G (tutteTree G) (tutteBag G) O).IsVertexConnected 3 :=
      isVertexConnected_three_adhesionTorso_of_infinite h2 O hinf
    have hqtO : (adhesionTorso G (tutteTree G) (tutteBag G) O).IsQuasiTransitive :=
      IsCanonicalTreeDecomposition.isQuasiTransitive_adhesionTorso hqt hequiv hfinFiber O
    have hminO : IsMinor (adhesionTorso G (tutteTree G) (tutteBag G) O) G :=
      hTD.isMinor_adhesionTorso_of_adhesion_le_two htight hfinAdh (fun _ _ h ↦ (hadh h).2) O
    have hplanO : (adhesionTorso G (tutteTree G) (tutteBag G) O).IsWagnerPlanar :=
      hplan.of_isMinor hminO
    exact h3 (tutteBag G O) (adhesionTorso G (tutteTree G) (tutteBag G) O)
      h3O hplanO hqtO (hP_torso O hP)

/-- **Reduction to 3-vertex-connected graphs (general case)**: to prove
`HasBoundedClosedWalkGenerator` for a locally finite, quasi-transitive, Wagner-planar graph `G`,
it suffices to prove it for every 3-vertex-connected, locally finite, quasi-transitive,
Wagner-planar graph in the same universe. -/
theorem hasBoundedClosedWalkGenerator_of_forall_threeConnected (G : SimpleGraph V)
    [G.LocallyFinite] (hplan : G.IsWagnerPlanar) (hqt : G.IsQuasiTransitive)
    (h3 : ∀ (W : Type u) (H : SimpleGraph W) [H.LocallyFinite],
      H.IsVertexConnected 3 → H.IsWagnerPlanar → H.IsQuasiTransitive →
      H.HasBoundedClosedWalkGenerator) :
    G.HasBoundedClosedWalkGenerator :=
  hasBoundedClosedWalkGenerator_of_forall_twoConnected G hplan hqt fun _ H _ h2H hp hq ↦
    hasBoundedClosedWalkGenerator_of_twoConnected_forall_threeConnected_aux H h2H hp hq
      (fun _ ↦ True) trivial (fun _ _ ↦ trivial)
      (fun W' H' _ h3' hp' hq' _ ↦ h3 W' H' h3' hp' hq')

/-- **Reduction to 3-vertex-connected graphs (at-most-one-end case)**: preserves `HasAtMostOneEnd`
through connected components, block-cut bags, and Tutte adhesion torsos. -/
theorem hasBoundedClosedWalkGenerator_of_forall_threeConnected_oneEnd (G : SimpleGraph V)
    [G.LocallyFinite] (hplan : G.IsWagnerPlanar) (hqt : G.IsQuasiTransitive)
    (h1 : G.HasAtMostOneEnd)
    (h3 : ∀ (W : Type u) (H : SimpleGraph W) [H.LocallyFinite],
      H.IsVertexConnected 3 → H.IsWagnerPlanar → H.IsQuasiTransitive →
      H.HasAtMostOneEnd → H.HasBoundedClosedWalkGenerator) :
    G.HasBoundedClosedWalkGenerator :=
  hasBoundedClosedWalkGenerator_of_forall_twoConnected_oneEnd G hplan hqt h1
    fun _ H _ h2H hp hq h1H ↦
      hasBoundedClosedWalkGenerator_of_twoConnected_forall_threeConnected_aux H h2H hp hq
        (fun K ↦ K.HasAtMostOneEnd) h1H
        (fun O h ↦ (isTreeDecomposition_tutteTree h2H).hasAtMostOneEnd_adhesionTorso
          (hasTightEdgeSeparations_tutteTree h2H) h O)
        h3

end ReductionToThreeConnected

end SimpleGraph
