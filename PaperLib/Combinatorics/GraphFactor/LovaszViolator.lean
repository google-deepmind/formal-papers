module

public import PaperLib.Combinatorics.GraphFactor.LovaszGadget

import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic.Linarith

/-!
# Minimal Tutte Violator Reduction for Lovász's Gadget Graph

This module establishes the general `SimpleGraph` Tutte-violator vertex-removal lemma when a
deleted vertex touches at most two components, and applies it to extract a cleanly partitioned
(reduced) Tutte violator of `Graph.lovaszGadgetGraph` whenever a Tutte violator exists.

## Main declarations

* `SimpleGraph.isTutteViolator_sdiff_singleton_of_ncard_neighborComponents_le_two`: removing a
  vertex `u ∈ U` whose neighbors in `H - U` meet at most `2` components preserves
  `SimpleGraph.IsTutteViolator`.
* `SimpleGraph.isTutteViolator_sdiff_singleton_of_neighborComponents_subset`: `Finset`-bounded
  form for at most `2` neighboring components of `u` in `H - U`.
* `SimpleGraph.isTutteViolator_sdiff_singleton_of_no_adj`: removing an isolated-from-survivors
  vertex `u ∈ U` preserves `SimpleGraph.IsTutteViolator`.
* `Graph.exists_reduced_lovaszGadget_tutteViolator`: if `Graph.lovaszGadgetGraph G o g f` admits
  any Tutte violator, then it admits a Tutte violator `U` such that at every vertex `v : V(G)`,
  either `lovaszGadgetFiber g f v ⊆ U` (disjoint from darts), `lovaszGadgetDarts o g f v ⊆ U`
  (disjoint from fiber), or `U` is disjoint from both fiber and darts.

## References

* Mateja Šajna, Andrew Wagner, *$\ell$-covering $k$-hypergraphs are quasi-eulerian*,
  arXiv:2101.11165 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Function

universe u v

/-! ### General SimpleGraph Tutte Violator Reduction -/

namespace SimpleGraph

section ViolatorReduction

private theorem ncard_biUnion_finset_vert {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

/-- Removing a vertex `u ∈ U` whose neighbors in `H - U` touch at most two connected components of
`H - U` preserves `SimpleGraph.IsTutteViolator`. -/
theorem isTutteViolator_sdiff_singleton_of_ncard_neighborComponents_le_two
    {V : Type*} [Finite V] {H : SimpleGraph V} {U : Set V} {u : V}
    (hU : H.IsTutteViolator U) (hu : u ∈ U)
    (hneig : {K : ((⊤ : H.Subgraph).deleteVerts U).coe.ConnectedComponent |
      ∃ w ∈ K.supp, H.Adj u w.val}.ncard ≤ 2) :
    H.IsTutteViolator (U \ {u}) := by
  classical
  let U' : Set V := U \ {u}
  let HU := ((⊤ : H.Subgraph).deleteVerts U).coe
  let HU' := ((⊤ : H.Subgraph).deleteVerts U').coe
  let u' : ((⊤ : H.Subgraph).deleteVerts U').verts := ⟨u, Set.mem_univ _, fun h ↦ h.2 rfl⟩
  let Ku : HU'.ConnectedComponent := HU'.connectedComponentMk u'
  let 𝒩 : Set HU.ConnectedComponent := {K | ∃ w ∈ K.supp, H.Adj u w.val}
  let ι : ((⊤ : H.Subgraph).deleteVerts U).verts →
      ((⊤ : H.Subgraph).deleteVerts U').verts :=
    fun w ↦ ⟨w.val, Set.mem_univ _, fun h ↦ w.property.2 h.1⟩
  have hι_inj : Function.Injective ι :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : ((⊤ : H.Subgraph).deleteVerts U').verts ↦ z.val) h)
  have hι_ne : ∀ w, ι w ≠ u' := fun w h ↦ w.property.2 (congrArg Subtype.val h ▸ hu)
  let ι_hom : HU →g HU' :=
    { toFun := ι
      map_rel' {a b} hab := by
        change ((⊤ : H.Subgraph).deleteVerts U).Adj a.val b.val at hab
        rw [Subgraph.deleteVerts_adj] at hab
        change ((⊤ : H.Subgraph).deleteVerts U').Adj a.val b.val
        rw [Subgraph.deleteVerts_adj]
        exact ⟨trivial, fun h ↦ a.property.2 h.1, trivial, fun h ↦ b.property.2 h.1, hab.2.2.2.2⟩ }
  let f : HU.ConnectedComponent → HU'.ConnectedComponent := ConnectedComponent.map ι_hom
  have hf_mk : ∀ w : ((⊤ : H.Subgraph).deleteVerts U).verts,
      f (HU.connectedComponentMk w) = HU'.connectedComponentMk (ι w) := fun _ ↦ rfl
  have hhit_u : ∀ {a z : ((⊤ : H.Subgraph).deleteVerts U').verts} (q : HU'.Walk a z),
      z = u' → ∀ (ha : a.val ∉ U), ∃ w : ((⊤ : H.Subgraph).deleteVerts U).verts,
        HU.Reachable ⟨a.val, Set.mem_univ _, ha⟩ w ∧ H.Adj u w.val := by
    intro a z q hz ha
    induction q with
    | nil =>
      subst hz
      exact absurd hu ha
    | @cons a b c hadj tail ih =>
      subst hz
      have hadj' : ((⊤ : H.Subgraph).deleteVerts U').Adj a.val b.val := hadj
      rw [Subgraph.deleteVerts_adj] at hadj'
      by_cases hb : b = u'
      · refine ⟨⟨a.val, Set.mem_univ _, ha⟩, Reachable.refl _, ?_⟩
        have hba : b.val = u := congrArg Subtype.val hb
        rw [← hba]
        exact hadj'.2.2.2.2.symm
      · have hbU : b.val ∉ U := fun hb_mem ↦ b.property.2 ⟨hb_mem, fun h ↦ hb (Subtype.ext h)⟩
        obtain ⟨w, hreach, hadj_uw⟩ := ih rfl hbU
        have hadjU : HU.Adj ⟨a.val, Set.mem_univ _, ha⟩ ⟨b.val, Set.mem_univ _, hbU⟩ := by
          change ((⊤ : H.Subgraph).deleteVerts U).Adj a.val b.val
          rw [Subgraph.deleteVerts_adj]
          exact ⟨trivial, ha, trivial, hbU, hadj'.2.2.2.2⟩
        exact ⟨w, hadjU.reachable.trans hreach, hadj_uw⟩
  have hf_eq_Ku : ∀ K : HU.ConnectedComponent, f K = Ku ↔ K ∈ 𝒩 := by
    intro K
    refine K.ind (fun x ↦ ?_)
    constructor
    · intro hfx
      have hreach' : HU'.Reachable (ι x) u' :=
        ConnectedComponent.exact (by simpa only [hf_mk] using hfx)
      obtain ⟨q⟩ := hreach'
      obtain ⟨w, hreach, hadj_uw⟩ := hhit_u q rfl x.property.2
      exact ⟨w, (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.sound hreach.symm), hadj_uw⟩
    · rintro ⟨w, hw, hadj_uw⟩
      have hxw : HU.Reachable x w :=
        (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hw)).symm
      have hadj_wu : HU'.Adj (ι w) u' := by
        change ((⊤ : H.Subgraph).deleteVerts U').Adj w.val u
        rw [Subgraph.deleteVerts_adj]
        exact ⟨trivial, fun h ↦ w.property.2 h.1, trivial, fun h ↦ h.2 rfl, hadj_uw.symm⟩
      exact ConnectedComponent.sound ((hxw.map ι_hom).trans hadj_wu.reachable)
  have hwalk_lift : ∀ {a b : ((⊤ : H.Subgraph).deleteVerts U').verts} (q : HU'.Walk a b),
      u' ∉ q.support → ∃ ha : a.val ∉ U, ∃ hb : b.val ∉ U,
        HU.Reachable ⟨a.val, Set.mem_univ _, ha⟩ ⟨b.val, Set.mem_univ _, hb⟩ := by
    intro a b q hq
    induction q with
    | nil =>
      rename_i x
      have hxU : x.val ∉ U := fun hx ↦ x.property.2 ⟨hx, fun h ↦ hq (by
        have heq : x = u' := Subtype.ext h
        rw [heq]; exact Walk.start_mem_support _)⟩
      exact ⟨hxU, hxU, Reachable.refl _⟩
    | @cons a b c hadj tail ih =>
      have hau' : a ≠ u' := fun h ↦ hq (h ▸ Walk.start_mem_support _)
      obtain ⟨hbU, hcU, hreach⟩ := ih (fun h ↦ hq (List.mem_cons_of_mem _ h))
      have haU : a.val ∉ U := fun ha ↦ a.property.2 ⟨ha, fun h ↦ hau' (Subtype.ext h)⟩
      have hadjU : HU.Adj ⟨a.val, Set.mem_univ _, haU⟩ ⟨b.val, Set.mem_univ _, hbU⟩ := by
        change ((⊤ : H.Subgraph).deleteVerts U').Adj a.val b.val at hadj
        rw [Subgraph.deleteVerts_adj] at hadj
        change ((⊤ : H.Subgraph).deleteVerts U).Adj a.val b.val
        rw [Subgraph.deleteVerts_adj]
        exact ⟨trivial, haU, trivial, hbU, hadj.2.2.2.2⟩
      exact ⟨haU, hcU, hadjU.reachable.trans hreach⟩
  have hsupp_of_notMem : ∀ {K : HU.ConnectedComponent}, K ∉ 𝒩 → (f K).supp = ι '' K.supp := by
    intro K hK
    ext y
    constructor
    · intro hy
      obtain ⟨x₀, hx₀⟩ := ConnectedComponent.nonempty_supp K
      have hyu' : y ≠ u' := fun hyu ↦ hK ((hf_eq_Ku K).mp (by
        have hyK : HU'.connectedComponentMk y = f K := (ConnectedComponent.mem_supp_iff _ _).mp hy
        rw [← hyK, hyu]))
      have hKx₀ : HU.connectedComponentMk x₀ = K := (ConnectedComponent.mem_supp_iff _ _).mp hx₀
      have hreach' : HU'.Reachable (ι x₀) y := by
        have hyK : HU'.connectedComponentMk y = f K := (ConnectedComponent.mem_supp_iff _ _).mp hy
        have hxK : HU'.connectedComponentMk (ι x₀) = f K := by rw [← hf_mk, hKx₀]
        exact ConnectedComponent.exact (hxK.trans hyK.symm)
      obtain ⟨q⟩ := hreach'
      have hno_u' : u' ∉ q.support := fun hmem ↦ hK ((hf_eq_Ku K).mp (by
        rw [← hKx₀, hf_mk]
        exact ConnectedComponent.sound (Walk.reachable_of_mem_support
          (Walk.start_mem_support q) hmem)))
      obtain ⟨hx₀U, hyU, hreach⟩ := hwalk_lift q hno_u'
      refine ⟨⟨y.val, Set.mem_univ _, hyU⟩, ?_, Subtype.ext rfl⟩
      rw [ConnectedComponent.mem_supp_iff, ← hKx₀]
      exact ConnectedComponent.sound hreach.symm
    · rintro ⟨x, hx, rfl⟩
      rw [ConnectedComponent.mem_supp_iff, ← hf_mk,
        (ConnectedComponent.mem_supp_iff _ _).mp hx]
  have hf_inj : Set.InjOn f 𝒩ᶜ := by
    intro K₁ hK₁ K₂ hK₂ hf_eq
    obtain ⟨x, hx⟩ := ConnectedComponent.nonempty_supp K₁
    have hx₂ : ι x ∈ (f K₂).supp := by
      rw [← hf_eq, hsupp_of_notMem hK₁]
      exact ⟨x, hx, rfl⟩
    rw [hsupp_of_notMem hK₂] at hx₂
    obtain ⟨x', hx', hxx'⟩ := hx₂
    have heq : x' = x := hι_inj hxx'
    exact ConnectedComponent.eq_of_common_vertex hx (heq ▸ hx')
  have hodd_image : f '' (HU.oddComponents \ 𝒩) = HU'.oddComponents \ {Ku} := by
    ext K'
    constructor
    · rintro ⟨K, ⟨hKodd, hKnot⟩, rfl⟩
      refine ⟨?_, fun hKu ↦ hKnot ((hf_eq_Ku K).mp hKu)⟩
      change Odd (f K).supp.ncard
      rw [hsupp_of_notMem hKnot, Set.ncard_image_of_injective _ hι_inj]
      exact hKodd
    · rintro ⟨hK'odd, hK'ne⟩
      obtain ⟨y, hy⟩ := ConnectedComponent.nonempty_supp K'
      have hyu' : y ≠ u' := fun hyu ↦ hK'ne (by
        have := (ConnectedComponent.mem_supp_iff K' y).mp hy
        rw [← this, hyu]
        exact Set.mem_singleton _)
      have hyU : y.val ∉ U := fun hy_mem ↦ y.property.2 ⟨hy_mem, fun h ↦ hyu' (Subtype.ext h)⟩
      let x : ((⊤ : H.Subgraph).deleteVerts U).verts := ⟨y.val, Set.mem_univ _, hyU⟩
      let K : HU.ConnectedComponent := HU.connectedComponentMk x
      have hfK : f K = K' := by
        rw [hf_mk]
        exact (ConnectedComponent.mem_supp_iff K' y).mp hy
      have hKnot : K ∉ 𝒩 := fun hK ↦ hK'ne (hfK.symm.trans ((hf_eq_Ku K).mpr hK))
      refine ⟨K, ⟨?_, hKnot⟩, hfK⟩
      change Odd K.supp.ncard
      rw [← Set.ncard_image_of_injective K.supp hι_inj, ← hsupp_of_notMem hKnot, hfK]
      exact hK'odd
  have hodd_sdiff_eq : (HU'.oddComponents \ {Ku}).ncard = (HU.oddComponents \ 𝒩).ncard := by
    rw [← hodd_image]
    exact (hf_inj.mono (fun _ (h : _ ∈ HU.oddComponents \ 𝒩) ↦ h.2)).ncard_image
  have h𝒩_fin : 𝒩.Finite := Set.toFinite 𝒩
  have hKu_supp : Ku.supp = insert u' (⋃ K ∈ 𝒩, ι '' K.supp) := by
    ext y
    constructor
    · intro hy
      by_cases hyu' : y = u'
      · exact .inl hyu'
      · refine .inr ?_
        have hyU : y.val ∉ U := fun hy_mem ↦ y.property.2 ⟨hy_mem, fun h ↦ hyu' (Subtype.ext h)⟩
        let x : ((⊤ : H.Subgraph).deleteVerts U).verts := ⟨y.val, Set.mem_univ _, hyU⟩
        let K : HU.ConnectedComponent := HU.connectedComponentMk x
        have hfK : f K = Ku := by
          rw [hf_mk]
          exact (ConnectedComponent.mem_supp_iff Ku y).mp hy
        exact Set.mem_iUnion₂.mpr ⟨K, (hf_eq_Ku K).mp hfK, x,
          (ConnectedComponent.mem_supp_iff K x).mpr rfl, rfl⟩
    · rintro (rfl | hy)
      · exact (ConnectedComponent.mem_supp_iff Ku u').mpr rfl
      · obtain ⟨K, hK, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hy
        rw [ConnectedComponent.mem_supp_iff, ← hf_mk,
          (ConnectedComponent.mem_supp_iff K x).mp hx, (hf_eq_Ku K).mpr hK]
  have hunion_eq : (⋃ K ∈ 𝒩, ι '' K.supp) = ⋃ K ∈ h𝒩_fin.toFinset, ι '' K.supp := by
    ext y
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
  have hdisj_K : (h𝒩_fin.toFinset : Set HU.ConnectedComponent).PairwiseDisjoint
      fun K ↦ ι '' K.supp := by
    intro K₁ _ K₂ _ hne
    exact Set.disjoint_image_of_injective hι_inj (pairwise_disjoint_supp_connectedComponent _ hne)
  have hnotMem_u' : u' ∉ ⋃ K ∈ h𝒩_fin.toFinset, ι '' K.supp := by
    rintro hy
    obtain ⟨K, -, x, -, hx⟩ := Set.mem_iUnion₂.mp hy
    exact hι_ne x hx
  have hKu_card : Ku.supp.ncard = 1 + ∑ K ∈ h𝒩_fin.toFinset, K.supp.ncard := by
    rw [hKu_supp, hunion_eq,
      Set.ncard_insert_of_notMem hnotMem_u' (h𝒩_fin.toFinset.finite_toSet.biUnion
        fun _ _ ↦ Set.toFinite _),
      ncard_biUnion_finset_vert h𝒩_fin.toFinset _ hdisj_K (fun _ _ ↦ Set.toFinite _),
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun K _ ↦ Set.ncard_image_of_injective K.supp hι_inj
  let S_odd := h𝒩_fin.toFinset.filter (fun K ↦ Odd K.supp.ncard)
  have hS_odd_card : S_odd.card = (HU.oddComponents ∩ 𝒩).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext K
    simp only [S_odd, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
      Set.mem_inter_iff, oddComponents, Set.mem_ofPred_eq, and_comm]
  have hS_odd_le : S_odd.card ≤ 2 := by
    rw [hS_odd_card]
    exact (Set.ncard_le_ncard Set.inter_subset_right h𝒩_fin).trans hneig
  have hKu_odd_iff : Ku ∈ HU'.oddComponents ↔ Even S_odd.card := by
    change Odd Ku.supp.ncard ↔ Even S_odd.card
    rw [hKu_card, Nat.odd_add, ← Nat.not_odd_iff_even, Finset.odd_sum_iff_odd_card_odd]
    simp only [S_odd, odd_one, true_iff, Nat.not_odd_iff_even]
  have hsplitU : (HU.oddComponents ∩ 𝒩).ncard + (HU.oddComponents \ 𝒩).ncard =
      HU.oddComponents.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard HU.oddComponents 𝒩 (Set.toFinite _)
  have hocc_bound : HU.oddComponents.ncard ≤ HU'.oddComponents.ncard + 1 := by
    by_cases hKu_mem : Ku ∈ HU'.oddComponents
    · have hadd : (HU'.oddComponents \ {Ku}).ncard + 1 = HU'.oddComponents.ncard :=
        Set.ncard_sdiff_singleton_add_one hKu_mem (Set.toFinite _)
      have hS_even : Even S_odd.card := hKu_odd_iff.mp hKu_mem
      have hS_le : S_odd.card ≤ 2 := hS_odd_le
      have h_even_cases : S_odd.card = 0 ∨ S_odd.card = 2 := by
        obtain ⟨r, hr⟩ := hS_even
        omega
      rw [← hadd, hodd_sdiff_eq]
      omega
    · have hsub : HU'.oddComponents \ {Ku} = HU'.oddComponents :=
        Set.sdiff_singleton_eq_self hKu_mem
      have hS_odd : Odd S_odd.card := Nat.not_even_iff_odd.mp fun he ↦ hKu_mem (hKu_odd_iff.mpr he)
      have hS_eq : S_odd.card = 1 := by
        obtain ⟨r, hr⟩ := hS_odd
        omega
      rw [← hsub, hodd_sdiff_eq]
      omega
  have hU_card : U'.ncard + 1 = U.ncard :=
    Set.ncard_sdiff_singleton_add_one hu (Set.toFinite U)
  change U'.ncard < HU'.oddComponents.ncard
  change U.ncard < HU.oddComponents.ncard at hU
  omega

/-- Removing a vertex `u ∈ U` whose neighbors in `H - U` lie inside a `Finset s` of at most two
components of `H - U` preserves `SimpleGraph.IsTutteViolator`. -/
theorem isTutteViolator_sdiff_singleton_of_neighborComponents_subset
    {V : Type*} [Finite V] {H : SimpleGraph V} {U : Set V} {u : V}
    (hU : H.IsTutteViolator U) (hu : u ∈ U)
    {s : Finset ((⊤ : H.Subgraph).deleteVerts U).coe.ConnectedComponent}
    (hs : s.card ≤ 2)
    (hmem : ∀ w : ((⊤ : H.Subgraph).deleteVerts U).verts, H.Adj u w.val →
      ((⊤ : H.Subgraph).deleteVerts U).coe.connectedComponentMk w ∈ s) :
    H.IsTutteViolator (U \ {u}) := by
  refine isTutteViolator_sdiff_singleton_of_ncard_neighborComponents_le_two hU hu ?_
  have hsub : {K : ((⊤ : H.Subgraph).deleteVerts U).coe.ConnectedComponent |
      ∃ w ∈ K.supp, H.Adj u w.val} ⊆ (s : Set _) := by
    rintro K ⟨w, hw, hadj⟩
    have hK : ((⊤ : H.Subgraph).deleteVerts U).coe.connectedComponentMk w = K :=
      (ConnectedComponent.mem_supp_iff K w).mp hw
    simpa only [Finset.mem_coe, hK] using hmem w hadj
  have hle := Set.ncard_le_ncard hsub s.finite_toSet
  rw [Set.ncard_coe_finset] at hle
  exact hle.trans hs

/-- Removing a vertex `u ∈ U` with no neighbors in `H - U` preserves `SimpleGraph.IsTutteViolator`.
-/
theorem isTutteViolator_sdiff_singleton_of_no_adj
    {V : Type*} [Finite V] {H : SimpleGraph V} {U : Set V} {u : V}
    (hU : H.IsTutteViolator U) (hu : u ∈ U)
    (hno : ∀ w : ((⊤ : H.Subgraph).deleteVerts U).verts, ¬ H.Adj u w.val) :
    H.IsTutteViolator (U \ {u}) :=
  isTutteViolator_sdiff_singleton_of_neighborComponents_subset hU hu
    (s := ∅) (by simp) (fun w hw ↦ (hno w hw).elim)

end ViolatorReduction

end SimpleGraph

/-! ### Reduced Tutte Violators of Lovász's Gadget Graph -/

namespace Graph

section LovaszViolator

variable {α : Type u} {β : Type v}

private theorem fiber_darts_connected_of_nonempty {G : Graph α β} {o : G.Orientation}
    {g f : V(G) → ℕ} {U : Set (LovaszGadgetVert G g f)} {v : V(G)}
    {a : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts U).verts}
    {d' : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts U).verts}
    (ha : a.val ∈ G.lovaszGadgetFiber g f v) (hd' : d'.val ∈ G.lovaszGadgetDarts o g f v) :
    ∀ w : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts U).verts,
      (w.val ∈ G.lovaszGadgetFiber g f v ∨ w.val ∈ G.lovaszGadgetDarts o g f v) →
      ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts U).coe.connectedComponentMk w =
        ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts U).coe.connectedComponentMk a := by
  classical
  let Gstar := lovaszGadgetGraph G o g f
  let HU := ((⊤ : Gstar.Subgraph).deleteVerts U).coe
  obtain ⟨pa, hpa⟩ := (mem_lovaszGadgetFiber_iff G g f v a.val).mp ha
  obtain ⟨ed', hed'1, hed'2⟩ := (mem_lovaszGadgetDarts_iff G o g f v d'.val).mp hd'
  have had' : HU.Adj a d' := by
    change ((⊤ : Gstar.Subgraph).deleteVerts U).Adj a.val d'.val
    rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
    refine ⟨trivial, a.property.2, trivial, d'.property.2, ?_⟩
    rw [hpa, hed'1, lovaszGadgetGraph_adj_inl_inr]
    exact hed'2
  intro w hw
  rcases hw with hwF | hwD
  · obtain ⟨pw, hpw⟩ := (mem_lovaszGadgetFiber_iff G g f v w.val).mp hwF
    have hwd' : HU.Adj w d' := by
      change ((⊤ : Gstar.Subgraph).deleteVerts U).Adj w.val d'.val
      rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
      refine ⟨trivial, w.property.2, trivial, d'.property.2, ?_⟩
      rw [hpw, hed'1, lovaszGadgetGraph_adj_inl_inr]
      exact hed'2
    exact SimpleGraph.ConnectedComponent.sound (hwd'.reachable.trans had'.symm.reachable)
  · obtain ⟨ew, hew, hed⟩ := (mem_lovaszGadgetDarts_iff G o g f v w.val).mp hwD
    have haw : HU.Adj a w := by
      change ((⊤ : Gstar.Subgraph).deleteVerts U).Adj a.val w.val
      rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
      refine ⟨trivial, a.property.2, trivial, w.property.2, ?_⟩
      rw [hpa, hew, lovaszGadgetGraph_adj_inl_inr]
      exact hed
    exact SimpleGraph.ConnectedComponent.sound haw.symm.reachable

private theorem disjoint_darts_of_fiber_subset_minimal {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {o : G.Orientation} {g f : V(G) → ℕ} {U : Set (LovaszGadgetVert G g f)}
    (hU : (lovaszGadgetGraph G o g f).IsTutteViolator U)
    (hmin : ∀ U', (lovaszGadgetGraph G o g f).IsTutteViolator U' → U.ncard ≤ U'.ncard)
    {v : V(G)} (hsub : G.lovaszGadgetFiber g f v ⊆ U) :
    Disjoint U (G.lovaszGadgetDarts o g f v) := by
  classical
  rw [Set.disjoint_left]
  intro u huU huD
  obtain ⟨d, rfl, hd⟩ := (mem_lovaszGadgetDarts_iff G o g f v u).mp huD
  let Gstar := lovaszGadgetGraph G o g f
  let HU := ((⊤ : Gstar.Subgraph).deleteVerts U).coe
  let opp : LovaszGadgetVert G g f := .inr (lovaszGadgetDartSymm d)
  let s : Finset HU.ConnectedComponent :=
    if h : opp ∈ ((⊤ : Gstar.Subgraph).deleteVerts U).verts then
      {HU.connectedComponentMk ⟨opp, h⟩}
    else ∅
  have hs : s.card ≤ 2 := by
    dsimp only [s]
    split_ifs <;> simp
  have hmem : ∀ w : ((⊤ : Gstar.Subgraph).deleteVerts U).verts,
      Gstar.Adj (.inr d) w.val → HU.connectedComponentMk w ∈ s := by
    intro w hadj
    cases hw : w.val with
    | inl p =>
      rcases p with ⟨vp, ap⟩
      have hp : vp = v := by
        have := (lovaszGadgetGraph_adj_inr_inl G o g f d ⟨vp, ap⟩).mp (hw ▸ hadj)
        exact hd ▸ this.symm
      subst hp
      have hp_mem : w.val ∈ G.lovaszGadgetFiber g f vp := by
        rw [hw, mem_lovaszGadgetFiber_iff]
        exact ⟨ap, rfl⟩
      exact (w.property.2 (hsub hp_mem)).elim
    | inr d₂ =>
      have hd₂ : d₂ = lovaszGadgetDartSymm d :=
        (lovaszGadgetGraph_adj_inr_inr G o g f d d₂).mp (hw ▸ hadj)
      have hw_opp : w.val = opp := hw.trans (by rw [hd₂])
      have hopp : opp ∈ ((⊤ : Gstar.Subgraph).deleteVerts U).verts := hw_opp ▸ w.property
      have hweq : w = ⟨opp, hopp⟩ := Subtype.ext hw_opp
      simp only [s, hopp, ↓reduceDIte, Finset.mem_singleton, hweq]
  have hU' := SimpleGraph.isTutteViolator_sdiff_singleton_of_neighborComponents_subset
    hU huU hs hmem
  have hle := hmin (U \ {.inr d}) hU'
  have hdec := Set.ncard_sdiff_singleton_add_one huU (Set.toFinite U)
  omega

private theorem disjoint_fiber_of_darts_subset_minimal {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {o : G.Orientation} {g f : V(G) → ℕ} {U : Set (LovaszGadgetVert G g f)}
    (hU : (lovaszGadgetGraph G o g f).IsTutteViolator U)
    (hmin : ∀ U', (lovaszGadgetGraph G o g f).IsTutteViolator U' → U.ncard ≤ U'.ncard)
    {v : V(G)} (hsub : G.lovaszGadgetDarts o g f v ⊆ U) :
    Disjoint U (G.lovaszGadgetFiber g f v) := by
  classical
  rw [Set.disjoint_left]
  intro u huU huF
  obtain ⟨a, rfl⟩ := (mem_lovaszGadgetFiber_iff G g f v u).mp huF
  let Gstar := lovaszGadgetGraph G o g f
  let HU := ((⊤ : Gstar.Subgraph).deleteVerts U).coe
  rcases a with i | j
  · have hno : ∀ w : ((⊤ : Gstar.Subgraph).deleteVerts U).verts,
        ¬ Gstar.Adj (.inl ⟨v, .inl i⟩) w.val := by
      intro w hadj
      cases hw : w.val with
      | inl q =>
        have h' := (lovaszGadgetGraph_adj_inl_inl G o g f ⟨v, .inl i⟩ q).mp (hw ▸ hadj)
        simp at h'
      | inr d =>
        have hd : lovaszGadgetDartVert o d = v :=
          (lovaszGadgetGraph_adj_inl_inr G o g f ⟨v, .inl i⟩ d).mp (hw ▸ hadj)
        exact w.property.2 (hsub (hw ▸ (mem_lovaszGadgetDarts_iff G o g f v
            (.inr d)).mpr ⟨d, rfl, hd⟩))
    have hU' := SimpleGraph.isTutteViolator_sdiff_singleton_of_no_adj hU huU hno
    have hle := hmin (U \ {.inl ⟨v, .inl i⟩}) hU'
    have hdec := Set.ncard_sdiff_singleton_add_one huU (Set.toFinite U)
    omega
  · let P_rem : Set ((⊤ : Gstar.Subgraph).deleteVerts U).verts :=
      {w | ∃ k : Fin (f v - g v), w.val = .inl ⟨v, .inr k⟩}
    rcases P_rem.eq_empty_or_nonempty with hrem_empty | ⟨p₀, hp₀⟩
    · have hno : ∀ w : ((⊤ : Gstar.Subgraph).deleteVerts U).verts,
          ¬ Gstar.Adj (.inl ⟨v, .inr j⟩) w.val := by
        intro w hadj
        cases hw : w.val with
        | inl q =>
          have h' := (lovaszGadgetGraph_adj_inl_inl G o g f ⟨v, .inr j⟩ q).mp (hw ▸ hadj)
          rcases q with ⟨vq, aq⟩
          cases aq with
          | inl iq => simp at h'
          | inr kq =>
            have hvq : vq = v := h'.1.symm
            subst hvq
            have hwP : w ∈ P_rem := ⟨kq, hw⟩
            rw [hrem_empty] at hwP
            exact hwP
        | inr d =>
          have hd : lovaszGadgetDartVert o d = v :=
            (lovaszGadgetGraph_adj_inl_inr G o g f ⟨v, .inr j⟩ d).mp (hw ▸ hadj)
          exact w.property.2 (hsub (hw ▸ (mem_lovaszGadgetDarts_iff G o g f v
              (.inr d)).mpr ⟨d, rfl, hd⟩))
      have hU' := SimpleGraph.isTutteViolator_sdiff_singleton_of_no_adj hU huU hno
      have hle := hmin (U \ {.inl ⟨v, .inr j⟩}) hU'
      have hdec := Set.ncard_sdiff_singleton_add_one huU (Set.toFinite U)
      omega
    · let K₀ := HU.connectedComponentMk p₀
      let s : Finset HU.ConnectedComponent := {K₀}
      have hs : s.card ≤ 2 := by simp [s]
      have hmem : ∀ w : ((⊤ : Gstar.Subgraph).deleteVerts U).verts,
          Gstar.Adj (.inl ⟨v, .inr j⟩) w.val → HU.connectedComponentMk w ∈ s := by
        intro w hadj
        cases hw : w.val with
        | inl q =>
          have h' := (lovaszGadgetGraph_adj_inl_inl G o g f ⟨v, .inr j⟩ q).mp (hw ▸ hadj)
          rcases q with ⟨vq, aq⟩
          cases aq with
          | inl iq => simp at h'
          | inr kq =>
            have hvq : vq = v := h'.1.symm
            subst hvq
            obtain ⟨kp₀, hkp₀⟩ := hp₀
            dsimp only [s]
            rw [Finset.mem_singleton]
            by_cases hwp₀ : w = p₀
            · rw [hwp₀]
            · have hadj_wp : HU.Adj w p₀ := by
                change ((⊤ : Gstar.Subgraph).deleteVerts U).Adj w.val p₀.val
                rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
                refine ⟨trivial, w.property.2, trivial, p₀.property.2, ?_⟩
                rw [hw, hkp₀, lovaszGadgetGraph_adj_inl_inl]
                exact ⟨rfl, fun h ↦ hwp₀ (Subtype.ext
                  (hw.trans ((congrArg Sum.inl h).trans hkp₀.symm))), rfl, rfl⟩
              exact SimpleGraph.ConnectedComponent.sound hadj_wp.reachable
        | inr d =>
          have hd : lovaszGadgetDartVert o d = v :=
            (lovaszGadgetGraph_adj_inl_inr G o g f ⟨v, .inr j⟩ d).mp (hw ▸ hadj)
          exact (w.property.2 (hsub (hw ▸ (mem_lovaszGadgetDarts_iff G o g f v (.inr d)).mpr
            ⟨d, rfl, hd⟩))).elim
      have hU' := SimpleGraph.isTutteViolator_sdiff_singleton_of_neighborComponents_subset
        hU huU hs hmem
      have hle := hmin (U \ {.inl ⟨v, .inr j⟩}) hU'
      have hdec := Set.ncard_sdiff_singleton_add_one huU (Set.toFinite U)
      omega

private theorem disjoint_fiber_and_darts_of_nonempty_sdiff_minimal
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {o : G.Orientation} {g f : V(G) → ℕ}
    {U : Set (LovaszGadgetVert G g f)}
    (hU : (lovaszGadgetGraph G o g f).IsTutteViolator U)
    (hmin : ∀ U', (lovaszGadgetGraph G o g f).IsTutteViolator U' → U.ncard ≤ U'.ncard)
    {v : V(G)} (hF_rem : (G.lovaszGadgetFiber g f v \ U).Nonempty)
    (hD_rem : (G.lovaszGadgetDarts o g f v \ U).Nonempty) :
    Disjoint U (G.lovaszGadgetFiber g f v) ∧ Disjoint U (G.lovaszGadgetDarts o g f v) := by
  classical
  let Gstar := lovaszGadgetGraph G o g f
  let HU := ((⊤ : Gstar.Subgraph).deleteVerts U).coe
  obtain ⟨xa, hxaF, hxaU⟩ := hF_rem
  obtain ⟨xd, hxdD, hxdU⟩ := hD_rem
  let a : ((⊤ : Gstar.Subgraph).deleteVerts U).verts := ⟨xa, Set.mem_univ _, hxaU⟩
  let d' : ((⊤ : Gstar.Subgraph).deleteVerts U).verts := ⟨xd, Set.mem_univ _, hxdU⟩
  let K₀ := HU.connectedComponentMk a
  have hcomp_all := fiber_darts_connected_of_nonempty (a := a) (d' := d') hxaF hxdD
  constructor
  · rw [Set.disjoint_left]
    intro u huU huF
    obtain ⟨pa, rfl⟩ := (mem_lovaszGadgetFiber_iff G g f v u).mp huF
    let s : Finset HU.ConnectedComponent := {K₀}
    have hs : s.card ≤ 2 := by simp [s]
    have hmem : ∀ w : ((⊤ : Gstar.Subgraph).deleteVerts U).verts,
        Gstar.Adj (.inl ⟨v, pa⟩) w.val → HU.connectedComponentMk w ∈ s := by
      intro w hadj
      dsimp only [s]
      rw [Finset.mem_singleton]
      cases hw : w.val with
      | inl q =>
        rcases q with ⟨vq, aq⟩
        have h' := (lovaszGadgetGraph_adj_inl_inl G o g f ⟨v, pa⟩ ⟨vq, aq⟩).mp (hw ▸ hadj)
        have hvq : vq = v := h'.1.symm
        subst hvq
        have hqw : w.val ∈ G.lovaszGadgetFiber g f vq := by
          rw [hw, mem_lovaszGadgetFiber_iff]
          exact ⟨aq, rfl⟩
        exact hcomp_all w (.inl hqw)
      | inr d =>
        have hd : lovaszGadgetDartVert o d = v :=
          (lovaszGadgetGraph_adj_inl_inr G o g f ⟨v, pa⟩ d).mp (hw ▸ hadj)
        have hdw : w.val ∈ G.lovaszGadgetDarts o g f v :=
          hw ▸ (mem_lovaszGadgetDarts_iff G o g f v (.inr d)).mpr ⟨d, rfl, hd⟩
        exact hcomp_all w (.inr hdw)
    have hU' := SimpleGraph.isTutteViolator_sdiff_singleton_of_neighborComponents_subset
      hU huU hs hmem
    have hle := hmin (U \ {.inl ⟨v, pa⟩}) hU'
    have hdec := Set.ncard_sdiff_singleton_add_one huU (Set.toFinite U)
    omega
  · rw [Set.disjoint_left]
    intro u huU huD
    obtain ⟨d, rfl, hd⟩ := (mem_lovaszGadgetDarts_iff G o g f v u).mp huD
    let opp : LovaszGadgetVert G g f := .inr (lovaszGadgetDartSymm d)
    let s : Finset HU.ConnectedComponent :=
      if h : opp ∈ ((⊤ : Gstar.Subgraph).deleteVerts U).verts then
        {K₀, HU.connectedComponentMk ⟨opp, h⟩}
      else {K₀}
    have hs : s.card ≤ 2 := by
      dsimp only [s]
      split_ifs
      · exact Finset.card_le_two
      · simp
    have hmem : ∀ w : ((⊤ : Gstar.Subgraph).deleteVerts U).verts,
        Gstar.Adj (.inr d) w.val → HU.connectedComponentMk w ∈ s := by
      intro w hadj
      cases hw : w.val with
      | inl q =>
        rcases q with ⟨vq, aq⟩
        have hq : vq = v := by
          have := (lovaszGadgetGraph_adj_inr_inl G o g f d ⟨vq, aq⟩).mp (hw ▸ hadj)
          exact hd ▸ this.symm
        subst hq
        have hqw : w.val ∈ G.lovaszGadgetFiber g f vq := by
          rw [hw, mem_lovaszGadgetFiber_iff]
          exact ⟨aq, rfl⟩
        have hK : HU.connectedComponentMk w = K₀ := hcomp_all w (.inl hqw)
        dsimp only [s]
        split_ifs <;> simp [hK]
      | inr d₂ =>
        have hd₂ : d₂ = lovaszGadgetDartSymm d :=
          (lovaszGadgetGraph_adj_inr_inr G o g f d d₂).mp (hw ▸ hadj)
        have hw_opp : w.val = opp := hw.trans (by rw [hd₂])
        have hopp : opp ∈ ((⊤ : Gstar.Subgraph).deleteVerts U).verts := hw_opp ▸ w.property
        have hweq : w = ⟨opp, hopp⟩ := Subtype.ext hw_opp
        simp only [s, hopp, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton, hweq, or_true]
    have hU' := SimpleGraph.isTutteViolator_sdiff_singleton_of_neighborComponents_subset
      hU huU hs hmem
    have hle := hmin (U \ {.inr d}) hU'
    have hdec := Set.ncard_sdiff_singleton_add_one huU (Set.toFinite U)
    omega

/-- **Reduced Tutte Violator Existence**: if `Graph.lovaszGadgetGraph G o g f` admits any Tutte
violator, then it admits a Tutte violator `U` of minimum cardinality such that at every vertex
`v : V(G)`, either `A_v ⊆ U` (and `U` is disjoint from `H_v`), or `¬ A_v ⊆ U` and `H_v ⊆ U`
(and `U` is disjoint from `A_v`), or neither `A_v ⊆ U` nor `H_v ⊆ U` (and `U` is disjoint from
both `A_v` and `H_v`). -/
theorem exists_reduced_lovaszGadget_tutteViolator
    {G : Graph α β} [Finite V(G)] [Finite E(G)] (o : G.Orientation) {g f : V(G) → ℕ}
    (hviol : ∃ U : Set (LovaszGadgetVert G g f), (lovaszGadgetGraph G o g f).IsTutteViolator U) :
    ∃ U : Set (LovaszGadgetVert G g f),
      (lovaszGadgetGraph G o g f).IsTutteViolator U ∧
      ∀ v : V(G),
        (G.lovaszGadgetFiber g f v ⊆ U ∧ Disjoint U (G.lovaszGadgetDarts o g f v)) ∨
        (¬ G.lovaszGadgetFiber g f v ⊆ U ∧ G.lovaszGadgetDarts o g f v ⊆ U ∧
          Disjoint U (G.lovaszGadgetFiber g f v)) ∨
        (¬ G.lovaszGadgetFiber g f v ⊆ U ∧ ¬ G.lovaszGadgetDarts o g f v ⊆ U ∧
          Disjoint U (G.lovaszGadgetFiber g f v) ∧ Disjoint U (G.lovaszGadgetDarts o g f v)) := by
  classical
  let Gstar := lovaszGadgetGraph G o g f
  have hP : ∃ n : ℕ, ∃ U : Set (LovaszGadgetVert G g f), Gstar.IsTutteViolator U ∧ U.ncard = n :=
    let ⟨U, hU⟩ := hviol; ⟨U.ncard, U, hU, rfl⟩
  obtain ⟨U, hU, hcard⟩ := Nat.find_spec hP
  have hmin : ∀ U' : Set (LovaszGadgetVert G g f),
      Gstar.IsTutteViolator U' → U.ncard ≤ U'.ncard := by
    intro U' hU'
    rw [hcard]
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hP hlt ⟨U', hU', rfl⟩
  refine ⟨U, hU, fun v ↦ ?_⟩
  by_cases hF : G.lovaszGadgetFiber g f v ⊆ U
  · exact .inl ⟨hF, disjoint_darts_of_fiber_subset_minimal hU hmin hF⟩
  · have hF_rem : (G.lovaszGadgetFiber g f v \ U).Nonempty := Set.sdiff_nonempty.mpr hF
    by_cases hD : G.lovaszGadgetDarts o g f v ⊆ U
    · exact .inr (.inl ⟨hF, hD, disjoint_fiber_of_darts_subset_minimal hU hmin hD⟩)
    · have hD_rem : (G.lovaszGadgetDarts o g f v \ U).Nonempty := Set.sdiff_nonempty.mpr hD
      have hdisj := disjoint_fiber_and_darts_of_nonempty_sdiff_minimal hU hmin hF_rem hD_rem
      exact .inr (.inr ⟨hF, hD, hdisj⟩)

end LovaszViolator

end Graph
