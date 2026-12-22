module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessReduce
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan

/-!
# Infinite Menger Lifting and Canonical Tutte Pairs

Infinite-graph Menger lifting (both pair form and fan form, lifted from `TauCeti`'s finite Menger
theorems) together with canonical uncrossed 2-separators (Tutte pairs) and their local finiteness
in locally finite 2-vertex-connected graphs.

## Main declarations

* `SimpleGraph.Separates`, `SimpleGraph.exists_paths_of_forall_reachable_induce`,
  `SimpleGraph.IsVertexConnected.exists_paths`,
  `SimpleGraph.IsVertexConnected.exists_fan_infinite`,
  `SimpleGraph.finite_twoSep_separating`: infinite-graph Menger lifting and finiteness of
  2-separators separating two given vertices.
* `SimpleGraph.IsTwoSep`, `SimpleGraph.IsTuttePair`, `SimpleGraph.Iso.isTuttePair_iff`,
  `SimpleGraph.IsTwoSep.exists_adj_in_component`, `SimpleGraph.finite_isTwoSep_mem`,
  `SimpleGraph.finite_isTuttePair_mem`: canonical uncrossed 2-separators (Tutte pairs) and local
  finiteness of 2-separators containing a given vertex.
-/

@[expose] public section

namespace SimpleGraph

universe u

section InfiniteMenger

variable {V : Type u}

/-- Predicate stating that a vertex set `S` separates `a` from `b` in `G`: neither `a` nor `b`
lies in `S`, and `a` and `b` are not reachable from each other in `G.induce Sᶜ`. -/
def Separates (G : SimpleGraph V) (S : Set V) (a b : V) : Prop :=
  ∃ (ha : a ∉ S) (hb : b ∉ S), ¬ (G.induce Sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩

@[simp]
lemma separates_iff {G : SimpleGraph V} {S : Set V} {a b : V} :
    G.Separates S a b ↔
      ∃ (ha : a ∉ S) (hb : b ∉ S), ¬ (G.induce Sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := Iff.rfl

lemma Separates.symm {G : SimpleGraph V} {S : Set V} {a b : V}
    (h : G.Separates S a b) : G.Separates S b a := by
  obtain ⟨ha, hb, hnr⟩ := h
  exact ⟨hb, ha, fun hr ↦ hnr hr.symm⟩

lemma Separates.ne {G : SimpleGraph V} {S : Set V} {a b : V}
    (h : G.Separates S a b) : a ≠ b := by
  obtain ⟨ha, hb, hnr⟩ := h
  rintro rfl
  exact hnr (Reachable.refl (G := G.induce Sᶜ) ⟨a, ha⟩)

lemma Separates.not_adj {G : SimpleGraph V} {S : Set V} {a b : V}
    (h : G.Separates S a b) : ¬ G.Adj a b := by
  obtain ⟨ha, hb, hnr⟩ := h
  intro hadj
  exact hnr (Adj.reachable (G := G.induce Sᶜ) hadj)

lemma Separates.exists_mem_support {G : SimpleGraph V} {S : Set V} {a b : V}
    (h : G.Separates S a b) (p : G.Walk a b) : ∃ v ∈ p.support, v ∈ S := by
  obtain ⟨ha, hb, hnr⟩ := h
  by_contra hno
  push Not at hno
  exact hnr ⟨p.induce Sᶜ (fun v hv ↦ hno v hv)⟩

lemma not_separates_of_isVertexConnected {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) {S : Set V} (hfin : S.Finite) (hcard : S.ncard < k)
    {a b : V} : ¬ G.Separates S a b := by
  rintro ⟨ha, hb, hnr⟩
  have hS : S.encard < k := by
    rw [← hfin.cast_ncard_eq]
    exact Nat.cast_lt.mpr hcard
  exact hnr (isVertexReachable_def.mp (hG.isVertexReachable a b) hS ha hb)

/-- **Infinite-graph Menger's theorem** for internally vertex-disjoint paths between two distinct
nonadjacent vertices: if no finite set of fewer than `k` vertices separates `s` from `t`, then
there exist `k` internally vertex-disjoint paths from `s` to `t` in `G`. -/
theorem exists_paths_of_forall_reachable_induce {G : SimpleGraph V} {s t : V}
    (hst : s ≠ t) (hadj : ¬ G.Adj s t) (k : ℕ)
    (hsep : ∀ (X : Finset V) (hs : s ∉ X) (ht : t ∉ X), X.card < k →
      (G.induce (X : Set V)ᶜ).Reachable ⟨s, hs⟩ ⟨t, ht⟩) :
    ∃ P : Fin k → G.Walk s t, (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨P, hP, hdisj⟩ := ih (fun X hs ht hX ↦ hsep X hs ht (Nat.lt_succ_of_lt hX))
    let S : Finset V := Finset.univ.biUnion fun i : Fin m ↦ (P i).support.toFinset
    let Sint : Finset V := (S.erase s).erase t
    let Xs : Finset (Finset V) := Sint.powersetCard m
    have hwalk : ∀ X ∈ Xs, ∃ q : G.Walk s t, ∀ v ∈ q.support, v ∉ X := by
      intro X hX
      have hXsub : X ⊆ Sint := (Finset.mem_powersetCard.mp hX).1
      have hXcard : X.card = m := (Finset.mem_powersetCard.mp hX).2
      have hsX : s ∉ X := fun h ↦ by
        have := hXsub h; simp [Sint] at this
      have htX : t ∉ X := fun h ↦ by
        have := hXsub h; simp [Sint] at this
      obtain ⟨w⟩ := hsep X hsX htX (by omega)
      refine ⟨w.map (Embedding.induce (X : Set V)ᶜ).toHom, fun v hv ↦ ?_⟩
      have hv' : v ∈ (w.map (Embedding.induce (X : Set V)ᶜ).toHom).support := hv
      rw [Walk.support_map] at hv'
      obtain ⟨⟨z, hz⟩, -, hzv⟩ := List.mem_map.mp hv'
      have hzeq : z = v := hzv
      subst hzeq
      exact hz
    let W : Finset V := ({s, t} ∪ S) ∪ Xs.attach.biUnion
      fun X ↦ (hwalk X.val X.property).choose.support.toFinset
    have hsW : s ∈ W := by simp [W]
    have htW : t ∈ W := by simp [W]
    let H : SimpleGraph W := G.induce (W : Set V)
    have hHsep : ∀ (Y : Finset W) (hsY : ⟨s, hsW⟩ ∉ Y) (htY : ⟨t, htW⟩ ∉ Y),
        Y.card < m + 1 → (H.induce (Y : Set W)ᶜ).Reachable ⟨⟨s, hsW⟩, hsY⟩ ⟨⟨t, htW⟩, htY⟩ := by
      intro Y hsY htY hYcard
      let YV : Finset V := Y.image Subtype.val
      have hsYV : s ∉ YV := by
        intro hmem
        obtain ⟨⟨y, hyW⟩, hyY, hyEq⟩ := Finset.mem_image.mp hmem
        dsimp only at hyEq
        subst hyEq
        exact hsY hyY
      have htYV : t ∉ YV := by
        intro hmem
        obtain ⟨⟨y, hyW⟩, hyY, hyEq⟩ := Finset.mem_image.mp hmem
        dsimp only at hyEq
        subst hyEq
        exact htY hyY
      by_cases hhit : ∀ i : Fin m, ∃ v ∈ (P i).support, v ∈ YV
      · have hYVcard : YV.card = Y.card := Finset.card_image_of_injective Y Subtype.val_injective
        have hmle : m ≤ YV.card := by
          let pick : Fin m → V := fun i ↦ (hhit i).choose
          have hpick_mem : ∀ i, pick i ∈ YV := fun i ↦ (hhit i).choose_spec.2
          have hpick_inj : Function.Injective pick := by
            intro i j hij
            by_contra hne
            have hi := (hhit i).choose_spec.1
            have hj := (hhit j).choose_spec.1
            have hmemj : pick i ∈ (P j).support := hij ▸ hj
            rcases (Walk.internallyDisjoint_def.mp (hdisj hne)) (pick i) hi hmemj with h | h
            · exact hsYV (h ▸ hpick_mem i)
            · exact htYV (h ▸ hpick_mem i)
          have := Fintype.card_le_of_injective (fun i : Fin m ↦ (⟨pick i, hpick_mem i⟩ : YV))
            (fun i j h ↦ hpick_inj (congrArg Subtype.val h))
          simpa using this
        have hYeq : YV.card = m := by omega
        have hYVsub : YV ⊆ Sint := by
          intro v hv
          by_contra hnot
          have hno : ∀ i : Fin m, v ∉ (P i).support := by
            intro i hvi
            apply hnot
            simp only [Sint, Finset.mem_erase, S, Finset.mem_biUnion, Finset.mem_univ,
              List.mem_toFinset, true_and]
            exact ⟨fun h ↦ htYV (h ▸ hv), fun h ↦ hsYV (h ▸ hv), i, hvi⟩
          let pick : Fin m → V := fun i ↦ (hhit i).choose
          have hpick_mem : ∀ i, pick i ∈ YV.erase v := fun i ↦ by
            refine Finset.mem_erase.mpr ⟨fun hEq ↦ hno i (hEq ▸ (hhit i).choose_spec.1),
              (hhit i).choose_spec.2⟩
          have hpick_inj : Function.Injective pick := by
            intro i j hij
            by_contra hne
            have hi := (hhit i).choose_spec.1
            have hj := (hhit j).choose_spec.1
            rcases (Walk.internallyDisjoint_def.mp (hdisj hne)) (pick i) hi (hij ▸ hj) with
              h | h
            · exact hsYV (h ▸ (hhit i).choose_spec.2)
            · exact htYV (h ▸ (hhit i).choose_spec.2)
          have hcard_le := Fintype.card_le_of_injective
            (fun i : Fin m ↦ (⟨pick i, hpick_mem i⟩ : YV.erase v))
            (fun i j h ↦ hpick_inj (congrArg Subtype.val h))
          have hpos : 0 < YV.card := Finset.card_pos.mpr ⟨v, hv⟩
          simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hv] at hcard_le
          omega
        have hYVXs : YV ∈ Xs := Finset.mem_powersetCard.mpr ⟨hYVsub, hYeq⟩
        let q := (hwalk YV hYVXs).choose
        have hq_avoid : ∀ v ∈ q.support, v ∉ YV := (hwalk YV hYVXs).choose_spec
        have hqW : ∀ v ∈ q.support, v ∈ W := fun v hv ↦ by
          simp only [W, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Subtype.exists, List.mem_toFinset]
          exact Or.inr ⟨YV, hYVXs, hv⟩
        let qH : H.Walk ⟨s, hsW⟩ ⟨t, htW⟩ := q.induce (W : Set V) (fun v hv ↦ hqW v hv)
        have hqY : ∀ x ∈ qH.support, x ∉ Y := by
          intro x hx hxY
          have hx_sup : x.val ∈ q.support := by
            rw [Walk.support_induce, List.mem_attachWith] at hx
            exact hx
          exact hq_avoid x.val hx_sup (Finset.mem_image.mpr ⟨x, hxY, rfl⟩)
        exact ⟨qH.induce (Y : Set W)ᶜ (fun x hx ↦ hqY x hx)⟩
      · push Not at hhit
        obtain ⟨i, hi⟩ := hhit
        have hPW : ∀ v ∈ (P i).support, v ∈ W := fun v hv ↦ by
          simp only [W, Finset.mem_union, S, Finset.mem_biUnion, Finset.mem_univ,
            List.mem_toFinset, true_and]
          exact Or.inl (Or.inr ⟨i, hv⟩)
        let pH : H.Walk ⟨s, hsW⟩ ⟨t, htW⟩ := (P i).induce (W : Set V) (fun v hv ↦ hPW v hv)
        have hpY : ∀ x ∈ pH.support, x ∉ Y := by
          intro x hx hxY
          have hx_sup : x.val ∈ (P i).support := by
            rw [Walk.support_induce, List.mem_attachWith] at hx
            exact hx
          exact hi x.val hx_sup (Finset.mem_image.mpr ⟨x, hxY, rfl⟩)
        exact ⟨pH.induce (Y : Set W)ᶜ (fun x hx ↦ hpY x hx)⟩
    obtain ⟨Q, hQpath, hQdisj⟩ :=
      (forall_reachable_induce_iff_exists_paths (G := H) (s := ⟨s, hsW⟩) (t := ⟨t, htW⟩)
        (m + 1)).mp hHsep
    let emb := Embedding.induce (G := G) (W : Set V)
    refine ⟨fun i ↦ (Q i).map emb.toHom,
      fun i ↦ (hQpath i).map emb.injective, fun i j hij ↦ Walk.internallyDisjoint_def.mpr ?_⟩
    intro v hvi hvj
    have hvi' : v ∈ ((Q i).map emb.toHom).support := hvi
    have hvj' : v ∈ ((Q j).map emb.toHom).support := hvj
    rw [Walk.support_map] at hvi' hvj'
    obtain ⟨x, hxi, hxv⟩ := List.mem_map.mp hvi'
    obtain ⟨y, hyj, hyv⟩ := List.mem_map.mp hvj'
    have hxy : x = y := Subtype.ext ((show x.val = v from hxv).trans (show y.val = v from hyv).symm)
    subst hxy
    rcases (Walk.internallyDisjoint_def.mp (hQdisj hij)) x hxi hyj with rfl | rfl
    · exact Or.inl (show s = v from hxv).symm
    · exact Or.inr (show t = v from hxv).symm

/-- **Infinite-graph Menger's theorem** for a `k`-vertex-connected graph: any two distinct
nonadjacent vertices are joined by `k` internally vertex-disjoint paths. -/
theorem IsVertexConnected.exists_paths {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) {s t : V} (hst : s ≠ t) (hadj : ¬ G.Adj s t) :
    ∃ P : Fin k → G.Walk s t, (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  refine exists_paths_of_forall_reachable_induce hst hadj k fun X hs ht hX ↦ ?_
  have hS : (X : Set V).encard < k := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_lt.mpr hX
  exact isVertexReachable_def.mp (hG.isVertexReachable s t) hS hs ht

/-- **Infinite-graph Fan Menger's theorem**: in a `k`-vertex-connected graph, for any vertex `x`
outside a finite vertex set `U` with `k ≤ U.card`, there exist `k` internally disjoint paths from
`x` to `k` distinct vertices of `U`, each meeting `U` only at its endpoint. -/
theorem IsVertexConnected.exists_fan_infinite {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) {x : V} {U : Finset V} (hx : x ∉ U) (hU : k ≤ U.card) :
    ∃ (u : Fin k → V) (P : ∀ i, G.Walk x (u i)), Function.Injective u ∧
      (∀ i, u i ∈ U) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ∈ U → v = u i) ∧
      Pairwise fun i j ↦ ∀ v ∈ (P i).support, v ∈ (P j).support → v = x := by
  classical
  have hmain : ∀ m ≤ k, ∃ (u : Fin m → V) (P : ∀ i, G.Walk x (u i)), Function.Injective u ∧
      (∀ i, u i ∈ U) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ∈ U → v = u i) ∧
      Pairwise fun i j ↦ ∀ v ∈ (P i).support, v ∈ (P j).support → v = x := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨u, P, hu_inj, hu_mem, hP, hP_U, hdisj⟩ := ih (Nat.le_of_succ_le hm)
      let S : Finset V := Finset.univ.biUnion fun i : Fin m ↦ (P i).support.toFinset
      let Sint : Finset V := S.erase x
      let Xs : Finset (Finset V) := Sint.powersetCard m
      have hwalk : ∀ X ∈ Xs, ∃ (y : V) (_ : y ∈ U) (q : G.Walk x y),
          ∀ v ∈ q.support, v ∉ X := by
        intro X hX
        have hXsub : X ⊆ Sint := (Finset.mem_powersetCard.mp hX).1
        have hXcard : X.card = m := (Finset.mem_powersetCard.mp hX).2
        have hxX : x ∉ X := fun h ↦ by have := hXsub h; simp [Sint] at this
        have hUdiff : (U \ X).Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro hemp
          have hsub : U ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have := Finset.card_le_card hsub
          omega
        obtain ⟨y, hy⟩ := hUdiff
        have hyU : y ∈ U := (Finset.mem_sdiff.mp hy).1
        have hyX : y ∉ X := (Finset.mem_sdiff.mp hy).2
        have hSenc : (X : Set V).encard < k := by
          rw [Set.encard_coe_eq_coe_finsetCard]
          exact Nat.cast_lt.mpr (by omega)
        obtain ⟨w⟩ := isVertexReachable_def.mp (hG.isVertexReachable x y) hSenc hxX hyX
        refine ⟨y, hyU, w.map (Embedding.induce (X : Set V)ᶜ).toHom, fun v hv ↦ ?_⟩
        have hv' : v ∈ (w.map (Embedding.induce (X : Set V)ᶜ).toHom).support := hv
        rw [Walk.support_map] at hv'
        obtain ⟨⟨z, hz⟩, -, hzv⟩ := List.mem_map.mp hv'
        exact (show z = v from hzv) ▸ hz
      let W : Finset V := (insert x U ∪ S) ∪ Xs.attach.biUnion
        fun X ↦ (hwalk X.val X.property).choose_spec.choose_spec.choose.support.toFinset
      have hxW : x ∈ W := by simp [W]
      have hUW : ∀ y ∈ U, y ∈ W := fun y hy ↦ by simp [W, hy]
      let H : SimpleGraph W := G.induce (W : Set V)
      let UH : Finset W := U.attach.map
        ⟨fun y : {v // v ∈ U} ↦ (⟨y.val, hUW y.val y.property⟩ : W),
          fun _ _ h ↦ Subtype.ext (congrArg (fun z : W ↦ z.val) h)⟩
      have hmem_UH : ∀ z : W, z ∈ UH ↔ z.val ∈ U := by
        intro z
        constructor
        · intro hz
          obtain ⟨y, _, hyz⟩ := Finset.mem_map.mp hz
          have hval : y.val = z.val := congrArg (fun w : W ↦ w.val) hyz
          exact hval ▸ y.property
        · intro hzU
          exact Finset.mem_map.mpr ⟨⟨z.val, hzU⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      have hxUH : (⟨x, hxW⟩ : W) ∉ UH := fun h ↦ hx ((hmem_UH ⟨x, hxW⟩).mp h)
      have hHfan : ∀ (Y : Finset W), (⟨x, hxW⟩ : W) ∉ Y → Y.card < m + 1 →
          ∃ y ∈ UH, ∃ p : H.Walk ⟨x, hxW⟩ y, ∀ v ∈ p.support, v ∉ Y := by
        intro Y hxY hYcard
        let YV : Finset V := Y.image Subtype.val
        have hxYV : x ∉ YV := by
          intro hmem
          obtain ⟨⟨y, hyW⟩, hyY, hyEq⟩ := Finset.mem_image.mp hmem
          dsimp only at hyEq; subst hyEq; exact hxY hyY
        by_cases hhit : ∀ i : Fin m, ∃ v ∈ (P i).support, v ∈ YV
        · have hYVcard : YV.card = Y.card := Finset.card_image_of_injective Y Subtype.val_injective
          have hmle : m ≤ YV.card := by
            let pick : Fin m → V := fun i ↦ (hhit i).choose
            have hpick_mem : ∀ i, pick i ∈ YV := fun i ↦ (hhit i).choose_spec.2
            have hpick_inj : Function.Injective pick := by
              intro i j hij
              by_contra hne
              have := hdisj hne (pick i) (hhit i).choose_spec.1 (hij ▸ (hhit j).choose_spec.1)
              exact hxYV (this ▸ hpick_mem i)
            have := Fintype.card_le_of_injective (fun i : Fin m ↦ (⟨pick i, hpick_mem i⟩ : YV))
              (fun i j h ↦ hpick_inj (congrArg Subtype.val h))
            simpa using this
          have hYeq : YV.card = m := by omega
          have hYVsub : YV ⊆ Sint := by
            intro v hv
            by_contra hnot
            have hno : ∀ i : Fin m, v ∉ (P i).support := fun i hvi ↦ by
              apply hnot
              simp only [Sint, Finset.mem_erase, S, Finset.mem_biUnion, Finset.mem_univ,
                List.mem_toFinset, true_and]
              exact ⟨fun h ↦ hxYV (h ▸ hv), i, hvi⟩
            let pick : Fin m → V := fun i ↦ (hhit i).choose
            have hpick_mem : ∀ i, pick i ∈ YV.erase v := fun i ↦
              Finset.mem_erase.mpr ⟨fun hEq ↦ hno i (hEq ▸ (hhit i).choose_spec.1),
                (hhit i).choose_spec.2⟩
            have hpick_inj : Function.Injective pick := by
              intro i j hij
              by_contra hne
              have := hdisj hne (pick i) (hhit i).choose_spec.1 (hij ▸ (hhit j).choose_spec.1)
              exact hxYV (this ▸ (hhit i).choose_spec.2)
            have hcard_le := Fintype.card_le_of_injective
              (fun i : Fin m ↦ (⟨pick i, hpick_mem i⟩ : YV.erase v))
              (fun i j h ↦ hpick_inj (congrArg Subtype.val h))
            have hpos : 0 < YV.card := Finset.card_pos.mpr ⟨v, hv⟩
            simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hv] at hcard_le
            omega
          have hYVXs : YV ∈ Xs := Finset.mem_powersetCard.mpr ⟨hYVsub, hYeq⟩
          let y := (hwalk YV hYVXs).choose
          have hyU : y ∈ U := (hwalk YV hYVXs).choose_spec.choose
          let q := (hwalk YV hYVXs).choose_spec.choose_spec.choose
          have hq_avoid : ∀ v ∈ q.support, v ∉ YV :=
            (hwalk YV hYVXs).choose_spec.choose_spec.choose_spec
          have hqW : ∀ v ∈ q.support, v ∈ W := fun v hv ↦ by
            simp only [W, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and,
              Subtype.exists, List.mem_toFinset]
            exact Or.inr ⟨YV, hYVXs, hv⟩
          let qH : H.Walk ⟨x, hxW⟩ ⟨y, hUW y hyU⟩ := q.induce (W : Set V) (fun v hv ↦ hqW v hv)
          refine ⟨⟨y, hUW y hyU⟩, (hmem_UH _).mpr hyU, qH, fun z hz hzY ↦ ?_⟩
          have hz_sup : z.val ∈ q.support := by
            rw [Walk.support_induce, List.mem_attachWith] at hz
            exact hz
          exact hq_avoid z.val hz_sup (Finset.mem_image.mpr ⟨z, hzY, rfl⟩)
        · push Not at hhit
          obtain ⟨i, hi⟩ := hhit
          have hPW : ∀ v ∈ (P i).support, v ∈ W := fun v hv ↦ by
            simp only [W, Finset.mem_union, S, Finset.mem_biUnion, Finset.mem_univ,
              List.mem_toFinset, true_and]
            exact Or.inl (Or.inr ⟨i, hv⟩)
          let pH : H.Walk ⟨x, hxW⟩ ⟨u i, hUW (u i) (hu_mem i)⟩ :=
            (P i).induce (W : Set V) (fun v hv ↦ hPW v hv)
          refine ⟨⟨u i, hUW (u i) (hu_mem i)⟩, (hmem_UH _).mpr (hu_mem i), pH, fun z hz hzY ↦ ?_⟩
          have hz_sup : z.val ∈ (P i).support := by
            rw [Walk.support_induce, List.mem_attachWith] at hz
            exact hz
          exact hi z.val hz_sup (Finset.mem_image.mpr ⟨z, hzY, rfl⟩)
      obtain ⟨uH, Q, huH_inj, huH_mem, hQ_path, hQ_U, hQ_disj⟩ :=
        (forall_exists_walk_iff_exists_fan (G := H) (x := ⟨x, hxW⟩) (U := UH) hxUH (m + 1)).mp
          (fun Y hY hxY ↦ by
            obtain ⟨y, hy, p, hp⟩ := hHfan Y hxY hY
            exact ⟨y, hy, p, fun z hz hzY ↦ hp z hz hzY⟩)
      let emb := Embedding.induce (G := G) (W : Set V)
      refine ⟨fun i ↦ (uH i).val, fun i ↦ (Q i).map emb.toHom,
        fun i j hij ↦ huH_inj (Subtype.ext hij),
        fun i ↦ (hmem_UH (uH i)).mp (huH_mem i), fun i ↦ (hQ_path i).map emb.injective,
        fun i v hv hvU ↦ ?_, fun i j hij v hvi hvj ↦ ?_⟩
      · have hv' : v ∈ ((Q i).map emb.toHom).support := hv
        rw [Walk.support_map] at hv'
        obtain ⟨z, hz, hzv⟩ := List.mem_map.mp hv'
        have hzUH : z ∈ UH := (hmem_UH z).mpr ((show z.val = v from hzv).symm ▸ hvU)
        by_contra hne
        exact hQ_U i z hz (fun hEq ↦ hne ((show z.val = v from hzv).symm.trans
          (congrArg Subtype.val hEq))) hzUH
      · have hvi' : v ∈ ((Q i).map emb.toHom).support := hvi
        have hvj' : v ∈ ((Q j).map emb.toHom).support := hvj
        rw [Walk.support_map] at hvi' hvj'
        obtain ⟨z₁, hz₁, hzv₁⟩ := List.mem_map.mp hvi'
        obtain ⟨z₂, hz₂, hzv₂⟩ := List.mem_map.mp hvj'
        have hzEq : z₁ = z₂ := Subtype.ext
          ((show z₁.val = v from hzv₁).trans (show z₂.val = v from hzv₂).symm)
        subst hzEq
        have := hQ_disj hij z₁ hz₁ hz₂
        exact (show z₁.val = v from hzv₁).symm.trans (congrArg Subtype.val this)
  exact hmain k le_rfl

/-- In a 2-vertex-connected graph, only finitely many 2-element vertex sets separate two given
vertices `a` and `b`. -/
theorem finite_twoSep_separating {G : SimpleGraph V} (hG : G.IsVertexConnected 2) (a b : V) :
    {S : Set V | S.ncard = 2 ∧ G.Separates S a b}.Finite := by
  classical
  by_cases hab : a = b
  · subst hab
    have hemp : {S : Set V | S.ncard = 2 ∧ G.Separates S a a} = ∅ := by
      ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h; exact h.ne rfl
    rw [hemp]; exact Set.finite_empty
  by_cases hadj : G.Adj a b
  · have hemp : {S : Set V | S.ncard = 2 ∧ G.Separates S a b} = ∅ := by
      ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h; exact h.not_adj hadj
    rw [hemp]; exact Set.finite_empty
  obtain ⟨P, _, hdisj⟩ := hG.exists_paths hab hadj
  let F : Set V := {v | v ∈ (P 0).support ∨ v ∈ (P 1).support}
  have hF : F.Finite := ((P 0).support.finite_toSet).union ((P 1).support.finite_toSet)
  refine (hF.powerset).subset fun S ⟨hcard, hsep⟩ ↦ ?_
  obtain ⟨v₀, hv₀P, hv₀S⟩ := hsep.exists_mem_support (P 0)
  obtain ⟨v₁, hv₁P, hv₁S⟩ := hsep.exists_mem_support (P 1)
  have hvne : v₀ ≠ v₁ := by
    intro hEq
    subst hEq
    rcases (Walk.internallyDisjoint_def.mp (hdisj (by decide : (0 : Fin 2) ≠ 1))) v₀ hv₀P hv₁P with
      rfl | rfl
    · exact hsep.1 hv₀S
    · exact hsep.2.1 hv₀S
  have hsub : ({v₀, v₁} : Set V) ⊆ S := Set.pair_subset hv₀S hv₁S
  have hfinS : S.Finite := Set.finite_of_ncard_pos (by omega)
  have hpair_card : ({v₀, v₁} : Set V).ncard = 2 := Set.ncard_pair hvne
  have hEq : ({v₀, v₁} : Set V) = S := Set.eq_of_subset_of_ncard_le hsub (by omega) hfinS
  rw [← hEq]
  intro v hv
  rcases hv with rfl | rfl
  · exact Or.inl hv₀P
  · exact Or.inr hv₁P

end InfiniteMenger

section TuttePairs

variable {V : Type u}

/-- A 2-separator of `G` is a 2-element vertex set whose removal disconnects `G`. -/
def IsTwoSep (G : SimpleGraph V) (S : Set V) : Prop :=
  S.ncard = 2 ∧ ¬ (G.induce Sᶜ).Connected

@[simp]
lemma isTwoSep_iff {G : SimpleGraph V} {S : Set V} :
    G.IsTwoSep S ↔ S.ncard = 2 ∧ ¬ (G.induce Sᶜ).Connected := Iff.rfl

lemma IsTwoSep.finite {G : SimpleGraph V} {S : Set V} (h : G.IsTwoSep S) : S.Finite := by
  have h2 : S.ncard = 2 := h.1
  exact Set.finite_of_ncard_pos (by omega)

lemma IsTwoSep.exists_separates {G : SimpleGraph V} {S : Set V} (hG : G.IsVertexConnected 2)
    (hS : G.IsTwoSep S) : ∃ a b : V, G.Separates S a b := by
  have hne : Nonempty (Sᶜ : Set V) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hSub : Set.univ ⊆ S := fun v _ ↦ by
      by_contra hv; exact hemp.false ⟨v, hv⟩
    have hVfin : Finite V := by
      have : (Set.univ : Set V).Finite := hS.finite.subset hSub
      exact Set.finite_univ_iff.mp this
    have hcard : 2 + 1 ≤ Nat.card V := hG.add_one_le_natCard (n := 2)
    have hle : Nat.card V ≤ S.ncard := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard hSub hS.finite
    have h2 : S.ncard = 2 := hS.1
    omega
  have hnotpre : ¬ (G.induce Sᶜ).Preconnected := fun hpre ↦ hS.2 ⟨hpre⟩
  unfold Preconnected at hnotpre
  push Not at hnotpre
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hnr⟩ := hnotpre
  exact ⟨a, b, ha, hb, hnr⟩

/-- A **Tutte pair** (uncrossed 2-separator) of `G` is a 2-separator `S` such that no 2-separator
of `G` separates the two vertices of `S`. -/
def IsTuttePair (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsTwoSep S ∧ ∀ T : Set V, G.IsTwoSep T → ∀ a ∈ S, ∀ b ∈ S, ¬ G.Separates T a b

@[simp]
lemma isTuttePair_iff {G : SimpleGraph V} {S : Set V} :
    G.IsTuttePair S ↔
      G.IsTwoSep S ∧ ∀ T : Set V, G.IsTwoSep T → ∀ a ∈ S, ∀ b ∈ S, ¬ G.Separates T a b := Iff.rfl

lemma Iso.separates_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} {a b : V} :
    H.Separates (e '' S) (e a) (e b) ↔ G.Separates S a b := by
  constructor
  · rintro ⟨ha, hb, hnr⟩
    have ha' : a ∉ S := fun h ↦ ha ⟨a, h, rfl⟩
    have hb' : b ∉ S := fun h ↦ hb ⟨b, h, rfl⟩
    refine ⟨ha', hb', fun hr ↦ hnr ?_⟩
    obtain ⟨w⟩ := hr
    let φ : G.induce Sᶜ →g H.induce (e '' S)ᶜ :=
      { toFun := fun x ↦ ⟨e x.val, fun ⟨y, hyS, hyEq⟩ ↦ x.property (e.injective hyEq ▸ hyS)⟩
        map_rel' := fun hab ↦ e.map_rel_iff.mpr hab }
    exact ⟨(w.map φ).copy rfl rfl⟩
  · rintro ⟨ha, hb, hnr⟩
    have ha' : e a ∉ e '' S := fun ⟨y, hyS, hyEq⟩ ↦ ha (e.injective hyEq ▸ hyS)
    have hb' : e b ∉ e '' S := fun ⟨y, hyS, hyEq⟩ ↦ hb (e.injective hyEq ▸ hyS)
    refine ⟨ha', hb', fun hr ↦ hnr ?_⟩
    obtain ⟨w⟩ := hr
    let ψ : H.induce (e '' S)ᶜ →g G.induce Sᶜ :=
      { toFun := fun x ↦ ⟨e.symm x.val, fun hmem ↦ x.property ⟨e.symm x.val, hmem,
          e.apply_symm_apply x.val⟩⟩
        map_rel' := fun hab ↦ e.symm.map_rel_iff.mpr hab }
    exact ⟨(w.map ψ).copy (Subtype.ext (e.symm_apply_apply a)) (Subtype.ext (e.symm_apply_apply b))⟩

lemma Iso.isTwoSep_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} : H.IsTwoSep (e '' S) ↔ G.IsTwoSep S := by
  have hcard : (e '' S).ncard = S.ncard := Set.ncard_image_of_injective S e.injective
  have hEq : e '' Sᶜ = (e '' S)ᶜ := Set.image_compl_eq e.bijective
  let eqIso : H.induce (e '' Sᶜ) ≃g H.induce (e '' S)ᶜ :=
    { toFun := fun x ↦ ⟨x.val, hEq ▸ x.property⟩
      invFun := fun x ↦ ⟨x.val, hEq.symm ▸ x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hiso : G.induce Sᶜ ≃g H.induce (e '' S)ᶜ := (e.paIndImg Sᶜ).trans eqIso
  exact and_congr (by rw [hcard]) (not_congr hiso.connected_iff.symm)

lemma Iso.isTuttePair_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} : H.IsTuttePair (e '' S) ↔ G.IsTuttePair S := by
  constructor
  · intro ⟨h2, hunc⟩
    refine ⟨(e.isTwoSep_iff).mp h2, fun T hT a ha b hb hsep ↦ ?_⟩
    exact hunc (e '' T) ((e.isTwoSep_iff).mpr hT) (e a) ⟨a, ha, rfl⟩ (e b) ⟨b, hb, rfl⟩
      ((e.separates_iff).mpr hsep)
  · intro ⟨h2, hunc⟩
    refine ⟨(e.isTwoSep_iff).mpr h2, fun T hT a ha b hb hsep ↦ ?_⟩
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have hTeq : e '' (e.symm '' T) = T := by
      ext x; simp
    rw [← hTeq] at hT hsep
    exact hunc (e.symm '' T) ((e.isTwoSep_iff).mp hT) a' ha' b' hb' ((e.separates_iff).mp hsep)

/-- In a 2-vertex-connected graph, every connected component of `G - S` (for a 2-separator `S`)
contains a neighbor of each vertex of `S`. -/
lemma IsTwoSep.exists_adj_in_component {G : SimpleGraph V} (hG : G.IsVertexConnected 2)
    {S : Set V} (hS : G.IsTwoSep S) {u : V} (hu : u ∈ S)
    (c : (G.induce Sᶜ).ConnectedComponent) : ∃ w : (Sᶜ : Set V),
      (G.induce Sᶜ).connectedComponentMk w = c ∧ G.Adj u w.val := by
  classical
  obtain ⟨v, hvS, huv⟩ : ∃ v ∈ S, v ≠ u := by
    obtain ⟨a, b, hab, hEq⟩ := Set.ncard_eq_two.mp hS.1
    rw [hEq] at hu ⊢
    rcases hu with rfl | rfl
    · exact ⟨b, by simp, hab.symm⟩
    · exact ⟨a, by simp, hab⟩
  have hS_eq : S = {u, v} := by
    have hsub : ({u, v} : Set V) ⊆ S := Set.pair_subset hu hvS
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair huv.symm, hS.1]) hS.finite).symm
  by_contra hno
  push Not at hno
  obtain ⟨x, hx⟩ := c.exists_rep
  have hxnv : x.val ≠ v := fun h ↦ x.property (h ▸ hvS)
  have hV : ({v} : Set V).encard < 2 := by simp
  obtain ⟨p⟩ := isVertexReachable_def.mp (hG.isVertexReachable x.val u) hV hxnv huv.symm
  -- Walk along `p` from `x` to `u` in `G - v`; take the last vertex in `c` before hitting `u`.
  have hmem_c : ∀ (n : ℕ) {a : (({v} : Set V)ᶜ : Set V)}
      (q : (G.induce ({v} : Set V)ᶜ).Walk a ⟨u, huv.symm⟩),
      q.length = n → (haS : a.val ∉ S) → (G.induce Sᶜ).connectedComponentMk ⟨a.val, haS⟩ = c →
      ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w = c ∧ G.Adj u w.val := by
    intro n
    induction n with
    | zero =>
      intro a q hlen haS _
      cases q with
      | nil => exact absurd hu haS
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro a q hlen haS hac
      cases q with
      | nil => simp at hlen
      | @cons _ b _ hab q' =>
        by_cases hbu : b.val = u
        · exact ⟨⟨a.val, haS⟩, hac, hbu ▸ hab.symm⟩
        · have hbS : b.val ∉ S := by
            rw [hS_eq]
            rintro (h | h)
            · exact hbu h
            · exact b.property h
          have hbc : (G.induce Sᶜ).connectedComponentMk ⟨b.val, hbS⟩ = c := by
            rw [← hac]
            exact ConnectedComponent.sound (Adj.reachable (G := G.induce Sᶜ) hab.symm)
          exact ih q' (by simpa using hlen) hbS hbc
  obtain ⟨w, hwc, hwa⟩ := hmem_c p.length p rfl x.property hx
  exact hno w hwc hwa

/-- In a locally finite 2-vertex-connected graph, only finitely many 2-separators (and hence only
finitely many Tutte pairs) contain a given vertex `u`. -/
theorem finite_isTwoSep_mem {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsVertexConnected 2) (u : V) :
    {S : Set V | G.IsTwoSep S ∧ u ∈ S}.Finite := by
  classical
  let N : Set V := G.neighborSet u
  have hN : N.Finite := by
    have := (G.neighborFinset u).finite_toSet
    rwa [coe_neighborFinset] at this
  let A : Set (Set V) := (fun v ↦ ({u, v} : Set V)) '' N
  have hA : A.Finite := hN.image _
  let B : Set (Set V) :=
    ⋃ (p : {p : V × V // p.1 ∈ N ∧ p.2 ∈ N}), {S : Set V | S.ncard = 2 ∧
        G.Separates S p.val.1 p.val.2}
  have hB : B.Finite := by
    have hfinIdx : Finite {p : V × V // p.1 ∈ N ∧ p.2 ∈ N} :=
      Set.finite_coe_iff.mpr (hN.prod hN)
    exact Set.finite_iUnion fun p ↦ finite_twoSep_separating hG p.val.1 p.val.2
  refine (hA.union hB).subset fun S ⟨hS, huS⟩ ↦ ?_
  obtain ⟨v, hvS, huv⟩ : ∃ v ∈ S, v ≠ u := by
    obtain ⟨a, b, hab, hEq⟩ := Set.ncard_eq_two.mp hS.1
    rw [hEq] at huS ⊢
    rcases huS with rfl | rfl
    · exact ⟨b, by simp, hab.symm⟩
    · exact ⟨a, by simp, hab⟩
  have hS_eq : S = {u, v} :=
    (Set.eq_of_subset_of_ncard_le (Set.pair_subset huS hvS)
      (by rw [Set.ncard_pair huv.symm, hS.1]) hS.finite).symm
  by_cases huv_adj : G.Adj u v
  · exact Or.inl ⟨v, huv_adj, hS_eq.symm⟩
  · right
    obtain ⟨a, b, haS, hbS, hnr⟩ := hS.exists_separates hG
    let ca := (G.induce Sᶜ).connectedComponentMk ⟨a, haS⟩
    let cb := (G.induce Sᶜ).connectedComponentMk ⟨b, hbS⟩
    have hcab : ca ≠ cb := fun heq ↦ hnr (ConnectedComponent.exact heq)
    obtain ⟨wa, hwa_c, hwa_adj⟩ := hS.exists_adj_in_component hG huS ca
    obtain ⟨wb, hwb_c, hwb_adj⟩ := hS.exists_adj_in_component hG huS cb
    refine Set.mem_iUnion.mpr ⟨⟨(wa.val, wb.val), hwa_adj, hwb_adj⟩, hS.1, wa.property,
        wb.property, fun hr ↦ ?_⟩
    exact hcab (hwa_c.symm.trans ((ConnectedComponent.sound hr).trans hwb_c))

/-- In a locally finite 2-vertex-connected graph, only finitely many Tutte pairs contain `u`. -/
theorem finite_isTuttePair_mem {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsVertexConnected 2) (u : V) :
    {S : Set V | G.IsTuttePair S ∧ u ∈ S}.Finite :=
  (finite_isTwoSep_mem hG u).subset fun _ ⟨h, hu⟩ ↦ ⟨h.1, hu⟩

end TuttePairs

end SimpleGraph
