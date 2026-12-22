module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessTree
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Three-Branch Witness Bound, Isometric Tree Betti Bound, and Master Orbit Bound

This module builds on `PaperLib.Combinatorics.GraphMinor.PlanarAccessTree` to establish:
1. The 3-branch witness counting bound on arbitrary trees
   (`SimpleGraph.IsTree.branch3_finite_and_ncard_le`),
2. The `ZMod 2` rank-nullity Betti bound for isometric group actions on trees, permitting edge
   inversions (`SimpleGraph.IsTree.card_edgeOrbits_le`), and
3. The unified master structure-tree orbit bound
   (`SimpleGraph.NestedCuts.card_unorientedCut_orbits_le`), which does **not** require `H` to be
   locally finite and therefore applies both to primal graphs and to planar duals with infinite
   faces.

## Main declarations

* `SimpleGraph.branch3`, `SimpleGraph.IsTree.branch3_finite_and_ncard_le`: 3-branch witness bound.
* `SimpleGraph.edgeMulAction`, `SimpleGraph.EdgeOrbits`, `SimpleGraph.mkEdgeOrbit`,
  `SimpleGraph.IsTree.card_edgeOrbits_le`: `ZMod 2` Betti bound for isometric tree actions.
* `SimpleGraph.masterCutOrbitBound`, `SimpleGraph.NestedCuts.treeVertexAction`,
  `SimpleGraph.NestedCuts.unorientedAction`, `SimpleGraph.NestedCuts.card_unorientedCut_orbits_le`:
  the unified master structure-tree orbit bound.
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Three-Branch Witness Bound on Trees -/

section Branch3Bound

variable {I : Type*}

lemma IsTree.treeSide_subset_of_adj_ne {T : SimpleGraph I} (hT : T.IsTree) {t s₁ s₂ : I}
    (h1 : T.Adj t s₁) (h2 : T.Adj t s₂) (hne : s₁ ≠ s₂) :
    treeSide T s₂ t ⊆ treeSide T t s₁ := by
  classical
  intro x hx
  obtain ⟨w, hw⟩ := reachable_deleteEdges_iff_exists_walk.mp hx
  have ht_not : t ∉ w.support := fun ht ↦
    hT.notMem_treeSide h2.symm (reachable_deleteEdges_iff_exists_walk.mpr
      ⟨w.takeUntil t ht, fun hmem ↦ hw (Walk.edges_takeUntil_subset_edges w ht hmem)⟩)
  have hw_av : s(t, s₁) ∉ w.edges := fun hmem ↦
    ht_not (Walk.fst_mem_support_of_mem_edges w hmem)
  have hts_ne : s(t, s₂) ≠ s(t, s₁) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, hEq⟩ | ⟨hEq, _⟩
    · exact hne hEq.symm
    · exact h1.ne hEq
  exact reachable_deleteEdges_iff_exists_walk.mpr
    ⟨Walk.cons h2 w, fun hmem ↦ (List.mem_cons.mp hmem).elim (fun h ↦ hts_ne h.symm) hw_av⟩

lemma IsTree.disjoint_treeSide_of_adj_ne {T : SimpleGraph I} (hT : T.IsTree) {t s₁ s₂ : I}
    (h1 : T.Adj t s₁) (h2 : T.Adj t s₂) (hne : s₁ ≠ s₂) :
    Disjoint (treeSide T s₁ t) (treeSide T s₂ t) :=
  (hT.disjoint_treeSide h1.symm).mono_right (hT.treeSide_subset_of_adj_ne h1 h2 hne)

lemma IsTree.exists_adj_toward_of_ne {T : SimpleGraph I} (hT : T.IsTree) {t t' : I} (hne : t ≠ t') :
    ∃ r r' : I, T.Adj t r ∧ T.Adj t' r' ∧
      (∀ s : I, T.Adj t s → s ≠ r → treeSide T s t ⊆ treeSide T r' t') ∧
      (∀ s' : I, T.Adj t' s' → s' ≠ r' → treeSide T s' t' ⊆ treeSide T r t) := by
  classical
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path t t'
  cases hp_eq : p with
  | nil => exact (hne rfl).elim
  | @cons _ r _ htr q =>
    have ht_not_q : t ∉ q.support := by
      rw [hp_eq] at hp
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    cases hpr_eq : p.reverse with
    | nil => exact (hne rfl).elim
    | @cons _ r' _ ht'r' q' =>
      have ht'_not_q' : t' ∉ q'.support := by
        have hprev : p.reverse.IsPath := hp.reverse
        rw [hpr_eq] at hprev
        have hnd := hprev.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have ht'_mem_r : t' ∈ treeSide T r t :=
        reachable_deleteEdges_iff_exists_walk.mpr
          ⟨q, fun hmem ↦ ht_not_q (Walk.snd_mem_support_of_mem_edges q hmem)⟩
      have ht_mem_r' : t ∈ treeSide T r' t' :=
        reachable_deleteEdges_iff_exists_walk.mpr
          ⟨q', fun hmem ↦ ht'_not_q' (Walk.snd_mem_support_of_mem_edges q' hmem)⟩
      have hsub : ∀ {a b ra rb s : I}, a ≠ b → T.Adj a ra → T.Adj b rb → T.Adj a s → s ≠ ra →
          b ∈ treeSide T ra a → a ∈ treeSide T rb b →
          treeSide T s a ⊆ treeSide T rb b := by
        intro a b ra rb s hab hara hbrb has hsra hb_ra ha_rb x hx
        obtain ⟨w, hw⟩ := reachable_deleteEdges_iff_exists_walk.mp hx
        have hdisj := hT.disjoint_treeSide_of_adj_ne has hara hsra
        have hb_not_w : b ∉ w.support := fun hbw ↦
          Set.disjoint_left.mp hdisj
            (reachable_deleteEdges_iff_exists_walk.mpr
              ⟨w.takeUntil b hbw, fun hm ↦ hw (Walk.edges_takeUntil_subset_edges w hbw hm)⟩) hb_ra
        have hw_av : s(rb, b) ∉ w.edges := fun hm ↦
          hb_not_w (Walk.snd_mem_support_of_mem_edges w hm)
        have hs_ne_b : s ≠ b := fun h ↦
          Set.disjoint_left.mp hdisj (h ▸ self_mem_treeSide T s a) hb_ra
        have has_ne : s(a, s) ≠ s(rb, b) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hs_ne_b h2
          · exact hab h1
        have ha_x : (T.deleteEdges {s(rb, b)}).Reachable a x :=
          reachable_deleteEdges_iff_exists_walk.mpr
            ⟨Walk.cons has w, fun hm ↦ (List.mem_cons.mp hm).elim (fun h ↦ has_ne h.symm) hw_av⟩
        exact ha_rb.trans ha_x
      exact ⟨r, r', htr, ht'r',
        fun s hs hsr ↦ hsub hne htr ht'r' hs hsr ht'_mem_r ht_mem_r',
        fun s' hs' hsr' ↦ hsub hne.symm ht'r' htr hs' hsr' ht_mem_r' ht'_mem_r⟩

/-- Vertices of a tree `T` at which a finite set `F` meets at least three distinct branches. -/
def branch3 (T : SimpleGraph I) (F : Finset I) : Set I :=
  {t : I | ∃ s₁ s₂ s₃ : I, s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ ∧
    T.Adj t s₁ ∧ T.Adj t s₂ ∧ T.Adj t s₃ ∧
    (∃ x ∈ F, x ∈ treeSide T s₁ t) ∧
    (∃ x ∈ F, x ∈ treeSide T s₂ t) ∧
    (∃ x ∈ F, x ∈ treeSide T s₃ t)}

@[simp]
lemma mem_branch3_iff {T : SimpleGraph I} {F : Finset I} {t : I} :
    t ∈ branch3 T F ↔ ∃ s₁ s₂ s₃ : I, s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ ∧
      T.Adj t s₁ ∧ T.Adj t s₂ ∧ T.Adj t s₃ ∧
      (∃ x ∈ F, x ∈ treeSide T s₁ t) ∧
      (∃ x ∈ F, x ∈ treeSide T s₂ t) ∧
      (∃ x ∈ F, x ∈ treeSide T s₃ t) := Iff.rfl

/-- Deleting a single vertex `a` from `F` removes at most one vertex from `branch3 T F`. -/
lemma IsTree.branch3_sdiff_erase_subsingleton [DecidableEq I] {T : SimpleGraph I} (hT : T.IsTree)
    (F : Finset I) (a : I) :
    (branch3 T F \ branch3 T (F.erase a)).Subsingleton := by
  have huniq : ∀ t ∈ branch3 T F \ branch3 T (F.erase a),
      ∃ sa s₁ s₂ : I, sa ≠ s₁ ∧ sa ≠ s₂ ∧ s₁ ≠ s₂ ∧
        T.Adj t sa ∧ T.Adj t s₁ ∧ T.Adj t s₂ ∧
        a ∈ treeSide T sa t ∧ (∀ x ∈ F.erase a, x ∉ treeSide T sa t) ∧
        (∃ x ∈ F.erase a, x ∈ treeSide T s₁ t) ∧
        (∃ x ∈ F.erase a, x ∈ treeSide T s₂ t) := by
    rintro t ⟨⟨s₁, s₂, s₃, h12, h13, h23, ha1, ha2, ha3, ⟨x₁, hx₁F, hx₁⟩,
      ⟨x₂, hx₂F, hx₂⟩, ⟨x₃, hx₃F, hx₃⟩⟩, hnot⟩
    have hex_only : ∀ (s : I), T.Adj t s → (∃ x ∈ F, x ∈ treeSide T s t) →
        (∃ x ∈ F.erase a, x ∈ treeSide T s t) ∨
        (a ∈ treeSide T s t ∧ ∀ x ∈ F.erase a, x ∉ treeSide T s t) := by
      intro s _ ⟨x, hxF, hx⟩
      by_cases hex : ∃ y ∈ F.erase a, y ∈ treeSide T s t
      · exact Or.inl hex
      · right
        push Not at hex
        have hxa : x = a := by_contra fun hne ↦ hex x (Finset.mem_erase.mpr ⟨hne, hxF⟩) hx
        exact ⟨hxa ▸ hx, hex⟩
    rcases hex_only s₁ ha1 ⟨x₁, hx₁F, hx₁⟩ with h1 | ⟨ha1', hno1⟩
    · rcases hex_only s₂ ha2 ⟨x₂, hx₂F, hx₂⟩ with h2 | ⟨ha2', hno2⟩
      · rcases hex_only s₃ ha3 ⟨x₃, hx₃F, hx₃⟩ with h3 | ⟨ha3', hno3⟩
        · exact (hnot ⟨s₁, s₂, s₃, h12, h13, h23, ha1, ha2, ha3, h1, h2, h3⟩).elim
        · exact ⟨s₃, s₁, s₂, h13.symm, h23.symm, h12, ha3, ha1, ha2, ha3', hno3, h1, h2⟩
      · rcases hex_only s₃ ha3 ⟨x₃, hx₃F, hx₃⟩ with h3 | ⟨ha3', _⟩
        · exact ⟨s₂, s₁, s₃, h12.symm, h23, h13, ha2, ha1, ha3, ha2', hno2, h1, h3⟩
        · exact (Set.disjoint_left.mp (hT.disjoint_treeSide_of_adj_ne ha2 ha3 h23) ha2' ha3').elim
    · rcases hex_only s₂ ha2 ⟨x₂, hx₂F, hx₂⟩ with h2 | ⟨ha2', _⟩
      · rcases hex_only s₃ ha3 ⟨x₃, hx₃F, hx₃⟩ with h3 | ⟨ha3', _⟩
        · exact ⟨s₁, s₂, s₃, h12, h13, h23, ha1, ha2, ha3, ha1', hno1, h2, h3⟩
        · exact (Set.disjoint_left.mp (hT.disjoint_treeSide_of_adj_ne ha1 ha3 h13) ha1' ha3').elim
      · exact (Set.disjoint_left.mp (hT.disjoint_treeSide_of_adj_ne ha1 ha2 h12) ha1' ha2').elim
  intro t ht t' ht'
  by_contra hne
  obtain ⟨sa, s₁, s₂, _, _, h12, hasa, has1, has2, ha_sa, hno_sa, ⟨y₁, hy₁, hy₁s⟩,
    ⟨y₂, hy₂, hy₂s⟩⟩ := huniq t ht
  obtain ⟨sa', s₁', s₂', _, _, h12', hasa', has1', has2', ha_sa', hno_sa', ⟨y₁', hy₁', hy₁s'⟩,
    ⟨y₂', hy₂', hy₂s'⟩⟩ := huniq t' ht'
  obtain ⟨r, r', htr, ht'r', hsub_t, hsub_t'⟩ := hT.exists_adj_toward_of_ne hne
  have hne_r : sa ≠ r := by
    rintro rfl
    by_cases h1 : s₁' = r'
    · have h2 : s₂' ≠ r' := fun h ↦ h12' (h1.trans h.symm)
      exact hno_sa y₂' hy₂' (hsub_t' s₂' has2' h2 hy₂s')
    · exact hno_sa y₁' hy₁' (hsub_t' s₁' has1' h1 hy₁s')
  have hne_r' : sa' ≠ r' := by
    rintro rfl
    by_cases h1 : s₁ = r
    · have h2 : s₂ ≠ r := fun h ↦ h12 (h1.trans h.symm)
      exact hno_sa' y₂ hy₂ (hsub_t s₂ has2 h2 hy₂s)
    · exact hno_sa' y₁ hy₁ (hsub_t s₁ has1 h1 hy₁s)
  have ha_r' : a ∈ treeSide T r' t' := hsub_t sa hasa hne_r ha_sa
  exact Set.disjoint_left.mp (hT.disjoint_treeSide_of_adj_ne hasa' ht'r' hne_r') ha_sa' ha_r'

/-- Every finite set `F` in a tree `T` meets at least three branches at finitely many vertices,
and in fact at most `F.card` vertices. -/
theorem IsTree.branch3_finite_and_ncard_le {T : SimpleGraph I} (hT : T.IsTree) (F : Finset I) :
    (branch3 T F).Finite ∧ (branch3 T F).ncard ≤ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hemp : branch3 T ∅ = ∅ := by ext t; simp [branch3]
    rw [hemp]; exact ⟨Set.finite_empty, by simp⟩
  | @insert a F' ha ih =>
    have her : (insert a F').erase a = F' := Finset.erase_insert ha
    have hsub_sing : (branch3 T (insert a F') \ branch3 T F').Subsingleton := by
      have h := hT.branch3_sdiff_erase_subsingleton (insert a F') a
      rwa [her] at h
    have hun : branch3 T (insert a F') ⊆ branch3 T F' ∪ (branch3 T (insert a F') \ branch3 T F') :=
      fun x hx ↦ if hx' : x ∈ branch3 T F' then Or.inl hx' else Or.inr ⟨hx, hx'⟩
    have hfin_diff : (branch3 T (insert a F') \ branch3 T F').Finite := hsub_sing.finite
    have hfin : (branch3 T (insert a F')).Finite := (ih.1.union hfin_diff).subset hun
    have hdiff_le : (branch3 T (insert a F') \ branch3 T F').ncard ≤ 1 := by
      rcases hsub_sing.eq_empty_or_singleton with hemp | ⟨x, hEq⟩
      · rw [hemp, Set.ncard_empty]; omega
      · rw [hEq, Set.ncard_singleton]
    have hle : (branch3 T (insert a F')).ncard ≤ (branch3 T F').ncard + 1 :=
      (Set.ncard_le_ncard hun (ih.1.union hfin_diff)).trans
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hdiff_le _))
    rw [Finset.card_insert_of_notMem ha]
    exact ⟨hfin, by omega⟩

end Branch3Bound

/-! ### 2. `ZMod 2` Rank-Nullity Betti Bound for Isometric Tree Actions -/

section BettiBound

/-- Induced `MulAction` of an isometric group `Γ` on the edge set `G.edgeSet`. -/
@[instance_reducible]
def edgeMulAction {V : Type*} (G : SimpleGraph V) (Γ : Type*) [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] : MulAction Γ G.edgeSet where
  smul g e := ⟨Sym2.map (g • ·) e.val, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    exact (IsIsometricAction.adj_smul_iff g).mpr he⟩
  one_smul e := by
    apply Subtype.ext
    change Sym2.map ((1 : Γ) • ·) e.val = e.val
    have h1 : ((1 : Γ) • · : V → V) = id := funext (one_smul Γ)
    rw [h1, Sym2.map_id]; rfl
  mul_smul g h e := by
    apply Subtype.ext
    change Sym2.map ((g * h) • ·) e.val = Sym2.map (g • ·) (Sym2.map (h • ·) e.val)
    rw [Sym2.map_map]
    congr 1; ext v; exact mul_smul g h v

/-- The quotient of `G.edgeSet` by the induced isometric action of `Γ`. -/
abbrev EdgeOrbits {V : Type*} (G : SimpleGraph V) (Γ : Type*) [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] : Type _ :=
  @MulAction.orbitRel.Quotient Γ G.edgeSet _ (edgeMulAction G Γ)

/-- Orbit projection for edges under `edgeMulAction`. -/
def mkEdgeOrbit {V : Type*} (G : SimpleGraph V) (Γ : Type*) [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (e : G.edgeSet) : EdgeOrbits G Γ :=
  @Quotient.mk G.edgeSet (@MulAction.orbitRel Γ G.edgeSet _ (edgeMulAction G Γ)) e

lemma mkEdgeOrbit_smul {V : Type*} (G : SimpleGraph V) (Γ : Type*) [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) (e : G.edgeSet) :
    mkEdgeOrbit G Γ ⟨Sym2.map (g • ·) e.val, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      exact (IsIsometricAction.adj_smul_iff g).mpr he⟩ = mkEdgeOrbit G Γ e := by
  let _ : MulAction Γ G.edgeSet := edgeMulAction G Γ
  exact @Quotient.sound G.edgeSet (@MulAction.orbitRel Γ G.edgeSet _ (edgeMulAction G Γ)) _ _
    ⟨g, rfl⟩

private def walkOrbitSum {I Γ : Type*} {T : SimpleGraph I} [Group Γ] [MulAction Γ I]
    (hT_iso : T.IsIsometricAction Γ)
    (α : @EdgeOrbits I T Γ _ _ hT_iso → ZMod 2) : ∀ {x y : I}, T.Walk x y → ZMod 2
  | _, _, .nil => 0
  | _, _, .cons h q => α (@mkEdgeOrbit I T Γ _ _ hT_iso ⟨s(_, _), h⟩) + walkOrbitSum hT_iso α q

/-- **Isometric Tree Betti Bound (`ZMod 2` rank-nullity, allowing edge inversions)**:
given a connected graph `H` on nonempty `U`, a tree `T` on `I`, an isometric `Γ`-action on both,
and a `Γ`-equivariant map `π : U → I`,
`|E(T)/Γ| + 1 ≤ |V(T)/Γ| + |E(H)/Γ|`. -/
theorem IsTree.card_edgeOrbits_le {U I Γ : Type*} [Nonempty U]
    {H : SimpleGraph U} (hH : H.Connected)
    {T : SimpleGraph I} (hT : T.IsTree)
    [Group Γ] [MulAction Γ U] [MulAction Γ I]
    (hH_iso : H.IsIsometricAction Γ) (hT_iso : T.IsIsometricAction Γ)
    (π : U → I) (hπ : ∀ (g : Γ) (u : U), π (g • u) = g • π u)
    (hfin_I : Finite (MulAction.orbitRel.Quotient Γ I))
    (hfin_Te : Finite (@EdgeOrbits I T Γ _ _ hT_iso))
    (hfin_He : Finite (@EdgeOrbits U H Γ _ _ hH_iso)) :
    Nat.card (@EdgeOrbits I T Γ _ _ hT_iso) + 1 ≤
      Nat.card (MulAction.orbitRel.Quotient Γ I) + Nat.card (@EdgeOrbits U H Γ _ _ hH_iso) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (MulAction.orbitRel.Quotient Γ I) := Fintype.ofFinite _
  let _ : Fintype (@EdgeOrbits I T Γ _ _ hT_iso) := Fintype.ofFinite _
  let _ : Fintype (@EdgeOrbits U H Γ _ _ hH_iso) := Fintype.ofFinite _
  let _ : MulAction Γ T.edgeSet := @edgeMulAction I T Γ _ _ hT_iso
  let _ : MulAction Γ H.edgeSet := @edgeMulAction U H Γ _ _ hH_iso
  let Qv := MulAction.orbitRel.Quotient Γ I
  let Qe := @EdgeOrbits I T Γ _ _ hT_iso
  let Qh := @EdgeOrbits U H Γ _ _ hH_iso
  let pathT : ∀ x y : I, T.Walk x y := fun x y ↦ (hT.existsUnique_path x y).choose
  have hpathT_isPath : ∀ x y : I, (pathT x y).IsPath := fun x y ↦
    (hT.existsUnique_path x y).choose_spec.1
  have hpathT_uniq : ∀ {x y : I} (p : T.Walk x y), p.IsPath → p = pathT x y := fun p hp ↦
    (hT.existsUnique_path _ _).choose_spec.2 p hp
  have hpathT_rev : ∀ x y : I, pathT y x = (pathT x y).reverse := fun x y ↦
    (hpathT_uniq (pathT x y).reverse (hpathT_isPath x y).reverse).symm
  have hpathT_smul : ∀ (g : Γ) (x y : I),
      pathT (g • x) (g • y) = (pathT x y).map (T.mulActionIso g).toHom := fun g x y ↦ by
    have hp : ((pathT x y).map (T.mulActionIso g).toHom).IsPath :=
      (hpathT_isPath x y).map (T.mulActionIso g).injective
    exact (hpathT_uniq _ hp).symm
  let walkSum : (Qe → ZMod 2) → ∀ {x y : I}, T.Walk x y → ZMod 2 := walkOrbitSum hT_iso
  have hwalkSum_nil : ∀ (α : Qe → ZMod 2) (x : I), walkSum α (Walk.nil : T.Walk x x) = 0 :=
    fun _ _ ↦ rfl
  have hwalkSum_cons : ∀ (α : Qe → ZMod 2) {x y z : I} (h : T.Adj x y) (q : T.Walk y z),
      walkSum α (Walk.cons h q) =
        α (@mkEdgeOrbit I T Γ _ _ hT_iso ⟨s(x, y), h⟩) + walkSum α q := by
    intro _ _ _ _ _ _; rfl
  have hwalkSum_append : ∀ (α : Qe → ZMod 2) {x y z : I} (p : T.Walk x y) (q : T.Walk y z),
      walkSum α (p.append q) = walkSum α p + walkSum α q := by
    intro α x y z p q
    induction p with
    | nil => simp only [Walk.nil_append, hwalkSum_nil, zero_add]
    | cons h p' ih => simp only [Walk.cons_append, hwalkSum_cons, ih, add_assoc]
  have hwalkSum_reverse : ∀ (α : Qe → ZMod 2) {x y : I} (p : T.Walk x y),
      walkSum α p.reverse = walkSum α p := by
    intro α x y p
    induction p with
    | nil => rfl
    | @cons a b c hab p' ih =>
      rw [Walk.reverse_cons, hwalkSum_append, ih, hwalkSum_cons, hwalkSum_cons, hwalkSum_nil,
        add_zero]
      have heq : (⟨s(b, a), hab.symm⟩ : T.edgeSet) = ⟨s(a, b), hab⟩ := Subtype.ext Sym2.eq_swap
      rw [heq, add_comm]
  have hwalkSum_smul : ∀ (α : Qe → ZMod 2) (g : Γ) {x y : I} (p : T.Walk x y),
      walkSum α (p.map (T.mulActionIso g).toHom) = walkSum α p := by
    intro α g x y p
    induction p with
    | nil => rfl
    | @cons a b c hab p' ih =>
      rw [Walk.map_cons, hwalkSum_cons, hwalkSum_cons, ih]
      congr 1
      exact congrArg α (@mkEdgeOrbit_smul I T Γ _ _ hT_iso g ⟨s(a, b), hab⟩)
  have hwalkSum_add : ∀ (α β : Qe → ZMod 2) {x y : I} (p : T.Walk x y),
      walkSum (α + β) p = walkSum α p + walkSum β p := by
    intro α β x y p
    induction p with
    | nil => simp only [hwalkSum_nil, add_zero]
    | cons h p' ih =>
      rw [hwalkSum_cons, hwalkSum_cons, hwalkSum_cons, ih]; simp only [Pi.add_apply]; ring
  have hwalkSum_smul_zmod : ∀ (c : ZMod 2) (α : Qe → ZMod 2) {x y : I} (p : T.Walk x y),
      walkSum (c • α) p = c * walkSum α p := by
    intro c α x y p
    induction p with
    | nil => simp only [hwalkSum_nil, mul_zero]
    | cons h p' ih =>
      rw [hwalkSum_cons, hwalkSum_cons, ih]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hpot_adj : ∀ (α : Qe → ZMod 2) (r x y : I) (hxy : T.Adj x y),
      walkSum α (pathT r x) + walkSum α (pathT r y) =
        α (@mkEdgeOrbit I T Γ _ _ hT_iso ⟨s(x, y), hxy⟩) := by
    intro α r x y hxy
    have hz2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
    by_cases hy : y ∈ (pathT r x).support
    · have htake : (pathT r x).takeUntil y hy = pathT r y :=
        hpathT_uniq _ ((hpathT_isPath r x).takeUntil hy)
      have hdrop_path : ((pathT r x).dropUntil y hy).IsPath :=
        (hpathT_isPath r x).dropUntil hy
      have hdrop_eq : (pathT r x).dropUntil y hy = Walk.cons hxy.symm Walk.nil := by
        have hp1 : (Walk.cons hxy.symm Walk.nil : T.Walk y x).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne.symm])
        exact (hT.existsUnique_path y x).unique hdrop_path hp1
      have hspec := (pathT r x).take_spec hy
      have hsum : walkSum α (pathT r x) =
          walkSum α (pathT r y) + α (@mkEdgeOrbit I T Γ _ _ hT_iso ⟨s(x, y), hxy⟩) := by
        rw [← hspec, hwalkSum_append, htake, hdrop_eq, hwalkSum_cons, hwalkSum_nil, add_zero]
        have heq : (⟨s(y, x), hxy.symm⟩ : T.edgeSet) = ⟨s(x, y), hxy⟩ := Subtype.ext Sym2.eq_swap
        rw [heq]
      rw [hsum, add_comm (walkSum α (pathT r y)), add_assoc, hz2, add_zero]
    · have hcons : (pathT r x).append (Walk.cons hxy Walk.nil) = pathT r y := by
        refine hpathT_uniq _ ?_
        rw [Walk.isPath_def, Walk.support_append]
        have hnd := (hpathT_isPath r x).support_nodup
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_append,
          List.nodup_singleton, List.mem_singleton, true_and]
        refine ⟨hnd, fun a ha b hb ↦ by subst hb; exact fun hEq ↦ hy (hEq ▸ ha)⟩
      have hsum : walkSum α (pathT r y) =
          walkSum α (pathT r x) + α (@mkEdgeOrbit I T Γ _ _ hT_iso ⟨s(x, y), hxy⟩) := by
        rw [← hcons, hwalkSum_append, hwalkSum_cons, hwalkSum_nil, add_zero]
      rw [hsum, ← add_assoc, hz2, zero_add]
  have hpot_walk : ∀ (α : Qe → ZMod 2) (r : I) {x y : I} (w : T.Walk x y),
      walkSum α (pathT r x) + walkSum α (pathT r y) = walkSum α w := by
    intro α r x y w
    have hz2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
    induction w with
    | nil => rw [hwalkSum_nil, hz2]
    | @cons a b c hab q ih =>
      rw [hwalkSum_cons]
      have h1 := hpot_adj α r a b hab
      calc walkSum α (pathT r a) + walkSum α (pathT r c)
          = (walkSum α (pathT r a) + walkSum α (pathT r b)) +
              (walkSum α (pathT r b) + walkSum α (pathT r c)) := by
            rw [add_assoc, ← add_assoc (walkSum α (pathT r b)), hz2, zero_add]
        _ = α (@mkEdgeOrbit I T Γ _ _ hT_iso ⟨s(a, b), hab⟩) + walkSum α q := by rw [h1, ih]
  let dFun : (Qv → ZMod 2) → (Qe → ZMod 2) := fun f ↦
    Quotient.lift (fun e : T.edgeSet ↦
      Sym2.lift ⟨fun a b ↦ f (Quotient.mk _ a) + f (Quotient.mk _ b),
        fun _ _ ↦ add_comm _ _⟩ e.val)
      (fun e₁ e₂ ⟨g, hg⟩ ↦ by
        rcases e₁ with ⟨e₁, he₁⟩
        rcases e₂ with ⟨e₂, he₂⟩
        have hEq : Sym2.map (g • ·) e₂ = e₁ := congrArg Subtype.val hg
        subst hEq
        induction e₂ using Sym2.ind with | _ a b =>
        change f (Quotient.mk _ (g • a)) + f (Quotient.mk _ (g • b)) =
          f (Quotient.mk _ a) + f (Quotient.mk _ b)
        have ha : (Quotient.mk (MulAction.orbitRel Γ I) (g • a)) = Quotient.mk _ a :=
          Quotient.sound ⟨g, rfl⟩
        have hb : (Quotient.mk (MulAction.orbitRel Γ I) (g • b)) = Quotient.mk _ b :=
          Quotient.sound ⟨g, rfl⟩
        rw [ha, hb])
  let dLin : (Qv → ZMod 2) →ₗ[ZMod 2] (Qe → ZMod 2) :=
    { toFun := dFun
      map_add' := fun f₁ f₂ ↦ by
        ext q
        induction q using Quotient.inductionOn with | _ e =>
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ a b =>
        change (f₁ _ + f₂ _) + (f₁ _ + f₂ _) = (f₁ _ + f₁ _) + (f₂ _ + f₂ _); ring
      map_smul' := fun c f ↦ by
        ext q
        induction q using Quotient.inductionOn with | _ e =>
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ a b =>
        change c * f _ + c * f _ = c * (f _ + f _); ring }
  let phiFun : (Qe → ZMod 2) → (Qh → ZMod 2) := fun α ↦
    Quotient.lift (fun e : H.edgeSet ↦
      Sym2.lift ⟨fun u v ↦ walkSum α (pathT (π u) (π v)),
        fun u v ↦ by dsimp only; rw [hpathT_rev, hwalkSum_reverse]⟩ e.val)
      (fun e₁ e₂ ⟨g, hg⟩ ↦ by
        rcases e₁ with ⟨e₁, he₁⟩
        rcases e₂ with ⟨e₂, he₂⟩
        have hEq : Sym2.map (g • ·) e₂ = e₁ := congrArg Subtype.val hg
        subst hEq
        induction e₂ using Sym2.ind with | _ u v =>
        change walkSum α (pathT (π (g • u)) (π (g • v))) = walkSum α (pathT (π u) (π v))
        rw [hπ g u, hπ g v, hpathT_smul]
        exact hwalkSum_smul α g (pathT (π u) (π v)))
  let phiLin : (Qe → ZMod 2) →ₗ[ZMod 2] (Qh → ZMod 2) :=
    { toFun := phiFun
      map_add' := fun α β ↦ by
        ext q
        induction q using Quotient.inductionOn with | _ e =>
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
        exact hwalkSum_add α β (pathT (π u) (π v))
      map_smul' := fun c α ↦ by
        ext q
        induction q using Quotient.inductionOn with | _ e =>
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
        exact hwalkSum_smul_zmod c α (pathT (π u) (π v)) }
  have hker_le : LinearMap.ker phiLin ≤ LinearMap.range dLin := by
    intro α hα
    rw [LinearMap.mem_ker] at hα
    obtain ⟨u₀⟩ := ‹Nonempty U›
    let r : I := π u₀
    let pot : I → ZMod 2 := fun x ↦ walkSum α (pathT r x)
    have hpot_Hadj : ∀ {u v : U}, H.Adj u v → pot (π u) + pot (π v) = 0 := fun {u v} huv ↦ by
      rw [hpot_walk α r (pathT (π u) (π v))]
      exact congrFun hα (@mkEdgeOrbit U H Γ _ _ hH_iso ⟨s(u, v), huv⟩)
    have hpot_Hwalk : ∀ {u v : U} (w : H.Walk u v), pot (π u) + pot (π v) = 0 := by
      have hz2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
      intro u v w
      induction w with
      | nil => exact hz2 _
      | @cons a b c hab q ih =>
        calc pot (π a) + pot (π c)
            = (pot (π a) + pot (π b)) + (pot (π b) + pot (π c)) := by
              rw [add_assoc, ← add_assoc (pot (π b)), hz2, zero_add]
          _ = 0 := by rw [hpot_Hadj hab, ih, add_zero]
    have hpot_smul : ∀ (g : Γ) (x : I), pot (g • x) = pot x := by
      intro g x
      obtain ⟨w⟩ := hH.preconnected u₀ (g • u₀)
      have hgr0 : pot (g • r) = 0 := by
        have h0 := hpot_Hwalk w
        have hr0 : pot r = 0 := by
          have hnil : pathT r r = Walk.nil := (hpathT_uniq Walk.nil Walk.IsPath.nil).symm
          simp only [pot, hnil, hwalkSum_nil]
        rw [hπ g u₀] at h0
        change pot r + pot (g • r) = 0 at h0
        rwa [hr0, zero_add] at h0
      have hgx : pot (g • r) + pot (g • x) = walkSum α (pathT (g • r) (g • x)) :=
        hpot_walk α r (pathT (g • r) (g • x))
      rw [hgr0, zero_add, hpathT_smul] at hgx
      exact hgx.trans (hwalkSum_smul α g (pathT r x))
    let f : Qv → ZMod 2 := Quotient.lift pot (fun x y ⟨g, hg⟩ ↦ by
      dsimp only at hg; rw [← hg]; exact hpot_smul g y)
    refine ⟨f, ?_⟩
    ext q
    induction q using Quotient.inductionOn with | _ e =>
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    change pot a + pot b = α (@mkEdgeOrbit I T Γ _ _ hT_iso ⟨s(a, b), he⟩)
    exact hpot_adj α r a b he
  have hd_ker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker dLin) := by
    have h1_mem : (fun _ : Qv ↦ (1 : ZMod 2)) ∈ LinearMap.ker dLin := by
      rw [LinearMap.mem_ker]
      ext q
      induction q using Quotient.inductionOn with | _ e =>
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ a b =>
      change (1 : ZMod 2) + 1 = 0; decide
    have h1_ne : (fun _ : Qv ↦ (1 : ZMod 2)) ≠ 0 := by
      intro h
      obtain ⟨u₀⟩ := ‹Nonempty U›
      exact one_ne_zero (congrFun h (Quotient.mk _ (π u₀)))
    have hnt : Nontrivial (LinearMap.ker dLin) :=
      ⟨⟨⟨_, h1_mem⟩, 0, fun h ↦ h1_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hrn_d := dLin.finrank_range_add_finrank_ker
  have hrn_phi := phiLin.finrank_range_add_finrank_ker
  have hdim_v : Module.finrank (ZMod 2) (Qv → ZMod 2) = Fintype.card Qv :=
    Module.finrank_fintype_fun_eq_card (ZMod 2)
  have hdim_e : Module.finrank (ZMod 2) (Qe → ZMod 2) = Fintype.card Qe :=
    Module.finrank_fintype_fun_eq_card (ZMod 2)
  have hdim_h : Module.finrank (ZMod 2) (Qh → ZMod 2) = Fintype.card Qh :=
    Module.finrank_fintype_fun_eq_card (ZMod 2)
  have hle_ker : Module.finrank (ZMod 2) (LinearMap.ker phiLin) ≤
      Module.finrank (ZMod 2) (LinearMap.range dLin) := Submodule.finrank_mono hker_le
  have hle_im : Module.finrank (ZMod 2) (LinearMap.range phiLin) ≤ Fintype.card Qh := by
    rw [← hdim_h]; exact Submodule.finrank_le _
  have hcard_e : Nat.card (@EdgeOrbits I T Γ _ _ hT_iso) = Fintype.card Qe :=
    Nat.card_eq_fintype_card
  have hcard_v : Nat.card (MulAction.orbitRel.Quotient Γ I) = Fintype.card Qv :=
    Nat.card_eq_fintype_card
  have hcard_h : Nat.card (@EdgeOrbits U H Γ _ _ hH_iso) = Fintype.card Qh :=
    Nat.card_eq_fintype_card
  omega

end BettiBound

/-! ### 3. Unified Master Structure-Tree Orbit Bound -/

section MasterBound

/-- Explicit orbit bound depending only on `(H, Γ, X, W)`, independent of the cut system `S`. -/
noncomputable def masterCutOrbitBound {U X : Type*} (H : SimpleGraph U) (Γ : Type*)
    [Group Γ] [MulAction Γ U] [H.IsIsometricAction Γ] [MulAction Γ X]
    (W : X → Finset U) : ℕ := by
  classical
  exact Nat.card (MulAction.orbitRel.Quotient Γ U) +
    (if h : Finite (MulAction.orbitRel.Quotient Γ X) then
      let _ : Fintype (MulAction.orbitRel.Quotient Γ X) := Fintype.ofFinite _
      ∑ q : MulAction.orbitRel.Quotient Γ X, (W q.out).card
    else 0) +
    Nat.card (EdgeOrbits H Γ)

/-- Induced `Γ`-action on `S.TreeVertex` for a `Γ`-invariant `NestedCuts`. -/
@[instance_reducible]
def NestedCuts.treeVertexAction {U : Type u} (S : NestedCuts U) {Γ : Type*}
    [Group Γ] [MulAction Γ U]
    (hinv : ∀ (g : Γ) {A : Set U}, A ∈ S.cuts → (g • ·) '' A ∈ S.cuts) :
    MulAction Γ S.TreeVertex where
  smul g O :=
    { orient := ((g • ·) '' ·) '' O.orient
      sub := by rintro _ ⟨A, hA, rfl⟩; exact hinv g (O.sub hA)
      dichot := fun B hB ↦ by
        have hpre : (g⁻¹ • ·) '' B ∈ S.cuts := hinv g⁻¹ hB
        have hbij : ∀ (D C : Set U), (g • ·) '' C = D ↔ C = (g⁻¹ • ·) '' D := fun D C ↦ by
          constructor
          · rintro rfl; ext x; simp [Set.mem_image]
          · rintro rfl; ext x; simp [Set.mem_image]
        have hbij_c : ∀ C : Set U, (g • ·) '' C = Bᶜ ↔ C = ((g⁻¹ • ·) '' B)ᶜ := fun C ↦ by
          rw [hbij Bᶜ C, image_smul_compl]
        simp only [Set.mem_image, hbij B, hbij_c, exists_eq_right]
        exact O.dichot _ hpre
      upward := by
        rintro _ ⟨A, hA, rfl⟩ B hB hsub
        refine ⟨(g⁻¹ • ·) '' B, O.upward A hA _ (hinv g⁻¹ hB) ?_, by ext x; simp⟩
        intro x hx
        exact ⟨g • x, hsub ⟨x, hx, rfl⟩, inv_smul_smul g x⟩
      finDiff := fun u ↦ by
        refine ((O.finDiff (g⁻¹ • u)).image ((g • ·) '' ·)).subset ?_
        rintro _ ⟨⟨A, hAO, rfl⟩, hu⟩
        exact ⟨A, ⟨hAO, fun hmem ↦ hu ⟨g⁻¹ • u, hmem, smul_inv_smul g u⟩⟩, rfl⟩ }
  one_smul O := by
    ext B
    have h1 : ∀ A : Set U, ((1 : Γ) • ·) '' A = A := fun A ↦ by ext x; simp
    change B ∈ (((1 : Γ) • ·) '' ·) '' O.orient ↔ B ∈ O.orient
    simp only [Set.mem_image, h1, exists_eq_right]
  mul_smul g h O := by
    ext B
    have hmh : ∀ A : Set U, ((g * h) • ·) '' A = (g • ·) '' ((h • ·) '' A) := fun A ↦ by
      ext x; simp [mul_smul, Set.mem_image]
    change B ∈ (((g * h) • ·) '' ·) '' O.orient ↔
      B ∈ ((g • ·) '' ·) '' (((h • ·) '' ·) '' O.orient)
    simp only [Set.mem_image, hmh]
    constructor
    · rintro ⟨A, hA, rfl⟩; exact ⟨(h • ·) '' A, ⟨A, hA, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩

/-- Induced `Γ`-action on `S.UnorientedCut` for a `Γ`-invariant `NestedCuts`. -/
@[instance_reducible]
def NestedCuts.unorientedAction {U : Type u} (S : NestedCuts U) {Γ : Type*}
    [Group Γ] [MulAction Γ U]
    (hinv : ∀ (g : Γ) {A : Set U}, A ∈ S.cuts → (g • ·) '' A ∈ S.cuts) :
    MulAction Γ S.UnorientedCut where
  smul g := Quotient.map (fun A : S.cuts ↦ ⟨(g • ·) '' A.val, hinv g A.property⟩) (fun A B hAB ↦ by
    rcases hAB with h | h
    · exact Or.inl (congrArg ((g • ·) '' ·) h)
    · exact Or.inr (by
        change (g • ·) '' A.val = ((g • ·) '' B.val)ᶜ
        rw [h, image_smul_compl]))
  one_smul q := by
    induction q using Quotient.inductionOn with | _ A =>
    exact Quotient.sound (Or.inl (by ext x; simp))
  mul_smul g h q := by
    induction q using Quotient.inductionOn with | _ A =>
    exact Quotient.sound (Or.inl (by ext x; simp [mul_smul]))

/-- **Unified Master Structure-Tree Orbit Bound**:
for any connected graph `H` on nonempty `U` with finitely many `Γ`-orbits on vertices and edges
(no local finiteness of `H` required!), any `Γ`-set `X` with finitely many orbits and equivariant
finite witness subsets `W : X → Finset U`, and any `Γ`-invariant `NestedCuts S` with finitely many
`Γ`-orbits such that every empty vertex of `T(S)` has a witness `x : X` whose `W x` meets at least
three distinct minimal branches, the number of `Γ`-orbits of unoriented cuts of `S` is at most
`masterCutOrbitBound H Γ W`. -/
theorem NestedCuts.card_unorientedCut_orbits_le {U X Γ : Type u} [Nonempty U]
    {H : SimpleGraph U} (hH : H.Connected)
    [Group Γ] [MulAction Γ U] [hH_iso : H.IsIsometricAction Γ] [MulAction Γ X]
    [Finite (MulAction.orbitRel.Quotient Γ U)]
    [hfin_He : Finite (EdgeOrbits H Γ)]
    [Finite (MulAction.orbitRel.Quotient Γ X)]
    (W : X → Finset U) (hW : ∀ (g : Γ) (x : X) (u : U), u ∈ W x ↔ g • u ∈ W (g • x))
    (S : NestedCuts U)
    (hinv : ∀ (g : Γ) {A : Set U}, A ∈ S.cuts → (g • ·) '' A ∈ S.cuts)
    (hfin_orbits : @Finite (@MulAction.orbitRel.Quotient Γ S.UnorientedCut _
      (S.unorientedAction hinv)))
    (hwit : ∀ O : S.TreeVertex, (∀ u : U, O ≠ S.principalVertex u) →
      ∃ x : X, ∃ A₁ A₂ A₃ : Set U,
        A₁ ∈ S.minimalCuts O ∧ A₂ ∈ S.minimalCuts O ∧ A₃ ∈ S.minimalCuts O ∧
        A₁ ≠ A₂ ∧ A₁ ≠ A₃ ∧ A₂ ≠ A₃ ∧
        (∃ u ∈ W x, u ∈ A₁ᶜ) ∧ (∃ u ∈ W x, u ∈ A₂ᶜ) ∧ (∃ u ∈ W x, u ∈ A₃ᶜ)) :
    @Nat.card (@MulAction.orbitRel.Quotient Γ S.UnorientedCut _ (S.unorientedAction hinv)) ≤
      masterCutOrbitBound H Γ W := by
  classical
  let _ : MulAction Γ S.TreeVertex := S.treeVertexAction hinv
  let _ : MulAction Γ S.UnorientedCut := S.unorientedAction hinv
  have hT_iso : S.cutTree.IsIsometricAction Γ := by
    refine ⟨fun g {O₁ O₂} ↦ ?_⟩
    simp only [cutTree_adj_iff]
    have hdiff_eq : (g • O₁).orient \ (g • O₂).orient =
        ((g • ·) '' ·) '' (O₁.orient \ O₂.orient) := by
      ext B
      simp only [Set.mem_sdiff, Set.mem_image]
      change (∃ A ∈ O₁.orient, (g • ·) '' A = B) ∧ ¬ (∃ A ∈ O₂.orient, (g • ·) '' A = B) ↔
        ∃ A, (A ∈ O₁.orient ∧ A ∉ O₂.orient) ∧ (g • ·) '' A = B
      constructor
      · rintro ⟨⟨A, hA1, rfl⟩, hnot⟩
        exact ⟨A, ⟨hA1, fun hA2 ↦ hnot ⟨A, hA2, rfl⟩⟩, rfl⟩
      · rintro ⟨A, ⟨hA1, hA2⟩, rfl⟩
        refine ⟨⟨A, hA1, rfl⟩, ?_⟩
        rintro ⟨C, hC2, hEq⟩
        have hCA : C = A := by
          ext x
          have := Set.ext_iff.mp hEq (g • x)
          simp only [Set.mem_image, (MulAction.injective g).eq_iff, exists_eq_right] at this
          exact this
        exact hA2 (hCA ▸ hC2)
    have hinj_img : Function.Injective (fun A : Set U ↦ (g • ·) '' A) := fun A B h ↦ by
      ext x
      have := Set.ext_iff.mp h (g • x)
      simp only [Set.mem_image, (MulAction.injective g).eq_iff, exists_eq_right] at this
      exact this
    rw [hdiff_eq, Set.ncard_image_of_injective _ hinj_img]
  have hπ_eq : ∀ (g : Γ) (u : U), S.principalVertex (g • u) = g • S.principalVertex u := by
    intro g u
    ext B
    simp only [mem_principalVertex_orient]
    change (B ∈ S.cuts ∧ g • u ∈ B) ↔ ∃ A ∈ (S.principalVertex u).orient, (g • ·) '' A = B
    constructor
    · rintro ⟨hB, hgu⟩
      exact ⟨(g⁻¹ • ·) '' B, ⟨hinv g⁻¹ hB, ⟨g • u, hgu, inv_smul_smul g u⟩⟩, by ext x; simp⟩
    · rintro ⟨A, ⟨hA, huA⟩, rfl⟩
      exact ⟨hinv g hA, ⟨u, huA, rfl⟩⟩
  have hedge_eq : ∀ (g : Γ) (A : Set U) (hA : A ∈ S.cuts),
      S.edgeVertex ((g • ·) '' A) (hinv g hA) = g • S.edgeVertex A hA := by
    intro g A hA
    ext B
    change (B ∈ S.cuts ∧ ((g • ·) '' A ⊆ B ∨ ((g • ·) '' A)ᶜ ⊂ B)) ↔
      ∃ C ∈ (S.edgeVertex A hA).orient, (g • ·) '' C = B
    constructor
    · rintro ⟨hB, hsub | hss⟩
      · refine ⟨(g⁻¹ • ·) '' B, ⟨hinv g⁻¹ hB, Or.inl fun x hx ↦
          ⟨g • x, hsub ⟨x, hx, rfl⟩, inv_smul_smul g x⟩⟩, by ext x; simp⟩
      · refine ⟨(g⁻¹ • ·) '' B, ⟨hinv g⁻¹ hB, Or.inr ⟨fun x hx ↦
          ⟨g • x, hss.1 (by rw [image_smul_compl]; exact ⟨x, hx, rfl⟩), inv_smul_smul g x⟩,
          fun hle ↦ hss.2 fun y hy ↦ by
            rw [image_smul_compl]
            exact ⟨g⁻¹ • y, hle ⟨y, hy, rfl⟩, smul_inv_smul g y⟩⟩⟩, by ext x; simp⟩
    · rintro ⟨C, ⟨hC, hsub | hss⟩, rfl⟩
      · exact ⟨hinv g hC, Or.inl (Set.image_mono hsub)⟩
      · refine ⟨hinv g hC, Or.inr ⟨by rw [image_smul_compl]; exact Set.image_mono hss.1,
          fun hle ↦ hss.2 fun x hx ↦ ?_⟩⟩
        have hgx : g • x ∈ ((g • ·) '' A)ᶜ := hle ⟨x, hx, rfl⟩
        rw [image_smul_compl] at hgx
        obtain ⟨y, hy, hEq⟩ := hgx
        exact MulAction.injective g hEq ▸ hy
  have hEquiv_orb : MulAction.orbitRel.Quotient Γ S.UnorientedCut ≃ EdgeOrbits S.cutTree Γ := by
    let _ : MulAction Γ S.cutTree.edgeSet := edgeMulAction S.cutTree Γ
    have heqv : ∀ (g : Γ) (q : S.UnorientedCut),
        S.unorientedToEdge (g • q) = g • S.unorientedToEdge q := by
      intro g q
      induction q using Quotient.inductionOn with | _ A =>
      apply Subtype.ext
      change s(S.edgeVertex ((g • ·) '' A.val) (hinv g A.property),
          S.edgeVertex (((g • ·) '' A.val)ᶜ) (S.compl_mem _ (hinv g A.property))) =
        s(g • S.edgeVertex A.val A.property, g • S.edgeVertex A.valᶜ (S.compl_mem A.val A.property))
      rw [hedge_eq g A.val A.property]
      have hc : S.edgeVertex (((g • ·) '' A.val)ᶜ) (S.compl_mem _ (hinv g A.property)) =
          g • S.edgeVertex A.valᶜ (S.compl_mem A.val A.property) := by
        rw [← hedge_eq g A.valᶜ (S.compl_mem A.val A.property)]
        ext B; simp [image_smul_compl]
      rw [hc]
    refine Equiv.ofBijective
      (Quotient.map S.unorientedToEdge fun q₁ q₂ ⟨g, hg⟩ ↦
        ⟨g, by dsimp only at hg ⊢; rw [← heqv, hg]⟩) ⟨?_, ?_⟩
    · intro a b hEq
      induction a using Quotient.inductionOn with | _ q₁ =>
      induction b using Quotient.inductionOn with | _ q₂ =>
      obtain ⟨g, hg⟩ := Quotient.exact hEq
      dsimp only at hg
      exact Quotient.sound ⟨g, S.unorientedToEdge_bijective.1 (by rw [heqv]; exact hg)⟩
    · intro b
      induction b using Quotient.inductionOn with | _ e =>
      obtain ⟨q, rfl⟩ := S.unorientedToEdge_bijective.2 e
      exact ⟨Quotient.mk _ q, rfl⟩
  have hfin_Te : Finite (EdgeOrbits S.cutTree Γ) := Finite.of_equiv _ hEquiv_orb
  let _ : Fintype (MulAction.orbitRel.Quotient Γ X) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient Γ U) := Fintype.ofFinite _
  let F_of : X → Finset S.TreeVertex := fun x ↦ (W x).image S.principalVertex
  let B_of : MulAction.orbitRel.Quotient Γ X → Set S.TreeVertex :=
    fun q ↦ branch3 S.cutTree (F_of q.out)
  have hB_fin : ∀ q, (B_of q).Finite := fun q ↦
    (S.cutTree_isTree.branch3_finite_and_ncard_le (F_of q.out)).1
  have hB_le : ∀ q, (B_of q).ncard ≤ (W q.out).card := fun q ↦
    (S.cutTree_isTree.branch3_finite_and_ncard_le (F_of q.out)).2.trans Finset.card_image_le
  let Qv := MulAction.orbitRel.Quotient Γ S.TreeVertex
  let S_princ : Set Qv := Set.range fun u : MulAction.orbitRel.Quotient Γ U ↦
    Quotient.mk (MulAction.orbitRel Γ S.TreeVertex) (S.principalVertex u.out)
  let S_emp : Set Qv := ⋃ q : MulAction.orbitRel.Quotient Γ X,
    (Quotient.mk (MulAction.orbitRel Γ S.TreeVertex)) '' B_of q
  have hcover : (Set.univ : Set Qv) ⊆ S_princ ∪ S_emp := by
    intro qO _
    induction qO using Quotient.inductionOn with | _ O =>
    by_cases hpr : ∃ u : U, O = S.principalVertex u
    · left
      obtain ⟨u, rfl⟩ := hpr
      let qu : MulAction.orbitRel.Quotient Γ U := Quotient.mk _ u
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq qu)
      dsimp only at hg
      refine ⟨qu, Quotient.sound ⟨g, ?_⟩⟩
      dsimp only
      rw [← hπ_eq g u, hg]
    · right
      push Not at hpr
      obtain ⟨x, A₁, A₂, A₃, h1, h2, h3, h12, h13, h23,
        ⟨u₁, hu₁W, hu₁⟩, ⟨u₂, hu₂W, hu₂⟩, ⟨u₃, hu₃W, hu₃⟩⟩ := hwit O hpr
      have hO_in : O ∈ branch3 S.cutTree (F_of x) := by
        have hO1 := S.edgeVertex_eq_of_mem_minimalCuts h1
        have hO2 := S.edgeVertex_eq_of_mem_minimalCuts h2
        have hO3 := S.edgeVertex_eq_of_mem_minimalCuts h3
        let s₁ := S.edgeVertex A₁ᶜ (S.compl_mem A₁ (O.sub h1.1))
        let s₂ := S.edgeVertex A₂ᶜ (S.compl_mem A₂ (O.sub h2.1))
        let s₃ := S.edgeVertex A₃ᶜ (S.compl_mem A₃ (O.sub h3.1))
        have hs_ne : ∀ {A B : Set U} (hAO : A ∈ S.minimalCuts O) (hBO : B ∈ S.minimalCuts O),
            A ≠ B →
            S.edgeVertex Aᶜ (S.compl_mem A (O.sub hAO.1)) ≠
              S.edgeVertex Bᶜ (S.compl_mem B (O.sub hBO.1)) := by
          intro A B hAO hBO hAB hEq
          have h1' := S.diff_edgeVertex_compl (O.sub hAO.1)
          have h2' := S.diff_edgeVertex_compl (O.sub hBO.1)
          rw [← S.edgeVertex_eq_of_mem_minimalCuts hAO] at h1'
          rw [← S.edgeVertex_eq_of_mem_minimalCuts hBO, ← hEq] at h2'
          exact hAB (Set.singleton_eq_singleton_iff.mp (h1'.symm.trans h2'))
        have hmem_ts : ∀ {A : Set U} (hAO : A ∈ S.minimalCuts O) {u : U}, u ∈ Aᶜ →
            S.principalVertex u ∈
              treeSide S.cutTree (S.edgeVertex Aᶜ (S.compl_mem A (O.sub hAO.1))) O := by
          intro A hAO u hu
          have hA : A ∈ S.cuts := O.sub hAO.1
          have hAc : Aᶜ ∈ S.cuts := S.compl_mem A hA
          have hcc : S.edgeVertex Aᶜᶜ (S.compl_mem Aᶜ hAc) = O := by
            rw [S.edgeVertex_eq_of_mem_minimalCuts hAO]
            ext C; simp [compl_compl]
          have hmem := (S.mem_treeSide_edgeVertex_iff hAc (S.principalVertex u)).mpr ⟨hAc, hu⟩
          rwa [hcc] at hmem
        refine ⟨s₁, s₂, s₃, hs_ne h1 h2 h12, hs_ne h1 h3 h13, hs_ne h2 h3 h23,
          hO1.symm ▸ S.cutTree_adj_edgeVertex (O.sub h1.1),
          hO2.symm ▸ S.cutTree_adj_edgeVertex (O.sub h2.1),
          hO3.symm ▸ S.cutTree_adj_edgeVertex (O.sub h3.1),
          ⟨S.principalVertex u₁, Finset.mem_image_of_mem _ hu₁W, hmem_ts h1 hu₁⟩,
          ⟨S.principalVertex u₂, Finset.mem_image_of_mem _ hu₂W, hmem_ts h2 hu₂⟩,
          ⟨S.principalVertex u₃, Finset.mem_image_of_mem _ hu₃W, hmem_ts h3 hu₃⟩⟩
      let qx : MulAction.orbitRel.Quotient Γ X := Quotient.mk _ x
      obtain ⟨g, hg⟩ : ∃ g : Γ, g • x = qx.out := by
        obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq qx)
        exact ⟨g, hg⟩
      have hgO_in : g • O ∈ B_of qx := by
        obtain ⟨s₁, s₂, s₃, h12, h13, h23, ha1, ha2, ha3,
          ⟨p₁, hp₁, hts₁⟩, ⟨p₂, hp₂, hts₂⟩, ⟨p₃, hp₃, hts₃⟩⟩ := hO_in
        have hts_smul : ∀ {s t p : S.TreeVertex}, p ∈ treeSide S.cutTree s t →
            g • p ∈ treeSide S.cutTree (g • s) (g • t) := by
          intro s t p hp
          obtain ⟨w, hw⟩ := reachable_deleteEdges_iff_exists_walk.mp hp
          refine reachable_deleteEdges_iff_exists_walk.mpr ⟨w.map (S.cutTree.mulActionIso g).toHom,
            ?_⟩
          have hmap_not : ∀ {x y : S.TreeVertex} (q : S.cutTree.Walk x y),
              s(s, t) ∉ q.edges →
              s(g • s, g • t) ∉ (q.map (S.cutTree.mulActionIso g).toHom).edges := by
            intro x y q
            induction q with
            | nil => intro _; simp
            | @cons a b c hab q' ih =>
              intro hnot hmem
              rw [Walk.edges_cons, List.mem_cons] at hnot
              rw [Walk.map_cons, Walk.edges_cons, List.mem_cons] at hmem
              rcases hmem with hEq | hmem
              · apply hnot; left
                rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [MulAction.injective g h1, MulAction.injective g h2]
                · rw [MulAction.injective g h1, MulAction.injective g h2, Sym2.eq_swap]
              · exact ih (fun h ↦ hnot (Or.inr h)) hmem
          exact hmap_not w hw
        have hF_smul : ∀ {p : S.TreeVertex}, p ∈ F_of x → g • p ∈ F_of qx.out := by
          intro p hp
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
          rw [← hπ_eq g u]
          exact Finset.mem_image_of_mem _ (hg ▸ (hW g x u).mp hu)
        exact ⟨g • s₁, g • s₂, g • s₃,
          fun h ↦ h12 (MulAction.injective g h),
          fun h ↦ h13 (MulAction.injective g h),
          fun h ↦ h23 (MulAction.injective g h),
          (IsIsometricAction.adj_smul_iff g).mpr ha1,
          (IsIsometricAction.adj_smul_iff g).mpr ha2,
          (IsIsometricAction.adj_smul_iff g).mpr ha3,
          ⟨g • p₁, hF_smul hp₁, hts_smul hts₁⟩,
          ⟨g • p₂, hF_smul hp₂, hts_smul hts₂⟩,
          ⟨g • p₃, hF_smul hp₃, hts_smul hts₃⟩⟩
      exact Set.mem_iUnion.mpr ⟨qx, g • O, hgO_in, Quotient.sound ⟨g, rfl⟩⟩
  have hSpr_fin : S_princ.Finite := Set.finite_range _
  have hSemp_fin : S_emp.Finite := Set.finite_iUnion fun q ↦ (hB_fin q).image _
  have hQv_fin : Finite Qv := Set.finite_univ_iff.mp ((hSpr_fin.union hSemp_fin).subset hcover)
  have hSpr_le : S_princ.ncard ≤ Fintype.card (MulAction.orbitRel.Quotient Γ U) := by
    change (Set.range fun u : MulAction.orbitRel.Quotient Γ U ↦
      Quotient.mk (MulAction.orbitRel Γ S.TreeVertex) (S.principalVertex u.out)).ncard ≤ _
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have hSemp_le : S_emp.ncard ≤ ∑ q : MulAction.orbitRel.Quotient Γ X, (W q.out).card := by
    have hbi : S_emp = ⋃ q ∈ (Finset.univ : Finset (MulAction.orbitRel.Quotient Γ X)),
        (Quotient.mk (MulAction.orbitRel Γ S.TreeVertex)) '' B_of q := by
      ext x; simp [S_emp]
    rw [hbi]
    have hsum : ∀ s : Finset (MulAction.orbitRel.Quotient Γ X),
        (⋃ q ∈ s, (Quotient.mk (MulAction.orbitRel Γ S.TreeVertex)) '' B_of q).ncard ≤
          ∑ q ∈ s, (W q.out).card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (Set.ncard_union_le _ _).trans
          (Nat.add_le_add ((Set.ncard_image_le (hB_fin a)).trans (hB_le a)) ih)
    exact hsum Finset.univ
  have hQv_le : Nat.card (MulAction.orbitRel.Quotient Γ S.TreeVertex) ≤
      Nat.card (MulAction.orbitRel.Quotient Γ U) +
        ∑ q : MulAction.orbitRel.Quotient Γ X, (W q.out).card := by
    change Nat.card Qv ≤ _
    rw [← Set.ncard_univ, Nat.card_eq_fintype_card]
    exact (Set.ncard_le_ncard hcover (hSpr_fin.union hSemp_fin)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add hSpr_le hSemp_le))
  have hBetti := S.cutTree_isTree.card_edgeOrbits_le (H := H) (Γ := Γ) hH hH_iso hT_iso
    S.principalVertex hπ_eq hQv_fin hfin_Te hfin_He
  have hUnor_eq : Nat.card (MulAction.orbitRel.Quotient Γ S.UnorientedCut) =
      Nat.card (EdgeOrbits S.cutTree Γ) := Nat.card_congr hEquiv_orb
  have hfinX : Finite (MulAction.orbitRel.Quotient Γ X) := inferInstance
  simp only [masterCutOrbitBound, hfinX, ↓reduceDIte]
  have hsum_eq : (∑ q : MulAction.orbitRel.Quotient Γ X, (W q.out).card) =
      @Finset.sum (MulAction.orbitRel.Quotient Γ X) ℕ _ (@Finset.univ _ (Fintype.ofFinite _))
        (fun q ↦ (W q.out).card) := by
    congr 1
  rw [← hsum_eq]
  omega

end MasterBound

end SimpleGraph
