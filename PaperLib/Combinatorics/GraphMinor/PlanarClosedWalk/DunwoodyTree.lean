module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.TightCut

/-!
# Dunwoody Canonical Uncrossing and Accessibility Reduction

Building on `TightCut.lean`, this module proves Dunwoody's canonical uncrossing extension at a
multi-ended bag of a nested tight-cut structure tree (`exists_larger_cutSystem_of_not_oneEnd`) and
deduces the accessibility reduction (`hasBoundedClosedWalkGenerator_of_nestedCut_orbit_bound`):
any connected, locally finite, quasi-transitive, Wagner-planar graph with a uniform upper bound on
`(cutOrbits G ℰ).ncard` across all nested tight-cut systems `IsCutSystem G ℰ` has a
bounded-length closed-walk generator.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Dunwoody Canonical Uncrossing at a Multi-Ended Bag -/

section CanonicalUncrossing

variable {V : Type*}

private lemma isTree_singleton {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (t : I) :
    (T.induce ({t} : Set I)).IsTree :=
  ⟨(connected_iff _).mpr ⟨fun a b ↦ by
    have : a = b := Subtype.ext (a.property.trans b.property.symm); rw [this], ⟨⟨t, rfl⟩⟩⟩,
    hT.isAcyclic.induce _⟩

/-- Projection `V → SubtreeVertex T P {t}` assigning each vertex of `G` to its unique branch at
node `t`. -/
private noncomputable def branchProj {G : SimpleGraph V} {I : Type*} {T : SimpleGraph I}
    {P : I → Set V} (hPT : G.IsPartitionTree T P) (t : I) (v : V) : SubtreeVertex T P {t} :=
  (Set.mem_iUnion.mp ((hPT.subtreeBranch_partition (isTree_singleton hPT.isTree t)).2.2.2 ▸
    Set.mem_univ v)).choose

private lemma mem_subtreeBranch_branchProj {G : SimpleGraph V} {I : Type*} {T : SimpleGraph I}
    {P : I → Set V} (hPT : G.IsPartitionTree T P) (t : I) (v : V) :
    v ∈ subtreeBranch T P {t} (branchProj hPT t v) :=
  (Set.mem_iUnion.mp ((hPT.subtreeBranch_partition (isTree_singleton hPT.isTree t)).2.2.2 ▸
    Set.mem_univ v)).choose_spec

private lemma branchProj_eq_of_mem {G : SimpleGraph V} {I : Type*} {T : SimpleGraph I}
    {P : I → Set V} (hPT : G.IsPartitionTree T P) {t : I} {v : V} {x : SubtreeVertex T P {t}}
    (hv : v ∈ subtreeBranch T P {t} x) : branchProj hPT t v = x := by
  by_contra hne
  exact Set.disjoint_left.mp
    ((hPT.subtreeBranch_partition (isTree_singleton hPT.isTree t)).2.2.1 hne)
    (mem_subtreeBranch_branchProj hPT t v) hv

private lemma branchProj_surjective {G : SimpleGraph V} {I : Type*} {T : SimpleGraph I}
    {P : I → Set V} (hPT : G.IsPartitionTree T P) (t : I) :
    Function.Surjective (branchProj hPT t) := fun x ↦ by
  obtain ⟨v, hv⟩ := (hPT.subtreeBranch_partition (isTree_singleton hPT.isTree t)).1 x
  exact ⟨v, branchProj_eq_of_mem hPT hv⟩

/-- The branch contraction `branchContract G T P t` of a connected graph is connected. -/
lemma connected_branchContract {G : SimpleGraph V} (hconn : G.Connected) {I : Type*}
    {T : SimpleGraph I} {P : I → Set V} (hPT : G.IsPartitionTree T P) (t : I) :
    (branchContract G T P t).Connected := by
  have hwalk : ∀ {u v : V} (w : G.Walk u v),
      (branchContract G T P t).Reachable (branchProj hPT t u) (branchProj hPT t v) := by
    intro u v w
    induction w with
    | nil => exact Reachable.refl _
    | @cons x y z hxy q ih =>
      by_cases heq : branchProj hPT t x = branchProj hPT t y
      · exact heq ▸ ih
      · have hadj : (branchContract G T P t).Adj (branchProj hPT t x) (branchProj hPT t y) :=
          ⟨heq, x, mem_subtreeBranch_branchProj hPT t x,
            y, mem_subtreeBranch_branchProj hPT t y, hxy⟩
        exact hadj.reachable.trans ih
  refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨branchProj hPT t hconn.nonempty.some⟩⟩
  obtain ⟨u, rfl⟩ := branchProj_surjective hPT t a
  obtain ⟨v, rfl⟩ := branchProj_surjective hPT t b
  obtain ⟨w⟩ := hconn.preconnected u v
  exact hwalk w

/-- Corner-crossing lemma: crossing both `A ∩ B` and `A ∪ B` implies crossing both `A` and `B`;
crossing either `A ∩ B` or `A ∪ B` (when `A` and `B` cross) implies crossing `A` or `B`. -/
private lemma cutCrosses_inter_union {A B X : Set V} (hAB : CutCrosses A B) :
    (CutCrosses X (A ∩ B) → CutCrosses X (A ∪ B) → CutCrosses X A ∧ CutCrosses X B) ∧
    (CutCrosses X (A ∩ B) ∨ CutCrosses X (A ∪ B) → CutCrosses X A ∨ CutCrosses X B) := by
  have h1 : ∀ {U W : Set V}, CutNested X U → CutNested X (U ∩ W) ∨ CutNested X (U ∪ W) := by
    intro U W hXU
    rcases hXU with h | h | h | h
    · exact Or.inr (Or.inl (h.trans Set.subset_union_left))
    · exact Or.inl (Or.inr (Or.inl (h.trans (Set.compl_subset_compl.mpr Set.inter_subset_left))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans Set.subset_union_left))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr
        (h.trans (Set.compl_subset_compl.mpr Set.inter_subset_left)))))
  refine ⟨fun hI hU ↦ ⟨fun hXA ↦ (h1 hXA).elim hI hU, fun hXB ↦ ?_⟩, ?_⟩
  · rw [Set.inter_comm] at hI; rw [Set.union_comm] at hU
    exact (h1 hXB).elim hI hU
  · intro hIU
    by_contra hboth; push Not at hboth
    have hXA : CutNested X A := not_not.mp hboth.1
    have hXB : CutNested X B := not_not.mp hboth.2
    have hnest_aux : ∀ {Y : Set V}, (Y ⊆ A ∨ Y ⊆ Aᶜ) → CutNested Y B →
        CutNested Y (A ∩ B) ∧ CutNested Y (A ∪ B) := by
      intro Y hYA hYB
      rcases hYA with hYA | hYA
      · refine ⟨?_, Or.inl (hYA.trans Set.subset_union_left)⟩
        rcases hYB with h | h | h | h
        · exact Or.inl (Set.subset_inter hYA h)
        · exact Or.inr (Or.inl (h.trans (Set.compl_subset_compl.mpr Set.inter_subset_right)))
        · exact (hAB (Or.inr (Or.inr (Or.inl ((Set.compl_subset_compl.mpr hYA).trans h))))).elim
        · exact (hAB (Or.inr (Or.inr (Or.inr ((Set.compl_subset_compl.mpr hYA).trans h))))).elim
      · refine ⟨Or.inr (Or.inl (hYA.trans (Set.compl_subset_compl.mpr Set.inter_subset_left))), ?_⟩
        have hAYc : A ⊆ Yᶜ := Set.subset_compl_comm.mp hYA
        rcases hYB with h | h | h | h
        · exact Or.inl (h.trans Set.subset_union_right)
        · exact Or.inr (Or.inl (by rw [Set.compl_union]; exact Set.subset_inter hYA h))
        · exact (hAB (Or.inl (hAYc.trans h))).elim
        · exact (hAB (Or.inr (Or.inl (hAYc.trans h)))).elim
    rcases hXA with h | h | h | h
    · obtain ⟨hI, hU⟩ := hnest_aux (Or.inl h) hXB
      exact hIU.elim (fun h1 ↦ h1 hI) (fun h2 ↦ h2 hU)
    · obtain ⟨hI, hU⟩ := hnest_aux (Or.inr h) hXB
      exact hIU.elim (fun h1 ↦ h1 hI) (fun h2 ↦ h2 hU)
    · obtain ⟨hI, hU⟩ := hnest_aux (Or.inl h) ((cutNested_compl_left X B).mpr hXB)
      exact hIU.elim (fun h1 ↦ h1 ((cutNested_compl_left X _).mp hI))
        (fun h2 ↦ h2 ((cutNested_compl_left X _).mp hU))
    · obtain ⟨hI, hU⟩ := hnest_aux (Or.inr h) ((cutNested_compl_left X B).mpr hXB)
      exact hIU.elim (fun h1 ↦ h1 ((cutNested_compl_left X _).mp hI))
        (fun h2 ↦ h2 ((cutNested_compl_left X _).mp hU))

/-- **Dunwoody's Canonical Uncrossing Extension**: if `ℰ` is a cut system of a locally finite
connected graph `G`, and some node `t₀ : CutNode ℰ` has `¬ (branchContract G (cutTree ℰ)
(cutPart ℰ) t₀).HasAtMostOneEnd`, then there exists an `Aut(G)`-invariant cut system `ℰ'`
extending `ℰ` with strictly more `Aut(G)`-orbits. -/
theorem exists_larger_cutSystem_of_not_oneEnd {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {ℰ : Set (Set V)} (hCS : G.IsCutSystem ℰ) {t₀ : CutNode ℰ}
    (hnot1 : ¬ (branchContract G (cutTree ℰ) (cutPart ℰ) t₀).HasAtMostOneEnd) :
    ∃ ℰ' : Set (Set V), G.IsCutSystem ℰ' ∧ ℰ ⊆ ℰ' ∧
      (cutOrbits G ℰ).ncard < (cutOrbits G ℰ').ncard := by
  classical
  let T := cutTree ℰ
  let P := cutPart ℰ
  obtain ⟨hPT, act, hisoT, hequiv⟩ := isCanonicalPartitionTree_cutTree hconn hCS
  let _ : MulAction (G ≃g G) (CutNode ℰ) := act
  have _ : T.IsIsometricAction (G ≃g G) := hisoT
  let H₀ := branchContract G T P t₀
  let _ : H₀.LocallyFinite := hPT.locallyFiniteSubtreeContract (isTree_singleton hPT.isTree t₀)
  have hH₀conn : H₀.Connected := connected_branchContract hconn hPT t₀
  let π : V → SubtreeVertex T P {t₀} := branchProj hPT t₀
  have hπ_mem : ∀ v : V, v ∈ subtreeBranch T P {t₀} (π v) := mem_subtreeBranch_branchProj hPT t₀
  have hπ_eq : ∀ {v : V} {x : SubtreeVertex T P {t₀}},
      v ∈ subtreeBranch T P {t₀} x → π v = x := branchProj_eq_of_mem hPT
  have hπ_surj : Function.Surjective π := branchProj_surjective hPT t₀
  -- Define cuts saturated at `t₀` and infinite on both sides in `H₀`.
  let Sat (t : CutNode ℰ) (A : Set V) : Prop :=
    ∀ s : CutNode ℰ, T.Adj t s → branchSide T P s t ⊆ A ∨ branchSide T P s t ⊆ Aᶜ
  let 𝒞 : Set (Set V) :=
    {A : Set V | G.IsTightCut A ∧ Sat t₀ A ∧ (π '' A).Infinite ∧ (π '' Aᶜ).Infinite}
  -- (P1) `𝒞` is nonempty by pulling back an infinite tight cut of `H₀`.
  have h𝒞ne : 𝒞.Nonempty := by
    obtain ⟨At, hAt_tight, hAt_inf, hAtc_inf⟩ :=
      exists_infinite_tightCut_of_not_hasAtMostOneEnd hH₀conn hnot1
    let A : Set V := π ⁻¹' At
    have hsat : Sat t₀ A := fun s hs ↦ by
      let e : SubtreeVertex T P {t₀} :=
        .inr ⟨(t₀, s), rfl, fun h ↦ hs.ne (Set.mem_singleton_iff.mp h).symm, hs⟩
      have hbr : ∀ v ∈ branchSide T P s t₀, π v = e := fun v hv ↦ hπ_eq (x := e) hv
      by_cases he : e ∈ At
      · exact Or.inl fun v hv ↦ by change π v ∈ At; rw [hbr v hv]; exact he
      · exact Or.inr fun v hv ↦ by change π v ∉ At; rw [hbr v hv]; exact he
    have himA : π '' A = At := Set.image_preimage_eq At hπ_surj
    have himAc : π '' Aᶜ = Atᶜ := by
      have : Aᶜ = π ⁻¹' Atᶜ := rfl
      rw [this]; exact Set.image_preimage_eq Atᶜ hπ_surj
    have hpull_conn : ∀ {S : Set (SubtreeVertex T P {t₀})},
        (H₀.induce S).Connected → (G.induce (π ⁻¹' S)).Connected := by
      intro S hS
      obtain ⟨x₀⟩ := hS.nonempty
      obtain ⟨v₀, hv₀⟩ := hπ_surj x₀.val
      refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨v₀, by change π v₀ ∈ S; rw [hv₀]; exact
          x₀.property⟩⟩⟩
      obtain ⟨w⟩ := hS.preconnected ⟨π a.val, a.property⟩ ⟨π b.val, b.property⟩
      have hwalk : ∀ {x y : S} (q : (H₀.induce S).Walk x y) (u v : (π ⁻¹' S : Set V)),
          π u.val = x.val → π v.val = y.val → (G.induce (π ⁻¹' S)).Reachable u v := by
        intro x y q
        induction q with
        | @nil x =>
          intro u v hu hv
          have hbr_conn := (hPT.subtreeBranch_partition (isTree_singleton hPT.isTree t₀)).2.1 x.val
          have hu' : u.val ∈ subtreeBranch T P {t₀} x.val := hu ▸ hπ_mem u.val
          have hv' : v.val ∈ subtreeBranch T P {t₀} x.val := hv ▸ hπ_mem v.val
          obtain ⟨p⟩ := hbr_conn.preconnected ⟨u.val, hu'⟩ ⟨v.val, hv'⟩
          let f : G.induce (subtreeBranch T P {t₀} x.val) →g G.induce (π ⁻¹' S) :=
            { toFun := fun z ↦ ⟨z.val, by change π z.val ∈ S; rw [hπ_eq z.property]; exact
                x.property⟩
              map_rel' := id }
          exact ⟨(p.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
        | @cons x y z hxy q ih =>
          intro u v hu hv
          obtain ⟨_, p₁, hp₁, p₂, hp₂, hp12⟩ := hxy
          have hp₁S : p₁ ∈ π ⁻¹' S := by change π p₁ ∈ S; rw [hπ_eq hp₁]; exact x.property
          have hp₂S : p₂ ∈ π ⁻¹' S := by change π p₂ ∈ S; rw [hπ_eq hp₂]; exact y.property
          have hbr_conn := (hPT.subtreeBranch_partition (isTree_singleton hPT.isTree t₀)).2.1 x.val
          obtain ⟨p⟩ := hbr_conn.preconnected ⟨u.val, hu ▸ hπ_mem u.val⟩ ⟨p₁, hp₁⟩
          let f : G.induce (subtreeBranch T P {t₀} x.val) →g G.induce (π ⁻¹' S) :=
            { toFun := fun w ↦ ⟨w.val, by change π w.val ∈ S; rw [hπ_eq w.property]; exact
                x.property⟩
              map_rel' := id }
          have hr1 : (G.induce (π ⁻¹' S)).Reachable u ⟨p₁, hp₁S⟩ :=
            ⟨(p.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
          have hr2 : (G.induce (π ⁻¹' S)).Adj ⟨p₁, hp₁S⟩ ⟨p₂, hp₂S⟩ := hp12
          exact hr1.trans (hr2.reachable.trans (ih ⟨p₂, hp₂S⟩ v (hπ_eq hp₂) hv))
      exact hwalk w a b rfl rfl
    have hbdry_fin : (edgeBoundary G A).Finite := by
      let Bverts : Set (SubtreeVertex T P {t₀}) := {x | ∃ e ∈ edgeBoundary H₀ At, x ∈ e}
      have hBverts_fin : Bverts.Finite := by
        have hsub : Bverts ⊆ ⋃ e ∈ edgeBoundary H₀ At, {x | x ∈ e} :=
          fun x ⟨e, he, hxe⟩ ↦ Set.mem_biUnion he hxe
        refine (hAt_tight.2.2.1.biUnion fun e _ ↦ ?_).subset hsub
        rcases e with ⟨a, b⟩
        refine ((Set.finite_singleton a).union (Set.finite_singleton b)).subset fun x hx ↦ ?_
        rw [Set.mem_ofPred_eq, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> simp
      have hsub : edgeBoundary G A ⊆ ⋃ x ∈ Bverts, edgeBoundary G (subtreeBranch T P {t₀} x) := by
        rintro ⟨u, v⟩ he
        obtain ⟨hadj, hsep⟩ := sym2_mem_edgeBoundary_iff.mp he
        have hne : π u ≠ π v := fun h ↦ by
          rcases hsep with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · exact hv (by change π v ∈ At; rw [← h]; exact hu)
          · exact hu (by change π u ∈ At; rw [h]; exact hv)
        have hadjH : H₀.Adj (π u) (π v) := ⟨hne, u, hπ_mem u, v, hπ_mem v, hadj⟩
        have heH : s(π u, π v) ∈ edgeBoundary H₀ At :=
          sym2_mem_edgeBoundary_iff.mpr ⟨hadjH, hsep⟩
        refine Set.mem_biUnion ⟨s(π u, π v), heH, Sym2.mem_mk_left _ _⟩ ?_
        exact sym2_mem_edgeBoundary_iff.mpr ⟨hadj, Or.inl ⟨hπ_mem u,
          fun hv ↦ hne (hπ_eq hv).symm⟩⟩
      refine (hBverts_fin.biUnion fun x _ ↦ ?_).subset hsub
      cases x with
      | inl v =>
        have hnb : (G.neighborSet v.val).Finite := by
          rw [← G.coe_neighborFinset v.val]; exact (G.neighborFinset v.val).finite_toSet
        refine (hnb.image (fun w ↦ s(v.val, w))).subset ?_
        rintro ⟨a, b⟩ h
        obtain ⟨hadj, hsep⟩ := sym2_mem_edgeBoundary_iff.mp h
        rcases hsep with ⟨ha, _⟩ | ⟨hb, _⟩
        · have ha' : a = v.val := ha; subst ha'; exact ⟨b, hadj, rfl⟩
        · have hb' : b = v.val := hb; subst hb'; exact ⟨a, hadj.symm, Sym2.eq_swap⟩
      | inr e =>
        have hsubE : edgeBoundary G (subtreeBranch T P {t₀} (.inr e)) ⊆
            (fun p : V × V ↦ s(p.1, p.2)) '' cutEdges G T P e.val.2 e.val.1 := by
          rintro ⟨a, b⟩ h
          obtain ⟨hadj, hsep⟩ := sym2_mem_edgeBoundary_iff.mp h
          have huniv := hPT.branchSide_union_eq_univ e.property.2.2.symm
          rcases hsep with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · exact ⟨(a, b), ⟨hadj, ha, (huniv ▸ Set.mem_univ b).resolve_left hb⟩, rfl⟩
          · exact ⟨(b, a), ⟨hadj.symm, hb, (huniv ▸ Set.mem_univ a).resolve_left ha⟩, Sym2.eq_swap⟩
        exact ((hPT.finite_cut e.property.2.2.symm).image _).subset hsubE
    obtain ⟨vA, hvA⟩ := hπ_surj hAt_inf.nonempty.some
    obtain ⟨vAc, hvAc⟩ := hπ_surj hAtc_inf.nonempty.some
    have hAtight : G.IsTightCut A :=
      ⟨⟨vA, by change π vA ∈ At; rw [hvA]; exact hAt_inf.nonempty.some_mem⟩,
       ⟨vAc, by change π vAc ∉ At; rw [hvAc]; exact hAtc_inf.nonempty.some_mem⟩,
       hbdry_fin, hpull_conn hAt_tight.2.2.2.1, hpull_conn hAt_tight.2.2.2.2⟩
    exact ⟨A, hAtight, hsat, himA ▸ hAt_inf, himAc ▸ hAtc_inf⟩
  -- (P2) Complement closure of `𝒞`.
  have h𝒞compl : ∀ {A : Set V}, A ∈ 𝒞 → Aᶜ ∈ 𝒞 := fun ⟨ht, hsat, hinf1, hinf2⟩ ↦
    ⟨ht.compl, fun s hs ↦ (hsat s hs).elim (fun h ↦ Or.inr (by rwa [compl_compl])) Or.inl,
      hinf2, by rwa [compl_compl]⟩
  -- Connected components of a saturated set are saturated.
  have hsat_comp : ∀ {S : Set V}, Sat t₀ S →
      ∀ (K : (G.induce S).ConnectedComponent), Sat t₀ (Subtype.val '' K.supp) := by
    intro S hsat K s hs
    by_cases hhit : (branchSide T P s t₀ ∩ Subtype.val '' K.supp).Nonempty
    · left
      obtain ⟨v₀, hv₀B, x₀, hx₀K, rfl⟩ := hhit
      have hBsubS : branchSide T P s t₀ ⊆ S :=
        (hsat s hs).resolve_right fun h ↦ h hv₀B x₀.property
      intro v hv
      obtain ⟨w⟩ := (hPT.connected_branch hs.symm).preconnected ⟨x₀.val, hv₀B⟩ ⟨v, hv⟩
      let f : G.induce (branchSide T P s t₀) →g G.induce S :=
        { toFun := fun z ↦ ⟨z.val, hBsubS z.property⟩, map_rel' := id }
      have hreach : (G.induce S).Reachable x₀ ⟨v, hBsubS hv⟩ :=
        ⟨(w.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
      exact ⟨⟨v, hBsubS hv⟩, (ConnectedComponent.sound hreach.symm).trans hx₀K, rfl⟩
    · right
      intro v hvB hvK
      exact hhit ⟨v, hvB, hvK⟩
  -- (P3) `Stab(t₀)`-invariance of `𝒞`.
  have hstab_smul : ∀ {g : G ≃g G}, g • t₀ = t₀ → ∀ {A : Set V}, A ∈ 𝒞 →
      (g : V → V) '' A ∈ 𝒞 := by
    intro g hgt A ⟨hAt, hsat, hinfA, hinfAc⟩
    have hsat' : Sat t₀ ((g : V → V) '' A) := fun s hs ↦ by
      have hg1 : g⁻¹ • t₀ = t₀ :=
        calc g⁻¹ • t₀ = g⁻¹ • (g • t₀) := congrArg (g⁻¹ • ·) hgt.symm
          _ = t₀ := inv_smul_smul g t₀
      have hs' : T.Adj t₀ (g⁻¹ • s) := by
        have h1 := (T.adj_smul g⁻¹ t₀ s).mpr hs
        rwa [hg1] at h1
      have hbr_eq : (g : V → V) '' branchSide T P (g⁻¹ • s) t₀ = branchSide T P s t₀ := by
        rw [← IsCanonicalPartitionTree.branchSide_smul hequiv g (g⁻¹ • s) t₀,
          smul_inv_smul, hgt]
      rcases hsat (g⁻¹ • s) hs' with h | h
      · exact Or.inl (hbr_eq ▸ Set.image_mono h)
      · refine Or.inr fun v hv ⟨u, hu, huv⟩ ↦ ?_
        rw [← hbr_eq] at hv
        rcases hv with ⟨w, hw, hwv⟩
        exact h hw (g.injective (huv.trans hwv.symm) ▸ hu)
    let eIso := IsCanonicalPartitionTree.branchContractIso (T := T) hequiv g t₀
    have hpi_comm : ∀ v : V,
        π (g v) = (cast (congrArg (fun t ↦ SubtreeVertex T P {t}) hgt) (eIso (π v))) := by
      intro v
      apply hπ_eq
      have hv := hπ_mem v
      have hbr_cast : ∀ (t₁ t₂ : CutNode ℰ) (ht : t₁ = t₂) (x : SubtreeVertex T P {t₁}),
          subtreeBranch T P {t₂} (cast (congrArg (fun t ↦ SubtreeVertex T P {t}) ht) x) =
            subtreeBranch T P {t₁} x := by
        rintro t₁ _ rfl x; rfl
      rw [hbr_cast (g • t₀) t₀ hgt (eIso (π v))]
      cases hx : π v with
      | inl a =>
        rw [hx] at hv
        have : v = a.val := hv
        subst this; rfl
      | inr ed =>
        rw [hx] at hv
        change g v ∈ branchSide T P (g • ed.val.2) (g • ed.val.1)
        rw [IsCanonicalPartitionTree.branchSide_smul hequiv g ed.val.2 ed.val.1]
        exact ⟨v, hv, rfl⟩
    let φ : SubtreeVertex T P {t₀} → SubtreeVertex T P {t₀} :=
      fun x ↦ cast (congrArg (fun t ↦ SubtreeVertex T P {t}) hgt) (eIso x)
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
      have h1 : eIso x = eIso y := by
        have := congrArg (cast (congrArg (fun t ↦ SubtreeVertex T P {t}) hgt.symm)) hxy
        simpa [φ] using this
      exact eIso.injective h1
    have him_eq : ∀ S : Set V, π '' ((g : V → V) '' S) = φ '' (π '' S) := fun S ↦ by
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨π v, ⟨v, hv, rfl⟩, (hpi_comm v).symm⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨g v, ⟨v, hv, rfl⟩, hpi_comm v⟩
    have hcmpl : ((g : V → V) '' A)ᶜ = (g : V → V) '' Aᶜ := by
      ext v; simp only [Set.mem_compl_iff, Set.mem_image]
      exact ⟨fun hv ↦ ⟨g.symm v, fun hA ↦ hv ⟨g.symm v, hA, g.apply_symm_apply v⟩,
          g.apply_symm_apply v⟩,
        fun ⟨u, hu, hgu⟩ ⟨w, hw, hgw⟩ ↦ hu (g.injective (hgw.trans hgu.symm) ▸ hw)⟩
    exact ⟨hAt.smul g, hsat', him_eq A ▸ hinfA.image hφ_inj.injOn,
      hcmpl ▸ him_eq Aᶜ ▸ hinfAc.image hφ_inj.injOn⟩
  -- Minimize `k = |∂A|` over `𝒞`.
  let k : ℕ := sInf {(edgeBoundary G A).ncard | A ∈ 𝒞}
  have hk_mem : k ∈ {(edgeBoundary G A).ncard | A ∈ 𝒞} :=
    Nat.sInf_mem ⟨(edgeBoundary G h𝒞ne.some).ncard, h𝒞ne.some, h𝒞ne.some_mem, rfl⟩
  have hk_le : ∀ A ∈ 𝒞, k ≤ (edgeBoundary G A).ncard :=
    fun A hA ↦ Nat.sInf_le ⟨A, hA, rfl⟩
  let 𝒞min : Set (Set V) := {A ∈ 𝒞 | (edgeBoundary G A).ncard = k}
  have h𝒞min_ne : 𝒞min.Nonempty := by
    obtain ⟨A, hA, hAk⟩ := hk_mem; exact ⟨A, hA, hAk⟩
  -- Key closure property (P6): if `A, B ∈ 𝒞min` have infinite `π '' (A ∩ B)` and
  -- `π '' (Aᶜ ∩ Bᶜ)`, then `A ∩ B ∈ 𝒞min` and `A ∪ B ∈ 𝒞min`.
  have hcorner_closed : ∀ {A B : Set V}, A ∈ 𝒞min → B ∈ 𝒞min →
      (π '' (A ∩ B)).Infinite → (π '' (Aᶜ ∩ Bᶜ)).Infinite →
      A ∩ B ∈ 𝒞min ∧ A ∪ B ∈ 𝒞min := by
    intro A B ⟨hA, hAk⟩ ⟨hB, hBk⟩ hinf1 hinf4
    have hsat1 : Sat t₀ (A ∩ B) := fun s hs ↦ by
      rcases hA.2.1 s hs with h1 | h1
      · rcases hB.2.1 s hs with h2 | h2
        · exact Or.inl (Set.subset_inter h1 h2)
        · exact Or.inr fun v hv ⟨_, hvB⟩ ↦ h2 hv hvB
      · exact Or.inr fun v hv ⟨hvA, _⟩ ↦ h1 hv hvA
    have hsat4 : Sat t₀ (Aᶜ ∩ Bᶜ) := fun s hs ↦ by
      rcases (h𝒞compl hA).2.1 s hs with h1 | h1
      · rcases (h𝒞compl hB).2.1 s hs with h2 | h2
        · exact Or.inl (Set.subset_inter h1 h2)
        · exact Or.inr fun v hv ⟨_, hvBc⟩ ↦ h2 hv hvBc
      · exact Or.inr fun v hv ⟨hvAc, _⟩ ↦ h1 hv hvAc
    obtain ⟨hfin1, hfinU, hsubmod⟩ := edgeBoundary_submodular hA.1.2.2.1 hB.1.2.2.1
    have hC4_eq : Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ := (Set.compl_union A B).symm
    have hfin4 : (edgeBoundary G (Aᶜ ∩ Bᶜ)).Finite := by
      rw [hC4_eq, edgeBoundary_compl]; exact hfinU
    have hex_inf_comp : ∀ {C : Set V}, Sat t₀ C → (edgeBoundary G C).Finite →
        (π '' C).Infinite → Cᶜ.Nonempty →
        ∃ K : (G.induce C).ConnectedComponent,
          let S := Subtype.val '' K.supp
          (π '' S).Infinite ∧ (G.induce S).Connected ∧ Sat t₀ S ∧
          edgeBoundary G S ⊆ edgeBoundary G C ∧
          ((edgeBoundary G S).ncard = (edgeBoundary G C).ncard → S = C) := by
      intro C hsatC hfinC hinfC hCcne
      have hcomp_bdry : ∀ K : (G.induce C).ConnectedComponent,
          edgeBoundary G (Subtype.val '' K.supp) ⊆ edgeBoundary G C ∧
          (edgeBoundary G (Subtype.val '' K.supp)).Nonempty := by
        intro K
        have hsubK : edgeBoundary G (Subtype.val '' K.supp) ⊆ edgeBoundary G C := by
          rintro ⟨u, v⟩ h
          obtain ⟨hadj, hsep⟩ := sym2_mem_edgeBoundary_iff.mp h
          rw [sym2_mem_edgeBoundary_iff]
          refine ⟨hadj, ?_⟩
          rcases hsep with ⟨⟨x, hxK, rfl⟩, hvK⟩ | ⟨⟨x, hxK, rfl⟩, huK⟩
          · refine Or.inl ⟨x.property, fun hvC ↦ hvK ⟨⟨v, hvC⟩, ?_, rfl⟩⟩
            have hadj' : (G.induce C).Adj x ⟨v, hvC⟩ := hadj
            exact (ConnectedComponent.sound hadj'.symm.reachable).trans hxK
          · refine Or.inr ⟨x.property, fun huC ↦ huK ⟨⟨u, huC⟩, ?_, rfl⟩⟩
            have hadj' : (G.induce C).Adj x ⟨u, huC⟩ := hadj.symm
            exact (ConnectedComponent.sound hadj'.symm.reachable).trans hxK
        have hKne : (Subtype.val '' K.supp).Nonempty := K.nonempty_supp.image _
        have hKcne : (Subtype.val '' K.supp)ᶜ.Nonempty := by
          obtain ⟨z, hz⟩ := hCcne
          exact ⟨z, fun ⟨x, _, hxz⟩ ↦ hz (hxz ▸ x.property)⟩
        exact ⟨hsubK, edgeBoundary_nonempty_of_connected hconn hKne hKcne⟩
      have hcomp_disj : Pairwise fun K₁ K₂ : (G.induce C).ConnectedComponent ↦
          Disjoint (edgeBoundary G (Subtype.val '' K₁.supp))
            (edgeBoundary G (Subtype.val '' K₂.supp)) := by
        intro K₁ K₂ hne
        rw [Set.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        obtain ⟨_, hsep1⟩ := sym2_mem_edgeBoundary_iff.mp h1
        obtain ⟨_, hsep2⟩ := sym2_mem_edgeBoundary_iff.mp h2
        have hC1 : s(u, v) ∈ edgeBoundary G C := (hcomp_bdry K₁).1 h1
        obtain ⟨_, hsepC⟩ := sym2_mem_edgeBoundary_iff.mp hC1
        have hsame : ∀ {w : V}, w ∈ Subtype.val '' K₁.supp →
            w ∈ Subtype.val '' K₂.supp → False := by
          rintro w ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
          exact hne (hx₁.symm.trans ((Subtype.ext hEq) ▸ hx₂))
        rcases hsep1 with ⟨hu1, _⟩ | ⟨hv1, _⟩ <;> rcases hsep2 with ⟨hu2, _⟩ | ⟨hv2, _⟩
        · exact hsame hu1 hu2
        · rcases hsepC with ⟨_, hvC⟩ | ⟨_, huC⟩
          · exact hvC (by rcases hv2 with ⟨x, _, rfl⟩; exact x.property)
          · exact huC (by rcases hu1 with ⟨x, _, rfl⟩; exact x.property)
        · rcases hsepC with ⟨_, hvC⟩ | ⟨_, huC⟩
          · exact hvC (by rcases hv1 with ⟨x, _, rfl⟩; exact x.property)
          · exact huC (by rcases hu2 with ⟨x, _, rfl⟩; exact x.property)
        · exact hsame hv1 hv2
      have hfin_comp : Finite (G.induce C).ConnectedComponent := by
        let f : (G.induce C).ConnectedComponent → edgeBoundary G C :=
          fun K ↦ ⟨(hcomp_bdry K).2.some, (hcomp_bdry K).1 (hcomp_bdry K).2.some_mem⟩
        have hinj : Function.Injective f := fun K₁ K₂ heq ↦ by
          by_contra hne
          have hv : (hcomp_bdry K₁).2.some = (hcomp_bdry K₂).2.some := congrArg Subtype.val heq
          exact Set.disjoint_left.mp (hcomp_disj hne) (hcomp_bdry K₁).2.some_mem
            (hv ▸ (hcomp_bdry K₂).2.some_mem)
        have _ : Finite (edgeBoundary G C) := hfinC.to_subtype
        exact Finite.of_injective f hinj
      have hexK : ∃ K : (G.induce C).ConnectedComponent,
          (π '' (Subtype.val '' K.supp)).Infinite := by
        by_contra hno; push Not at hno
        have hCeq : π '' C ⊆ ⋃ K : (G.induce C).ConnectedComponent,
            π '' (Subtype.val '' K.supp) := by
          rintro _ ⟨v, hvC, rfl⟩
          exact Set.mem_iUnion.mpr
            ⟨(G.induce C).connectedComponentMk ⟨v, hvC⟩, v, ⟨⟨v, hvC⟩, rfl, rfl⟩, rfl⟩
        exact hinfC ((Set.finite_iUnion fun K ↦ hno K).subset hCeq)
      obtain ⟨K, hKinf⟩ := hexK
      have hSconn : (G.induce (Subtype.val '' K.supp)).Connected := by
        obtain ⟨x₀, hx₀⟩ := K.nonempty_supp
        refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨x₀.val, ⟨x₀, hx₀, rfl⟩⟩⟩⟩
        obtain ⟨xa, hxa, hxa_eq⟩ := a.property
        obtain ⟨xb, hxb, hxb_eq⟩ := b.property
        obtain ⟨w⟩ := ConnectedComponent.exact (hxa.trans hxb.symm)
        let q : (G.induce (Subtype.val '' K.supp)).Walk
            ⟨xa.val, ⟨xa, hxa, rfl⟩⟩ ⟨xb.val, ⟨xb, hxb, rfl⟩⟩ :=
          (w.map { toFun := Subtype.val, map_rel' := id }).induce _ (fun z hz ↦ by
            rw [Walk.support_map] at hz
            obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
            exact ⟨z', (ConnectedComponent.sound (w.takeUntil z' hz').reachable.symm).trans hxa,
              rfl⟩)
        exact ⟨q.copy (Subtype.ext hxa_eq) (Subtype.ext hxb_eq)⟩
      refine ⟨K, hKinf, hSconn, hsat_comp hsatC K, (hcomp_bdry K).1, fun hcardEq ↦ ?_⟩
      refine Set.Subset.antisymm (fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property) fun v hvC ↦ ?_
      let K' := (G.induce C).connectedComponentMk ⟨v, hvC⟩
      by_cases hKK' : K' = K
      · exact ⟨⟨v, hvC⟩, hKK', rfl⟩
      · have hdisj := hcomp_disj (Ne.symm hKK')
        have hsubU : edgeBoundary G (Subtype.val '' K.supp) ∪
            edgeBoundary G (Subtype.val '' K'.supp) ⊆ edgeBoundary G C :=
          Set.union_subset (hcomp_bdry K).1 (hcomp_bdry K').1
        have hfinK : (edgeBoundary G (Subtype.val '' K.supp)).Finite :=
          hfinC.subset (hcomp_bdry K).1
        have hfinK' : (edgeBoundary G (Subtype.val '' K'.supp)).Finite :=
          hfinC.subset (hcomp_bdry K').1
        have hle := Set.ncard_le_ncard hsubU hfinC
        rw [Set.ncard_union_eq hdisj hfinK hfinK', hcardEq] at hle
        have hpos : 0 < (edgeBoundary G (Subtype.val '' K'.supp)).ncard :=
          (Set.ncard_pos hfinK').mpr (hcomp_bdry K').2
        omega
    have hC1c_ne : (A ∩ B)ᶜ.Nonempty := by
      obtain ⟨_, ⟨v, hv, rfl⟩⟩ := hinf4.nonempty
      exact ⟨v, fun h ↦ hv.1 h.1⟩
    have hC4c_ne : (Aᶜ ∩ Bᶜ)ᶜ.Nonempty := by
      obtain ⟨_, ⟨v, hv, rfl⟩⟩ := hinf1.nonempty
      exact ⟨v, fun h ↦ h.1 hv.1⟩
    obtain ⟨K₁, hS₁inf, hS₁conn, hS₁sat, hS₁bdry, hS₁eq⟩ := hex_inf_comp hsat1 hfin1 hinf1 hC1c_ne
    obtain ⟨K₄, hS₄inf, hS₄conn, hS₄sat, hS₄bdry, hS₄eq⟩ := hex_inf_comp hsat4 hfin4 hinf4 hC4c_ne
    let S₁ : Set V := Subtype.val '' K₁.supp
    let S₄ : Set V := Subtype.val '' K₄.supp
    have hS₁sub : S₁ ⊆ A ∩ B := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
    have hS₄sub : S₄ ⊆ Aᶜ ∩ Bᶜ := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
    have hS₄_in_S₁c : S₄ ⊆ S₁ᶜ := fun v hv4 hv1 ↦ (hS₄sub hv4).1 (hS₁sub hv1).1
    have hS₁_in_S₄c : S₁ ⊆ S₄ᶜ := fun v hv1 hv4 ↦ (hS₄sub hv4).1 (hS₁sub hv1).1
    obtain ⟨c₄, hc₄S₄⟩ := hS₄conn.nonempty
    obtain ⟨c₁, hc₁S₁⟩ := hS₁conn.nonempty
    have hS₁fin : (edgeBoundary G S₁).Finite := hfin1.subset hS₁bdry
    have hS₄fin : (edgeBoundary G S₄).Finite := hfin4.subset hS₄bdry
    obtain ⟨hD₁t, _, hS₁_sub_D₁c, hD₁bdry⟩ :=
      component_of_compl_isTightCut hconn hS₁conn hS₁fin (hS₄_in_S₁c hc₄S₄)
    obtain ⟨hD₄t, _, hS₄_sub_D₄c, hD₄bdry⟩ :=
      component_of_compl_isTightCut hconn hS₄conn hS₄fin (hS₁_in_S₄c hc₁S₁)
    let KD₁ := (G.induce S₁ᶜ).connectedComponentMk ⟨c₄, hS₄_in_S₁c hc₄S₄⟩
    let D₁ : Set V := Subtype.val '' KD₁.supp
    let KD₄ := (G.induce S₄ᶜ).connectedComponentMk ⟨c₁, hS₁_in_S₄c hc₁S₁⟩
    let D₄ : Set V := Subtype.val '' KD₄.supp
    have hS₄_sub_D₁ : S₄ ⊆ D₁ := fun v hv4 ↦ by
      obtain ⟨w⟩ := hS₄conn.preconnected ⟨c₄, hc₄S₄⟩ ⟨v, hv4⟩
      let f : G.induce S₄ →g G.induce S₁ᶜ :=
        { toFun := fun z ↦ ⟨z.val, hS₄_in_S₁c z.property⟩, map_rel' := id }
      exact ⟨⟨v, hS₄_in_S₁c hv4⟩, ConnectedComponent.sound ⟨(w.map f).reverse⟩, rfl⟩
    have hS₁_sub_D₄ : S₁ ⊆ D₄ := fun v hv1 ↦ by
      obtain ⟨w⟩ := hS₁conn.preconnected ⟨c₁, hc₁S₁⟩ ⟨v, hv1⟩
      let f : G.induce S₁ →g G.induce S₄ᶜ :=
        { toFun := fun z ↦ ⟨z.val, hS₁_in_S₄c z.property⟩, map_rel' := id }
      exact ⟨⟨v, hS₁_in_S₄c hv1⟩, ConnectedComponent.sound ⟨(w.map f).reverse⟩, rfl⟩
    have hD₁_in_𝒞 : D₁ ∈ 𝒞 :=
      ⟨hD₁t, hsat_comp
        (fun s hs ↦ (hS₁sat s hs).elim (fun h ↦ Or.inr (by rwa [compl_compl])) Or.inl) KD₁,
        hS₄inf.mono (Set.image_mono hS₄_sub_D₁),
        hS₁inf.mono (Set.image_mono hS₁_sub_D₁c)⟩
    have hD₄_in_𝒞 : D₄ ∈ 𝒞 :=
      ⟨hD₄t, hsat_comp
        (fun s hs ↦ (hS₄sat s hs).elim (fun h ↦ Or.inr (by rwa [compl_compl])) Or.inl) KD₄,
        hS₁inf.mono (Set.image_mono hS₁_sub_D₄),
        hS₄inf.mono (Set.image_mono hS₄_sub_D₄c)⟩
    have hle1 : k ≤ (edgeBoundary G D₁).ncard := hk_le D₁ hD₁_in_𝒞
    have hle4 : k ≤ (edgeBoundary G D₄).ncard := hk_le D₄ hD₄_in_𝒞
    have hD₁_le_S₁ : (edgeBoundary G D₁).ncard ≤ (edgeBoundary G S₁).ncard :=
      Set.ncard_le_ncard hD₁bdry hS₁fin
    have hS₁_le_C₁ : (edgeBoundary G S₁).ncard ≤ (edgeBoundary G (A ∩ B)).ncard :=
      Set.ncard_le_ncard hS₁bdry hfin1
    have hD₄_le_S₄ : (edgeBoundary G D₄).ncard ≤ (edgeBoundary G S₄).ncard :=
      Set.ncard_le_ncard hD₄bdry hS₄fin
    have hS₄_le_C₄ : (edgeBoundary G S₄).ncard ≤ (edgeBoundary G (Aᶜ ∩ Bᶜ)).ncard :=
      Set.ncard_le_ncard hS₄bdry hfin4
    have hC₄_eq_U : (edgeBoundary G (Aᶜ ∩ Bᶜ)).ncard = (edgeBoundary G (A ∪ B)).ncard := by
      rw [hC4_eq, edgeBoundary_compl]
    have hS₁_card : (edgeBoundary G S₁).ncard = (edgeBoundary G (A ∩ B)).ncard := by omega
    have hS₄_card : (edgeBoundary G S₄).ncard = (edgeBoundary G (Aᶜ ∩ Bᶜ)).ncard := by omega
    have hD₁_card : (edgeBoundary G D₁).ncard = (edgeBoundary G S₁).ncard := by omega
    have hD₄_card : (edgeBoundary G D₄).ncard = (edgeBoundary G S₄).ncard := by omega
    have hC₁_card : (edgeBoundary G (A ∩ B)).ncard = k := by omega
    have hU_card : (edgeBoundary G (A ∪ B)).ncard = k := by omega
    have hS₁_full : S₁ = A ∩ B := hS₁eq hS₁_card
    have hS₄_full : S₄ = Aᶜ ∩ Bᶜ := hS₄eq hS₄_card
    have hcomp_full : ∀ {S : Set V} {KD : (G.induce Sᶜ).ConnectedComponent},
        (edgeBoundary G S).Finite → S.Nonempty →
        (edgeBoundary G (Subtype.val '' KD.supp)).ncard = (edgeBoundary G S).ncard →
        Subtype.val '' KD.supp = Sᶜ := by
      intro S KD hSfin' hSne hEqCard
      refine Set.Subset.antisymm (fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property) fun v hvSc ↦ ?_
      let KD' := (G.induce Sᶜ).connectedComponentMk ⟨v, hvSc⟩
      by_cases hEq : KD' = KD
      · exact ⟨⟨v, hvSc⟩, hEq, rfl⟩
      · have hbdry_sub' : ∀ K' : (G.induce Sᶜ).ConnectedComponent,
            edgeBoundary G (Subtype.val '' K'.supp) ⊆ edgeBoundary G S := by
          intro K'
          rintro ⟨u, w⟩ h
          obtain ⟨hadj, hsep⟩ := sym2_mem_edgeBoundary_iff.mp h
          rw [sym2_mem_edgeBoundary_iff]
          refine ⟨hadj, ?_⟩
          rcases hsep with ⟨⟨x, hxK, rfl⟩, hwK⟩ | ⟨⟨x, hxK, rfl⟩, huK⟩
          · refine Or.inr ⟨?_, x.property⟩
            by_contra hwSc
            have hadj' : (G.induce Sᶜ).Adj x ⟨w, hwSc⟩ := hadj
            exact hwK ⟨⟨w, hwSc⟩, (ConnectedComponent.sound hadj'.symm.reachable).trans hxK, rfl⟩
          · refine Or.inl ⟨?_, x.property⟩
            by_contra huSc
            have hadj' : (G.induce Sᶜ).Adj x ⟨u, huSc⟩ := hadj.symm
            exact huK ⟨⟨u, huSc⟩, (ConnectedComponent.sound hadj'.symm.reachable).trans hxK, rfl⟩
        have hdisj : Disjoint (edgeBoundary G (Subtype.val '' KD.supp))
            (edgeBoundary G (Subtype.val '' KD'.supp)) := by
          rw [Set.disjoint_left]
          rintro ⟨u, w⟩ h1 h2
          obtain ⟨_, hsep1⟩ := sym2_mem_edgeBoundary_iff.mp h1
          obtain ⟨_, hsep2⟩ := sym2_mem_edgeBoundary_iff.mp h2
          have hS1 := hbdry_sub' KD h1
          obtain ⟨_, hsepS⟩ := sym2_mem_edgeBoundary_iff.mp hS1
          have hsame : ∀ {z : V}, z ∈ Subtype.val '' KD.supp →
              z ∈ Subtype.val '' KD'.supp → False := by
            rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEqz⟩
            exact hEq (hx₂.symm.trans ((Subtype.ext hEqz).symm ▸ hx₁))
          rcases hsep1 with ⟨hu1, _⟩ | ⟨hw1, _⟩ <;> rcases hsep2 with ⟨hu2, _⟩ | ⟨hw2, _⟩
          · exact hsame hu1 hu2
          · rcases hsepS with ⟨huS, _⟩ | ⟨hwS, _⟩
            · exact (by rcases hu1 with ⟨x, _, rfl⟩; exact x.property : u ∉ S) huS
            · exact (by rcases hw2 with ⟨x, _, rfl⟩; exact x.property : w ∉ S) hwS
          · rcases hsepS with ⟨huS, _⟩ | ⟨hwS, _⟩
            · exact (by rcases hu2 with ⟨x, _, rfl⟩; exact x.property : u ∉ S) huS
            · exact (by rcases hw1 with ⟨x, _, rfl⟩; exact x.property : w ∉ S) hwS
          · exact hsame hw1 hw2
        have hneK' : (edgeBoundary G (Subtype.val '' KD'.supp)).Nonempty :=
          edgeBoundary_nonempty_of_connected hconn (KD'.nonempty_supp.image _)
            (let ⟨s, hs⟩ := hSne; ⟨s, fun ⟨x, _, hxs⟩ ↦ x.property (hxs ▸ hs)⟩)
        have hfin1' := hSfin'.subset (hbdry_sub' KD)
        have hfin2' := hSfin'.subset (hbdry_sub' KD')
        have hle := Set.ncard_le_ncard (Set.union_subset (hbdry_sub' KD) (hbdry_sub' KD')) hSfin'
        rw [Set.ncard_union_eq hdisj hfin1' hfin2', hEqCard] at hle
        have hpos : 0 < (edgeBoundary G (Subtype.val '' KD'.supp)).ncard :=
          (Set.ncard_pos hfin2').mpr hneK'
        omega
    have hD₁_eq : D₁ = (A ∩ B)ᶜ := by rw [← hS₁_full]; exact hcomp_full hS₁fin ⟨c₁, hc₁S₁⟩ hD₁_card
    have hD₄_eq : D₄ = A ∪ B := by
      rw [show A ∪ B = (Aᶜ ∩ Bᶜ)ᶜ by rw [hC4_eq, compl_compl], ← hS₄_full]
      exact hcomp_full hS₄fin ⟨c₄, hc₄S₄⟩ hD₄_card
    have hC₁_in : A ∩ B ∈ 𝒞min := by
      have h1 := h𝒞compl hD₁_in_𝒞
      rw [hD₁_eq, compl_compl] at h1
      exact ⟨h1, hC₁_card⟩
    have hU_in : A ∪ B ∈ 𝒞min := ⟨hD₄_eq ▸ hD₄_in_𝒞, hU_card⟩
    exact ⟨hC₁_in, hU_in⟩
  -- Minimize `|(cross A)|` over `𝒞min`.
  let cross (A : Set V) : Set (Set V) := {B ∈ 𝒞min | CutCrosses A B}
  have hcross_fin : ∀ A ∈ 𝒞min, (cross A).Finite := fun A hA ↦
    (finite_tightCuts_crossing hconn hA.1.1.2.2.1 k).subset
      fun B ⟨⟨hB, hBk⟩, hcr⟩ ↦ ⟨hB.1, le_of_eq hBk, hcr⟩
  let m : ℕ := sInf {(cross A).ncard | A ∈ 𝒞min}
  have hm_mem : m ∈ {(cross A).ncard | A ∈ 𝒞min} :=
    Nat.sInf_mem ⟨(cross h𝒞min_ne.some).ncard, h𝒞min_ne.some, h𝒞min_ne.some_mem, rfl⟩
  obtain ⟨Astar, hAstar_min, hAstar_cross⟩ := hm_mem
  have hm_le : ∀ A ∈ 𝒞min, m ≤ (cross A).ncard := fun A hA ↦ Nat.sInf_le ⟨A, hA, rfl⟩
  -- Show `Astar` is nested with every `g '' Astar` for `g ∈ Stab(t₀)`.
  have hnest_stab : ∀ g : G ≃g G, g • t₀ = t₀ → CutNested Astar ((g : V → V) '' Astar) := by
    intro g hgt
    by_contra hcr_raw
    let B : Set V := (g : V → V) '' Astar
    have hcr : CutCrosses Astar B := hcr_raw
    have hB_min : B ∈ 𝒞min :=
      ⟨hstab_smul hgt hAstar_min.1, (edgeBoundary_ncard_smul g Astar).trans hAstar_min.2⟩
    have hcrossB_eq : (cross B).ncard = m := by
      have hbij : cross B = (fun X : Set V ↦ (g : V → V) '' X) '' cross Astar := by
        ext X; simp only [cross, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · intro ⟨hX, hcrBX⟩
          have hg1 : g⁻¹ • t₀ = t₀ :=
            calc g⁻¹ • t₀ = g⁻¹ • (g • t₀) := congrArg (g⁻¹ • ·) hgt.symm
              _ = t₀ := inv_smul_smul g t₀
          have hX' : (g.symm : V → V) '' X ∈ 𝒞min :=
            ⟨hstab_smul hg1 hX.1, (edgeBoundary_ncard_smul g.symm X).trans hX.2⟩
          have hcr' : CutCrosses Astar ((g.symm : V → V) '' X) := by
            have h1 := hcrBX.smul g.symm
            have hinv : (g.symm : V → V) '' B = Astar := by
              ext x; simp only [B, Set.mem_image]
              exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
                fun hx ↦ ⟨g x, ⟨x, hx, rfl⟩, g.symm_apply_apply x⟩⟩
            rwa [hinv] at h1
          refine ⟨(g.symm : V → V) '' X, ⟨hX', hcr'⟩, ?_⟩
          ext x; simp only [Set.mem_image]
          exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
            fun hx ↦ ⟨g.symm x, ⟨x, hx, rfl⟩, g.apply_symm_apply x⟩⟩
        · rintro ⟨Y, ⟨hY, hcrY⟩, rfl⟩
          exact ⟨⟨hstab_smul hgt hY.1, (edgeBoundary_ncard_smul g Y).trans hY.2⟩, hcrY.smul g⟩
      rw [hbij, Set.ncard_image_of_injective _ (Set.image_injective.mpr g.injective), hAstar_cross]
    have hex_inf_opp : ∃ B' : Set V, B' ∈ 𝒞min ∧ CutCrosses Astar B' ∧ (cross B').ncard = m ∧
        (π '' (Astar ∩ B')).Infinite ∧ (π '' (Astarᶜ ∩ B'ᶜ)).Infinite := by
      have hsplit : ∀ (X Y : Set V), π '' (X ∩ Y) ∪ π '' (X ∩ Yᶜ) = π '' X := fun X Y ↦ by
        rw [← Set.image_union, Set.inter_union_compl]
      by_cases h14 : (π '' (Astar ∩ B)).Infinite ∧ (π '' (Astarᶜ ∩ Bᶜ)).Infinite
      · exact ⟨B, hB_min, hcr, hcrossB_eq, h14.1, h14.2⟩
      · have h23 : (π '' (Astar ∩ Bᶜ)).Infinite ∧ (π '' (Astarᶜ ∩ B)).Infinite := by
          by_cases h1 : (π '' (Astar ∩ B)).Finite
          · refine ⟨fun h2 ↦ hAstar_min.1.2.2.1 ((h1.union h2).subset (by rw [hsplit Astar B])),
              fun h3 ↦ hB_min.1.2.2.1 ((h1.union h3).subset (by
                rw [Set.inter_comm Astar B, Set.inter_comm Astarᶜ B, hsplit B Astar]))⟩
          · have h4 : (π '' (Astarᶜ ∩ Bᶜ)).Finite := by
              by_contra h4inf; exact h14 ⟨h1, h4inf⟩
            refine ⟨fun h2 ↦ hB_min.1.2.2.2 ((h2.union h4).subset (by
                rw [Set.inter_comm Astar Bᶜ, Set.inter_comm Astarᶜ Bᶜ, hsplit Bᶜ Astar])),
              fun h3 ↦ hAstar_min.1.2.2.2 ((h3.union h4).subset (by rw [hsplit Astarᶜ B]))⟩
        refine ⟨Bᶜ, ⟨h𝒞compl hB_min.1, by rw [edgeBoundary_compl]; exact hB_min.2⟩,
          hcr.compl_right, ?_, h23.1, by rw [compl_compl]; exact h23.2⟩
        have heq : cross Bᶜ = cross B := by
          ext X; simp only [cross, Set.mem_ofPred_eq, cutCrosses_compl_left]
        rw [heq]; exact hcrossB_eq
    obtain ⟨B', hB'min, hcrB', hcrossB'm, hinf1, hinf4⟩ := hex_inf_opp
    obtain ⟨hI_min, hU_min⟩ := hcorner_closed hAstar_min hB'min hinf1 hinf4
    have hsubU : cross (Astar ∩ B') ∪ cross (Astar ∪ B') ⊆
        (cross Astar ∪ cross B') \ {Astar, B'} := by
      intro X hX
      have hXmin : X ∈ 𝒞min := hX.elim (fun h ↦ h.1) (fun h ↦ h.1)
      have hcrX : CutCrosses X (Astar ∩ B') ∨ CutCrosses X (Astar ∪ B') :=
        hX.elim (fun h ↦ Or.inl h.2.symm) (fun h ↦ Or.inr h.2.symm)
      refine ⟨((cutCrosses_inter_union hcrB').2 hcrX).elim
          (fun h ↦ Or.inl ⟨hXmin, h.symm⟩) (fun h ↦ Or.inr ⟨hXmin, h.symm⟩), ?_⟩
      rintro (rfl | rfl)
      · exact hcrX.elim
          (fun h ↦ h (Or.inr (Or.inr (Or.inr (Set.compl_subset_compl.mpr Set.inter_subset_left)))))
          (fun h ↦ h (Or.inl Set.subset_union_left))
      · exact hcrX.elim
          (fun h ↦ h (Or.inr (Or.inr (Or.inr (Set.compl_subset_compl.mpr Set.inter_subset_right)))))
          (fun h ↦ h (Or.inl Set.subset_union_right))
    have hsubI : cross (Astar ∩ B') ∩ cross (Astar ∪ B') ⊆ cross Astar ∩ cross B' := by
      intro X ⟨h1, h2⟩
      have h := (cutCrosses_inter_union hcrB').1 h1.2.symm h2.2.symm
      exact ⟨⟨h1.1, h.1.symm⟩, ⟨h1.1, h.2.symm⟩⟩
    have hfinA := hcross_fin Astar hAstar_min
    have hfinB' := hcross_fin B' hB'min
    have hfinI := hcross_fin (Astar ∩ B') hI_min
    have hfinU := hcross_fin (Astar ∪ B') hU_min
    have hAneB' : Astar ≠ B' := fun h ↦ hcrB' (h ▸ CutNested.refl Astar)
    have hpair_sub : ({Astar, B'} : Set (Set V)) ⊆ cross Astar ∪ cross B' := by
      rintro X (rfl | rfl)
      · exact Or.inr ⟨hAstar_min, hcrB'.symm⟩
      · exact Or.inl ⟨hB'min, hcrB'⟩
    have hcardU_lt : (cross (Astar ∩ B') ∪ cross (Astar ∪ B')).ncard + 2 ≤
        (cross Astar ∪ cross B').ncard := by
      have h1 := Set.ncard_le_ncard hsubU ((hfinA.union hfinB').subset Set.sdiff_subset)
      have hdisj : Disjoint ((cross Astar ∪ cross B') \ {Astar, B'}) {Astar, B'} :=
        disjoint_sdiff_self_left
      have hunion : ((cross Astar ∪ cross B') \ {Astar, B'}) ∪ {Astar, B'} =
          cross Astar ∪ cross B' := Set.sdiff_union_of_subset hpair_sub
      have hfinD : ((cross Astar ∪ cross B') \ {Astar, B'}).Finite :=
        (hfinA.union hfinB').subset Set.sdiff_subset
      have hfinP : ({Astar, B'} : Set (Set V)).Finite :=
        (Set.finite_singleton _).union (Set.finite_singleton _)
      have h2 := Set.ncard_union_eq hdisj hfinD hfinP
      rw [hunion, Set.ncard_pair hAneB'] at h2
      omega
    have hcardI_le : (cross (Astar ∩ B') ∩ cross (Astar ∪ B')).ncard ≤
        (cross Astar ∩ cross B').ncard :=
      Set.ncard_le_ncard hsubI (hfinA.inter_of_left _)
    have hsum1 := Set.ncard_union_add_ncard_inter
      (cross (Astar ∩ B')) (cross (Astar ∪ B')) hfinI hfinU
    have hsum2 := Set.ncard_union_add_ncard_inter (cross Astar) (cross B') hfinA hfinB'
    have hleI := hm_le (Astar ∩ B') hI_min
    have hleU := hm_le (Astar ∪ B') hU_min
    omega
  -- Show `Astar` is nested with `g '' Astar` for ALL `g : G ≃g G` (case `g • t₀ ≠ t₀` via tree).
  have hnest_all : ∀ g : G ≃g G, CutNested Astar ((g : V → V) '' Astar) := by
    intro g
    by_cases hgt : g • t₀ = t₀
    · exact hnest_stab g hgt
    · generalize ht₁_eq : g • t₀ = t₁
      have hne01 : t₁ ≠ t₀ := ht₁_eq ▸ hgt
      obtain ⟨p, hp, _⟩ := hPT.isTree.existsUnique_path t₀ t₁
      cases p with
      | nil => exact (hne01 rfl).elim
      | @cons _ s₀ _ hs₀ q =>
        have ht₁_side : t₁ ∈ treeSide T s₀ t₀ := by
          rw [mem_treeSide_iff]
          refine reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun hm ↦ ?_⟩
          have ht₀_supp := Walk.snd_mem_support_of_mem_edges q hm
          exact (List.nodup_cons.mp hp.support_nodup).1 ht₀_supp
        cases hqr : (Walk.cons hs₀ q).reverse with
        | nil => exact (hne01 rfl).elim
        | @cons _ s₁ _ hs₁ q' =>
          have ht₀_side : t₀ ∈ treeSide T s₁ t₁ := by
            rw [mem_treeSide_iff]
            have hnd' : (Walk.cons hs₁ q').support.Nodup := by
              rw [← hqr, Walk.support_reverse]; exact List.nodup_reverse.mpr hp.support_nodup
            refine reachable_deleteEdges_iff_exists_walk.mpr ⟨q', fun hm ↦ ?_⟩
            have ht₁_supp := Walk.snd_mem_support_of_mem_edges q' hm
            exact (List.nodup_cons.mp hnd').1 ht₁_supp
          have htsub : treeSide T t₀ s₀ ⊆ treeSide T s₁ t₁ := by
            intro z hz
            rw [mem_treeSide_iff] at hz ⊢
            obtain ⟨w⟩ := hz
            have hreach : (T.deleteEdges {s(s₁, t₁)}).Reachable t₀ z := by
              refine reachable_deleteEdges_iff_exists_walk.mpr
                ⟨w.map (Hom.ofLE (deleteEdges_le _)), fun hm ↦ ?_⟩
              have ht₁_supp := Walk.snd_mem_support_of_mem_edges _ hm
              rw [Walk.support_map] at ht₁_supp
              obtain ⟨x, hx, hxt⟩ := List.mem_map.mp ht₁_supp
              have ht₁_in : t₁ ∈ treeSide T t₀ s₀ := ⟨(w.takeUntil x hx).copy rfl hxt⟩
              exact Set.disjoint_left.mp (hPT.isTree.disjoint_treeSide hs₀) ht₁_in ht₁_side
            exact (mem_treeSide_iff.mp ht₀_side).trans hreach
          have hbr_sub : branchSide T P t₀ s₀ ⊆ branchSide T P s₁ t₁ := by
            intro v hv
            obtain ⟨t, ht, hvt⟩ := mem_branchSide_iff.mp hv
            exact mem_branchSide_iff.mpr ⟨t, htsub ht, hvt⟩
          have hAside : Astarᶜ ⊆ branchSide T P t₀ s₀ ∨ Astar ⊆ branchSide T P t₀ s₀ := by
            have huniv := hPT.branchSide_union_eq_univ hs₀
            rcases hAstar_min.1.2.1 s₀ hs₀ with h | h
            · exact Or.inl fun v hv ↦ (huniv ▸ Set.mem_univ v).resolve_right (fun h' ↦ hv (h h'))
            · exact Or.inr fun v hv ↦ (huniv ▸ Set.mem_univ v).resolve_right (fun h' ↦ h h' hv)
          have hBside : branchSide T P s₁ t₁ ⊆ (g : V → V) '' Astar ∨
              branchSide T P s₁ t₁ ⊆ ((g : V → V) '' Astar)ᶜ := by
            have hs₁' : T.Adj t₀ (g⁻¹ • s₁) := by
              have h1 := (T.adj_smul g⁻¹ t₁ s₁).mpr hs₁
              rw [← ht₁_eq, inv_smul_smul] at h1
              exact h1
            have hbr_eq : (g : V → V) '' branchSide T P (g⁻¹ • s₁) t₀ = branchSide T P s₁ t₁ := by
              rw [← IsCanonicalPartitionTree.branchSide_smul hequiv g (g⁻¹ • s₁) t₀,
                smul_inv_smul, ht₁_eq]
            rcases hAstar_min.1.2.1 (g⁻¹ • s₁) hs₁' with h | h
            · exact Or.inl (hbr_eq ▸ Set.image_mono h)
            · refine Or.inr fun v hv ⟨u, hu, huv⟩ ↦ ?_
              rw [← hbr_eq] at hv
              rcases hv with ⟨w, hw, hwv⟩
              exact h hw (g.injective (huv.trans hwv.symm) ▸ hu)
          rcases hAside with hA | hA <;> rcases hBside with hB | hB
          · exact Or.inr (Or.inr (Or.inl (hA.trans (hbr_sub.trans hB))))
          · exact Or.inr (Or.inr (Or.inr (hA.trans (hbr_sub.trans hB))))
          · exact Or.inl (hA.trans (hbr_sub.trans hB))
          · exact Or.inr (Or.inl (hA.trans (hbr_sub.trans hB)))
  -- (P4) `Astar` is nested with every `E ∈ ℰ` and `Astar ∉ ℰ`.
  have hsub_of_mem_ℰ : ∀ E ∈ ℰ, ∃ s : CutNode ℰ, T.Adj t₀ s ∧
      (E ⊆ branchSide T P s t₀ ∨ Eᶜ ⊆ branchSide T P s t₀) := by
    intro E hE
    obtain ⟨O₁, O₂, hE1, hEc2, heq⟩ := exists_edge_of_mem_cutSystem hconn hCS hE
    have hO12 : T.Adj O₁ O₂ := ⟨E, hE1, hEc2, heq⟩
    have hsideE := branchSide_cutTree_eq hconn hCS hE1 hEc2 heq
    have hsideEc := branchSide_cutTree_eq hconn hCS (O₁ := O₂) (O₂ := O₁) (A := Eᶜ)
      hEc2 (by rwa [compl_compl]) (by rw [compl_compl]; exact heq.symm)
    have htsub_path : ∀ {a b : CutNode ℰ}, T.Adj a b → t₀ ∈ treeSide T b a →
        ∃ s : CutNode ℰ, T.Adj t₀ s ∧ treeSide T a b ⊆ treeSide T s t₀ := by
      intro a b hab ht₀b
      have ha_self : a ∈ treeSide T a b := mem_treeSide_iff.mpr (Reachable.refl a)
      have hne : t₀ ≠ a := fun h ↦
        Set.disjoint_left.mp (hPT.isTree.disjoint_treeSide hab) (h ▸ ha_self) ht₀b
      obtain ⟨p, hp, _⟩ := hPT.isTree.existsUnique_path t₀ a
      cases p with
      | nil => exact (hne rfl).elim
      | @cons _ s _ hs q =>
        refine ⟨s, hs, fun z hz ↦ ?_⟩
        have ha_in : a ∈ treeSide T s t₀ := by
          rw [mem_treeSide_iff]
          refine reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun hm ↦ ?_⟩
          exact (List.nodup_cons.mp hp.support_nodup).1 (Walk.snd_mem_support_of_mem_edges q hm)
        rw [mem_treeSide_iff] at hz ⊢
        obtain ⟨w⟩ := hz
        have hreach : (T.deleteEdges {s(s, t₀)}).Reachable a z := by
          refine reachable_deleteEdges_iff_exists_walk.mpr
            ⟨w.map (Hom.ofLE (deleteEdges_le _)), fun hm ↦ ?_⟩
          have ht₀_supp := Walk.snd_mem_support_of_mem_edges _ hm
          rw [Walk.support_map] at ht₀_supp
          obtain ⟨x, hx, hxt⟩ := List.mem_map.mp ht₀_supp
          have ht₀a : t₀ ∈ treeSide T a b := ⟨(w.takeUntil x hx).copy rfl hxt⟩
          exact Set.disjoint_left.mp (hPT.isTree.disjoint_treeSide hab) ht₀a ht₀b
        exact (mem_treeSide_iff.mp ha_in).trans hreach
    rcases (hPT.isTree.treeSide_union_eq_univ hO12 ▸ Set.mem_univ t₀) with ht1 | ht2
    · obtain ⟨s, hs, hsub⟩ := htsub_path hO12.symm ht1
      refine ⟨s, hs, Or.inr ?_⟩
      rw [← hsideEc]
      intro v hv
      obtain ⟨t, ht, hvt⟩ := mem_branchSide_iff.mp hv
      exact mem_branchSide_iff.mpr ⟨t, hsub ht, hvt⟩
    · obtain ⟨s, hs, hsub⟩ := htsub_path hO12 ht2
      refine ⟨s, hs, Or.inl ?_⟩
      rw [← hsideE]
      intro v hv
      obtain ⟨t, ht, hvt⟩ := mem_branchSide_iff.mp hv
      exact mem_branchSide_iff.mpr ⟨t, hsub ht, hvt⟩
  have hAstar_not_mem : Astar ∉ ℰ := by
    intro hmem
    obtain ⟨s, hs, hsub⟩ := hsub_of_mem_ℰ Astar hmem
    let e : SubtreeVertex T P {t₀} :=
      .inr ⟨(t₀, s), rfl, fun h ↦ hs.ne (Set.mem_singleton_iff.mp h).symm, hs⟩
    have hbr_sub : π '' branchSide T P s t₀ ⊆ {e} := by
      rintro _ ⟨v, hv, rfl⟩
      exact Set.mem_singleton_iff.mpr (hπ_eq (x := e) hv)
    rcases hsub with h | h
    · exact hAstar_min.1.2.2.1 ((Set.finite_singleton e).subset ((Set.image_mono h).trans hbr_sub))
    · exact hAstar_min.1.2.2.2 ((Set.finite_singleton e).subset ((Set.image_mono h).trans hbr_sub))
  have hAstar_nest_ℰ : ∀ E ∈ ℰ, CutNested Astar E := by
    intro E hE
    obtain ⟨s, hs, hsub⟩ := hsub_of_mem_ℰ E hE
    rcases hAstar_min.1.2.1 s hs with hA | hA <;> rcases hsub with hE' | hE'
    · exact CutNested.symm (Or.inl (hE'.trans hA))
    · exact CutNested.symm (Or.inr (Or.inr (Or.inl (hE'.trans hA))))
    · exact CutNested.symm (Or.inr (Or.inl (hE'.trans hA)))
    · exact CutNested.symm (Or.inr (Or.inr (Or.inr (hE'.trans hA))))
  -- Assemble the strictly larger cut system `ℰ'`.
  let Orb : Set (Set V) :=
    {X : Set V | ∃ g : G ≃g G, X = (g : V → V) '' Astar ∨ X = (g : V → V) '' Astarᶜ}
  let ℰ' : Set (Set V) := ℰ ∪ Orb
  have hcmpl_im : ∀ (g : G ≃g G) (S : Set V),
      ((g : V → V) '' S)ᶜ = (g : V → V) '' Sᶜ := fun g S ↦ by
    ext v; simp only [Set.mem_compl_iff, Set.mem_image]
    exact ⟨fun hv ↦ ⟨g.symm v, fun hS ↦ hv ⟨g.symm v, hS, g.apply_symm_apply v⟩,
        g.apply_symm_apply v⟩,
      fun ⟨u, hu, hgu⟩ ⟨w, hw, hgw⟩ ↦ hu (g.injective (hgw.trans hgu.symm) ▸ hw)⟩
  have hAstar_inf : Astar.Infinite := fun hfin ↦ hAstar_min.1.2.2.1 (hfin.image π)
  have hAstarc_inf : Astarᶜ.Infinite := fun hfin ↦ hAstar_min.1.2.2.2 (hfin.image π)
  have hCS' : G.IsCutSystem ℰ' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro X (hX | ⟨g, rfl | rfl⟩)
      · exact hCS.tight X hX
      · exact ⟨hAstar_min.1.1.smul g, hAstar_inf.image g.injective.injOn,
          hcmpl_im g Astar ▸ hAstarc_inf.image g.injective.injOn⟩
      · exact ⟨(hAstar_min.1.1.compl).smul g, hAstarc_inf.image g.injective.injOn,
          (hcmpl_im g Astarᶜ).trans (by rw [compl_compl]) ▸ hAstar_inf.image g.injective.injOn⟩
    · rintro X (hX | ⟨g, rfl | rfl⟩)
      · exact Or.inl (hCS.compl_mem X hX)
      · exact Or.inr ⟨g, Or.inr (hcmpl_im g Astar)⟩
      · exact Or.inr ⟨g, Or.inl (by rw [hcmpl_im g Astarᶜ, compl_compl])⟩
    · rintro g X (hX | ⟨h, rfl | rfl⟩)
      · exact Or.inl (hCS.smul_mem g hX)
      · exact Or.inr ⟨g * h, Or.inl (by rw [Set.image_image]; rfl)⟩
      · exact Or.inr ⟨g * h, Or.inr (by rw [Set.image_image]; rfl)⟩
    · have hnest_im : ∀ (g : G ≃g G) {X : Set V}, X ∈ ℰ →
          CutNested ((g : V → V) '' Astar) X := fun g X hX ↦ by
        have h1 := (hAstar_nest_ℰ ((g.symm : V → V) '' X) (hCS.smul_mem g.symm hX)).smul g
        have hinv : (g : V → V) '' ((g.symm : V → V) '' X) = X := by
          ext v; simp only [Set.mem_image]
          exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
            fun hv ↦ ⟨g.symm v, ⟨v, hv, rfl⟩, g.apply_symm_apply v⟩⟩
        rwa [hinv] at h1
      have hnest_two : ∀ g₁ g₂ : G ≃g G,
          CutNested ((g₁ : V → V) '' Astar) ((g₂ : V → V) '' Astar) := fun g₁ g₂ ↦ by
        have h1 := (hnest_all (g₁⁻¹ * g₂)).smul g₁
        have h2 : (g₁ : V → V) '' (((g₁⁻¹ * g₂ : G ≃g G) : V → V) '' Astar) =
            (g₂ : V → V) '' Astar := by
          rw [Set.image_image]; ext v; simp
        rwa [h2] at h1
      rintro X (hX | ⟨g₁, rfl | rfl⟩) Y (hY | ⟨g₂, rfl | rfl⟩)
      · exact hCS.nested X hX Y hY
      · exact (hnest_im g₂ hX).symm
      · rw [← hcmpl_im g₂ Astar, cutNested_compl_right]; exact (hnest_im g₂ hX).symm
      · exact hnest_im g₁ hY
      · exact hnest_two g₁ g₂
      · rw [← hcmpl_im g₂ Astar, cutNested_compl_right]; exact hnest_two g₁ g₂
      · rw [← hcmpl_im g₁ Astar, cutNested_compl_left]; exact hnest_im g₁ hY
      · rw [← hcmpl_im g₁ Astar, cutNested_compl_left]; exact hnest_two g₁ g₂
      · rw [← hcmpl_im g₁ Astar, ← hcmpl_im g₂ Astar, cutNested_compl_left,
          cutNested_compl_right]
        exact hnest_two g₁ g₂
    · have hsub : cutOrbits G ℰ' ⊆
          cutOrbits G ℰ ∪ {Quotient.mk (cutOrbitSetoid G) Astar,
            Quotient.mk (cutOrbitSetoid G) Astarᶜ} := by
        rintro _ ⟨X, hX | ⟨g, rfl | rfl⟩, rfl⟩
        · exact Or.inl ⟨X, hX, rfl⟩
        · exact Or.inr (Or.inl (Quotient.sound (s := cutOrbitSetoid G) ⟨g, rfl⟩).symm)
        · exact Or.inr (Or.inr (Quotient.sound (s := cutOrbitSetoid G) ⟨g, rfl⟩).symm)
      exact (hCS.finite_orbits.union
        ((Set.finite_singleton _).union (Set.finite_singleton _))).subset hsub
  have hnew_not_mem : Quotient.mk (cutOrbitSetoid G) Astar ∉ cutOrbits G ℰ := by
    rintro ⟨E, hE, hEq⟩
    obtain ⟨g, hg⟩ := Quotient.exact hEq
    exact hAstar_not_mem (hg ▸ hCS.smul_mem g hE)
  have hnew_mem : Quotient.mk (cutOrbitSetoid G) Astar ∈ cutOrbits G ℰ' :=
    ⟨Astar, Or.inr ⟨1, Or.inl (by ext x; simp)⟩, rfl⟩
  have hlt : (cutOrbits G ℰ).ncard < (cutOrbits G ℰ').ncard := by
    have hsub : insert (Quotient.mk (cutOrbitSetoid G) Astar) (cutOrbits G ℰ) ⊆
        cutOrbits G ℰ' :=
      Set.insert_subset hnew_mem (Set.image_mono Set.subset_union_left)
    have hle := Set.ncard_le_ncard hsub hCS'.finite_orbits
    rw [Set.ncard_insert_of_notMem hnew_not_mem hCS.finite_orbits] at hle
    omega
  exact ⟨ℰ', hCS', Set.subset_union_left, hlt⟩

end CanonicalUncrossing

/-! ### 2. Accessibility Reduction to Bounded Cut-System Orbits -/

section AccessibilityReduction

universe u

variable {V : Type u}

/-- **Dunwoody Accessibility Reduction**: if a connected, locally finite, quasi-transitive,
Wagner-planar graph `G` admits a uniform upper bound `K` on the number of `Aut(G)`-orbits of any
nested tight-cut system `IsCutSystem G ℰ`, then `G` has a bounded-length closed-walk generator. -/
theorem hasBoundedClosedWalkGenerator_of_nestedCut_orbit_bound (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (hplan : G.IsWagnerPlanar) (hqt : G.IsQuasiTransitive)
    (hbound : ∃ K : ℕ, ∀ ℰ : Set (Set V), G.IsCutSystem ℰ → (cutOrbits G ℰ).ncard ≤ K) :
    G.HasBoundedClosedWalkGenerator := by
  classical
  obtain ⟨K, hK⟩ := hbound
  have hex_max : ∃ ℰ : Set (Set V), G.IsCutSystem ℰ ∧
      ∀ ℰ' : Set (Set V), G.IsCutSystem ℰ' → (cutOrbits G ℰ').ncard ≤ (cutOrbits G ℰ).ncard := by
    let S : Set ℕ := {n : ℕ | ∃ ℰ : Set (Set V), G.IsCutSystem ℰ ∧ (cutOrbits G ℰ).ncard = n}
    have hSne : S.Nonempty := ⟨0, ∅, isCutSystem_empty G, by rw [cutOrbits_empty]; simp⟩
    have hSfin : S.Finite := (Set.finite_le_nat K).subset fun n ⟨ℰ, hCS, hn⟩ ↦ hn ▸ hK ℰ hCS
    obtain ⟨m, hmS, hmmax⟩ := hSfin.exists_maximalFor id S hSne
    obtain ⟨ℰ, hCS, hℰm⟩ := hmS
    refine ⟨ℰ, hCS, fun ℰ' hCS' ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hle := hmmax ⟨ℰ', hCS', rfl⟩ (le_of_lt (hℰm ▸ hlt))
    dsimp only [id] at hle
    omega
  obtain ⟨ℰ, hCS, hℰmax⟩ := hex_max
  have hcan := isCanonicalPartitionTree_cutTree hconn hCS
  obtain ⟨hPT, act, hisoT, hequiv⟩ := hcan
  let _ : MulAction (G ≃g G) (CutNode ℰ) := act
  have _ : (cutTree ℰ).IsIsometricAction (G ≃g G) := hisoT
  refine IsCanonicalPartitionTree.hasBoundedClosedWalkGenerator hqt ⟨hPT, act, hisoT, hequiv⟩
    fun t ↦ ?_
  let Ht := branchContract G (cutTree ℰ) (cutPart ℰ) t
  let _ : Ht.LocallyFinite := hPT.locallyFiniteSubtreeContract (isTree_singleton hPT.isTree t)
  have hplan_t : Ht.IsWagnerPlanar := hplan.of_isMinor (hPT.isMinor_branchContract t)
  have hqt_t : Ht.IsQuasiTransitive :=
    IsCanonicalPartitionTree.isQuasiTransitive_branchContract hqt hPT hequiv t
  have h1_t : Ht.HasAtMostOneEnd := by
    by_contra hnot1
    obtain ⟨ℰ', hCS', _, hlt⟩ := exists_larger_cutSystem_of_not_oneEnd hconn hCS hnot1
    have hle := hℰmax ℰ' hCS'
    omega
  exact hasBoundedClosedWalkGenerator_of_isWagnerPlanar_oneEnd Ht hplan_t hqt_t h1_t

end AccessibilityReduction

end SimpleGraph
