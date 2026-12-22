module

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph

/-!
# Gallai's Modular Decomposition Theorem and First-Stage Decomposition

This module establishes Gallai's modular decomposition theorem and the first-stage structural
modular decomposition for finite simple graphs on canonical `SimpleGraph` carriers:

1. **Primality, cardinality, and connectivity (`thm:sd_prime_connectivity`)**:
   - `SimpleGraph.not_isPrimeGraph_of_card_eq_three`: no simple graph on `3` vertices is prime.
   - `SimpleGraph.IsPrimeGraph.four_le_card_of_three_le`: every prime graph on `≥ 3` vertices has
     `≥ 4` vertices.
   - `SimpleGraph.IsPrimeGraph.connected_of_three_le` and
     `SimpleGraph.IsPrimeGraph.connected_compl_of_three_le`: every prime graph on `≥ 3` vertices is
     both connected and co-connected.
   - `SimpleGraph.IsPrimeGraph.exists_adj_of_three_le` and
     `SimpleGraph.IsPrimeGraph.exists_not_adj_of_three_le`: every vertex of a prime graph on `≥ 3`
     vertices has at least one neighbor and at least one non-neighbor.
2. **Gallai's modular decomposition theorem (`thm:sd_gallai_modular_decomposition`)**:
   - `SimpleGraph.exists_prime_isModularPartition` and `SimpleGraph.exists_prime_subst_iso`:
     every finite graph on `≥ 2` vertices decomposes as `H.subst Gs` over a prime skeleton `H` on
     `≥ 2` vertices with nonempty modules `Gs v`.
   - `SimpleGraph.unique_prime_subst_iso` and
     `SimpleGraph.unique_prime_isModularPartition_of_four_le`: uniqueness of the prime skeleton `H`
     up to isomorphism, and uniqueness of the modules along a skeleton/quotient graph isomorphism
     when `H` has at least `4` vertices.
3. **First-stage modular decomposition (`thm:sd_first_stage_modular_decomposition`)**:
   - `SimpleGraph.exists_firstStage_modularDecomp`: canonical three-way decomposition into
     connected components (`H = ⊥`), co-components (`H = ⊤`), or a prime quotient on `≥ 4`
     vertices (`H.IsPrimeGraph`), with strict fiber cardinality descent.

## Main declarations

* `SimpleGraph.not_isPrimeGraph_of_card_eq_three`,
  `SimpleGraph.IsPrimeGraph.four_le_card_of_three_le`,
  `SimpleGraph.IsPrimeGraph.connected_of_three_le`,
  `SimpleGraph.IsPrimeGraph.connected_compl_of_three_le`,
  `SimpleGraph.IsPrimeGraph.exists_adj_of_three_le`,
  `SimpleGraph.IsPrimeGraph.exists_not_adj_of_three_le`
* `SimpleGraph.exists_prime_isModularPartition`, `SimpleGraph.exists_prime_subst_iso`,
  `SimpleGraph.unique_prime_subst_iso`, `SimpleGraph.unique_prime_isModularPartition_of_four_le`
* `SimpleGraph.exists_firstStage_modularDecomp`

## References

* Robert Brignall, Michal Opler, Vincent Vatter, *Linear clique-width and modular
  decomposition*, arXiv:2602.22089 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function

universe u

namespace SimpleGraph

/-! ### Primality, three-vertex impossibility, and connectivity -/

section PrimeConnectivity

/-- No simple graph on `3` vertices is prime with respect to modular decomposition. -/
theorem not_isPrimeGraph_of_card_eq_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V = 3) : ¬ G.IsPrimeGraph := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hfc : Fintype.card V = 3 := Nat.card_eq_fintype_card.symm.trans hcard
  let eqV : Fin 3 ≃ V := (Fintype.equivFinOfCardEq hfc).symm
  have hmod2 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (G.Adj (eqV c) (eqV a) ↔ G.Adj (eqV c) (eqV b)) → ¬ G.IsPrimeGraph := by
    intro a b c hab hac hbc hiff
    refine not_isPrimeGraph_iff.mpr ⟨{eqV a, eqV b}, ?_, ?_,
      ⟨eqV a, by simp, eqV b, by simp, eqV.injective.ne hab⟩⟩
    · intro x hx u v hu hv
      obtain ⟨y, rfl⟩ := eqV.surjective x
      have hya : y ≠ a := fun h ↦ hx (by simp [h])
      have hyb : y ≠ b := fun h ↦ hx (by simp [h])
      have hyc : y = c := by omega
      subst hyc
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [hiff]
    · intro huniv
      have hmem : eqV c ∈ ({eqV a, eqV b} : Set V) := huniv ▸ Set.mem_univ _
      rcases hmem with h | h
      · exact hac.symm (eqV.injective h)
      · exact hbc.symm (eqV.injective h)
  by_cases h01 : G.Adj (eqV 0) (eqV 1) <;>
    by_cases h02 : G.Adj (eqV 0) (eqV 2) <;>
    by_cases h12 : G.Adj (eqV 1) (eqV 2)
  · exact hmod2 1 2 0 (by decide) (by decide) (by decide) (iff_of_true h01 h02)
  · exact hmod2 1 2 0 (by decide) (by decide) (by decide) (iff_of_true h01 h02)
  · exact hmod2 0 2 1 (by decide) (by decide) (by decide) (iff_of_true h01.symm h12)
  · exact hmod2 0 1 2 (by decide) (by decide) (by decide)
      (iff_of_false (fun h ↦ h02 h.symm) (fun h ↦ h12 h.symm))
  · exact hmod2 0 1 2 (by decide) (by decide) (by decide) (iff_of_true h02.symm h12.symm)
  · exact hmod2 0 2 1 (by decide) (by decide) (by decide) (iff_of_false (fun h ↦ h01 h.symm) h12)
  · exact hmod2 1 2 0 (by decide) (by decide) (by decide) (iff_of_false h01 h02)
  · exact hmod2 1 2 0 (by decide) (by decide) (by decide) (iff_of_false h01 h02)

/-- Every finite prime graph on at least `3` vertices has at least `4` vertices. -/
theorem IsPrimeGraph.four_le_card_of_three_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hG : G.IsPrimeGraph) : 4 ≤ Nat.card V := by
  by_contra hlt
  exact not_isPrimeGraph_of_card_eq_three (by omega) hG

/-- Every finite prime graph on at least `3` vertices is connected. -/
theorem IsPrimeGraph.connected_of_three_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hG : G.IsPrimeGraph) : G.Connected := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_contra hdisc
  by_cases hbot : G = ⊥
  · subst hbot
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hlt : ({u, v} : Finset V).card < Fintype.card V :=
      lt_of_le_of_lt Finset.card_le_two hcard
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    refine False.elim (not_isPrimeGraph_iff.mpr ⟨{u, v}, isModule_bot {u, v}, fun huniv ↦ ?_,
      ⟨u, by simp, v, by simp, huv⟩⟩ hG)
    rcases (huniv ▸ Set.mem_univ w : w ∈ ({u, v} : Set V)) with rfl | rfl
    · exact hw.1 rfl
    · exact hw.2 rfl
  · obtain ⟨u, v, hadj⟩ : ∃ u v : V, G.Adj u v := by
      by_contra! hall
      exact hbot (SimpleGraph.ext (funext₂ fun x y ↦
        propext ⟨fun h ↦ (hall x y h).elim, False.elim⟩))
    let c := G.connectedComponentMk u
    refine False.elim (not_isPrimeGraph_iff.mpr ⟨c.supp, c.isModule_supp, fun huniv ↦ ?_,
      ⟨u, rfl, v, ConnectedComponent.sound hadj.symm.reachable, hadj.ne⟩⟩ hG)
    exact hdisc ⟨fun x y ↦ ConnectedComponent.exact
      ((huniv.symm ▸ Set.mem_univ x).trans (huniv.symm ▸ Set.mem_univ y).symm)⟩

/-- Every finite prime graph on at least `3` vertices has a connected complement. -/
theorem IsPrimeGraph.connected_compl_of_three_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hG : G.IsPrimeGraph) : Gᶜ.Connected :=
  IsPrimeGraph.connected_of_three_le hcard (isPrimeGraph_compl.mpr hG)

/-- Every vertex of a finite prime graph on at least `3` vertices has at least one neighbor. -/
theorem IsPrimeGraph.exists_adj_of_three_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hG : G.IsPrimeGraph) (a : V) : ∃ c : V, G.Adj a c := by
  by_contra! hnadj
  have hmod : G.IsModule ({a}ᶜ : Set V) := by
    intro x hx u v hu hv
    rw [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hx
    subst hx
    simp [hnadj u, hnadj v]
  rcases hG hmod with huniv | hsub
  · have hmem : a ∈ ({a}ᶜ : Set V) := huniv ▸ Set.mem_univ a
    exact hmem rfl
  · classical
    let _ : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card] at hcard
    have hcard_compl : 2 ≤ Fintype.card ↥({a}ᶜ : Set V) := by
      have heq : Fintype.card ↥({a}ᶜ : Set V) = Fintype.card {x : V // ¬ x = a} := rfl
      rw [heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    have : Nontrivial ↥({a}ᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩ := exists_pair_ne ↥({a}ᶜ : Set V)
    exact huv (Subtype.ext (hsub hu hv))

/-- Every vertex of a finite prime graph on at least `3` vertices has at least one distinct
non-neighbor. -/
theorem IsPrimeGraph.exists_not_adj_of_three_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hG : G.IsPrimeGraph) (a : V) :
    ∃ c : V, a ≠ c ∧ ¬ G.Adj a c := by
  obtain ⟨c, hc⟩ := IsPrimeGraph.exists_adj_of_three_le hcard (isPrimeGraph_compl.mpr hG) a
  exact ⟨c, hc.ne, hc.2⟩

end PrimeConnectivity

/-! ### Gallai's modular decomposition theorem and first-stage decomposition -/

section ModularDecompositionTheorem

private lemma not_connected_or_not_connected_compl_of_union_eq_univ {V : Type*}
    {G : SimpleGraph V} {A B : Set V} (hA : G.IsModule A) (hB : G.IsModule B)
    (hAne : A ≠ Set.univ) (hBne : B ≠ Set.univ) (hAB : (A ∩ B).Nonempty)
    (huniv : A ∪ B = Set.univ) : ¬ G.Connected ∨ ¬ Gᶜ.Connected := by
  obtain ⟨w, hwA, hwB⟩ := hAB
  obtain ⟨a₀, ha₀_notB⟩ : ∃ a₀, a₀ ∉ B := by
    by_contra! hall; exact hBne (Set.eq_univ_of_forall hall)
  have ha₀A : a₀ ∈ A := by
    rcases (huniv.symm ▸ Set.mem_univ a₀ : a₀ ∈ A ∪ B) with h | h
    · exact h
    · exact (ha₀_notB h).elim
  obtain ⟨b₀, hb₀_notA⟩ : ∃ b₀, b₀ ∉ A := by
    by_contra! hall; exact hAne (Set.eq_univ_of_forall hall)
  have hb₀B : b₀ ∈ B := by
    rcases (huniv.symm ▸ Set.mem_univ b₀ : b₀ ∈ A ∪ B) with h | h
    · exact (hb₀_notA h).elim
    · exact h
  have hcross : ∀ u ∈ A, ∀ v ∉ A, (G.Adj u v ↔ G.Adj a₀ b₀) := by
    intro u hu v hv
    have hvB : v ∈ B := by
      rcases (huniv.symm ▸ Set.mem_univ v : v ∈ A ∪ B) with h | h
      · exact (hv h).elim
      · exact h
    rw [G.adj_comm u v, hA.adj_iff hv hu ha₀A, G.adj_comm v a₀, hB.adj_iff ha₀_notB hvB hb₀B]
  by_cases hadj : G.Adj a₀ b₀
  · refine Or.inr fun hc ↦ ?_
    obtain ⟨p⟩ := hc.preconnected a₀ b₀
    obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart A ha₀A hb₀_notA
    exact d.adj.2 ((hcross d.fst hdfst d.snd hdsnd).mpr hadj)
  · refine Or.inl fun hc ↦ ?_
    obtain ⟨p⟩ := hc.preconnected a₀ b₀
    obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart A ha₀A hb₀_notA
    exact hadj ((hcross d.fst hdfst d.snd hdsnd).mp d.adj)

private lemma connected_induce_connectedComponent {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) : (G.induce c.supp).Connected := by
  classical
  obtain ⟨v₀, rfl⟩ := c.exists_rep
  refine { nonempty := ⟨⟨v₀, rfl⟩⟩, preconnected := fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ ?_ }
  suffices hreach : ∀ x (hx : x ∈ (G.connectedComponentMk v₀).supp),
      (G.induce (G.connectedComponentMk v₀).supp).Reachable ⟨v₀, rfl⟩ ⟨x, hx⟩ from
    (hreach u hu).symm.trans (hreach w hw)
  intro x hx
  obtain ⟨p⟩ := ConnectedComponent.exact hx.symm
  have hp_mem : ∀ z ∈ p.support, z ∈ (G.connectedComponentMk v₀).supp := by
    intro z hz
    exact ConnectedComponent.sound (p.takeUntil z hz).reachable.symm
  exact ⟨p.induce (G.connectedComponentMk v₀).supp hp_mem⟩

private lemma isModule_biUnion_of_isModule_modularQuotient {I V : Type*} {G : SimpleGraph V}
    {P : I → Set V} (hP : G.IsModularPartition P) {N : Set I}
    (hN : (G.modularQuotient P).IsModule N) :
    G.IsModule (⋃ i ∈ N, P i) := by
  have hadj_quot : ∀ {i j : I} {a b : V}, i ≠ j → a ∈ P i → b ∈ P j →
      (G.Adj a b ↔ (G.modularQuotient P).Adj i j) := fun hij ha hb ↦
    ⟨fun h ↦ ⟨hij, _, ha, _, hb, h⟩,
      fun hq ↦ (hP.modularQuotient_adj_iff_forall hij).mp hq _ ha _ hb⟩
  intro x hx u v hu hv
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hx hu hv
  obtain ⟨ix, hix⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ x)
  have hxN : ix ∉ N := fun h ↦ hx ix h hix
  obtain ⟨iu, hiuN, hiu⟩ := hu
  obtain ⟨iv, hivN, hiv⟩ := hv
  have hxiu : ix ≠ iu := fun h ↦ hxN (h ▸ hiuN)
  have hxiv : ix ≠ iv := fun h ↦ hxN (h ▸ hivN)
  rw [hadj_quot hxiu hix hiu, hadj_quot hxiv hix hiv]
  exact hN hxN hiuN hivN

private def IsMaxProperModule {V : Type*} (G : SimpleGraph V) (M : Set V) : Prop :=
  G.IsModule M ∧ M ≠ Set.univ ∧ M.Nonempty ∧
    ∀ N : Set V, G.IsModule N → N ≠ Set.univ → M ⊆ N → N = M

private lemma exists_isMaxProperModule_of_mem {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 2 ≤ Nat.card V) (v₀ : V) :
    ∃ M : Set V, IsMaxProperModule G M ∧ v₀ ∈ M := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  let ℱ : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦
      G.IsModule (S : Set V) ∧ (S : Set V) ≠ Set.univ ∧ v₀ ∈ S
  have hsingleton_ne : ({v₀} : Set V) ≠ Set.univ := by
    intro huniv
    have hle : Fintype.card V ≤ 1 := by
      have := Fintype.card_le_of_injective (fun x : V ↦ (⟨x, huniv.symm ▸ Set.mem_univ x⟩ :
        ({v₀} : Set V))) (fun _ _ h ↦ Subtype.mk.inj h)
      simpa using this
    omega
  have hsing_mem : ({v₀} : Finset V) ∈ ℱ := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, Finset.mem_singleton_self v₀⟩
    · simpa only [Finset.coe_singleton] using isModule_singleton G v₀
    · simpa only [Finset.coe_singleton] using hsingleton_ne
  obtain ⟨S, hSℱ, hSmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨{v₀}, hsing_mem⟩
  rw [Finset.mem_filter] at hSℱ
  refine ⟨(S : Set V), ⟨hSℱ.2.1, hSℱ.2.2.1, ⟨v₀, hSℱ.2.2.2⟩, fun N hN hNne hSN ↦ ?_⟩,
    hSℱ.2.2.2⟩
  have hTℱ : N.toFinset ∈ ℱ := by
    rw [Finset.mem_filter, Set.coe_toFinset]
    exact ⟨Finset.mem_univ _, hN, hNne, Set.mem_toFinset.mpr (hSN hSℱ.2.2.2)⟩
  have hsub : S ⊆ N.toFinset := fun x hx ↦ Set.mem_toFinset.mpr (hSN hx)
  have heq : S = N.toFinset := Finset.eq_of_subset_of_card_le hsub (hSmax N.toFinset hTℱ)
  rw [← Set.coe_toFinset N, ← heq]

private lemma disjoint_of_isMaxProperModule {V : Type*} {G : SimpleGraph V}
    (hc : G.Connected) (hcC : Gᶜ.Connected) {M₁ M₂ : Set V}
    (h₁ : IsMaxProperModule G M₁) (h₂ : IsMaxProperModule G M₂) (hne : M₁ ≠ M₂) :
    Disjoint M₁ M₂ := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hinter
  have hinter_ne : (M₁ ∩ M₂).Nonempty := Set.ne_empty_iff_nonempty.mp hinter
  have hunion_mod : G.IsModule (M₁ ∪ M₂) := h₁.1.union_of_nonempty_inter h₂.1 hinter_ne
  have hunion_ne : M₁ ∪ M₂ ≠ Set.univ := fun huniv ↦
    (not_connected_or_not_connected_compl_of_union_eq_univ h₁.1 h₂.1 h₁.2.1 h₂.2.1
      hinter_ne huniv).elim (· hc) (· hcC)
  have hsub₁ : M₁ ∪ M₂ = M₁ := h₁.2.2.2 (M₁ ∪ M₂) hunion_mod hunion_ne Set.subset_union_left
  have hsub₂ : M₁ ∪ M₂ = M₂ := h₂.2.2.2 (M₁ ∪ M₂) hunion_mod hunion_ne Set.subset_union_right
  exact hne (hsub₁.symm.trans hsub₂)

private lemma connected_subst_of_connected {I : Type*} {W : I → Type*}
    {H : SimpleGraph I} {Fs : ∀ i : I, SimpleGraph (W i)}
    (hH : H.Connected) (hW : ∀ i : I, Nonempty (W i)) (hdeg : ∀ i : I, ∃ j : I, H.Adj i j) :
    (H.subst Fs).Connected := by
  obtain ⟨i₀⟩ := hH.nonempty
  obtain ⟨w₀⟩ := hW i₀
  refine { nonempty := ⟨⟨i₀, w₀⟩⟩, preconnected := fun ⟨i, u⟩ ⟨j, v⟩ ↦ ?_ }
  suffices hrep : ∀ a b : I, (H.subst Fs).Reachable ⟨a, (hW a).some⟩ ⟨b, (hW b).some⟩ by
    obtain ⟨k, hik⟩ := hdeg i
    obtain ⟨wk⟩ := hW k
    have hu : (H.subst Fs).Reachable ⟨i, u⟩ ⟨i, (hW i).some⟩ :=
      Reachable.trans
        (Adj.reachable ((subst_adj_mk_of_ne hik.ne (u := u) (v := wk)).mpr hik))
        (Adj.reachable
          ((subst_adj_mk_of_ne hik.ne.symm (u := wk) (v := (hW i).some)).mpr hik.symm))
    obtain ⟨m, hjm⟩ := hdeg j
    obtain ⟨wm⟩ := hW m
    have hv : (H.subst Fs).Reachable ⟨j, (hW j).some⟩ ⟨j, v⟩ :=
      Reachable.trans
        (Adj.reachable ((subst_adj_mk_of_ne hjm.ne (u := (hW j).some) (v := wm)).mpr hjm))
        (Adj.reachable ((subst_adj_mk_of_ne hjm.ne.symm (u := wm) (v := v)).mpr hjm.symm))
    exact (hu.trans (hrep i j)).trans hv
  intro a b
  obtain ⟨p⟩ := hH a b
  induction p with
  | nil => exact Reachable.rfl
  | @cons x y z hxy _ ih =>
      exact Reachable.trans
        (Adj.reachable
          ((subst_adj_mk_of_ne hxy.ne (u := (hW x).some) (v := (hW y).some)).mpr hxy))
        ih

private lemma fintype_card_eq_two {α : Type*} [Fintype α] (h : Fintype.card α = 2) :
    ∃ a b : α, a ≠ b ∧ ∀ x : α, x = a ∨ x = b := by
  classical
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp h
  refine ⟨a, b, hab, fun x ↦ ?_⟩
  have hx : x ∈ ({a, b} : Finset α) := huniv ▸ Finset.mem_univ x
  simpa [Finset.mem_insert, Finset.mem_singleton] using hx

private lemma exists_prime_isModularPartition_of_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcard : 2 ≤ Nat.card V) (hc : G.Connected) (hcC : Gᶜ.Connected) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Set V),
      4 ≤ Fintype.card I ∧ G.IsModularPartition P ∧
      (G.modularQuotient P).IsPrimeGraph ∧ ∀ i : I, P i ≠ Set.univ := by
  classical
  let MSet := {M : Set V // IsMaxProperModule G M}
  let _ : Fintype MSet := Fintype.ofFinite MSet
  let I : Type := Fin (Fintype.card MSet)
  let eI : I ≃ MSet := (Fintype.equivFin MSet).symm
  let P : I → Set V := fun i ↦ (eI i).val
  have hP : G.IsModularPartition P := by
    refine ⟨fun i ↦ (eI i).property.2.2.1, fun i j hij ↦
      disjoint_of_isMaxProperModule hc hcC (eI i).property (eI j).property
        (Subtype.coe_ne_coe.mpr (eI.injective.ne hij)),
      ?_, fun i ↦ (eI i).property.1⟩
    ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨M, hM, hv⟩ := exists_isMaxProperModule_of_mem hcard v
    exact ⟨eI.symm ⟨M, hM⟩, by simp [P, hv]⟩
  have hprime : (G.modularQuotient P).IsPrimeGraph := by
    intro N hN
    by_cases hNe : N = ∅
    · subst hNe; exact Or.inr Set.subsingleton_empty
    · obtain ⟨i₀, hi₀⟩ := Set.ne_empty_iff_nonempty.mp hNe
      let U : Set V := ⋃ i ∈ N, P i
      have hU_mod : G.IsModule U := isModule_biUnion_of_isModule_modularQuotient hP hN
      have hsub_i₀ : P i₀ ⊆ U := Set.subset_biUnion_of_mem hi₀
      by_cases hU_univ : U = Set.univ
      · refine Or.inl (Set.eq_univ_of_forall fun j ↦ ?_)
        obtain ⟨v, hv⟩ := hP.nonempty j
        have hvU : v ∈ U := hU_univ.symm ▸ Set.mem_univ v
        simp only [U, Set.mem_iUnion, exists_prop] at hvU
        obtain ⟨i, hiN, hvi⟩ := hvU
        exact hP.eq_of_mem hv hvi ▸ hiN
      · have hU_eq : U = P i₀ := (eI i₀).property.2.2.2 U hU_mod hU_univ hsub_i₀
        refine Or.inr fun j hj k hk ↦ ?_
        obtain ⟨vj, hvj⟩ := hP.nonempty j
        obtain ⟨vk, hvk⟩ := hP.nonempty k
        have hvj0 : vj ∈ P i₀ := hU_eq ▸ Set.mem_biUnion hj hvj
        have hvk0 : vk ∈ P i₀ := hU_eq ▸ Set.mem_biUnion hk hvk
        exact (hP.eq_of_mem hvj hvj0).trans (hP.eq_of_mem hvk hvk0).symm
  have h2 : 2 ≤ Fintype.card I := by
    obtain ⟨v₀⟩ := hc.nonempty
    obtain ⟨M₀, hM₀, _⟩ := exists_isMaxProperModule_of_mem hcard v₀
    obtain ⟨v₁, hv₁⟩ : ∃ v₁ : V, v₁ ∉ M₀ := by
      by_contra! hall; exact hM₀.2.1 (Set.eq_univ_of_forall hall)
    obtain ⟨M₁, hM₁, hv₁M₁⟩ := exists_isMaxProperModule_of_mem hcard v₁
    have hneM : (⟨M₀, hM₀⟩ : MSet) ≠ ⟨M₁, hM₁⟩ := by
      intro h
      have hM : M₀ = M₁ := congrArg Subtype.val h
      exact hv₁ (hM ▸ hv₁M₁)
    exact Fintype.one_lt_card_iff.mpr
      ⟨eI.symm ⟨M₀, hM₀⟩, eI.symm ⟨M₁, hM₁⟩, eI.symm.injective.ne hneM⟩
  have hne3 : Fintype.card I ≠ 3 := fun h3 ↦
    not_isPrimeGraph_of_card_eq_three (Nat.card_eq_fintype_card.trans h3) hprime
  have hne2 : Fintype.card I ≠ 2 := by
    intro h2eq
    obtain ⟨i₀, i₁, hi₀₁, huniv⟩ := fintype_card_eq_two h2eq
    have hcov : P i₀ ∪ P i₁ = Set.univ := by
      ext v
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ v)
      rcases huniv j with rfl | rfl
      · exact Or.inl hj
      · exact Or.inr hj
    have hdisj : Disjoint (P i₀) (P i₁) := hP.disjoint hi₀₁
    by_cases hadj : (G.modularQuotient P).Adj i₀ i₁
    · obtain ⟨u₀, hu₀⟩ := hP.nonempty i₀
      obtain ⟨u₁, hu₁⟩ := hP.nonempty i₁
      obtain ⟨p⟩ := hcC u₀ u₁
      have hu₁_not : u₁ ∉ P i₀ := Set.disjoint_right.mp hdisj hu₁
      obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart (P i₀) hu₀ hu₁_not
      have hdsnd1 : d.snd ∈ P i₁ := by
        rcases (hcov.symm ▸ Set.mem_univ d.snd : d.snd ∈ P i₀ ∪ P i₁) with h | h
        · exact (hdsnd h).elim
        · exact h
      exact d.adj.2 ((hP.modularQuotient_adj_iff_forall hi₀₁).mp hadj d.fst hdfst d.snd hdsnd1)
    · obtain ⟨u₀, hu₀⟩ := hP.nonempty i₀
      obtain ⟨u₁, hu₁⟩ := hP.nonempty i₁
      obtain ⟨p⟩ := hc u₀ u₁
      have hu₁_not : u₁ ∉ P i₀ := Set.disjoint_right.mp hdisj hu₁
      obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart (P i₀) hu₀ hu₁_not
      have hdsnd1 : d.snd ∈ P i₁ := by
        rcases (hcov.symm ▸ Set.mem_univ d.snd : d.snd ∈ P i₀ ∪ P i₁) with h | h
        · exact (hdsnd h).elim
        · exact h
      exact hadj ⟨hi₀₁, d.fst, hdfst, d.snd, hdsnd1, d.adj⟩
  exact ⟨I, inferInstance, P, by omega, hP, hprime, fun i ↦ (eI i).property.2.1⟩

private lemma exists_two_part_modularPartition_of_not_connected {V : Type*}
    {G : SimpleGraph V} (hdisc : ¬ G.Connected) (hne : Nonempty V) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Set V),
      Fintype.card I = 2 ∧ G.IsModularPartition P ∧
      (G.modularQuotient P).IsPrimeGraph := by
  classical
  obtain ⟨v₀⟩ := hne
  let c := G.connectedComponentMk v₀
  have hex : ∃ v₁ : V, v₁ ∉ c.supp := by
    by_contra! hall
    exact hdisc
      ({ nonempty := ⟨v₀⟩,
         preconnected := fun x y ↦ ConnectedComponent.exact ((hall x).trans (hall y).symm) } :
        G.Connected)
  obtain ⟨v₁, hv₁⟩ := hex
  let P : Bool → Set V := fun b ↦ bif b then c.supp else (c.supp)ᶜ
  have hmodC : G.IsModule (c.supp)ᶜ := by
    intro x hx u v hu hv
    rw [Set.mem_compl_iff, not_not] at hx
    have hxu : ¬ G.Adj x u := fun h ↦ hu (c.mem_supp_of_adj_mem_supp hx h)
    have hxv : ¬ G.Adj x v := fun h ↦ hv (c.mem_supp_of_adj_mem_supp hx h)
    simp [hxu, hxv]
  have hP : G.IsModularPartition P := by
    refine ⟨fun b ↦ ?_, fun a b hab ↦ ?_, ?_, fun b ↦ ?_⟩
    · cases b <;> [exact ⟨v₁, hv₁⟩; exact ⟨v₀, rfl⟩]
    · cases a <;> cases b
      · exact (hab rfl).elim
      · exact disjoint_compl_left
      · exact disjoint_compl_right
      · exact (hab rfl).elim
    · ext x
      simp only [Set.mem_iUnion, Bool.exists_bool, P, Set.mem_univ, iff_true]
      by_cases hx : x ∈ c.supp
      · exact Or.inr hx
      · exact Or.inl hx
    · cases b <;> [exact hmodC; exact c.isModule_supp]
  refine ⟨Bool, inferInstance, P, rfl, hP, ?_⟩
  exact isPrimeGraph_of_ncard_le_two (by simp)

/-- Existence part of Gallai's modular decomposition theorem: every finite simple graph on at
least `2` vertices admits a modular partition `P : I → Set V` over a finite index type `I` with
`2 ≤ Fintype.card I` whose modular quotient `G.modularQuotient P` is prime. -/
theorem exists_prime_isModularPartition {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 2 ≤ Nat.card V) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Set V),
      2 ≤ Fintype.card I ∧ G.IsModularPartition P ∧
      (G.modularQuotient P).IsPrimeGraph := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hne : Nonempty V :=
    Fintype.card_pos_iff.mp (by rw [Nat.card_eq_fintype_card] at hcard; omega)
  by_cases hc : G.Connected
  · by_cases hcC : Gᶜ.Connected
    · obtain ⟨I, inst, P, h4, hP, hprime, _⟩ :=
        exists_prime_isModularPartition_of_connected hcard hc hcC
      exact ⟨I, inst, P, by omega, hP, hprime⟩
    · obtain ⟨I, inst, P, h2, hP, hprime⟩ :=
        exists_two_part_modularPartition_of_not_connected hcC hne
      rw [isModularPartition_compl] at hP
      rw [← hP.compl_modularQuotient, isPrimeGraph_compl] at hprime
      exact ⟨I, inst, P, by omega, hP, hprime⟩
  · obtain ⟨I, inst, P, h2, hP, hprime⟩ :=
      exists_two_part_modularPartition_of_not_connected hc hne
    exact ⟨I, inst, P, by omega, hP, hprime⟩

/-- Substitution form of Gallai's modular decomposition existence theorem: every finite simple graph
on at least `2` vertices is isomorphic to `H.subst Gs` for a prime graph `H` on at least `2`
vertices and nonempty fiber graphs `Gs v`. -/
theorem exists_prime_subst_iso {V : Type u} [Finite V] {G : SimpleGraph V}
    (hcard : 2 ≤ Nat.card V) :
    ∃ (I : Type) (_ : Fintype I) (H : SimpleGraph I)
      (W : I → Type u) (_ : ∀ i, Fintype (W i)) (Gs : ∀ i, SimpleGraph (W i)),
      2 ≤ Fintype.card I ∧ H.IsPrimeGraph ∧ (∀ i, Nonempty (W i)) ∧
      Nonempty (H.subst Gs ≃g G) := by
  obtain ⟨I, instI, P, h2, hP, hprime⟩ := exists_prime_isModularPartition hcard
  refine ⟨I, instI, G.modularQuotient P, fun i ↦ ↥(P i), fun _ ↦ Fintype.ofFinite _,
    fun i ↦ G.induce (P i), h2, hprime, fun i ↦ (hP.nonempty i).coe_sort, ⟨hP.substIso⟩⟩

private lemma proper_module_subset_part_of_prime {I V : Type*} [Finite I]
    {G : SimpleGraph V} {P : I → Set V} (hP : G.IsModularPartition P)
    (hH : (G.modularQuotient P).IsPrimeGraph) (hcard : 3 ≤ Nat.card I)
    {M : Set V} (hM : G.IsModule M) (hMne : M ≠ Set.univ) :
    ∃ i : I, M ⊆ P i := by
  classical
  let H := G.modularQuotient P
  have hadj_quot : ∀ {i j : I} {a b : V}, i ≠ j → a ∈ P i → b ∈ P j →
      (G.Adj a b ↔ H.Adj i j) := fun hij ha hb ↦
    ⟨fun h ↦ ⟨hij, _, ha, _, hb, h⟩,
      fun hq ↦ (hP.modularQuotient_adj_iff_forall hij).mp hq _ ha _ hb⟩
  let S : Set I := {i : I | (M ∩ P i).Nonempty}
  have hS_mod : H.IsModule S := by
    intro ix hx iu iv hu hv
    obtain ⟨x, hxP⟩ := hP.nonempty ix
    have hxM : x ∉ M := fun h ↦ hx ⟨x, h, hxP⟩
    obtain ⟨u, huM, huP⟩ := hu
    obtain ⟨v, hvM, hvP⟩ := hv
    have hxiu : ix ≠ iu := fun h ↦ hx (h ▸ ⟨u, huM, huP⟩)
    have hxiv : ix ≠ iv := fun h ↦ hx (h ▸ ⟨v, hvM, hvP⟩)
    rw [← hadj_quot hxiu hxP huP, ← hadj_quot hxiv hxP hvP]
    exact hM hxM huM hvM
  have hS_sub : S.Subsingleton := by
    rcases hH hS_mod with hSuniv | hSsub
    · exfalso
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, x₀ ∉ M := by
        by_contra! hall; exact hMne (Set.eq_univ_of_forall hall)
      obtain ⟨ix, hix⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ x₀)
      have hall : ∀ j₁, j₁ ≠ ix → ∀ j₂, j₂ ≠ ix → (H.Adj ix j₁ ↔ H.Adj ix j₂) := by
        intro j₁ hj₁ j₂ hj₂
        have hj1S : j₁ ∈ S := hSuniv ▸ Set.mem_univ j₁
        have hj2S : j₂ ∈ S := hSuniv ▸ Set.mem_univ j₂
        obtain ⟨u₁, hu₁M, hu₁P⟩ := hj1S
        obtain ⟨u₂, hu₂M, hu₂P⟩ := hj2S
        have h1 : H.Adj ix j₁ ↔ G.Adj x₀ u₁ := (hadj_quot hj₁.symm hix hu₁P).symm
        have h2 : H.Adj ix j₂ ↔ G.Adj x₀ u₂ := (hadj_quot hj₂.symm hix hu₂P).symm
        exact h1.trans ((hM hx₀ hu₁M hu₂M).trans h2.symm)
      have hmod : H.IsModule ({ix}ᶜ : Set I) := by
        rw [isModule_iff]
        intro z hz j₁ j₂ hj₁ hj₂
        rw [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hz
        subst hz
        exact hall j₁ hj₁ j₂ hj₂
      rcases hH hmod with huniv | hsub
      · exact (huniv ▸ Set.mem_univ ix : ix ∈ ({ix}ᶜ : Set I)) rfl
      · let _ : Fintype I := Fintype.ofFinite I
        rw [Nat.card_eq_fintype_card] at hcard
        have h2 : 2 ≤ Fintype.card ↥({ix}ᶜ : Set I) := by
          have heq : Fintype.card ↥({ix}ᶜ : Set I) = Fintype.card {x : I // ¬ x = ix} := rfl
          rw [heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          omega
        have hnt : Nontrivial ↥({ix}ᶜ : Set I) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩, hjne⟩ := @exists_pair_ne _ hnt
        exact hjne (Subtype.ext (hsub hj₁ hj₂))
    · exact hSsub
  let _ : Fintype I := Fintype.ofFinite I
  have hneI : Nonempty I :=
    Fintype.card_pos_iff.mp (by rw [Nat.card_eq_fintype_card] at hcard; omega)
  by_cases hMe : M = ∅
  · subst hMe; exact ⟨hneI.some, Set.empty_subset _⟩
  · obtain ⟨u₀, hu₀⟩ := Set.ne_empty_iff_nonempty.mp hMe
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ u₀)
    refine ⟨i₀, fun u hu ↦ ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ u)
    exact hS_sub ⟨u, hu, hi⟩ ⟨u₀, hu₀, hi₀⟩ ▸ hi

private lemma connected_and_compl_of_four_le_prime {I V : Type*} [Finite I]
    {G : SimpleGraph V} {P : I → Set V} (hP : G.IsModularPartition P)
    (hH : (G.modularQuotient P).IsPrimeGraph) (hcard : 4 ≤ Nat.card I) :
    G.Connected ∧ Gᶜ.Connected := by
  have hcH : (G.modularQuotient P).Connected := hH.connected_of_three_le (by omega)
  have hcHC : (G.modularQuotient P)ᶜ.Connected := hH.connected_compl_of_three_le (by omega)
  have hdeg : ∀ i : I, ∃ j : I, (G.modularQuotient P).Adj i j :=
    fun i ↦ hH.exists_adj_of_three_le (by omega) i
  have hdegC : ∀ i : I, ∃ j : I, (G.modularQuotient P)ᶜ.Adj i j :=
    fun i ↦ (isPrimeGraph_compl.mpr hH).exists_adj_of_three_le (by omega) i
  have hcSubst : ((G.modularQuotient P).subst (fun i ↦ G.induce (P i))).Connected :=
    connected_subst_of_connected hcH (fun i ↦ (hP.nonempty i).coe_sort) hdeg
  have hP' : Gᶜ.IsModularPartition P := isModularPartition_compl.mpr hP
  have hcSubstC : ((Gᶜ.modularQuotient P).subst (fun i ↦ Gᶜ.induce (P i))).Connected :=
    connected_subst_of_connected (hP.compl_modularQuotient ▸ hcHC)
      (fun i ↦ (hP'.nonempty i).coe_sort) (fun i ↦ hP.compl_modularQuotient ▸ hdegC i)
  exact ⟨hP.substIso.connected_iff.mp hcSubst, hP'.substIso.connected_iff.mp hcSubstC⟩

private lemma four_le_of_four_le_prime {I₁ I₂ V : Type*} [Finite I₁] [Finite I₂]
    {G : SimpleGraph V} {P₁ : I₁ → Set V} (hP₁ : G.IsModularPartition P₁)
    (hH₁ : (G.modularQuotient P₁).IsPrimeGraph) (hcard₁ : 4 ≤ Nat.card I₁)
    {P₂ : I₂ → Set V} (hP₂ : G.IsModularPartition P₂)
    (hH₂ : (G.modularQuotient P₂).IsPrimeGraph) (hcard₂ : 2 ≤ Nat.card I₂) :
    4 ≤ Nat.card I₂ := by
  by_contra hlt
  have hne3 : Nat.card I₂ ≠ 3 := fun h3 ↦ not_isPrimeGraph_of_card_eq_three h3 hH₂
  have h2 : Nat.card I₂ = 2 := by omega
  obtain ⟨hc, hcC⟩ := connected_and_compl_of_four_le_prime hP₁ hH₁ hcard₁
  let _ : Fintype I₂ := Fintype.ofFinite I₂
  rw [Nat.card_eq_fintype_card] at h2
  obtain ⟨i₀, i₁, hi₀₁, huniv⟩ := fintype_card_eq_two h2
  have hcov : P₂ i₀ ∪ P₂ i₁ = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hP₂.iUnion_eq_univ.symm ▸ Set.mem_univ v)
    rcases huniv j with rfl | rfl
    · exact Or.inl hj
    · exact Or.inr hj
  have hdisj : Disjoint (P₂ i₀) (P₂ i₁) := hP₂.disjoint hi₀₁
  by_cases hadj : (G.modularQuotient P₂).Adj i₀ i₁
  · obtain ⟨u₀, hu₀⟩ := hP₂.nonempty i₀
    obtain ⟨u₁, hu₁⟩ := hP₂.nonempty i₁
    obtain ⟨p⟩ := hcC u₀ u₁
    have hu₁_not : u₁ ∉ P₂ i₀ := Set.disjoint_right.mp hdisj hu₁
    obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart (P₂ i₀) hu₀ hu₁_not
    have hdsnd1 : d.snd ∈ P₂ i₁ := by
      rcases (hcov.symm ▸ Set.mem_univ d.snd : d.snd ∈ P₂ i₀ ∪ P₂ i₁) with h | h
      · exact (hdsnd h).elim
      · exact h
    exact d.adj.2 ((hP₂.modularQuotient_adj_iff_forall hi₀₁).mp hadj _ hdfst _ hdsnd1)
  · obtain ⟨u₀, hu₀⟩ := hP₂.nonempty i₀
    obtain ⟨u₁, hu₁⟩ := hP₂.nonempty i₁
    obtain ⟨p⟩ := hc u₀ u₁
    have hu₁_not : u₁ ∉ P₂ i₀ := Set.disjoint_right.mp hdisj hu₁
    obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart (P₂ i₀) hu₀ hu₁_not
    have hdsnd1 : d.snd ∈ P₂ i₁ := by
      rcases (hcov.symm ▸ Set.mem_univ d.snd : d.snd ∈ P₂ i₀ ∪ P₂ i₁) with h | h
      · exact (hdsnd h).elim
      · exact h
    exact hadj ⟨hi₀₁, d.fst, hdfst, d.snd, hdsnd1, d.adj⟩

/-- Uniqueness of the modular partition when the prime quotient has at least `4` vertices: any two
prime modular partitions `P₁ : I₁ → Set V` and `P₂ : I₂ → Set V` with `4 ≤ Nat.card I₁` and
`2 ≤ Nat.card I₂` are related by a quotient graph isomorphism
`e : G.modularQuotient P₁ ≃g G.modularQuotient P₂` satisfying `P₂ (e i) = P₁ i` for all `i`. -/
theorem unique_prime_isModularPartition_of_four_le {I₁ I₂ V : Type*} [Finite I₁] [Finite I₂]
    {G : SimpleGraph V} {P₁ : I₁ → Set V} (hP₁ : G.IsModularPartition P₁)
    (hH₁ : (G.modularQuotient P₁).IsPrimeGraph) (hcard₁ : 4 ≤ Nat.card I₁)
    {P₂ : I₂ → Set V} (hP₂ : G.IsModularPartition P₂)
    (hH₂ : (G.modularQuotient P₂).IsPrimeGraph) (hcard₂ : 2 ≤ Nat.card I₂) :
    ∃ e : G.modularQuotient P₁ ≃g G.modularQuotient P₂, ∀ i : I₁, P₂ (e i) = P₁ i := by
  classical
  have hcard₂' : 4 ≤ Nat.card I₂ := four_le_of_four_le_prime hP₁ hH₁ hcard₁ hP₂ hH₂ hcard₂
  let _ : Fintype I₁ := Fintype.ofFinite I₁
  let _ : Fintype I₂ := Fintype.ofFinite I₂
  have hne_univ₁ : ∀ i₁ : I₁, P₁ i₁ ≠ Set.univ := by
    intro i₁ huniv
    have h1 : 1 < Fintype.card I₁ := by rw [Nat.card_eq_fintype_card] at hcard₁; omega
    have hnt1 : Nontrivial I₁ := Fintype.one_lt_card_iff_nontrivial.mp h1
    obtain ⟨j₁, hj₁⟩ := @exists_ne _ hnt1 i₁
    obtain ⟨v, hv⟩ := hP₁.nonempty j₁
    exact Set.disjoint_left.mp (hP₁.disjoint hj₁.symm) (huniv.symm ▸ Set.mem_univ v) hv
  have hne_univ₂ : ∀ i₂ : I₂, P₂ i₂ ≠ Set.univ := by
    intro i₂ huniv
    have h1 : 1 < Fintype.card I₂ := by rw [Nat.card_eq_fintype_card] at hcard₂'; omega
    have hnt2 : Nontrivial I₂ := Fintype.one_lt_card_iff_nontrivial.mp h1
    obtain ⟨j₂, hj₂⟩ := @exists_ne _ hnt2 i₂
    obtain ⟨v, hv⟩ := hP₂.nonempty j₂
    exact Set.disjoint_left.mp (hP₂.disjoint hj₂.symm) (huniv.symm ▸ Set.mem_univ v) hv
  have h12 : ∀ i₁ : I₁, ∃ i₂ : I₂, P₁ i₁ = P₂ i₂ := by
    intro i₁
    obtain ⟨i₂, hsub12⟩ := proper_module_subset_part_of_prime hP₂ hH₂ (by omega)
      (hP₁.isModule i₁) (hne_univ₁ i₁)
    obtain ⟨i₁', hsub21⟩ := proper_module_subset_part_of_prime hP₁ hH₁ (by omega)
      (hP₂.isModule i₂) (hne_univ₂ i₂)
    obtain ⟨v, hv⟩ := hP₁.nonempty i₁
    have hi1eq : i₁' = i₁ := hP₁.eq_of_mem (hsub21 (hsub12 hv)) hv
    exact ⟨i₂, subset_antisymm hsub12 (hi1eq ▸ hsub21)⟩
  have h21 : ∀ i₂ : I₂, ∃ i₁ : I₁, P₂ i₂ = P₁ i₁ := by
    intro i₂
    obtain ⟨i₁, hsub21⟩ := proper_module_subset_part_of_prime hP₁ hH₁ (by omega)
      (hP₂.isModule i₂) (hne_univ₂ i₂)
    obtain ⟨i₂', hsub12⟩ := proper_module_subset_part_of_prime hP₂ hH₂ (by omega)
      (hP₁.isModule i₁) (hne_univ₁ i₁)
    obtain ⟨v, hv⟩ := hP₂.nonempty i₂
    have hi2eq : i₂' = i₂ := hP₂.eq_of_mem (hsub12 (hsub21 hv)) hv
    exact ⟨i₁, subset_antisymm hsub21 (hi2eq ▸ hsub12)⟩
  let toF : I₁ → I₂ := fun i₁ ↦ (h12 i₁).choose
  let invF : I₂ → I₁ := fun i₂ ↦ (h21 i₂).choose
  have htoF : ∀ i₁, P₂ (toF i₁) = P₁ i₁ := fun i₁ ↦ (h12 i₁).choose_spec.symm
  have hinvF : ∀ i₂, P₁ (invF i₂) = P₂ i₂ := fun i₂ ↦ (h21 i₂).choose_spec.symm
  let e : I₁ ≃ I₂ :=
    { toFun := toF
      invFun := invF
      left_inv := fun i₁ ↦ by
        obtain ⟨v, hv⟩ := hP₁.nonempty i₁
        exact hP₁.eq_of_mem (by rw [hinvF, htoF]; exact hv) hv
      right_inv := fun i₂ ↦ by
        obtain ⟨v, hv⟩ := hP₂.nonempty i₂
        exact hP₂.eq_of_mem (by rw [htoF, hinvF]; exact hv) hv }
  have he : ∀ i : I₁, P₂ (e i) = P₁ i := htoF
  let q : G.modularQuotient P₁ ≃g G.modularQuotient P₂ :=
    ⟨e, fun {a b} ↦ by simp only [modularQuotient_adj, e.injective.ne_iff, he a, he b]⟩
  exact ⟨q, he⟩

private lemma two_vertex_prime_iso {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    {H₁ : SimpleGraph I₁} {H₂ : SimpleGraph I₂}
    (hc₁ : Fintype.card I₁ = 2) (hc₂ : Fintype.card I₂ = 2)
    (hconn : H₁.Connected ↔ H₂.Connected) :
    Nonempty (H₁ ≃g H₂) := by
  classical
  obtain ⟨a₁, b₁, hab₁, huniv₁⟩ := fintype_card_eq_two hc₁
  obtain ⟨a₂, b₂, hab₂, huniv₂⟩ := fintype_card_eq_two hc₂
  let f : I₁ ≃ I₂ :=
    { toFun := fun x ↦ if x = a₁ then a₂ else b₂
      invFun := fun y ↦ if y = a₂ then a₁ else b₁
      left_inv := fun x ↦ by
        rcases huniv₁ x with rfl | rfl
        · simp
        · simp [hab₁.symm, hab₂.symm]
      right_inv := fun y ↦ by
        rcases huniv₂ y with rfl | rfl
        · simp
        · simp [hab₁.symm, hab₂.symm] }
  have hadj_iff : H₁.Adj a₁ b₁ ↔ H₂.Adj a₂ b₂ := by
    constructor
    · intro h1
      have hc1 : H₁.Connected :=
        { nonempty := ⟨a₁⟩
          preconnected := fun x y ↦ by
            rcases huniv₁ x with rfl | rfl <;> rcases huniv₁ y with rfl | rfl
            · exact Reachable.rfl
            · exact h1.reachable
            · exact h1.symm.reachable
            · exact Reachable.rfl }
      obtain ⟨p⟩ := (hconn.mp hc1) a₂ b₂
      obtain ⟨d, _, hdfst, hdsnd⟩ :=
        p.exists_boundary_dart ({a₂} : Set I₂) rfl (fun h ↦ hab₂ h.symm)
      have ha : d.fst = a₂ := hdfst
      have hb : d.snd = b₂ := (huniv₂ d.snd).resolve_left hdsnd
      exact ha ▸ hb ▸ d.adj
    · intro h2
      have hc2 : H₂.Connected :=
        { nonempty := ⟨a₂⟩
          preconnected := fun x y ↦ by
            rcases huniv₂ x with rfl | rfl <;> rcases huniv₂ y with rfl | rfl
            · exact Reachable.rfl
            · exact h2.reachable
            · exact h2.symm.reachable
            · exact Reachable.rfl }
      obtain ⟨p⟩ := (hconn.mpr hc2) a₁ b₁
      obtain ⟨d, _, hdfst, hdsnd⟩ :=
        p.exists_boundary_dart ({a₁} : Set I₁) rfl (fun h ↦ hab₁ h.symm)
      have ha : d.fst = a₁ := hdfst
      have hb : d.snd = b₁ := (huniv₁ d.snd).resolve_left hdsnd
      exact ha ▸ hb ▸ d.adj
  refine ⟨⟨f, fun {x y} ↦ ?_⟩⟩
  rcases huniv₁ x with rfl | rfl <;> rcases huniv₁ y with rfl | rfl
  · simp [f]
  · simp [f, hab₁.symm, hadj_iff]
  · rw [H₂.adj_comm, H₁.adj_comm]
    simp [f, hab₁.symm, hadj_iff]
  · simp [f, hab₁.symm]

private noncomputable def modularPartitionOfSubstIso {I V : Type*} {W : I → Type*}
    {G : SimpleGraph V} {H : SimpleGraph I} {Gs : ∀ i, SimpleGraph (W i)}
    (hW : ∀ i, Nonempty (W i)) (iso : H.subst Gs ≃g G) :
    { P : I → Set V // G.IsModularPartition P ∧
      (∀ i j : I, H.Adj i j ↔ (G.modularQuotient P).Adj i j) ∧
      ∀ i : I, Nonempty (G.induce (P i) ≃g Gs i) } := by
  let P : I → Set V := fun i ↦ iso '' Set.range (Sigma.mk i)
  have hP : G.IsModularPartition P := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
    · obtain ⟨w⟩ := hW i
      exact ⟨iso ⟨i, w⟩, ⟨⟨i, w⟩, ⟨w, rfl⟩, rfl⟩⟩
    · dsimp
      rw [Set.disjoint_left]
      rintro v ⟨_, ⟨w₁, rfl⟩, rfl⟩ ⟨_, ⟨w₂, rfl⟩, heq⟩
      exact hij (Sigma.mk.inj_iff.mp (iso.injective heq)).1.symm
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P]
      obtain ⟨⟨i, w⟩, rfl⟩ := iso.surjective v
      exact ⟨i, ⟨i, w⟩, ⟨w, rfl⟩, rfl⟩
    · exact iso.isModule_image_iff.mpr (isModule_subst_fiber H Gs i)
  have hQ : ∀ i j : I, H.Adj i j ↔ (G.modularQuotient P).Adj i j := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [hP.modularQuotient_adj_iff_forall hij]
      constructor
      · rintro hijH _ ⟨_, ⟨wi, rfl⟩, rfl⟩ _ ⟨_, ⟨wj, rfl⟩, rfl⟩
        rw [iso.map_adj_iff, subst_adj_mk_of_ne hij]
        exact hijH
      · intro hall
        obtain ⟨wi⟩ := hW i
        obtain ⟨wj⟩ := hW j
        have hadj := hall (iso ⟨i, wi⟩) ⟨⟨i, wi⟩, ⟨wi, rfl⟩, rfl⟩
          (iso ⟨j, wj⟩) ⟨⟨j, wj⟩, ⟨wj, rfl⟩, rfl⟩
        rw [iso.map_adj_iff, subst_adj_mk_of_ne hij] at hadj
        exact hadj
  have hfib : ∀ i : I, Nonempty (G.induce (P i) ≃g Gs i) := by
    intro i
    have hfst : ∀ v : P i, (iso.symm v.val).1 = i := by
      rintro ⟨v, _, ⟨w, rfl⟩, rfl⟩
      rw [iso.symm_apply_apply]
    let toF : P i → W i := fun v ↦ (hfst v) ▸ (iso.symm v.val).2
    have hspec : ∀ v : P i, iso ⟨i, toF v⟩ = v.val := by
      rintro ⟨v, hmem⟩
      have hfst' : (iso.symm v).1 = i := hfst ⟨v, hmem⟩
      change iso ⟨i, hfst' ▸ (iso.symm v).2⟩ = v
      have hmk : (⟨i, hfst' ▸ (iso.symm v).2⟩ : Σ j : I, W j) = iso.symm v := by
        cases hfst'
        rfl
      rw [hmk, iso.apply_symm_apply]
    refine ⟨⟨⟨toF, fun w ↦ ⟨iso ⟨i, w⟩, ⟨⟨i, w⟩, ⟨w, rfl⟩, rfl⟩⟩, fun v ↦ ?_, fun w ↦ ?_⟩,
      fun {u v} ↦ ?_⟩⟩
    · exact Subtype.ext (hspec v)
    · have h1 := hspec ⟨iso ⟨i, w⟩, ⟨⟨i, w⟩, ⟨w, rfl⟩, rfl⟩⟩
      exact eq_of_heq (Sigma.mk.inj_iff.mp (iso.injective h1)).2
    · change (Gs i).Adj (toF u) (toF v) ↔ G.Adj u.val v.val
      rw [← hspec u, ← hspec v, iso.map_adj_iff, subst_adj_mk_same]
  exact ⟨P, hP, hQ, hfib⟩

private noncomputable def walkSubstProj {I : Type*} {W : I → Type*} {H : SimpleGraph I}
    {Fs : ∀ i : I, SimpleGraph (W i)} :
    ∀ {x y : Σ i : I, W i}, (H.subst Fs).Walk x y → H.Walk x.1 y.1
  | _, _, .nil => .nil
  | x, _, @Walk.cons _ _ _ v _ hadj q => by
      classical
      by_cases hik : x.1 = v.1
      · exact hik ▸ walkSubstProj q
      · exact .cons ((subst_adj_mk_of_ne hik).mp hadj) (walkSubstProj q)

private lemma subst_connected_iff {I : Type*} [Fintype I] {W : I → Type*}
    {H : SimpleGraph I} {Fs : ∀ i : I, SimpleGraph (W i)}
    (hcard : 2 ≤ Fintype.card I) (hW : ∀ i, Nonempty (W i)) :
    (H.subst Fs).Connected ↔ H.Connected := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ connected_subst_of_connected hc hW fun i ↦ ?_⟩
  · have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i₀⟩ := hnt.to_nonempty
    refine { nonempty := ⟨i₀⟩, preconnected := fun i j ↦ ?_ }
    obtain ⟨p⟩ := hc ⟨i, (hW i).some⟩ ⟨j, (hW j).some⟩
    exact ⟨walkSubstProj p⟩
  · have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j, hj⟩ := @exists_ne _ hnt i
    obtain ⟨p⟩ := hc i j
    cases p with
    | nil => exact (hj rfl).elim
    | @cons _ k _ hik _ => exact ⟨k, hik⟩

/-- Uniqueness part of Gallai's modular decomposition theorem: if a finite simple graph `G`
decomposes as both `H₁.subst Gs₁` and `H₂.subst Gs₂` over prime graphs `H₁, H₂` on at least `2`
vertices with nonempty fiber graphs, then `H₁ ≃g H₂`, and if `4 ≤ Fintype.card I₁`, then there is
a skeleton graph isomorphism `e : H₁ ≃g H₂` with fiber isomorphisms `Gs₁ i ≃g Gs₂ (e i)`. -/
theorem unique_prime_subst_iso {I₁ I₂ V : Type*} [Fintype I₁] [Fintype I₂]
    {G : SimpleGraph V} {H₁ : SimpleGraph I₁} {H₂ : SimpleGraph I₂}
    {W₁ : I₁ → Type*} {W₂ : I₂ → Type*}
    {Gs₁ : ∀ i, SimpleGraph (W₁ i)} {Gs₂ : ∀ j, SimpleGraph (W₂ j)}
    (hcard₁ : 2 ≤ Fintype.card I₁) (hH₁ : H₁.IsPrimeGraph) (hW₁ : ∀ i, Nonempty (W₁ i))
    (iso₁ : H₁.subst Gs₁ ≃g G)
    (hcard₂ : 2 ≤ Fintype.card I₂) (hH₂ : H₂.IsPrimeGraph) (hW₂ : ∀ j, Nonempty (W₂ j))
    (iso₂ : H₂.subst Gs₂ ≃g G) :
    Nonempty (H₁ ≃g H₂) ∧
      (4 ≤ Fintype.card I₁ →
        ∃ e : H₁ ≃g H₂, ∀ i : I₁, Nonempty (Gs₁ i ≃g Gs₂ (e i))) := by
  classical
  obtain ⟨P₁, hP₁, hQ₁, hfib₁⟩ := modularPartitionOfSubstIso hW₁ iso₁
  obtain ⟨P₂, hP₂, hQ₂, hfib₂⟩ := modularPartitionOfSubstIso hW₂ iso₂
  let q₁ : G.modularQuotient P₁ ≃g H₁ := ⟨Equiv.refl I₁, fun {i j} ↦ hQ₁ i j⟩
  let q₂ : G.modularQuotient P₂ ≃g H₂ := ⟨Equiv.refl I₂, fun {i j} ↦ hQ₂ i j⟩
  have hQp₁ : (G.modularQuotient P₁).IsPrimeGraph := q₁.symm.isPrimeGraph_iff.mp hH₁
  have hQp₂ : (G.modularQuotient P₂).IsPrimeGraph := q₂.symm.isPrimeGraph_iff.mp hH₂
  by_cases h4₁ : 4 ≤ Fintype.card I₁
  · obtain ⟨q12, he⟩ := @unique_prime_isModularPartition_of_four_le I₁ I₂ V
      inferInstance inferInstance G P₁ hP₁ hQp₁
      ((Nat.card_eq_fintype_card (α := I₁)).symm ▸ h4₁)
      P₂ hP₂ hQp₂ ((Nat.card_eq_fintype_card (α := I₂)).symm ▸ hcard₂)
    let e : H₁ ≃g H₂ := (q₁.symm.trans q12).trans q₂
    have he' : ∀ i : I₁, P₂ (e i) = P₁ i := he
    refine ⟨⟨e⟩, fun _ ↦ ⟨e, fun i ↦ ?_⟩⟩
    obtain ⟨f₁⟩ := hfib₁ i
    obtain ⟨f₂⟩ := hfib₂ (e i)
    have hid : G.induce (P₁ i) ≃g G.induce (P₂ (e i)) :=
      { toFun := fun x ↦ ⟨x.val, (he' i).symm ▸ x.property⟩
        invFun := fun x ↦ ⟨x.val, (he' i) ▸ x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact ⟨(f₁.symm.trans hid).trans f₂⟩
  · have hne3₁ : Fintype.card I₁ ≠ 3 := fun h3 ↦
      not_isPrimeGraph_of_card_eq_three (Nat.card_eq_fintype_card.trans h3) hH₁
    have hc2₁ : Fintype.card I₁ = 2 := by omega
    have hlt4₂ : ¬ 4 ≤ Fintype.card I₂ := fun h4₂ ↦ by
      have h4₁' := @four_le_of_four_le_prime I₂ I₁ V inferInstance inferInstance G
        P₂ hP₂ hQp₂ ((Nat.card_eq_fintype_card (α := I₂)).symm ▸ h4₂)
        P₁ hP₁ hQp₁ ((Nat.card_eq_fintype_card (α := I₁)).symm ▸ hcard₁)
      rw [Nat.card_eq_fintype_card] at h4₁'
      omega
    have hne3₂ : Fintype.card I₂ ≠ 3 := fun h3 ↦
      not_isPrimeGraph_of_card_eq_three (Nat.card_eq_fintype_card.trans h3) hH₂
    have hc2₂ : Fintype.card I₂ = 2 := by omega
    have hcG₁ : (H₁.subst Gs₁).Connected ↔ H₁.Connected := subst_connected_iff hcard₁ hW₁
    have hcG₂ : (H₂.subst Gs₂).Connected ↔ H₂.Connected := subst_connected_iff hcard₂ hW₂
    have hconn12 : H₁.Connected ↔ H₂.Connected :=
      hcG₁.symm.trans ((iso₁.connected_iff.trans iso₂.connected_iff.symm).trans hcG₂)
    exact ⟨two_vertex_prime_iso hc2₁ hc2₂ hconn12, fun h ↦ (h4₁ h).elim⟩

private lemma card_part_lt_of_two_le {I V : Type*} [Fintype I] [Finite V]
    {G : SimpleGraph V} {P : I → Set V} (hP : G.IsModularPartition P)
    (hcard : 2 ≤ Fintype.card I) (i : I) :
    Nat.card ↥(P i) < Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ↥(P i) := Fintype.ofFinite ↥(P i)
  have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hj⟩ := @exists_ne _ hnt i
  obtain ⟨w, hw⟩ := hP.nonempty j
  have hnot : w ∉ P i := Set.disjoint_right.mp (hP.disjoint hj.symm) hw
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : P i → V)
    Subtype.coe_injective (b := w) fun ⟨⟨_, hx⟩, rfl⟩ ↦ hnot hx

private lemma reindex_isModularPartition {I I' V : Type*} {G : SimpleGraph V} {P : I → Set V}
    (e : I' ≃ I) (hP : G.IsModularPartition P) :
    G.IsModularPartition (P ∘ e) ∧
      Nonempty (G.modularQuotient (P ∘ e) ≃g G.modularQuotient P) := by
  refine ⟨⟨fun i' ↦ hP.nonempty (e i'), fun i' j' hij ↦ hP.disjoint (e.injective.ne hij),
    ?_, fun i' ↦ hP.isModule (e i')⟩, ⟨⟨e, fun {a b} ↦ ?_⟩⟩⟩
  · ext v
    simp only [Set.mem_iUnion, Function.comp_apply, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ v)
    exact ⟨e.symm i, by simpa using hi⟩
  · simp [modularQuotient_adj, e.injective.ne_iff]

/-- First-stage modular decomposition of a finite simple graph `G` on at least `2` vertices:
produces a finite index type `I` (`2 ≤ Fintype.card I`) and a modular partition `P : I → Set V`
whose parts have strictly smaller cardinality than `V`, such that either:
1. `G.modularQuotient P = ⊥` and every fiber `G.induce (P i)` is connected (disjoint union of
   connected components),
2. `G.modularQuotient P = ⊤` and every complement fiber `(G.induce (P i))ᶜ` is connected
   (complete join of co-components), or
3. `G.modularQuotient P` is prime and `4 ≤ Fintype.card I`. -/
theorem exists_firstStage_modularDecomp {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 2 ≤ Nat.card V) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Set V),
      2 ≤ Fintype.card I ∧ G.IsModularPartition P ∧
      ((G.modularQuotient P = ⊥ ∧ ∀ i : I, (G.induce (P i)).Connected) ∨
       (G.modularQuotient P = ⊤ ∧ ∀ i : I, (G.induce (P i))ᶜ.Connected) ∨
       ((G.modularQuotient P).IsPrimeGraph ∧ 4 ≤ Fintype.card I)) ∧
      ∀ i : I, Nat.card ↥(P i) < Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hne : Nonempty V :=
    Fintype.card_pos_iff.mp (by rw [Nat.card_eq_fintype_card] at hcard; omega)
  by_cases hc : G.Connected
  · by_cases hcC : Gᶜ.Connected
    · obtain ⟨I, instI, P, h4, hP, hprime, _⟩ :=
        exists_prime_isModularPartition_of_connected hcard hc hcC
      have h2 : 2 ≤ Fintype.card I := by omega
      exact ⟨I, instI, P, h2, hP, Or.inr (Or.inr ⟨hprime, h4⟩),
        card_part_lt_of_two_le hP h2⟩
    · let C := Gᶜ.ConnectedComponent
      let _ : Fintype C := Fintype.ofFinite C
      let I : Type := Fin (Fintype.card C)
      let eI : I ≃ C := (Fintype.equivFin C).symm
      let P₀ : C → Set V := fun c ↦ c.supp
      have hP₀ : G.IsModularPartition P₀ := isModularPartition_compl_connectedComponent G
      have hQ₀ : G.modularQuotient P₀ = ⊤ := modularQuotient_compl_connectedComponent_eq_top G
      obtain ⟨hP, ⟨hqiso⟩⟩ := reindex_isModularPartition eI hP₀
      have hQadj : ∀ a b : C, (G.modularQuotient P₀).Adj a b ↔ a ≠ b := fun a b ↦ by
        simp [hQ₀]
      have hQ : G.modularQuotient (P₀ ∘ eI) = ⊤ := by
        ext i j
        rw [← hqiso.map_adj_iff, hQadj, hqiso.injective.ne_iff, top_adj]
      have h2 : 2 ≤ Fintype.card I := by
        obtain ⟨u, v, hnr⟩ : ∃ u v : V, ¬ Gᶜ.Reachable u v := by
          by_contra! hall; exact hcC ⟨hall⟩
        have hne_c : Gᶜ.connectedComponentMk u ≠ Gᶜ.connectedComponentMk v :=
          fun heq ↦ hnr (ConnectedComponent.exact heq)
        have h2C : 2 ≤ Fintype.card C := Fintype.one_lt_card_iff.mpr
          ⟨Gᶜ.connectedComponentMk u, Gᶜ.connectedComponentMk v, hne_c⟩
        simpa [I] using h2C
      have hfibC : ∀ i : I, (G.induce ((P₀ ∘ eI) i))ᶜ.Connected := by
        intro i
        have hc_comp : (Gᶜ.induce (eI i).supp).Connected :=
          connected_induce_connectedComponent Gᶜ (eI i)
        have hiso : Gᶜ.induce (eI i).supp ≃g (G.induce ((P₀ ∘ eI) i))ᶜ :=
          { toEquiv := Equiv.refl _
            map_rel_iff' := fun {a b} ↦ by
              simp [P₀, compl_adj, Subtype.ext_iff] }
        exact hiso.connected_iff.mp hc_comp
      exact ⟨I, inferInstance, P₀ ∘ eI, h2, hP, Or.inr (Or.inl ⟨hQ, hfibC⟩),
        card_part_lt_of_two_le hP h2⟩
  · let C := G.ConnectedComponent
    let _ : Fintype C := Fintype.ofFinite C
    let I : Type := Fin (Fintype.card C)
    let eI : I ≃ C := (Fintype.equivFin C).symm
    let P₀ : C → Set V := fun c ↦ c.supp
    have hP₀ : G.IsModularPartition P₀ := isModularPartition_connectedComponent G
    have hQ₀ : G.modularQuotient P₀ = ⊥ := modularQuotient_connectedComponent_eq_bot G
    obtain ⟨hP, ⟨hqiso⟩⟩ := reindex_isModularPartition eI hP₀
    have hQadj : ∀ a b : C, ¬ (G.modularQuotient P₀).Adj a b := fun a b ↦ by
      simp [hQ₀]
    have hQ : G.modularQuotient (P₀ ∘ eI) = ⊥ := by
      ext i j
      rw [← hqiso.map_adj_iff]
      simpa using hQadj (hqiso i) (hqiso j)
    have h2 : 2 ≤ Fintype.card I := by
      obtain ⟨u, v, hnr⟩ : ∃ u v : V, ¬ G.Reachable u v := by
        by_contra! hall; exact hc ⟨hall⟩
      have hne_c : G.connectedComponentMk u ≠ G.connectedComponentMk v :=
        fun heq ↦ hnr (ConnectedComponent.exact heq)
      have h2C : 2 ≤ Fintype.card C := Fintype.one_lt_card_iff.mpr
        ⟨G.connectedComponentMk u, G.connectedComponentMk v, hne_c⟩
      simpa [I] using h2C
    have hfib : ∀ i : I, (G.induce ((P₀ ∘ eI) i)).Connected :=
      fun i ↦ connected_induce_connectedComponent G (eI i)
    exact ⟨I, inferInstance, P₀ ∘ eI, h2, hP, Or.inl ⟨hQ, hfib⟩,
      card_part_lt_of_two_le hP h2⟩

end ModularDecompositionTheorem

end SimpleGraph
