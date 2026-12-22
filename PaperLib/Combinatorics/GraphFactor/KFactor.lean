/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphFactor.ParityFactor
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Tactic.FinCases

/-!
# $k$-Factors and Tutte's $k$-Factor Criterion

This module develops $k$-factor existence (`SimpleGraph.HasKFactor`) on simple graphs and proves
Tutte's $k$-factor criterion via the Tutte dart blow-up graph.

## Main declarations

- `SimpleGraph.HasKFactor`, `SimpleGraph.hasKFactor_def`, `SimpleGraph.hasKFactor_iff`,
  `SimpleGraph.HasKFactor.mono`, `SimpleGraph.Iso.hasKFactor_iff`,
  `SimpleGraph.even_card_mul_of_hasKFactor`: existence of $k$-factors, ambient-graph monotonicity,
  isomorphism invariance, and the parity constraint on $k|V|$.
- `SimpleGraph.oddKTutteCount`, `SimpleGraph.oddKTutteCount_def`,
  `SimpleGraph.exists_disjoint_finset_of_not_hasKFactor`: Tutte's $k$-factor criterion for
  $k \ge 1$ on finite graphs.
- Concrete positive and negative witnesses on `Fin 3` and `Fin 4`:
  `SimpleGraph.hasKFactor_one_top_fin_four`, `SimpleGraph.not_hasKFactor_one_top_fin_three`,
  `SimpleGraph.not_hasKFactor_one_star_fin_four`.

## References

* Tingyan Ma, Ligong Wang, *Distance spectral conditions for $ID$-factor-critical and fractional
  $[a, b]$-factor of graphs*, arXiv:2310.19259 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section KFactor

variable {V W : Type*}

/-- A graph `G` **has a `k`-factor** if there exists a spanning subgraph `H` satisfying
`G.IsKFactor H k`. -/
def HasKFactor (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : SimpleGraph V, G.IsKFactor H k

/-- Definitional equality for `SimpleGraph.HasKFactor`. -/
theorem hasKFactor_def (G : SimpleGraph V) (k : ℕ) :
    G.HasKFactor k = ∃ H : SimpleGraph V, G.IsKFactor H k := by
  rfl

@[simp, grind =]
theorem hasKFactor_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasKFactor k ↔ ∃ H : SimpleGraph V, G.IsKFactor H k := Iff.rfl

/-- Monotonicity of `SimpleGraph.HasKFactor` in the ambient graph. -/
theorem HasKFactor.mono {G G' : SimpleGraph V} {k : ℕ}
    (h : G.HasKFactor k) (hGG' : G ≤ G') : G'.HasKFactor k :=
  let ⟨H, hH⟩ := h; ⟨H, hH.mono_graph hGG'⟩

/-- Graph isomorphisms preserve and reflect the existence of a `k`-factor. -/
theorem Iso.hasKFactor_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {k : ℕ} :
    G.HasKFactor k ↔ G'.HasKFactor k := by
  constructor
  · rintro ⟨H, hH⟩; exact ⟨_, hH.congr e⟩
  · rintro ⟨H', hH'⟩; exact ⟨_, hH'.congr e.symm⟩

/-- On a finite vertex type, the existence of a `k`-factor forces `k * Fintype.card V` to be even.
-/
theorem even_card_mul_of_hasKFactor [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasKFactor k) : Even (k * Fintype.card V) := by
  classical
  obtain ⟨H, hH⟩ := h
  have hdeg : ∀ v : V, H.degree v = k := fun v ↦ hH.degree_eq v
  have hsum := H.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card V) k]
    at hsum
  rw [hsum]
  exact even_two_mul H.edgeFinset.card

end KFactor

section TutteKFactor

variable {V : Type*}

private theorem supp_connectedComponentEquiv {α β : Type*}
    {H₁ : SimpleGraph α} {H₂ : SimpleGraph β} (e : H₁ ≃g H₂) (C : H₁.ConnectedComponent) :
    (e.connectedComponentEquiv C).supp = e '' C.supp := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [ConnectedComponent.mem_supp_iff, Set.mem_image, e.apply_eq_iff_eq]
  have hmk : H₂.connectedComponentMk (e x) =
      e.connectedComponentEquiv (H₁.connectedComponentMk x) := rfl
  rw [hmk, e.connectedComponentEquiv.apply_eq_iff_eq]
  exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨_, hz, hzx⟩ ↦ hzx ▸ hz⟩

private theorem ncard_oddComponents_eq_of_iso {α β : Type*}
    {H₁ : SimpleGraph α} {H₂ : SimpleGraph β} (e : H₁ ≃g H₂) :
    H₁.oddComponents.ncard = H₂.oddComponents.ncard := by
  have hmem : ∀ C : H₁.ConnectedComponent,
      e.connectedComponentEquiv C ∈ H₂.oddComponents ↔ C ∈ H₁.oddComponents := fun C ↦ by
    change Odd (e.connectedComponentEquiv C).supp.ncard ↔ Odd C.supp.ncard
    rw [supp_connectedComponentEquiv e C, Set.ncard_image_of_injective _ e.injective]
  have himg : e.connectedComponentEquiv '' H₁.oddComponents = H₂.oddComponents := by
    ext C₂
    obtain ⟨C₁, rfl⟩ := e.connectedComponentEquiv.surjective C₂
    rw [e.connectedComponentEquiv.injective.mem_set_image]
    exact (hmem C₁).symm
  rw [← himg, Set.ncard_image_of_injective _ e.connectedComponentEquiv.injective]

/-- Number of connected components `C` of `((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).coe`
for which `k * C.supp.ncard + ∑ v ∈ C.supp.toFinset, (G.neighborFinset v.1 ∩ T).card` is odd. -/
noncomputable def oddKTutteCount [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (S T : Finset V) : ℕ := by
  classical
  exact {C : ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).coe.ConnectedComponent |
    Odd (k * C.supp.ncard + ∑ v ∈ C.supp.toFinset, (G.neighborFinset v.val ∩ T).card)}.ncard

/-- Definitional equality for `SimpleGraph.oddKTutteCount`. -/
theorem oddKTutteCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (S T : Finset V) :
    G.oddKTutteCount k S T = by
      classical
      exact {C : ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).coe.ConnectedComponent |
        Odd (k * C.supp.ncard +
          ∑ v ∈ C.supp.toFinset, (G.neighborFinset v.val ∩ T).card)}.ncard := by
  rfl

private theorem oddKTutteCount_eq_induce [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (S T : Finset V) :
    G.oddKTutteCount k S T = by
      classical
      exact {C : (G.induce (S ∪ T : Set V)ᶜ).ConnectedComponent |
        Odd (k * C.supp.ncard +
          ∑ v ∈ C.supp.toFinset, (G.neighborFinset v.val ∩ T).card)}.ncard := by
  classical
  let e := G.induceComplIsoDeleteVertsTop (S ∪ T : Set V)
  have hmem : ∀ C : (G.induce (S ∪ T : Set V)ᶜ).ConnectedComponent,
      Odd (k * (e.connectedComponentEquiv C).supp.ncard +
        ∑ v ∈ (e.connectedComponentEquiv C).supp.toFinset, (G.neighborFinset v.val ∩ T).card) ↔
      Odd (k * C.supp.ncard +
        ∑ v ∈ C.supp.toFinset, (G.neighborFinset v.val ∩ T).card) := fun C ↦ by
    have hsupp := supp_connectedComponentEquiv e C
    have hnc : (e.connectedComponentEquiv C).supp.ncard = C.supp.ncard := by
      rw [hsupp, Set.ncard_image_of_injective _ e.injective]
    have hsum : ∑ v ∈ (e.connectedComponentEquiv C).supp.toFinset,
        (G.neighborFinset v.val ∩ T).card =
        ∑ v ∈ C.supp.toFinset, (G.neighborFinset v.val ∩ T).card := by
      refine Finset.sum_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_ ?_
      · intro w hw
        rw [Set.mem_toFinset, hsupp] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        simpa [Set.mem_toFinset] using hu
      · intro w₁ _ w₂ _ h; exact e.symm.injective h
      · intro u hu
        rw [Set.mem_toFinset] at hu
        refine ⟨e u, ?_, e.symm_apply_apply u⟩
        rw [Set.mem_toFinset, hsupp]
        exact ⟨u, hu, rfl⟩
      · intro w _; rfl
    rw [hnc, hsum]
  have himg : e.connectedComponentEquiv ''
      {C : (G.induce (S ∪ T : Set V)ᶜ).ConnectedComponent |
        Odd (k * C.supp.ncard + ∑ v ∈ C.supp.toFinset, (G.neighborFinset v.val ∩ T).card)} =
      {C : ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).coe.ConnectedComponent |
        Odd (k * C.supp.ncard + ∑ v ∈ C.supp.toFinset, (G.neighborFinset v.val ∩ T).card)} := by
    ext C'
    obtain ⟨C, rfl⟩ := e.connectedComponentEquiv.surjective C'
    rw [e.connectedComponentEquiv.injective.mem_set_image]
    exact (hmem C).symm
  rw [oddKTutteCount, ← himg, Set.ncard_image_of_injective _ e.connectedComponentEquiv.injective]

private abbrev TutteVert [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :=
  (Σ v : V, Fin (G.degree v - k)) ⊕ G.Dart

private def tutteBlowup [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    SimpleGraph (TutteVert G k) where
  Adj x y := match x, y with
    | .inl ⟨u, _⟩, .inr d => d.fst = u
    | .inr d, .inl ⟨u, _⟩ => d.fst = u
    | .inr d₁, .inr d₂ => d₂ = d₁.symm
    | .inl _, .inl _ => False
  symm := ⟨by
    rintro (⟨u, _⟩ | d₁) (⟨v, _⟩ | d₂) h
    · exact h
    · exact h
    · exact h
    · subst h; exact (Dart.symm_symm d₁).symm⟩
  loopless := ⟨by
    rintro (⟨u, _⟩ | d) h
    · exact h
    · exact d.symm_ne h.symm⟩

private theorem even_card_tutteVert [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v, k ≤ G.degree v)
    (heven : Even (k * Fintype.card V)) : Even (Nat.card (TutteVert G k)) := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card (TutteVert G k) + k * Fintype.card V = 2 * ∑ v : V, G.degree v := by
    simp only [TutteVert, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
      G.dart_card_eq_sum_degrees]
    have hk : k * Fintype.card V = ∑ _ : V, k := by
      simp [Finset.sum_const, mul_comm]
    rw [hk]
    have hsum : (∑ v : V, (G.degree v - k)) + ∑ _ : V, k = ∑ v : V, G.degree v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hdeg v)
    omega
  have htot : Even (Fintype.card (TutteVert G k) + k * Fintype.card V) := by
    rw [hcard]; exact even_two_mul _
  exact (Nat.even_add.mp htot).mpr heven

private theorem hasKFactor_of_isPerfectMatching_tutteBlowup [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v, k ≤ G.degree v)
    {M : (tutteBlowup G k).Subgraph} (hM : M.IsPerfectMatching) : G.HasKFactor k := by
  classical
  have huniq : ∀ x : TutteVert G k, ∃! y, M.Adj x y := fun x ↦ hM.1 (hM.2 x)
  let mate : TutteVert G k → TutteVert G k := fun x ↦ (huniq x).exists.choose
  have hmate_adj : ∀ x, M.Adj x (mate x) := fun x ↦ (huniq x).exists.choose_spec
  have hmate_eq : ∀ {x y}, M.Adj x y → y = mate x :=
    fun hxy ↦ (huniq _).unique hxy (hmate_adj _)
  have hmate_invol : ∀ x, mate (mate x) = x := fun x ↦ (hmate_eq (hmate_adj x).symm).symm
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ d : G.Dart, d.fst = u ∧ d.snd = v ∧ M.Adj (.inr d) (.inr d.symm)
      symm := ⟨fun _ _ ⟨d, h1, h2, hm⟩ ↦ ⟨d.symm, h2, h1, hm.symm⟩⟩
      loopless := ⟨fun _ ⟨d, h1, h2, _⟩ ↦ d.fst_ne_snd (h1.trans h2.symm)⟩ }
  have hHG : H ≤ G := fun _ _ ⟨d, h1, h2, _⟩ ↦ h1 ▸ h2 ▸ d.adj
  refine ⟨H, (G.isKFactor_iff_isRegularOfDegree).mpr ⟨hHG, fun v ↦ ?_⟩⟩
  let Dv : Finset G.Dart := Finset.univ.filter fun d : G.Dart ↦ d.fst = v
  let DH : Finset G.Dart := Dv.filter fun d ↦ M.Adj (.inr d) (.inr d.symm)
  let DE : Finset G.Dart := Dv.filter fun d ↦ ¬ M.Adj (.inr d) (.inr d.symm)
  have hDv_card : Dv.card = G.degree v := G.dart_fst_fiber_card_eq_degree v
  have hsplit : DH.card + DE.card = G.degree v := by
    rw [Finset.card_filter_add_card_filter_not, hDv_card]
  have hDH : DH.card = H.degree v := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun d _ ↦ d.snd) ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdv, hmadj⟩ := Finset.mem_filter.mp hd
      exact (H.mem_neighborFinset v d.snd).mpr ⟨d, (Finset.mem_filter.mp hdv).2, rfl, hmadj⟩
    · intro d₁ hd₁ d₂ hd₂ hsnd
      have h1 : d₁.fst = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2
      have h2 : d₂.fst = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).2
      exact Dart.ext _ _ (Prod.ext (h1.trans h2.symm) hsnd)
    · intro w hw
      obtain ⟨d, h1, h2, hmadj⟩ := (H.mem_neighborFinset v w).mp hw
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, hmadj⟩, h2⟩
  have hDE : DE.card = G.degree v - k := by
    have hmap : ∀ j : Fin (G.degree v - k),
        ∃ d : G.Dart, mate (.inl ⟨v, j⟩) = .inr d ∧ d ∈ DE := fun j ↦ by
      have hadj : (tutteBlowup G k).Adj (.inl ⟨v, j⟩) (mate (.inl ⟨v, j⟩)) :=
        M.adj_sub (hmate_adj (.inl ⟨v, j⟩))
      cases hmx : mate (.inl ⟨v, j⟩) with
      | inl _ => simp [tutteBlowup, hmx] at hadj
      | inr d =>
        have hfst : d.fst = v := by simpa [tutteBlowup, hmx] using hadj
        have hno : ¬ M.Adj (.inr d) (.inr d.symm) := fun hbad ↦ by
          have heq := hmate_eq hbad
          rw [← hmx, hmate_invol] at heq
          cases heq
        exact ⟨d, rfl, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst⟩, hno⟩⟩
    symm
    rw [← Fintype.card_fin (G.degree v - k), ← Finset.card_univ]
    refine Finset.card_bij (fun j _ ↦ (hmap j).choose) (fun j _ ↦ (hmap j).choose_spec.2) ?_ ?_
    · intro j₁ _ j₂ _ heq
      have h1 := (hmap j₁).choose_spec.1
      have h2 := (hmap j₂).choose_spec.1
      have hmate_eqv : mate (.inl ⟨v, j₁⟩) = mate (.inl ⟨v, j₂⟩) := by rw [h1, h2, heq]
      have hinj := congrArg mate hmate_eqv
      rw [hmate_invol, hmate_invol] at hinj
      exact eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj hinj)).2
    · intro d hd
      obtain ⟨hdv, hno⟩ := Finset.mem_filter.mp hd
      have hfst : d.fst = v := (Finset.mem_filter.mp hdv).2
      have hadj : (tutteBlowup G k).Adj (.inr d) (mate (.inr d)) := M.adj_sub (hmate_adj (.inr d))
      cases hmx : mate (.inr d) with
      | inr d' =>
        have hd' : d' = d.symm := by simpa [tutteBlowup, hmx] using hadj
        exfalso; apply hno; rw [← hd', ← hmx]; exact hmate_adj (.inr d)
      | inl p =>
        have hpfst : d.fst = p.1 := by simpa [tutteBlowup, hmx] using hadj
        obtain ⟨u, j⟩ := p
        have huv : u = v := hpfst.symm.trans hfst
        subst huv
        refine ⟨j, Finset.mem_univ _, ?_⟩
        have hch := (hmap j).choose_spec.1
        have hback : mate (.inl ⟨u, j⟩) = .inr d := by rw [← hmx, hmate_invol]
        exact Sum.inr.inj (hch.symm.trans hback)
  have hk_le := hdeg v
  omega

private theorem exists_tutte_barrier {α : Type*} [Finite α]
    (K : SimpleGraph α) (hno : ¬ ∃ M : K.Subgraph, M.IsPerfectMatching) :
    ∃ U₀ : Finset α, U₀.card < (K.induce (U₀ : Set α)ᶜ).oddComponents.ncard ∧
      ∀ x ∈ U₀, ∃ N : Set (K.induce (U₀ : Set α)ᶜ).ConnectedComponent,
        N ⊆ (K.induce (U₀ : Set α)ᶜ).oddComponents ∧ 3 ≤ N.ncard ∧
        ∀ C ∈ N, ∃ z ∈ C.supp, K.Adj x z.val := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let oddC : Finset α → ℕ := fun U ↦ (K.induce (U : Set α)ᶜ).oddComponents.ncard
  let defc : Finset α → ℤ := fun U ↦ (oddC U : ℤ) - (U.card : ℤ)
  have hviol : ∃ U : Finset α, 1 ≤ defc U := by
    have hnot : ¬ ∀ u : Set α, ¬ K.IsTutteViolator u := fun h ↦
      hno (SimpleGraph.tutte.mpr fun u hu ↦ h u hu)
    push Not at hnot
    obtain ⟨U, hU⟩ := hnot
    refine ⟨U.toFinset, ?_⟩
    have heq : ((⊤ : K.Subgraph).deleteVerts U).coe.oddComponents.ncard = oddC U.toFinset := by
      dsimp only [oddC]
      rw [Set.coe_toFinset]
      exact (ncard_oddComponents_eq_of_iso (K.induceComplIsoDeleteVertsTop U)).symm
    have hUcard : U.toFinset.card = U.ncard := (Set.ncard_eq_toFinset_card' U).symm
    dsimp only [IsTutteViolator] at hU
    dsimp only [defc]
    omega
  obtain ⟨Umax, _, hUmax⟩ := Finset.univ.exists_max_image defc Finset.univ_nonempty
  let M : Finset (Finset α) := Finset.univ.filter fun U ↦ defc U = defc Umax
  have hMne : M.Nonempty := ⟨Umax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨U₀, hU₀M, hU₀min⟩ := M.exists_min_image Finset.card hMne
  have hU₀max : defc U₀ = defc Umax := (Finset.mem_filter.mp hU₀M).2
  have hdef_pos : 1 ≤ defc U₀ := by
    obtain ⟨U1, hU1⟩ := hviol
    have := hUmax U1 (Finset.mem_univ _)
    omega
  have hlt0 : U₀.card < oddC U₀ := by dsimp only [defc] at hdef_pos; omega
  refine ⟨U₀, hlt0, fun x hxU₀ ↦ ?_⟩
  let U' : Finset α := U₀.erase x
  have hlt_card : U'.card < U₀.card := Finset.card_erase_lt_of_mem hxU₀
  have hnotM : U' ∉ M := fun hU' ↦ absurd (hU₀min U' hU') (not_le_of_gt hlt_card)
  have hdef_lt : defc U' < defc U₀ := by
    have hne : defc U' ≠ defc Umax := fun heq ↦
      hnotM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    have hle := hUmax U' (Finset.mem_univ _)
    omega
  have hx'mem : x ∈ (U' : Set α)ᶜ := by simp [U']
  let x' : ((U' : Set α)ᶜ : Set α) := ⟨x, hx'mem⟩
  let G₁ := K.induce (U' : Set α)ᶜ
  let G₀ : SimpleGraph ((U' : Set α)ᶜ : Set α) :=
    { Adj := fun a b ↦ a ≠ x' ∧ b ≠ x' ∧ G₁.Adj a b
      symm := ⟨fun _ _ ⟨ha, hb, h⟩ ↦ ⟨hb, ha, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ ↦ G₁.ne_of_adj h rfl⟩ }
  have h₀₁ : G₀ ≤ G₁ := fun _ _ h ↦ h.2.2
  let ι : ((U₀ : Set α)ᶜ : Set α) → ((U' : Set α)ᶜ : Set α) :=
    fun a ↦ ⟨a.val, fun h ↦ a.property (Finset.mem_of_mem_erase h)⟩
  have hι_inj : Function.Injective ι := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  have hι_ne : ∀ a : ((U₀ : Set α)ᶜ : Set α), ι a ≠ x' :=
    fun a h ↦ a.property (congrArg Subtype.val h ▸ hxU₀)
  have hι_surj : ∀ y : ((U' : Set α)ᶜ : Set α),
      y ≠ x' → ∃ a : ((U₀ : Set α)ᶜ : Set α), ι a = y := fun ⟨v, hv⟩ hy ↦ by
    have hvU : v ∉ U₀ := fun hvU ↦ by
      have hne : v ≠ x := fun h ↦ hy (Subtype.ext h)
      exact hv (Finset.mem_erase.mpr ⟨hne, hvU⟩)
    exact ⟨⟨v, hvU⟩, rfl⟩
  let hι_hom : (K.induce (U₀ : Set α)ᶜ) →g G₀ := ⟨ι, fun h ↦ ⟨hι_ne _, hι_ne _, h⟩⟩
  let φ := ConnectedComponent.map hι_hom
  have hwalk_pull : ∀ {y₁ y₂ : ((U' : Set α)ᶜ : Set α)}, G₀.Walk y₁ y₂ →
      ∀ {a b : ((U₀ : Set α)ᶜ : Set α)},
        ι a = y₁ → ι b = y₂ → (K.induce (U₀ : Set α)ᶜ).Reachable a b := by
    intro y₁ y₂ p
    induction p with
    | nil =>
      intro a b ha hb
      cases hι_inj (ha.trans hb.symm)
      exact .refl _
    | @cons u v w hadj q ih =>
      intro a b ha hb
      obtain ⟨c, hc⟩ := hι_surj v hadj.2.1
      have hac : (K.induce (U₀ : Set α)ᶜ).Adj a c := by
        have hadj' := hadj.2.2
        rw [← ha, ← hc] at hadj'
        exact hadj'
      exact Reachable.trans (Adj.reachable hac) (ih hc hb)
  have hφ_inj : Function.Injective φ := fun C₁ C₂ hC ↦ by
    obtain ⟨a, rfl⟩ := C₁.exists_rep
    obtain ⟨b, rfl⟩ := C₂.exists_rep
    obtain ⟨p⟩ := ConnectedComponent.exact hC
    exact ConnectedComponent.sound (hwalk_pull p rfl rfl)
  have hwalk_ne_x' : ∀ {y₁ y₂ : ((U' : Set α)ᶜ : Set α)},
      y₁ ≠ x' → G₀.Walk y₁ y₂ → y₂ ≠ x' := by
    intro y₁ y₂ hy₁ p
    induction p with
    | nil => exact hy₁
    | cons hadj _ ih => exact ih hadj.2.1
  have hφ_supp : ∀ C, (φ C).supp = ι '' C.supp := fun C ↦ by
    obtain ⟨a, rfl⟩ := C.exists_rep
    ext y
    constructor
    · intro hy
      obtain ⟨p⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hy).symm
      have hyne : y ≠ x' := hwalk_ne_x' (hι_ne a) p
      obtain ⟨b, hb⟩ := hι_surj y hyne
      exact ⟨b, ConnectedComponent.sound (hwalk_pull p.reverse hb rfl), hb⟩
    · rintro ⟨b, hb, rfl⟩
      exact (ConnectedComponent.mem_supp_iff _ _).mpr (congrArg φ hb)
  let c₀ : G₀.ConnectedComponent := G₀.connectedComponentMk x'
  have hc₀_supp : c₀.supp = {x'} := by
    ext y
    constructor
    · intro hy
      obtain ⟨p⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hy).symm
      cases p with
      | nil => rfl
      | cons hadj _ => exact (hadj.1 rfl).elim
    · rintro rfl; exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have hc₀_odd : c₀ ∈ G₀.oddComponents := by
    change Odd c₀.supp.ncard
    rw [hc₀_supp]
    simp
  have hφ_ne : ∀ C, φ C ≠ c₀ := fun C h ↦ by
    have hx'mem_supp : x' ∈ (φ C).supp := h ▸ (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    rw [hφ_supp] at hx'mem_supp
    obtain ⟨a, _, ha⟩ := hx'mem_supp
    exact hι_ne a ha
  have hG₀_odd : G₀.oddComponents = insert c₀ (φ '' (K.induce (U₀ : Set α)ᶜ).oddComponents) := by
    ext c
    constructor
    · intro hc
      by_cases hcc₀ : c = c₀
      · subst hcc₀; exact Set.mem_insert _ _
      · right
        obtain ⟨y, rfl⟩ := c.exists_rep
        have hyne : y ≠ x' := fun h ↦ hcc₀ (by subst h; rfl)
        obtain ⟨a, ha⟩ := hι_surj y hyne
        refine ⟨(K.induce (U₀ : Set α)ᶜ).connectedComponentMk a, ?_, by rw [← ha]; rfl⟩
        change Odd ((K.induce (U₀ : Set α)ᶜ).connectedComponentMk a).supp.ncard
        have hnc : (φ ((K.induce (U₀ : Set α)ᶜ).connectedComponentMk a)).supp.ncard =
            ((K.induce (U₀ : Set α)ᶜ).connectedComponentMk a).supp.ncard := by
          rw [hφ_supp, Set.ncard_image_of_injective _ hι_inj]
        rw [← hnc]
        change Odd (G₀.connectedComponentMk (ι a)).supp.ncard
        rw [ha]
        exact hc
    · rintro (rfl | ⟨C, hC, rfl⟩)
      · exact hc₀_odd
      · change Odd (φ C).supp.ncard
        rw [hφ_supp, Set.ncard_image_of_injective _ hι_inj]
        exact hC
  have hG₀_odd_nc : G₀.oddComponents.ncard = oddC U₀ + 1 := by
    rw [hG₀_odd, Set.ncard_insert_of_notMem, Set.ncard_image_of_injective _ hφ_inj]
    rintro ⟨C, _, h⟩; exact hφ_ne C h
  let c₁_star : G₁.ConnectedComponent := G₁.connectedComponentMk x'
  let N' : Set G₀.ConnectedComponent :=
    {c ∈ G₀.oddComponents | c.supp ⊆ c₁_star.supp ∧ c ≠ c₀}
  have hsub_eq : {c ∈ G₀.oddComponents | c.supp ⊆ c₁_star.supp} = insert c₀ N' := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, N']
    constructor
    · rintro ⟨hc, hsub⟩
      by_cases hcc₀ : c = c₀
      · exact Or.inl hcc₀
      · exact Or.inr ⟨hc, hsub, hcc₀⟩
    · rintro (rfl | ⟨hc, hsub, _⟩)
      · exact ⟨hc₀_odd, by rw [hc₀_supp]; intro y hy; rw [hy]; exact rfl⟩
      · exact ⟨hc, hsub⟩
  have hc₀_not_N' : c₀ ∉ N' := fun h ↦ h.2.2 rfl
  have hsub_nc : {c ∈ G₀.oddComponents | c.supp ⊆ c₁_star.supp}.ncard = 1 + N'.ncard := by
    rw [hsub_eq, Set.ncard_insert_of_notMem hc₀_not_N', add_comm]
  have hc₁_odd : Odd c₁_star.supp.ncard ↔ Even N'.ncard := by
    rw [← ConnectedComponent.odd_oddComponents_ncard_subset_supp G₀ h₀₁ c₁_star, hsub_nc]
    simp [Nat.odd_add]
  let m₀₁ := ConnectedComponent.map (SimpleGraph.Hom.ofLE h₀₁)
  have hm₀₁_out : ∀ {c : G₀.ConnectedComponent}, ¬ c.supp ⊆ c₁_star.supp →
      m₀₁ c ≠ c₁_star ∧ (m₀₁ c).supp = c.supp := by
    intro c hnsub
    have hdisj : ¬ ∃ y ∈ c.supp, y ∈ c₁_star.supp := by
      rintro ⟨y, hy1, hy2⟩
      apply hnsub
      intro z hz
      have hy_eq : G₀.connectedComponentMk y = c := (ConnectedComponent.mem_supp_iff _ _).mp hy1
      have hz_eq : G₀.connectedComponentMk z = c := (ConnectedComponent.mem_supp_iff _ _).mp hz
      have hy2_eq : G₁.connectedComponentMk y = c₁_star :=
        (ConnectedComponent.mem_supp_iff _ _).mp hy2
      have hm_eq : m₀₁ (G₀.connectedComponentMk z) = m₀₁ (G₀.connectedComponentMk y) :=
        congrArg m₀₁ (hz_eq.trans hy_eq.symm)
      exact (ConnectedComponent.mem_supp_iff _ _).mpr (hm_eq.trans hy2_eq)
    have hne : m₀₁ c ≠ c₁_star := fun heq ↦ by
      obtain ⟨y, hy⟩ := c.nonempty_supp
      apply hdisj
      refine ⟨y, hy, ?_⟩
      rw [← heq, ConnectedComponent.mem_supp_iff]
      exact congrArg m₀₁ ((ConnectedComponent.mem_supp_iff _ _).mp hy)
    have hsupp : (m₀₁ c).supp = c.supp := by
      ext y
      obtain ⟨a, rfl⟩ := c.exists_rep
      constructor
      · intro hy
        obtain ⟨p⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hy).symm
        have hx'_not : ∀ z, G₁.Reachable a z → z ≠ x' := fun z hz hzx ↦ by
          apply hdisj
          refine ⟨a, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, ?_⟩
          rw [ConnectedComponent.mem_supp_iff]
          exact ConnectedComponent.sound (hzx ▸ hz)
        have hpull : ∀ {u v : ((U' : Set α)ᶜ : Set α)},
            G₁.Walk u v → G₁.Reachable a u → G₀.Reachable u v := by
          intro u v q
          induction q with
          | nil => intro _; exact .refl _
          | @cons u w v hadj rest ih =>
            intro hau
            have hu : u ≠ x' := hx'_not u hau
            have hw : w ≠ x' := hx'_not w (hau.trans (Adj.reachable hadj))
            exact Reachable.trans (Adj.reachable ⟨hu, hw, hadj⟩)
              (ih (hau.trans (Adj.reachable hadj)))
        exact (ConnectedComponent.mem_supp_iff _ _).mpr
          (ConnectedComponent.sound (hpull p (.refl _)).symm)
      · intro hy
        obtain ⟨p⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hy).symm
        exact (ConnectedComponent.mem_supp_iff _ _).mpr
          (ConnectedComponent.sound ⟨(p.map (SimpleGraph.Hom.ofLE h₀₁)).reverse⟩)
    exact ⟨hne, hsupp⟩
  have hm₀₁_bij :
      Set.BijOn m₀₁ (G₀.oddComponents \ insert c₀ N') (G₁.oddComponents \ {c₁_star}) := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      have hnsub : ¬ c.supp ⊆ c₁_star.supp :=
        fun hsub ↦ hc.2 (by rw [← hsub_eq]; exact ⟨hc.1, hsub⟩)
      obtain ⟨hne, hsupp⟩ := hm₀₁_out hnsub
      exact ⟨by change Odd (m₀₁ c).supp.ncard; rw [hsupp]; exact hc.1, hne⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      have hnsub1 : ¬ c₁.supp ⊆ c₁_star.supp := fun hsub ↦
        hc₁.2 (by rw [← hsub_eq]; exact ⟨hc₁.1, hsub⟩)
      have hnsub2 : ¬ c₂.supp ⊆ c₁_star.supp := fun hsub ↦
        hc₂.2 (by rw [← hsub_eq]; exact ⟨hc₂.1, hsub⟩)
      have heq' : c₁.supp = c₂.supp := by
        rw [← (hm₀₁_out hnsub1).2, heq, (hm₀₁_out hnsub2).2]
      obtain ⟨y, hy⟩ := c₁.nonempty_supp
      exact ConnectedComponent.eq_of_common_vertex hy (heq' ▸ hy)
    · intro c' hc'
      obtain ⟨y, hy⟩ := c'.nonempty_supp
      have hc'eq : c' = G₁.connectedComponentMk y :=
        ((ConnectedComponent.mem_supp_iff _ _).mp hy).symm
      let c := G₀.connectedComponentMk y
      have hnsub : ¬ c.supp ⊆ c₁_star.supp := fun hsub ↦ by
        apply hc'.2
        rw [hc'eq]
        exact (ConnectedComponent.mem_supp_iff _ _).mp
          (hsub ((ConnectedComponent.mem_supp_iff _ _).mpr rfl))
      have hm_eq : m₀₁ c = c' := hc'eq.symm
      have hsupp : c.supp = c'.supp := by rw [← (hm₀₁_out hnsub).2, hm_eq]
      have hc_odd : c ∈ G₀.oddComponents := by change Odd c.supp.ncard; rw [hsupp]; exact hc'.1
      have hc_mem : c ∈ G₀.oddComponents \ insert c₀ N' :=
        ⟨hc_odd, fun hmem ↦ hnsub (by rw [← hsub_eq] at hmem; exact hmem.2)⟩
      exact ⟨c, hc_mem, hm_eq⟩
  have hbij_nc :
      (G₁.oddComponents \ {c₁_star}).ncard = (G₀.oddComponents \ insert c₀ N').ncard :=
    hm₀₁_bij.ncard_eq.symm
  have hG₀_part : (G₀.oddComponents \ insert c₀ N').ncard + (1 + N'.ncard) =
      G₀.oddComponents.ncard := by
    have hsub : insert c₀ N' ⊆ G₀.oddComponents := by
      rw [← hsub_eq]; exact fun _ h ↦ h.1
    have h := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hc₀_not_N'] at h
    omega
  have hG₁_part : G₁.oddComponents.ncard =
      (G₁.oddComponents \ {c₁_star}).ncard + (if Odd c₁_star.supp.ncard then 1 else 0) := by
    by_cases hodd : Odd c₁_star.supp.ncard
    · have hc₁_mem : c₁_star ∈ G₁.oddComponents := hodd
      have h := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hc₁_mem)
        (Set.toFinite _)
      rw [Set.ncard_singleton] at h
      simp only [hodd, ↓reduceIte]
      exact h.symm
    · have hc₁_nmem : c₁_star ∉ G₁.oddComponents := hodd
      have hdiff : G₁.oddComponents \ {c₁_star} = G₁.oddComponents :=
        Set.sdiff_singleton_eq_self hc₁_nmem
      simp only [hodd, ↓reduceIte, add_zero, hdiff]
  have hU'_card : U'.card + 1 = U₀.card := Finset.card_erase_add_one hxU₀
  have h3_N' : 3 ≤ N'.ncard := by
    have hG₁_eq : G₁.oddComponents.ncard = oddC U' := rfl
    rw [hG₁_eq, hbij_nc] at hG₁_part
    dsimp only [defc] at hdef_lt
    by_cases hev : Even N'.ncard
    · have hodd1 : Odd c₁_star.supp.ncard := hc₁_odd.mpr hev
      simp only [hodd1, ↓reduceIte] at hG₁_part
      omega
    · have hodd1 : ¬ Odd c₁_star.supp.ncard := fun h ↦ hev (hc₁_odd.mp h)
      simp only [hodd1, ↓reduceIte, add_zero] at hG₁_part
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
      omega
  let N : Set (K.induce (U₀ : Set α)ᶜ).ConnectedComponent := φ ⁻¹' N'
  have hN_sub : N ⊆ (K.induce (U₀ : Set α)ᶜ).oddComponents := fun C hC ↦ by
    have hC' : φ C ∈ G₀.oddComponents := hC.1
    change Odd C.supp.ncard
    have hnc : (φ C).supp.ncard = C.supp.ncard := by
      rw [hφ_supp, Set.ncard_image_of_injective _ hι_inj]
    exact hnc ▸ hC'
  have hN_img : φ '' N = N' := by
    ext c
    refine ⟨fun ⟨C, hC, h⟩ ↦ h ▸ hC, fun hc ↦ ?_⟩
    have hcc₀ : c ≠ c₀ := hc.2.2
    obtain ⟨y, rfl⟩ := c.exists_rep
    have hyne : y ≠ x' := fun h ↦ hcc₀ (by subst h; rfl)
    obtain ⟨a, ha⟩ := hι_surj y hyne
    refine ⟨(K.induce (U₀ : Set α)ᶜ).connectedComponentMk a, ?_, by rw [← ha]; rfl⟩
    change φ ((K.induce (U₀ : Set α)ᶜ).connectedComponentMk a) ∈ N'
    have hφa : φ ((K.induce (U₀ : Set α)ᶜ).connectedComponentMk a) =
        G₀.connectedComponentMk y := by rw [← ha]; rfl
    rwa [hφa]
  have hN_nc : 3 ≤ N.ncard := by
    have hnc := Set.ncard_image_of_injective N hφ_inj
    rw [hN_img] at hnc
    omega
  refine ⟨N, hN_sub, hN_nc, fun C hC ↦ ?_⟩
  have hφC : φ C ∈ N' := hC
  obtain ⟨a, ha⟩ := C.nonempty_supp
  have hreach : G₁.Reachable (ι a) x' := by
    have hmem : ι a ∈ (φ C).supp := hφ_supp C ▸ ⟨a, ha, rfl⟩
    exact ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp (hφC.2.1 hmem))
  obtain ⟨p⟩ := hreach
  have hwalk_adj : ∀ {y w : ((U' : Set α)ᶜ : Set α)}, w = x' → y ≠ w →
      G₀.connectedComponentMk y = φ C → G₁.Walk y w →
      ∃ z : ((U' : Set α)ᶜ : Set α), G₀.connectedComponentMk z = φ C ∧ G₁.Adj z x' := by
    intro y w hw hyne hyc q
    induction q with
    | nil => exact absurd rfl hyne
    | @cons u v w' hadj rest ih =>
      subst hw
      by_cases hv : v = x'
      · exact ⟨u, hyc, hv ▸ hadj⟩
      · exact ih rfl hv
          (hyc.symm ▸ (ConnectedComponent.sound (Adj.reachable (G := G₀) ⟨hyne, hv, hadj⟩))).symm
  obtain ⟨z', hz'c, hz'adj⟩ := hwalk_adj rfl (hι_ne a) (by
    rw [← ConnectedComponent.mem_supp_iff, hφ_supp C]; exact ⟨a, ha, rfl⟩) p
  have hz'supp : z' ∈ (φ C).supp := (ConnectedComponent.mem_supp_iff _ _).mpr hz'c
  rw [hφ_supp C] at hz'supp
  obtain ⟨z, hzC, rfl⟩ := hz'supp
  exact ⟨z, hzC, hz'adj.symm⟩

private lemma card_oddComponents_tutteBlowup_induce [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v, k ≤ G.degree v)
    (U₀ : Finset (TutteVert G k)) (S T : Finset V) (hdisj : Disjoint S T)
    (hU₀_mem_inl : ∀ v j, (.inl ⟨v, j⟩ : TutteVert G k) ∈ U₀ ↔ v ∈ T)
    (hU₀_mem_inr : ∀ d : G.Dart, (.inr d : TutteVert G k) ∈ U₀ ↔ d.fst ∈ S)
    (hR_pos : ∀ v : V, v ∉ S → v ∉ T → 0 < G.degree v - k) :
    ((tutteBlowup G k).induce (U₀ : Set (TutteVert G k))ᶜ).oddComponents.ncard =
      (∑ v ∈ S, (G.degree v - k)) + (∑ v ∈ T, (G.neighborFinset v ∩ S).card) +
        G.oddKTutteCount k S T := by
  classical
  let K := tutteBlowup G k
  let W₀ := ((U₀ : Set (TutteVert G k))ᶜ : Set (TutteVert G k))
  let H₀ := K.induce (U₀ : Set (TutteVert G k))ᶜ
  let R : Set V := (S ∪ T : Set V)ᶜ
  let GR := G.induce R
  let IsIsoInl : W₀ → Prop := fun x ↦ ∃ v ∈ S, ∃ j, x.val = .inl ⟨v, j⟩
  let IsIsoInr : W₀ → Prop := fun x ↦ ∃ d : G.Dart, x.val = .inr d ∧ d.fst ∈ T ∧ d.snd ∈ S
  let IsPairInr : W₀ → Prop := fun x ↦ ∃ d : G.Dart, x.val = .inr d ∧ d.fst ∈ T ∧ d.snd ∈ T
  let InR : W₀ → Prop := fun x ↦ ¬ IsIsoInl x ∧ ¬ IsIsoInr x ∧ ¬ IsPairInr x
  have hIsoInl_adj : ∀ {a b : W₀}, IsIsoInl a → ¬ H₀.Adj a b := by
    rintro a b ⟨v, hvS, j, ha⟩ hadj
    change K.Adj a.val b.val at hadj
    cases hb : b.val with
    | inl _ => simp [K, tutteBlowup, ha, hb] at hadj
    | inr d =>
      have hfst : d.fst = v := by simpa [K, tutteBlowup, ha, hb] using hadj
      exact b.property (hb ▸ (hU₀_mem_inr d).mpr (hfst ▸ hvS))
  have hIsoInr_adj : ∀ {a b : W₀}, IsIsoInr a → ¬ H₀.Adj a b := by
    rintro a b ⟨d, ha, hdT, hdS⟩ hadj
    change K.Adj a.val b.val at hadj
    cases hb : b.val with
    | inl p =>
      have hpf : d.fst = p.1 := by simpa [K, tutteBlowup, ha, hb] using hadj
      obtain ⟨u, j⟩ := p
      have hpf' : d.fst = u := hpf
      exact b.property (hb ▸ (hU₀_mem_inl u j).mpr (hpf' ▸ hdT))
    | inr d' =>
      have hd' : d' = d.symm := by simpa [K, tutteBlowup, ha, hb] using hadj
      exact b.property (hb ▸ (hU₀_mem_inr d').mpr (by simpa [hd'] using hdS))
  have hPairInr_adj : ∀ {a b : W₀}, IsPairInr a → H₀.Adj a b → IsPairInr b := by
    rintro a b ⟨d, ha, hdT1, hdT2⟩ hadj
    change K.Adj a.val b.val at hadj
    cases hb : b.val with
    | inl p =>
      have hpf : d.fst = p.1 := by simpa [K, tutteBlowup, ha, hb] using hadj
      obtain ⟨u, j⟩ := p
      have hpf' : d.fst = u := hpf
      exact absurd (hb ▸ (hU₀_mem_inl u j).mpr (hpf' ▸ hdT1)) b.property
    | inr d' =>
      have hd' : d' = d.symm := by simpa [K, tutteBlowup, ha, hb] using hadj
      exact ⟨d.symm, hb.trans (congrArg Sum.inr hd'), hdT2, hdT1⟩
  have hPairInr_even : ∀ {a : W₀}, IsPairInr a →
      ¬ Odd (H₀.connectedComponentMk a).supp.ncard := by
    rintro a ⟨d, ha, hdT1, hdT2⟩
    have hnot : (.inr d.symm : TutteVert G k) ∉ U₀ :=
      fun h ↦ Finset.disjoint_right.mp hdisj hdT2 ((hU₀_mem_inr d.symm).mp h)
    let b : W₀ := ⟨.inr d.symm, hnot⟩
    have hab : H₀.Adj a b := by simp [H₀, K, tutteBlowup, ha, b]
    have hne : a ≠ b := fun h ↦
      d.symm_ne (Sum.inr.inj (ha.symm.trans (congrArg Subtype.val h))).symm
    have hsupp : (H₀.connectedComponentMk a).supp = {a, b} := by
      ext z
      constructor
      · intro hz
        obtain ⟨p⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hz).symm
        have hpair_step : ∀ {p q : W₀}, (p = a ∨ p = b) → H₀.Adj p q → (q = a ∨ q = b) := by
          intro p q hp hpq
          rcases hp with hpa | hpb
          · right
            rw [hpa] at hpq
            change K.Adj a.val q.val at hpq
            cases hq : q.val with
            | inl r =>
              have hrf : d.fst = r.1 := by simpa [K, tutteBlowup, ha, hq] using hpq
              obtain ⟨u', j'⟩ := r
              have hrf' : d.fst = u' := hrf
              exact absurd (hq ▸ (hU₀_mem_inl u' j').mpr (hrf' ▸ hdT1)) q.property
            | inr d' =>
              have hd' : d' = d.symm := by simpa [K, tutteBlowup, ha, hq] using hpq
              exact Subtype.ext (hq.trans (congrArg Sum.inr hd'))
          · left
            rw [hpb] at hpq
            change K.Adj b.val q.val at hpq
            cases hq : q.val with
            | inl r =>
              have hrf : d.snd = r.1 := by simpa [K, tutteBlowup, b, hq] using hpq
              obtain ⟨u', j'⟩ := r
              have hrf' : d.snd = u' := hrf
              exact absurd (hq ▸ (hU₀_mem_inl u' j').mpr (hrf' ▸ hdT2)) q.property
            | inr d' =>
              have hd' : d' = d := by simpa [K, tutteBlowup, b, hq] using hpq
              exact Subtype.ext ((hq.trans (congrArg Sum.inr hd')).trans ha.symm)
        have hrec : ∀ {u' v' : W₀}, (u' = a ∨ u' = b) → H₀.Walk u' v' → (v' = a ∨ v' = b) := by
          intro u' v' hu' q
          induction q with
          | nil => exact hu'
          | cons hstep _ ih' => exact ih' (hpair_step hu' hstep)
        exact hrec (Or.inl rfl) p
      · rintro (rfl | rfl)
        · exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
        · exact (ConnectedComponent.mem_supp_iff _ _).mpr
            (ConnectedComponent.sound hab.reachable.symm)
    rw [hsupp, Set.ncard_pair hne]
    decide
  have hInR_adj : ∀ {a b : W₀}, H₀.Adj a b → (InR a ↔ InR b) := by
    intro a b hadj
    have hstep : ∀ {u v : W₀}, H₀.Adj u v → InR u → InR v := fun huv ⟨h1, h2, h3⟩ ↦
      ⟨fun h ↦ hIsoInl_adj h huv.symm, fun h ↦ hIsoInr_adj h huv.symm,
        fun h ↦ h3 (hPairInr_adj h huv.symm)⟩
    exact ⟨hstep hadj, hstep hadj.symm⟩
  have hInR_reach : ∀ {a b : W₀}, H₀.Reachable a b → (InR a ↔ InR b) := by
    rintro a b ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hInR_adj hadj).trans ih
  let projV : TutteVert G k → V
    | .inl ⟨v, _⟩ => v
    | .inr d => if d.fst ∈ T then d.snd else d.fst
  have hInR_memR : ∀ x : W₀, InR x → projV x.val ∈ R := fun x ⟨h1, h2, h3⟩ ↦ by
    cases hx : x.val with
    | inl p =>
      obtain ⟨v, j⟩ := p
      have hvT : v ∉ T := fun hv ↦ x.property (hx ▸ (hU₀_mem_inl v j).mpr hv)
      have hvS : v ∉ S := fun hv ↦ h1 ⟨v, hv, j, hx⟩
      simpa [projV, hx, R] using not_or.mpr ⟨hvS, hvT⟩
    | inr d =>
      have hdS : d.fst ∉ S := fun hs ↦ x.property (hx ▸ (hU₀_mem_inr d).mpr hs)
      by_cases hdt : d.fst ∈ T
      · have hsndS : d.snd ∉ S := fun hs ↦ h2 ⟨d, hx, hdt, hs⟩
        have hsndT : d.snd ∉ T := fun ht ↦ h3 ⟨d, hx, hdt, ht⟩
        simpa [projV, hx, hdt, R] using not_or.mpr ⟨hsndS, hsndT⟩
      · simpa [projV, hx, hdt, R] using not_or.mpr ⟨hdS, hdt⟩
  let toR (x : W₀) (hx : InR x) : R := ⟨projV x.val, hInR_memR x hx⟩
  have hwalk_toR : ∀ {a b : W₀} (ha : InR a) (hb : InR b), H₀.Walk a b →
      GR.Reachable (toR a ha) (toR b hb) := by
    intro a b ha hb p
    induction p with
    | nil => exact .refl _
    | @cons u v w huv rest ih =>
      have hv : InR v := (hInR_adj huv).mp ha
      refine Reachable.trans ?_ (ih hv hb)
      change K.Adj u.val v.val at huv
      cases hu1 : u.val with
      | inl pu =>
        obtain ⟨u0, ju⟩ := pu
        cases hv1 : v.val with
        | inl _ => simp [K, tutteBlowup, hu1, hv1] at huv
        | inr d =>
          have hfst : d.fst = u0 := by simpa [K, tutteBlowup, hu1, hv1] using huv
          have hnt : d.fst ∉ T := fun ht ↦ u.property (hu1 ▸ (hU₀_mem_inl u0 ju).mpr (hfst ▸ ht))
          have hu0T : u0 ∉ T := hfst ▸ hnt
          have heq : toR u ha = toR v hv := Subtype.ext (by
            simp [toR, projV, hu1, hv1, hfst, hu0T])
          rw [heq]
      | inr du =>
        cases hv1 : v.val with
        | inl pv =>
          obtain ⟨v0, jv⟩ := pv
          have hfst : du.fst = v0 := by simpa [K, tutteBlowup, hu1, hv1] using huv
          have hnt : du.fst ∉ T := fun ht ↦ v.property (hv1 ▸ (hU₀_mem_inl v0 jv).mpr (hfst ▸ ht))
          have hv0T : v0 ∉ T := hfst ▸ hnt
          have heq : toR u ha = toR v hv := Subtype.ext (by
            simp [toR, projV, hu1, hv1, hfst, hv0T])
          rw [heq]
        | inr dv =>
          have hdv : dv = du.symm := by simpa [K, tutteBlowup, hu1, hv1] using huv
          by_cases hdt1 : du.fst ∈ T
          · have hdt2 : dv.fst ∉ T := by
              rw [hdv]; exact fun ht ↦ ha.2.2 ⟨du, hu1, hdt1, ht⟩
            have hdt2' : du.snd ∉ T := fun ht ↦ hdt2 (by rw [hdv]; exact ht)
            have heq : toR u ha = toR v hv := Subtype.ext (by
              simp [toR, projV, hu1, hv1, hdt1, hdt2', hdv])
            rw [heq]
          · by_cases hdt2 : dv.fst ∈ T
            · have hsndT : du.snd ∈ T := by rw [hdv] at hdt2; exact hdt2
              have heq : toR u ha = toR v hv := Subtype.ext (by
                simp [toR, projV, hu1, hv1, hdt1, hsndT, hdv])
              rw [heq]
            · have hdt2' : du.snd ∉ T := fun ht ↦ hdt2 (by rw [hdv]; exact ht)
              refine Adj.reachable ?_
              change G.Adj (projV u.val) (projV v.val)
              simp [projV, hu1, hv1, hdt1, hdt2', hdv]
  have hx₀_not : ∀ v : R, 0 < G.degree v.val - k := fun v ↦
    hR_pos v.val (fun h ↦ v.property (Or.inl h)) (fun h ↦ v.property (Or.inr h))
  let x₀ (v : R) : W₀ :=
    ⟨.inl ⟨v.val, ⟨0, hx₀_not v⟩⟩,
      fun h ↦ v.property (Or.inr ((hU₀_mem_inl v.val ⟨0, hx₀_not v⟩).mp h))⟩
  have hx₀_InR : ∀ v : R, InR (x₀ v) := fun v ↦
    ⟨fun ⟨u, huS, _, hu⟩ ↦ v.property (Or.inl (by
      have hfst : v.val = u := congrArg Sigma.fst (Sum.inl.inj hu)
      exact hfst ▸ huS)),
     (by rintro ⟨_, hd, _, _⟩; cases hd),
     (by rintro ⟨_, hd, _, _⟩; cases hd)⟩
  have hwalk_fromR : ∀ {u v : R}, GR.Walk u v → H₀.Reachable (x₀ u) (x₀ v) := by
    intro u v p
    induction p with
    | nil => exact .refl _
    | @cons a b c hab rest ih =>
      refine Reachable.trans ?_ ih
      change G.Adj a.val b.val at hab
      let d : G.Dart := ⟨(a.val, b.val), hab⟩
      have haS : d.fst ∉ S := fun h ↦ a.property (Or.inl h)
      have hbS : d.symm.fst ∉ S := fun h ↦ b.property (Or.inl h)
      have hd1 : (.inr d : TutteVert G k) ∉ U₀ := fun h ↦ haS ((hU₀_mem_inr d).mp h)
      have hd2 : (.inr d.symm : TutteVert G k) ∉ U₀ :=
        fun h ↦ hbS ((hU₀_mem_inr d.symm).mp h)
      have hadj1 : H₀.Adj (x₀ a) ⟨.inr d, hd1⟩ := by simp [H₀, K, tutteBlowup, x₀, d]
      have hadj2 : H₀.Adj ⟨.inr d, hd1⟩ ⟨.inr d.symm, hd2⟩ := by simp [H₀, K, tutteBlowup]
      have hadj3 : H₀.Adj ⟨.inr d.symm, hd2⟩ (x₀ b) := by simp [H₀, K, tutteBlowup, x₀, d]
      exact (hadj1.reachable.trans hadj2.reachable).trans hadj3.reachable
  have hreach_x₀ : ∀ (x : W₀) (hx : InR x), H₀.Reachable x (x₀ (toR x hx)) := fun x hx ↦ by
    cases hx1 : x.val with
    | inl p =>
      obtain ⟨v, j⟩ := p
      have hvR : v ∈ R := by simpa [toR, projV, hx1] using hInR_memR x hx
      have hdeg_pos : 0 < G.degree v := lt_of_lt_of_le (hx₀_not ⟨v, hvR⟩) (Nat.sub_le _ _)
      obtain ⟨w, hw⟩ := (G.neighborFinset v).card_pos.mp (by rwa [G.card_neighborFinset_eq_degree])
      let d : G.Dart := ⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩
      have hd_not : (.inr d : TutteVert G k) ∉ U₀ :=
        fun h ↦ hvR (Or.inl ((hU₀_mem_inr d).mp h))
      have h1 : H₀.Adj x ⟨.inr d, hd_not⟩ := by simp [H₀, K, tutteBlowup, hx1, d]
      have h2 : H₀.Adj ⟨.inr d, hd_not⟩ (x₀ (toR x hx)) := by
        simp [H₀, K, tutteBlowup, x₀, toR, projV, hx1, d]
      exact h1.reachable.trans h2.reachable
    | inr d =>
      by_cases hdt : d.fst ∈ T
      · have hsndR : d.snd ∈ R := by simpa [toR, projV, hx1, hdt] using hInR_memR x hx
        have hds_not : (.inr d.symm : TutteVert G k) ∉ U₀ :=
          fun h ↦ hsndR (Or.inl ((hU₀_mem_inr d.symm).mp h))
        have h1 : H₀.Adj x ⟨.inr d.symm, hds_not⟩ := by simp [H₀, K, tutteBlowup, hx1]
        have h2 : H₀.Adj ⟨.inr d.symm, hds_not⟩ (x₀ (toR x hx)) := by
          simp [H₀, K, tutteBlowup, x₀, toR, projV, hx1, hdt]
        exact h1.reachable.trans h2.reachable
      · have h1 : H₀.Adj x (x₀ (toR x hx)) := by
          simp [H₀, K, tutteBlowup, x₀, toR, projV, hx1, hdt]
        exact h1.reachable
  let C₁ : Set H₀.ConnectedComponent :=
    {C | ∃ x : W₀, IsIsoInl x ∧ C = H₀.connectedComponentMk x}
  let C₂ : Set H₀.ConnectedComponent :=
    {C | ∃ x : W₀, IsIsoInr x ∧ C = H₀.connectedComponentMk x}
  let C₃ : Set H₀.ConnectedComponent :=
    {C ∈ H₀.oddComponents | ∃ x ∈ C.supp, InR x}
  have hIsoInl_supp : ∀ x : W₀, IsIsoInl x → (H₀.connectedComponentMk x).supp = {x} := fun x hx ↦ by
    ext y
    constructor
    · intro hy
      obtain ⟨p⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hy).symm
      cases p with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hIsoInl_adj hx)
    · rintro rfl; exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have hIsoInr_supp : ∀ x : W₀, IsIsoInr x → (H₀.connectedComponentMk x).supp = {x} := fun x hx ↦ by
    ext y
    constructor
    · intro hy
      obtain ⟨p⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hy).symm
      cases p with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hIsoInr_adj hx)
    · rintro rfl; exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have hC_eq : H₀.oddComponents = C₁ ∪ C₂ ∪ C₃ := by
    ext C
    constructor
    · intro hC
      obtain ⟨x, hx⟩ := C.nonempty_supp
      have hCmk : C = H₀.connectedComponentMk x :=
        ((ConnectedComponent.mem_supp_iff _ _).mp hx).symm
      by_cases h1 : IsIsoInl x
      · exact Or.inl (Or.inl ⟨x, h1, hCmk⟩)
      · by_cases h2 : IsIsoInr x
        · exact Or.inl (Or.inr ⟨x, h2, hCmk⟩)
        · by_cases h3 : IsPairInr x
          · exact absurd (hCmk ▸ hC) (hPairInr_even h3)
          · exact Or.inr ⟨hC, x, hx, h1, h2, h3⟩
    · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨hC, _⟩)
      · change Odd (H₀.connectedComponentMk x).supp.ncard; rw [hIsoInl_supp x hx]; simp
      · change Odd (H₀.connectedComponentMk x).supp.ncard; rw [hIsoInr_supp x hx]; simp
      · exact hC
  have hdisj12 : Disjoint C₁ C₂ := Set.disjoint_left.mpr fun C h1 h2 ↦ by
    rcases h1 with ⟨x, hx1, hCx⟩
    rcases h2 with ⟨y, hy2, hCy⟩
    have hxy : y ∈ (H₀.connectedComponentMk x).supp := by
      rw [← hCx, hCy]; exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    rw [hIsoInl_supp x hx1, Set.mem_singleton_iff] at hxy
    rcases hx1 with ⟨v, _, _, hx1⟩
    rcases hy2 with ⟨d, hy2, _, _⟩
    have hval : x.val = y.val := congrArg Subtype.val hxy.symm
    rw [hval, hy2] at hx1
    cases hx1
  have hdisj13 : Disjoint C₁ C₃ := Set.disjoint_left.mpr fun C h1 h2 ↦ by
    rcases h1 with ⟨x, hx1, hCx⟩
    rcases h2 with ⟨_, y, hyC, hyR⟩
    rw [hCx, hIsoInl_supp x hx1, Set.mem_singleton_iff] at hyC
    exact hyR.1 (hyC ▸ hx1)
  have hdisj23 : Disjoint C₂ C₃ := Set.disjoint_left.mpr fun C h1 h2 ↦ by
    rcases h1 with ⟨x, hx2, hCx⟩
    rcases h2 with ⟨_, y, hyC, hyR⟩
    rw [hCx, hIsoInr_supp x hx2, Set.mem_singleton_iff] at hyC
    exact hyR.2.1 (hyC ▸ hx2)
  have hC₁_nc : C₁.ncard = ∑ v ∈ S, (G.degree v - k) := by
    let f₁ : (Σ v : S, Fin (G.degree v.val - k)) → C₁ := fun ⟨⟨v, hvS⟩, j⟩ ↦
      ⟨H₀.connectedComponentMk ⟨.inl ⟨v, j⟩,
        fun h ↦ Finset.disjoint_left.mp hdisj hvS ((hU₀_mem_inl v j).mp h)⟩,
      ⟨⟨.inl ⟨v, j⟩, fun h ↦ Finset.disjoint_left.mp hdisj hvS ((hU₀_mem_inl v j).mp h)⟩,
        ⟨v, hvS, j, rfl⟩, rfl⟩⟩
    have hf₁_bij : Function.Bijective f₁ := by
      constructor
      · rintro ⟨⟨v₁, hv₁⟩, j₁⟩ ⟨⟨v₂, hv₂⟩, j₂⟩ heq
        have hC := congrArg Subtype.val heq
        dsimp only [f₁] at hC
        have hmem : (⟨.inl ⟨v₂, j₂⟩,
            fun h ↦ Finset.disjoint_left.mp hdisj hv₂ ((hU₀_mem_inl v₂ j₂).mp h)⟩ : W₀) ∈
            (H₀.connectedComponentMk ⟨.inl ⟨v₁, j₁⟩,
              fun h ↦ Finset.disjoint_left.mp hdisj hv₁ ((hU₀_mem_inl v₁ j₁).mp h)⟩).supp := by
          rw [hC]; exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
        rw [hIsoInl_supp _ ⟨v₁, hv₁, j₁, rfl⟩, Set.mem_singleton_iff] at hmem
        have hval := Sum.inl.inj (congrArg Subtype.val hmem)
        have hv : v₁ = v₂ := (Sigma.ext_iff.mp hval).1.symm
        subst hv
        congr 1
        exact (Sigma.ext_iff.mp hval).2 |> fun h ↦ by cases h; rfl
      · rintro ⟨C, x, ⟨v, hvS, j, hx⟩, rfl⟩
        refine ⟨⟨⟨v, hvS⟩, j⟩, Subtype.ext ?_⟩
        dsimp only [f₁]
        congr 1
        exact Subtype.ext hx.symm
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f₁ hf₁_bij),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.univ_eq_attach,
      Finset.sum_attach S (fun v ↦ G.degree v - k)]
  have hC₂_nc : C₂.ncard = ∑ v ∈ T, (G.neighborFinset v ∩ S).card := by
    let f₂ : (Σ v : T, ↑(G.neighborFinset v.val ∩ S)) → C₂ := fun ⟨⟨v, hvT⟩, ⟨w, hw⟩⟩ ↦
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
      have hwS : w ∈ S := (Finset.mem_inter.mp hw).2
      have hvnot : (.inr (⟨(v, w), hadj⟩ : G.Dart) : TutteVert G k) ∉ U₀ :=
        fun h ↦ Finset.disjoint_right.mp hdisj hvT ((hU₀_mem_inr _).mp h)
      ⟨H₀.connectedComponentMk ⟨.inr ⟨(v, w), hadj⟩, hvnot⟩,
        ⟨⟨.inr ⟨(v, w), hadj⟩, hvnot⟩, ⟨⟨(v, w), hadj⟩, rfl, hvT, hwS⟩, rfl⟩⟩
    have hf₂_bij : Function.Bijective f₂ := by
      constructor
      · rintro ⟨⟨v₁, hv₁⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨v₂, hv₂⟩, ⟨w₂, hw₂⟩⟩ heq
        have hC := congrArg Subtype.val heq
        dsimp only [f₂] at hC
        have hadj₁ : G.Adj v₁ w₁ := (G.mem_neighborFinset v₁ w₁).mp (Finset.mem_inter.mp hw₁).1
        have hadj₂ : G.Adj v₂ w₂ := (G.mem_neighborFinset v₂ w₂).mp (Finset.mem_inter.mp hw₂).1
        have hw₁S : w₁ ∈ S := (Finset.mem_inter.mp hw₁).2
        let d₁ : G.Dart := ⟨(v₁, w₁), hadj₁⟩
        let d₂ : G.Dart := ⟨(v₂, w₂), hadj₂⟩
        have hnot₁ : (.inr d₁ : TutteVert G k) ∉ U₀ :=
          fun h ↦ Finset.disjoint_right.mp hdisj hv₁ ((hU₀_mem_inr _).mp h)
        have hnot₂ : (.inr d₂ : TutteVert G k) ∉ U₀ :=
          fun h ↦ Finset.disjoint_right.mp hdisj hv₂ ((hU₀_mem_inr _).mp h)
        have hmem : (⟨.inr d₂, hnot₂⟩ : W₀) ∈
            (H₀.connectedComponentMk ⟨.inr d₁, hnot₁⟩).supp := by
          rw [hC]; exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
        rw [hIsoInr_supp _ ⟨d₁, rfl, hv₁, hw₁S⟩, Set.mem_singleton_iff] at hmem
        have hd_eq : d₂ = d₁ := Sum.inr.inj (congrArg Subtype.val hmem)
        have hv : v₁ = v₂ := congrArg (fun d : G.Dart ↦ d.fst) hd_eq.symm
        have hw : w₁ = w₂ := congrArg (fun d : G.Dart ↦ d.snd) hd_eq.symm
        subst hv hw
        rfl
      · rintro ⟨C, x, ⟨d, hx, hdT, hdS⟩, rfl⟩
        have hw : d.snd ∈ G.neighborFinset d.fst ∩ S :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d.fst d.snd).mpr d.adj, hdS⟩
        refine ⟨⟨⟨d.fst, hdT⟩, ⟨d.snd, hw⟩⟩, Subtype.ext ?_⟩
        dsimp only [f₂]
        congr 1
        exact Subtype.ext hx.symm
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f₂ hf₂_bij),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_coe, Finset.univ_eq_attach,
      Finset.sum_attach T (fun v ↦ (G.neighborFinset v ∩ S).card)]
  let mapD : GR.ConnectedComponent → H₀.ConnectedComponent :=
    Quot.lift (fun v : R ↦ H₀.connectedComponentMk (x₀ v))
      (fun _ _ huv ↦ ConnectedComponent.sound (hwalk_fromR huv.some))
  have hmapD_supp : ∀ D : GR.ConnectedComponent,
      Odd (mapD D).supp.ncard ↔
        Odd (k * D.supp.ncard + ∑ v ∈ D.supp.toFinset, (G.neighborFinset v.val ∩ T).card) := by
    intro D
    obtain ⟨u, rfl⟩ := D.exists_rep
    have hD_mk : mapD (GR.connectedComponentMk u) = H₀.connectedComponentMk (x₀ u) := rfl
    let E (z : (H₀.connectedComponentMk (x₀ u)).supp) :
        Σ v : (GR.connectedComponentMk u).supp,
          Fin (G.degree v.val.val - k) ⊕ {d : G.Dart // d.fst = v.val.val} ⊕
            ↑(G.neighborFinset v.val.val ∩ T) :=
      have hz_inR : InR z.val := by
        obtain ⟨p⟩ := ConnectedComponent.exact
            ((ConnectedComponent.mem_supp_iff _ _).mp z.property).symm
        exact (hInR_reach ⟨p⟩).mp (hx₀_InR u)
      have hv_mem : toR z.val hz_inR ∈ (GR.connectedComponentMk u).supp := by
        obtain ⟨p⟩ := ConnectedComponent.exact
            ((ConnectedComponent.mem_supp_iff _ _).mp z.property).symm
        have hre := hwalk_toR (hx₀_InR u) hz_inR p
        have hto : toR (x₀ u) (hx₀_InR u) = u := by ext; rfl
        rw [hto] at hre
        exact (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound hre.symm)
      match hz1 : z.val.val with
      | .inl ⟨v, j⟩ =>
        have hvR : v ∈ R := by simpa [projV, hz1] using hInR_memR z.val hz_inR
        have hv_eq : toR z.val hz_inR = ⟨v, hvR⟩ := by
          ext; simp [toR, projV, hz1]
        ⟨⟨⟨v, hvR⟩, by rw [← hv_eq]; exact hv_mem⟩, .inl j⟩
      | .inr d =>
        if hdt : d.fst ∈ T then
          have hvR : d.snd ∈ R := by simpa [projV, hz1, hdt] using hInR_memR z.val hz_inR
          have hv_eq : toR z.val hz_inR = ⟨d.snd, hvR⟩ := by
            ext; simp [toR, projV, hz1, hdt]
          ⟨⟨⟨d.snd, hvR⟩, by rw [← hv_eq]; exact hv_mem⟩,
            .inr (.inr ⟨d.fst, Finset.mem_inter.mpr
              ⟨(G.mem_neighborFinset d.snd d.fst).mpr d.adj.symm, hdt⟩⟩)⟩
        else
          have hvR : d.fst ∈ R := by simpa [projV, hz1, hdt] using hInR_memR z.val hz_inR
          have hv_eq : toR z.val hz_inR = ⟨d.fst, hvR⟩ := by
            ext; simp [toR, projV, hz1, hdt]
          ⟨⟨⟨d.fst, hvR⟩, by rw [← hv_eq]; exact hv_mem⟩, .inr (.inl ⟨d, rfl⟩)⟩
    let invE :
        (Σ v : (GR.connectedComponentMk u).supp,
          Fin (G.degree v.val.val - k) ⊕ {d : G.Dart // d.fst = v.val.val} ⊕
            ↑(G.neighborFinset v.val.val ∩ T)) →
        (H₀.connectedComponentMk (x₀ u)).supp := by
      rintro ⟨⟨v, hv⟩, opt⟩
      rcases opt with j | (⟨d, hd⟩ | ⟨w, hw⟩)
      · have hnot : (.inl ⟨v.val, j⟩ : TutteVert G k) ∉ U₀ :=
          fun h ↦ v.property (Or.inr ((hU₀_mem_inl v.val j).mp h))
        have hre : H₀.Reachable (x₀ u) ⟨.inl ⟨v.val, j⟩, hnot⟩ := by
          obtain ⟨q⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hv).symm
          have h1 := hwalk_fromR q
          have hinr : InR ⟨.inl ⟨v.val, j⟩, hnot⟩ :=
            ⟨fun ⟨w, hwS, _, hw⟩ ↦ v.property (Or.inl (by
              have hfst : v.val = w := congrArg Sigma.fst (Sum.inl.inj hw)
              exact hfst ▸ hwS)),
             (by rintro ⟨_, hd', _, _⟩; cases hd'),
             (by rintro ⟨_, hd', _, _⟩; cases hd')⟩
          have h2 := hreach_x₀ ⟨.inl ⟨v.val, j⟩, hnot⟩ hinr
          have htoR : toR ⟨.inl ⟨v.val, j⟩, hnot⟩ hinr = v := by ext; simp [toR, projV]
          exact h1.trans (htoR ▸ h2).symm
        exact ⟨⟨.inl ⟨v.val, j⟩, hnot⟩,
          (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound hre.symm)⟩
      · have hnot : (.inr d : TutteVert G k) ∉ U₀ :=
          fun h ↦ v.property (Or.inl (hd ▸ (hU₀_mem_inr d).mp h))
        have hre : H₀.Reachable (x₀ u) ⟨.inr d, hnot⟩ := by
          obtain ⟨q⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hv).symm
          have h1 := hwalk_fromR q
          have hnt : d.fst ∉ T := fun h ↦ v.property (Or.inr (hd ▸ h))
          have hinr : InR ⟨.inr d, hnot⟩ :=
            ⟨(by rintro ⟨_, _, _, h⟩; cases h),
             fun ⟨d', hd', hd't, _⟩ ↦ hnt (by cases Sum.inr.inj hd'; exact hd't),
             fun ⟨d', hd', hd't, _⟩ ↦ hnt (by cases Sum.inr.inj hd'; exact hd't)⟩
          have h2 := hreach_x₀ ⟨.inr d, hnot⟩ hinr
          have hvnt : v.val ∉ T := hd ▸ hnt
          have htoR : toR ⟨.inr d, hnot⟩ hinr = v := by
            ext; simp [toR, projV, hvnt, hd]
          exact h1.trans (htoR ▸ h2).symm
        exact ⟨⟨.inr d, hnot⟩,
          (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound hre.symm)⟩
      · have hadj : G.Adj w v.val :=
          ((G.mem_neighborFinset v.val w).mp (Finset.mem_inter.mp hw).1).symm
        have hwT : w ∈ T := (Finset.mem_inter.mp hw).2
        let d : G.Dart := ⟨(w, v.val), hadj⟩
        have hnot : (.inr d : TutteVert G k) ∉ U₀ :=
          fun h ↦ Finset.disjoint_right.mp hdisj hwT ((hU₀_mem_inr d).mp h)
        have hre : H₀.Reachable (x₀ u) ⟨.inr d, hnot⟩ := by
          obtain ⟨q⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hv).symm
          have h1 := hwalk_fromR q
          have hinr : InR ⟨.inr d, hnot⟩ :=
            ⟨(by rintro ⟨_, _, _, h⟩; cases h),
             fun ⟨d', hd', _, hs⟩ ↦ v.property (Or.inl (by cases Sum.inr.inj hd'; exact hs)),
             fun ⟨d', hd', _, ht⟩ ↦ v.property (Or.inr (by cases Sum.inr.inj hd'; exact ht))⟩
          have h2 := hreach_x₀ ⟨.inr d, hnot⟩ hinr
          have htoR : toR ⟨.inr d, hnot⟩ hinr = v := by
            ext; simp [toR, projV, d, hwT]
          exact h1.trans (htoR ▸ h2).symm
        exact ⟨⟨.inr d, hnot⟩,
          (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound hre.symm)⟩
    have hE_bij : (H₀.connectedComponentMk (x₀ u)).supp ≃
        Σ v : (GR.connectedComponentMk u).supp,
          Fin (G.degree v.val.val - k) ⊕ {d : G.Dart // d.fst = v.val.val} ⊕
            ↑(G.neighborFinset v.val.val ∩ T) :=
      { toFun := E
        invFun := invE
        left_inv := fun ⟨⟨x, hx⟩, hmem⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext
          cases x with
          | inl p => obtain ⟨v, j⟩ := p; simp [E, invE]
          | inr d => by_cases hdt : d.fst ∈ T <;> simp [E, invE, hdt]
        right_inv := by
          rintro ⟨⟨⟨v, hvR⟩, hv⟩, opt⟩
          rcases opt with j | (⟨d, hd⟩ | ⟨w, hw⟩)
          · simp [E, invE]
          · dsimp at hd
            subst hd
            have hnt : d.fst ∉ T := fun h ↦ hvR (Or.inr h)
            simp [E, invE, hnt]
          · have hwT : w ∈ T := (Finset.mem_inter.mp hw).2
            simp [E, invE, hwT] }
    change Odd (mapD (GR.connectedComponentMk u)).supp.ncard ↔
      Odd (k * (GR.connectedComponentMk u).supp.ncard +
        ∑ v ∈ (GR.connectedComponentMk u).supp.toFinset, (G.neighborFinset v.val ∩ T).card)
    rw [hD_mk, ← Nat.card_coe_set_eq, Nat.card_congr hE_bij, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    have hsum : ∑ v : (GR.connectedComponentMk u).supp,
        Fintype.card (Fin (G.degree v.val.val - k) ⊕ {d : G.Dart // d.fst = v.val.val} ⊕
          ↑(G.neighborFinset v.val.val ∩ T)) =
        ∑ v ∈ (GR.connectedComponentMk u).supp.toFinset,
          ((2 * (G.degree v.val - k) + k) + (G.neighborFinset v.val ∩ T).card) := by
      rw [← Finset.sum_attach (GR.connectedComponentMk u).supp.toFinset]
      refine Finset.sum_bij (fun v _ ↦ ⟨v.val, (Set.mem_toFinset).mpr v.property⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; cases a; cases b; simp only [Subtype.mk.injEq] at h ⊢; exact h
      · intro v _; exact ⟨⟨v.val, (Set.mem_toFinset).mp v.property⟩, Finset.mem_univ _, rfl⟩
      · intro v _
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        have hdart : Fintype.card {d : G.Dart // d.fst = v.val.val} = G.degree v.val.val := by
          rw [Fintype.card_subtype]
          exact G.dart_fst_fiber_card_eq_degree v.val.val
        have hk_v := hdeg v.val.val
        omega
    rw [hsum]
    have hcard : (GR.connectedComponentMk u).supp.toFinset.card =
        (GR.connectedComponentMk u).supp.ncard := by
      rw [Set.ncard_eq_toFinset_card']
    have hsplit : ∑ v ∈ (GR.connectedComponentMk u).supp.toFinset,
        ((2 * (G.degree v.val - k) + k) + (G.neighborFinset v.val ∩ T).card) =
        2 * (∑ v ∈ (GR.connectedComponentMk u).supp.toFinset, (G.degree v.val - k)) +
          (k * (GR.connectedComponentMk u).supp.ncard +
            ∑ v ∈ (GR.connectedComponentMk u).supp.toFinset,
              (G.neighborFinset v.val ∩ T).card) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hcard]
      ring
    rw [hsplit, Nat.odd_add]
    have hnot : ¬ Odd (2 * ∑ v ∈ (GR.connectedComponentMk u).supp.toFinset, (G.degree v.val - k)) :=
      Nat.not_odd_iff_even.mpr (even_two_mul _)
    simp only [hnot, false_iff, Nat.not_even_iff_odd]
  have hmapD_bij : Set.BijOn mapD
      {D : GR.ConnectedComponent | Odd (k * D.supp.ncard +
        ∑ v ∈ D.supp.toFinset, (G.neighborFinset v.val ∩ T).card)} C₃ := by
    refine ⟨?_, ?_, ?_⟩
    · intro D hD
      obtain ⟨u, rfl⟩ := D.exists_rep
      refine ⟨(hmapD_supp _).mpr hD, x₀ u, ?_, hx₀_InR u⟩
      exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    · intro D₁ _ D₂ _ heq
      obtain ⟨u, rfl⟩ := D₁.exists_rep
      obtain ⟨w, rfl⟩ := D₂.exists_rep
      change H₀.connectedComponentMk (x₀ u) = H₀.connectedComponentMk (x₀ w) at heq
      obtain ⟨p⟩ := ConnectedComponent.exact heq
      have hre := hwalk_toR (hx₀_InR u) (hx₀_InR w) p
      have hu : toR (x₀ u) (hx₀_InR u) = u := by ext; rfl
      have hw : toR (x₀ w) (hx₀_InR w) = w := by ext; rfl
      rw [hu, hw] at hre
      exact ConnectedComponent.sound hre
    · intro C hC
      rcases hC with ⟨hCodd, x, hxC, hxR⟩
      let v : R := toR x hxR
      let D : GR.ConnectedComponent := GR.connectedComponentMk v
      have hCmk : C = H₀.connectedComponentMk x :=
        ((ConnectedComponent.mem_supp_iff _ _).mp hxC).symm
      have hmap_eq : mapD D = C := by
        rw [hCmk]
        exact (ConnectedComponent.sound (hreach_x₀ x hxR)).symm
      exact ⟨D, (hmapD_supp D).mp (hmap_eq ▸ hCodd), hmap_eq⟩
  have hC₃_nc : C₃.ncard = G.oddKTutteCount k S T := by
    rw [oddKTutteCount_eq_induce]
    exact hmapD_bij.ncard_eq.symm
  have hdisj12_3 : Disjoint (C₁ ∪ C₂) C₃ := Disjoint.union_left hdisj13 hdisj23
  rw [hC_eq, Set.ncard_union_eq hdisj12_3, Set.ncard_union_eq hdisj12, hC₁_nc, hC₂_nc, hC₃_nc]

/-- **Tutte's $k$-factor criterion**: for `1 ≤ k`, if every vertex of a finite graph `G` has
degree at least `k`, `k * Fintype.card V` is even, and `G` has no `k`-factor, then there exist
disjoint finsets `S, T : Finset V` such that
`k * S.card + ∑ v ∈ T, (G.neighborFinset v \ S).card + 2 ≤ G.oddKTutteCount k S T + k * T.card`. -/
theorem exists_disjoint_finset_of_not_hasKFactor [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk_pos : 1 ≤ k)
    (hdeg : ∀ v, k ≤ G.degree v) (heven : Even (k * Fintype.card V))
    (hno : ¬ G.HasKFactor k) :
    ∃ S T : Finset V, Disjoint S T ∧
      k * S.card + ∑ v ∈ T, (G.neighborFinset v \ S).card + 2 ≤
        G.oddKTutteCount k S T + k * T.card := by
  classical
  let K := tutteBlowup G k
  have hnoK : ¬ ∃ M : K.Subgraph, M.IsPerfectMatching := fun ⟨_, hM⟩ ↦
    hno (hasKFactor_of_isPerfectMatching_tutteBlowup hdeg hM)
  obtain ⟨U₀, hU₀_lt, hU₀_bar⟩ := exists_tutte_barrier K hnoK
  let H₀ := K.induce (U₀ : Set (TutteVert G k))ᶜ
  let T : Finset V := Finset.univ.filter fun v ↦ ∀ j : Fin (G.degree v - k), .inl ⟨v, j⟩ ∈ U₀
  let S : Finset V := Finset.univ.filter fun v ↦ v ∉ T ∧ ∀ d : G.Dart, d.fst = v → .inr d ∈ U₀
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun v hvS hvT ↦
    (Finset.mem_filter.mp hvS).2.1 hvT
  have hE_all : ∀ v (j₀ j₁ : Fin (G.degree v - k)), .inl ⟨v, j₀⟩ ∈ U₀ → .inl ⟨v, j₁⟩ ∈ U₀ := by
    intro v j₀ j₁ hj₀
    by_contra hj₁
    obtain ⟨N, _, hN3, hNadj⟩ := hU₀_bar (.inl ⟨v, j₀⟩) hj₀
    let x₁ : ((U₀ : Set (TutteVert G k))ᶜ : Set _) := ⟨.inl ⟨v, j₁⟩, hj₁⟩
    have hNsub : N ⊆ {H₀.connectedComponentMk x₁} := fun C hC ↦ by
      obtain ⟨z, hzC, hadj⟩ := hNadj C hC
      cases hz1 : z.val with
      | inl _ => simp [K, tutteBlowup, hz1] at hadj
      | inr d =>
        have hfst : d.fst = v := by simpa [K, tutteBlowup, hz1] using hadj
        have hzx₁ : H₀.Adj x₁ z := by simpa [H₀, K, tutteBlowup, x₁, hz1] using hfst
        rw [Set.mem_singleton_iff, ← (ConnectedComponent.mem_supp_iff _ _).mp hzC]
        exact (ConnectedComponent.sound (Adj.reachable hzx₁)).symm
    have hle1 : N.ncard ≤ 1 :=
      (Set.ncard_le_ncard hNsub (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
    omega
  have hT_no_I : ∀ v ∈ T, ∀ d : G.Dart, d.fst = v → .inr d ∉ U₀ := by
    intro v hvT d hfst hdU
    obtain ⟨N, _, hN3, hNadj⟩ := hU₀_bar (.inr d) hdU
    have hTall : ∀ j : Fin (G.degree v - k), .inl ⟨v, j⟩ ∈ U₀ := (Finset.mem_filter.mp hvT).2
    have huniq : ∀ z : ((U₀ : Set (TutteVert G k))ᶜ : Set _), K.Adj (.inr d) z.val →
        z.val = .inr d.symm := fun z hadj ↦ by
      cases hz1 : z.val with
      | inl p =>
        have hpf : d.fst = p.1 := by simpa [K, tutteBlowup, hz1] using hadj
        obtain ⟨u, j⟩ := p
        have huv : u = v := hpf.symm.trans hfst
        subst huv
        exact absurd (hz1 ▸ hTall j) z.property
      | inr d' =>
        have hd' : d' = d.symm := by simpa [K, tutteBlowup, hz1] using hadj
        rw [hd']
    have hsub : N.Subsingleton := fun C₁ hC₁ C₂ hC₂ ↦ by
      obtain ⟨z₁, hz₁, hadj₁⟩ := hNadj C₁ hC₁
      obtain ⟨z₂, hz₂, hadj₂⟩ := hNadj C₂ hC₂
      have heqz : z₁ = z₂ := Subtype.ext ((huniq z₁ hadj₁).trans (huniq z₂ hadj₂).symm)
      rw [← (ConnectedComponent.mem_supp_iff _ _).mp hz₁,
        ← (ConnectedComponent.mem_supp_iff _ _).mp hz₂, heqz]
    have hle1 : N.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite N)).mpr hsub
    omega
  have hR_no_I : ∀ v ∉ T, (∃ d₀ : G.Dart, d₀.fst = v ∧ .inr d₀ ∉ U₀) →
      ∀ d : G.Dart, d.fst = v → .inr d ∉ U₀ := by
    intro v hvT ⟨d₀, hd₀f, hd₀U⟩ d hfst hdU
    have hv_ex : ∃ j₀ : Fin (G.degree v - k), .inl ⟨v, j₀⟩ ∉ U₀ := by
      have := Finset.mem_filter.not.mp hvT
      push Not at this
      exact this (Finset.mem_univ v)
    obtain ⟨j₀, hj₀⟩ := hv_ex
    obtain ⟨N, _, hN3, hNadj⟩ := hU₀_bar (.inr d) hdU
    let x₀ : ((U₀ : Set (TutteVert G k))ᶜ : Set _) := ⟨.inl ⟨v, j₀⟩, hj₀⟩
    let y₀ : ((U₀ : Set (TutteVert G k))ᶜ : Set _) := ⟨.inr d₀, hd₀U⟩
    have hx₀y₀ : H₀.Adj x₀ y₀ := by simpa [H₀, K, tutteBlowup, x₀, y₀] using hd₀f
    have hNsub : N ⊆ {H₀.connectedComponentMk x₀,
        H₀.connectedComponentMk (if h : .inr d.symm ∉ U₀ then ⟨.inr d.symm, h⟩ else x₀)} := by
      intro C hC
      obtain ⟨z, hzC, hadj⟩ := hNadj C hC
      rw [← (ConnectedComponent.mem_supp_iff _ _).mp hzC]
      cases hz1 : z.val with
      | inl p =>
        have hpf : d.fst = p.1 := by simpa [K, tutteBlowup, hz1] using hadj
        obtain ⟨u, j⟩ := p
        have hpf' : d.fst = u := hpf
        have huv : u = v := hpf'.symm.trans hfst
        have hzy₀ : H₀.Adj z y₀ := by
          change K.Adj z.val y₀.val
          rw [hz1]
          simpa [K, tutteBlowup, y₀, huv] using hd₀f
        left
        change H₀.connectedComponentMk z = H₀.connectedComponentMk x₀
        exact ConnectedComponent.sound
          ((Adj.reachable hzy₀).trans (Adj.reachable hx₀y₀.symm))
      | inr d' =>
        have hd' : d' = d.symm := by simpa [K, tutteBlowup, hz1] using hadj
        have hnm : (.inr d.symm : TutteVert G k) ∉ U₀ := hd' ▸ hz1 ▸ z.property
        have hzeq : z = ⟨.inr d.symm, hnm⟩ := Subtype.ext (hz1.trans (congrArg Sum.inr hd'))
        right
        change H₀.connectedComponentMk z = _
        simp [hnm, hzeq]
    have hle2 : N.ncard ≤ 2 :=
      (Set.ncard_le_ncard hNsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
    omega
  have hS_iff : ∀ v : V, v ∈ S ↔ (∃ j : Fin (G.degree v - k), .inl ⟨v, j⟩ ∉ U₀) ∧
      ∀ d : G.Dart, d.fst = v → .inr d ∈ U₀ := fun v ↦ by
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
  have hT_iff : ∀ v : V, v ∈ T ↔ ∀ j : Fin (G.degree v - k), .inl ⟨v, j⟩ ∈ U₀ := fun v ↦ by
    simp [T]
  have hU₀_mem_inl : ∀ v j, (.inl ⟨v, j⟩ : TutteVert G k) ∈ U₀ ↔ v ∈ T := fun v j ↦
    ⟨fun hj ↦ (hT_iff v).mpr fun j₁ ↦ hE_all v j j₁ hj, fun hvT ↦ (hT_iff v).mp hvT j⟩
  have hU₀_mem_inr : ∀ d : G.Dart, (.inr d : TutteVert G k) ∈ U₀ ↔ d.fst ∈ S := fun d ↦ by
    constructor
    · intro hd
      have hnt : d.fst ∉ T := fun hvT ↦ hT_no_I d.fst hvT d rfl hd
      refine (hS_iff d.fst).mpr ⟨?_, fun d' hd' ↦ ?_⟩
      · have := (hT_iff d.fst).not.mp hnt
        push Not at this
        exact this
      · by_contra hd'n
        exact hR_no_I d.fst hnt ⟨d', hd', hd'n⟩ d rfl hd
    · intro hdS
      exact ((hS_iff d.fst).mp hdS).2 d rfl
  have hU₀_card : U₀.card = (∑ v ∈ T, (G.degree v - k)) + ∑ v ∈ S, G.degree v := by
    have hcard_eq : U₀.card = Fintype.card U₀ := (Fintype.card_coe U₀).symm
    let eU : U₀ ≃ (Σ v : T, Fin (G.degree v.val - k)) ⊕ {d : G.Dart // d.fst ∈ S} :=
      { toFun := fun ⟨x, hx⟩ ↦ match hx_eq : x with
          | .inl ⟨v, j⟩ => .inl ⟨⟨v, (hU₀_mem_inl v j).mp (hx_eq ▸ hx)⟩, j⟩
          | .inr d => .inr ⟨d, (hU₀_mem_inr d).mp (hx_eq ▸ hx)⟩
        invFun := fun
          | .inl ⟨⟨v, hv⟩, j⟩ => ⟨.inl ⟨v, j⟩, (hU₀_mem_inl v j).mpr hv⟩
          | .inr ⟨d, hd⟩ => ⟨.inr d, (hU₀_mem_inr d).mpr hd⟩
        left_inv := by rintro ⟨⟨v, j⟩ | d, hx⟩ <;> rfl
        right_inv := by rintro (⟨⟨v, hv⟩, j⟩ | ⟨d, hd⟩) <;> rfl }
    rw [hcard_eq, Fintype.card_congr eU, Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.univ_eq_attach,
      Finset.sum_attach T (fun v ↦ G.degree v - k)]
    congr 1
    have hdart : Fintype.card {d : G.Dart // d.fst ∈ S} =
        ∑ v ∈ S, (Finset.univ.filter fun d : G.Dart ↦ d.fst = v).card := by
      have hset : (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ S).card =
          ∑ v ∈ S, (Finset.univ.filter fun d : G.Dart ↦ d.fst = v).card := by
        rw [← Finset.card_biUnion (fun u _ v _ huv ↦ Finset.disjoint_left.mpr fun d h1 h2 ↦
          huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        congr 1; ext d; simp [Finset.mem_biUnion]
      rw [← hset, Fintype.card_subtype]
    rw [hdart]
    exact Finset.sum_congr rfl fun v _ ↦ G.dart_fst_fiber_card_eq_degree v
  have hR_pos : ∀ v : V, v ∉ S → v ∉ T → 0 < G.degree v - k := fun v _ hvT ↦ by
    have := (hT_iff v).not.mp hvT
    push Not at this
    obtain ⟨j₀, _⟩ := this
    exact j₀.pos
  have hH₀_odd : H₀.oddComponents.ncard =
      (∑ v ∈ S, (G.degree v - k)) + (∑ v ∈ T, (G.neighborFinset v ∩ S).card) +
        G.oddKTutteCount k S T :=
    card_oddComponents_tutteBlowup_induce G hdeg U₀ S T hdisj hU₀_mem_inl hU₀_mem_inr hR_pos
  have hpar_eq : Even (U₀.card + H₀.oddComponents.ncard) := by
    have hV_even : Even (Nat.card (TutteVert G k)) := even_card_tutteVert G hdeg heven
    have hsplit : (U₀ : Set (TutteVert G k)).ncard +
        ((U₀ : Set (TutteVert G k))ᶜ : Set (TutteVert G k)).ncard = Nat.card (TutteVert G k) :=
      Set.ncard_add_ncard_compl _
    have hodd_compl : Odd H₀.oddComponents.ncard ↔
        Odd (Nat.card ((U₀ : Set (TutteVert G k))ᶜ : Set (TutteVert G k))) :=
      H₀.odd_ncard_oddComponents
    rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq ((U₀ : Set (TutteVert G k))ᶜ)] at hsplit
    have hodd_iff : Odd U₀.card ↔ Odd H₀.oddComponents.ncard := by
      rw [hodd_compl]
      have hadd := Nat.even_add.mp (hsplit ▸ hV_even)
      constructor <;> intro h
      · rw [← Nat.not_even_iff_odd] at h ⊢
        exact fun he ↦ h (hadd.mpr he)
      · rw [← Nat.not_even_iff_odd] at h ⊢
        exact fun he ↦ h (hadd.mp he)
    by_cases hU : Even U₀.card
    · have hH : Even H₀.oddComponents.ncard := by
        rw [← Nat.not_odd_iff_even] at hU ⊢
        exact fun h ↦ hU (hodd_iff.mpr h)
      exact hU.add hH
    · have hU' : Odd U₀.card := Nat.not_even_iff_odd.mp hU
      have hH' : Odd H₀.oddComponents.ncard := hodd_iff.mp hU'
      exact hU'.add_odd hH'
  have hU₀_plus2 : U₀.card + 2 ≤ H₀.oddComponents.ncard := by
    change U₀.card < H₀.oddComponents.ncard at hU₀_lt
    obtain ⟨m, hm⟩ := hpar_eq
    omega
  have hT_deg : (∑ v ∈ T, (G.degree v - k)) + k * T.card =
      (∑ v ∈ T, (G.neighborFinset v ∩ S).card) + ∑ v ∈ T, (G.neighborFinset v \ S).card := by
    have hkT : k * T.card = ∑ _ ∈ T, k := by simp [Finset.sum_const, mul_comm]
    rw [hkT, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Nat.sub_add_cancel (hdeg v), ← G.card_neighborFinset_eq_degree,
      Finset.card_inter_add_card_sdiff]
  have hS_deg : ∑ v ∈ S, G.degree v = (∑ v ∈ S, (G.degree v - k)) + k * S.card := by
    have hkS : k * S.card = ∑ _ ∈ S, k := by simp [Finset.sum_const, mul_comm]
    rw [hkS, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ (Nat.sub_add_cancel (hdeg v)).symm
  have hk_use : 1 ≤ k := hk_pos
  refine ⟨S, T, hdisj, ?_⟩
  omega

end TutteKFactor

section Witnesses

/-- Positive witness: `K₄` has a `1`-factor. -/
theorem hasKFactor_one_top_fin_four : (⊤ : SimpleGraph (Fin 4)).HasKFactor 1 := by
  have hμ : (⊤ : SimpleGraph (Fin 4)).IsOneFactor Fin.rev :=
    ⟨Fin.rev_rev, fun v ↦ by fin_cases v <;> decide⟩
  exact ⟨hμ.toSimpleGraph, hμ.isKFactor_toSimpleGraph⟩

/-- Negative witness: `K₃` does not have a `1`-factor (`1 * 3` is odd). -/
theorem not_hasKFactor_one_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).HasKFactor 1 := by
  intro h
  have hev := even_card_mul_of_hasKFactor h
  simp only [Fintype.card_fin, one_mul] at hev
  exact absurd hev (by decide)

/-- Negative witness: the star graph `K₁,₃` on `Fin 4` has no `1`-factor. -/
theorem not_hasKFactor_one_star_fin_four :
    ¬ ({ Adj := fun u v : Fin 4 ↦ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
         symm := ⟨fun _ _ h ↦ h.symm⟩
         loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩ } :
        SimpleGraph (Fin 4)).HasKFactor 1 := by
  rintro ⟨H, hle, hdeg⟩
  have h0 := hdeg 0
  obtain ⟨w, hw⟩ := Set.encard_eq_one.mp h0
  have hw_mem : w ∈ H.neighborSet 0 := by rw [hw]; rfl
  have h0w : H.Adj 0 w := hw_mem
  have hw0 : w ≠ 0 := (H.ne_of_adj h0w).symm
  have hother : ∃ u : Fin 4, u ≠ 0 ∧ u ≠ w := by
    fin_cases w
    · exact absurd rfl hw0
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  obtain ⟨u, hu0, huw⟩ := hother
  have hu := hdeg u
  obtain ⟨z, hz⟩ := Set.encard_eq_one.mp hu
  have huz : H.Adj u z := by rw [← mem_neighborSet, hz]; rfl
  have hstar_uz := hle huz
  rcases hstar_uz with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hu0 rfl
  · have h0u : H.Adj 0 u := huz.symm
    have hu_mem : u ∈ H.neighborSet 0 := h0u
    rw [hw, Set.mem_singleton_iff] at hu_mem
    exact huw hu_mem

end Witnesses

end SimpleGraph
