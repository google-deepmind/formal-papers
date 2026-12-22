module

public import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
public import PaperLib.Combinatorics.StructuralDecomposition.KostochkaYancey

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Grötzsch's Three-Color Theorem for Triangle-Free Wagner-Planar Graphs

Proves Grötzsch's theorem (`SimpleGraph.IsWagnerPlanar.colorable_three_of_cliqueFree_proof`) under
standard Lean axioms by combining:
1. Kostochka--Yancey's edge bound `5 |V| ≤ 3 |E| + 2` for `4`-critical graphs (`KostochkaYancey`),
2. Combinatorial Wagner planarity (`CombinatorialWagner`) producing a genus-zero rotation system
   `PlanarRotation` on any `2`-connected Wagner-planar graph, and
3. Induction on vertex count eliminating `4`-faces via opposite-corner identification and a $K_5$
   minor in `addStarVertex`.

## Main declarations

* `SimpleGraph.IsWagnerPlanar.colorable_three_of_cliqueFree_proof`: every finite triangle-free
  Wagner-planar simple graph is `3`-colorable.
-/

public section

open Equiv Equiv.Perm

namespace SimpleGraph

section GrotzschColoring

private lemma not_triangle_of_cliqueFree {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  classical
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : a ≠ c := hac.ne
  refine hcf ({a, b, c} : Finset V) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · rw [Finset.card_insert_of_notMem (by simp [h1, h3]), Finset.card_pair h2]

private lemma connected_induce_singleton_opt {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected :=
  { preconnected := fun a b ↦ by
      have h : a = b := Subtype.ext (a.property.trans b.property.symm)
      rw [h]
    nonempty := ⟨⟨v, rfl⟩⟩ }

private lemma connected_induce_pair_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : (G.induce ({u, v} : Set V)).Connected := by
  have hu : u ∈ ({u, v} : Set V) := Or.inl rfl
  have hv : v ∈ ({u, v} : Set V) := Or.inr rfl
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨u, hu⟩⟩ }
  have hto : ∀ z : ({u, v} : Set V), (G.induce ({u, v} : Set V)).Reachable ⟨u, hu⟩ z := by
    rintro ⟨z, rfl | rfl⟩
    · exact .refl _
    · exact Adj.reachable huv
  exact (hto a).symm.trans (hto b)

private lemma exists_path3_of_not_cliqueFree_contractEdge {V : Type*}
    {H : SimpleGraph V} (hcf : H.CliqueFree 3) {u v : V} (huv_ne : u ≠ v)
    (htri : ¬ ((H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).contractEdge s(u, v)).CliqueFree 3) :
    ∃ b c : V, H.Adj u b ∧ H.Adj b c ∧ H.Adj c v := by
  classical
  set Hplus : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  set π : V → Quotient (edgeSetoid s(u, v)) := contractProj s(u, v)
  set Hcon : SimpleGraph (Quotient (edgeSetoid s(u, v))) := Hplus.contractEdge s(u, v)
  set q₀ : Quotient (edgeSetoid s(u, v)) := π u
  have hπ_uv : ∀ z : V, π z = q₀ ↔ z = u ∨ z = v := fun z ↦ by
    simp only [π, q₀, contractProj_eq_iff, Sym2.eq_iff]
    constructor
    · rintro (rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> [exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl) <;> simp
  have hπ_inj_out : ∀ {a b : V}, a ≠ u → a ≠ v → π b = π a → b = a := by
    intro a b hau hav heq
    rw [contractProj_eq_iff, Sym2.eq_iff] at heq
    rcases heq with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact (hav rfl).elim
    · exact (hau rfl).elim
  let liftV : Quotient (edgeSetoid s(u, v)) → V := fun q ↦ (Quotient.exists_rep q).choose
  have hπ_lift : ∀ q, π (liftV q) = q := fun q ↦ (Quotient.exists_rep q).choose_spec
  have hlift_ne : ∀ {q}, q ≠ q₀ → liftV q ≠ u ∧ liftV q ≠ v := fun hq ↦
    ⟨fun h ↦ hq ((hπ_lift _).symm.trans (congrArg π h)),
     fun h ↦ hq ((hπ_lift _).symm.trans ((congrArg π h).trans ((hπ_uv v).mpr (Or.inr rfl))))⟩
  have hlift_inj : Function.Injective liftV := fun q₁ q₂ h ↦
    (hπ_lift q₁).symm.trans ((congrArg π h).trans (hπ_lift q₂))
  have hcon_out_adj : ∀ {q₁ q₂}, q₁ ≠ q₀ → q₂ ≠ q₀ → Hcon.Adj q₁ q₂ →
      H.Adj (liftV q₁) (liftV q₂) := by
    intro q₁ q₂ h1 h2 hadj
    obtain ⟨h1u, h1v⟩ := hlift_ne h1
    obtain ⟨h2u, h2v⟩ := hlift_ne h2
    obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
    have ha' : a = liftV q₁ := hπ_inj_out h1u h1v (ha.trans (hπ_lift q₁).symm)
    have hb' : b = liftV q₂ := hπ_inj_out h2u h2v (hb.trans (hπ_lift q₂).symm)
    subst ha' hb'
    rcases hab with hH | ⟨hpair, _⟩
    · exact hH
    · rcases Sym2.eq_iff.mp hpair with ⟨h, _⟩ | ⟨h, _⟩
      · exact (h1u h).elim
      · exact (h1v h).elim
  have hcon_q0_adj : ∀ {q}, q ≠ q₀ → Hcon.Adj q₀ q →
      H.Adj u (liftV q) ∨ H.Adj v (liftV q) := by
    intro q hq hadj
    obtain ⟨hqu, hqv⟩ := hlift_ne hq
    obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
    have hb' : b = liftV q := hπ_inj_out hqu hqv (hb.trans (hπ_lift q).symm)
    subst hb'
    rcases (hπ_uv a).mp ha with rfl | rfl
    · rcases hab with hH | ⟨hpair, _⟩
      · exact Or.inl hH
      · rcases Sym2.eq_iff.mp hpair with ⟨_, h⟩ | ⟨h, _⟩
        · exact (hqv h).elim
        · exact (huv_ne h).elim
    · rcases hab with hH | ⟨hpair, _⟩
      · exact Or.inr hH
      · rcases Sym2.eq_iff.mp hpair with ⟨h, _⟩ | ⟨_, h⟩
        · exact (huv_ne h.symm).elim
        · exact (hqu h).elim
  unfold SimpleGraph.CliqueFree at htri
  push Not at htri
  obtain ⟨s, hs⟩ := htri
  have hq0_mem : q₀ ∈ s := by
    by_contra hnot
    refine hcf (s.image liftV) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hy
      have hq12 : q₁ ≠ q₂ := fun h ↦ hxy (congrArg liftV h)
      exact hcon_out_adj (fun h ↦ hnot (h ▸ hq₁)) (fun h ↦ hnot (h ▸ hq₂))
          (hs.isClique hq₁ hq₂ hq12)
    · rw [Finset.card_image_of_injective s hlift_inj, hs.card_eq]
  have herase_card : (s.erase q₀).card = 2 := by
    rw [Finset.card_erase_of_mem hq0_mem, hs.card_eq]
  obtain ⟨q₁, q₂, hq12, hser⟩ := Finset.card_eq_two.mp herase_card
  have hq1_er : q₁ ∈ s.erase q₀ := by rw [hser]; exact Finset.mem_insert_self _ _
  have hq2_er : q₂ ∈ s.erase q₀ := by
    rw [hser]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hq1_ne : q₁ ≠ q₀ := (Finset.mem_erase.mp hq1_er).1
  have hq2_ne : q₂ ≠ q₀ := (Finset.mem_erase.mp hq2_er).1
  have hq1_s : q₁ ∈ s := (Finset.mem_erase.mp hq1_er).2
  have hq2_s : q₂ ∈ s := (Finset.mem_erase.mp hq2_er).2
  have h12 : H.Adj (liftV q₁) (liftV q₂) :=
    hcon_out_adj hq1_ne hq2_ne (hs.isClique hq1_s hq2_s hq12)
  have h01 : H.Adj u (liftV q₁) ∨ H.Adj v (liftV q₁) :=
    hcon_q0_adj hq1_ne (hs.isClique hq0_mem hq1_s hq1_ne.symm)
  have h02 : H.Adj u (liftV q₂) ∨ H.Adj v (liftV q₂) :=
    hcon_q0_adj hq2_ne (hs.isClique hq0_mem hq2_s hq2_ne.symm)
  rcases h01 with hu1 | hv1 <;> rcases h02 with hu2 | hv2
  · exact (not_triangle_of_cliqueFree hcf hu1 h12 hu2).elim
  · exact ⟨liftV q₁, liftV q₂, hu1, h12, hv2.symm⟩
  · exact ⟨liftV q₂, liftV q₁, hu2, h12.symm, hv1.symm⟩
  · exact (not_triangle_of_cliqueFree hcf hv1 h12 hv2).elim

private lemma colorable_three_aux.{u} (n : ℕ) :
    ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsWagnerPlanar → G.CliqueFree 3 → G.Colorable 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hW hcf
    classical
    cases nonempty_fintype V
    by_contra hnc
    -- Extract a `4`-critical subgraph `H ≤ G.induce U`.
    obtain ⟨U, H, hHle, hH⟩ := exists_isFourCritical_subgraph hnc
    have hHminor : IsMinor H G := (IsMinor.of_le hHle).trans (isMinor_induce G U)
    have hHW : H.IsWagnerPlanar := hW.of_isMinor hHminor
    have hHcf : H.CliqueFree 3 := by
      intro s hs
      refine hcf (s.image Subtype.val) ⟨?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact hHle (hs.isClique ha hb (fun h ↦ hxy (congrArg Subtype.val h)))
      · rw [Finset.card_image_of_injective s Subtype.val_injective, hs.card_eq]
    have hH2 : H.IsVertexConnected 2 := hH.isVertexConnected_two
    have hcardU_le : Nat.card U ≤ n := by
      rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le _
    -- Obtain a `PlanarRotation` on the `2`-connected Wagner-planar graph `H`.
    obtain ⟨P⟩ := hHW.hasPlanarRotation_of_isVertexConnected_two hH2
    have hdeg3 : ∀ v : U, 3 ≤ H.degree v := fun v ↦ hH.three_le_degree v
    have hnoiso : ∀ v : U, ∃ w : U, H.Adj v w := fun v ↦ by
      have hpos : 0 < (H.neighborFinset v).card := by
        rw [H.card_neighborFinset_eq_degree]; have := hdeg3 v; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, (H.mem_neighborFinset v w).mp hw⟩
    have hdeg2 : ∀ v : U, ∃ w₁ w₂ : U, w₁ ≠ w₂ ∧ H.Adj v w₁ ∧ H.Adj v w₂ := fun v ↦ by
      have hgt : 1 < (H.neighborFinset v).card := by
        rw [H.card_neighborFinset_eq_degree]; have := hdeg3 v; omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hgt
      exact ⟨w₁, w₂, hne, (H.mem_neighborFinset v w₁).mp hw₁, (H.mem_neighborFinset v w₂).mp hw₂⟩
    -- Every face has length at least `4`; if every face had length ≥ 5, Euler contradicts KY.
    have hge4 : ∀ d : H.Dart, 4 ≤ Function.minimalPeriod P.facePerm d :=
      P.four_le_faceLen_of_cliqueFree hHcf hdeg2
    have hex4 : ∃ d₀ : H.Dart, Function.minimalPeriod P.facePerm d₀ = 4 := by
      by_contra hno4
      push Not at hno4
      have hge5 : ∀ d : H.Dart, 5 ≤ Function.minimalPeriod P.facePerm d := fun d ↦ by
        have h1 := hge4 d; have h2 := hno4 d; omega
      have heul := P.euler_bound_of_five_le_faceLen hnoiso hge5
      have hky := hH.five_mul_card_le_three_mul_ncard_edgeSet
      rw [Nat.card_eq_fintype_card] at hky
      omega
    obtain ⟨d₀, hlen4⟩ := hex4
    -- Unpack the simple `4`-face `(v 0, v 1, v 2, v 3)`.
    let f : Fin 4 → H.Dart := fun i ↦ (P.facePerm ^ i.val) d₀
    let v : Fin 4 → U := fun i ↦ (f i).fst
    have hfix4 : (P.facePerm ^ 4) d₀ = d₀ := by
      simpa only [hlen4, Perm.coe_pow] using
        Function.iterate_minimalPeriod (f := P.facePerm) (x := d₀)
    have hf_step : ∀ i : Fin 4, P.facePerm (f i) = f (i + 1) := by
      intro i; fin_cases i
      · change P.facePerm d₀ = (P.facePerm ^ 1) d₀; simp
      · change P.facePerm ((P.facePerm ^ 1) d₀) = (P.facePerm ^ 2) d₀
        rw [← Perm.mul_apply, ← pow_succ']
      · change P.facePerm ((P.facePerm ^ 2) d₀) = (P.facePerm ^ 3) d₀
        rw [← Perm.mul_apply, ← pow_succ']
      · change P.facePerm ((P.facePerm ^ 3) d₀) = d₀
        rw [← Perm.mul_apply, ← pow_succ', hfix4]
    have hv_pair : Pairwise fun i j : Fin 4 ↦ v i ≠ v j := by
      intro i j hij hEq
      have hinj := P.facePerm_pow_fst_injective hH2 d₀
      have h1 : i.val < Function.minimalPeriod P.facePerm d₀ := by rw [hlen4]; exact i.isLt
      have h2 : j.val < Function.minimalPeriod P.facePerm d₀ := by rw [hlen4]; exact j.isLt
      have hfeq := hinj (a₁ := ⟨i.val, h1⟩) (a₂ := ⟨j.val, h2⟩) hEq
      exact hij (Fin.ext (Fin.mk.inj hfeq))
    have hv_adj : ∀ i : Fin 4, H.Adj (v i) (v (i + 1)) := fun i ↦ by
      have hsnd : (f (i + 1)).snd = v i := by rw [← hf_step i, P.facePerm_snd]
      have hadj : H.Adj (v (i + 1)) (v i) := hsnd ▸ (f (i + 1)).adj
      exact hadj.symm
    have h01 : H.Adj (v 0) (v 1) := hv_adj 0
    have h12 : H.Adj (v 1) (v 2) := hv_adj 1
    have h23 : H.Adj (v 2) (v 3) := hv_adj 2
    have h30 : H.Adj (v 3) (v 0) := hv_adj 3
    have hn02 : ¬ H.Adj (v 0) (v 2) := fun h ↦ not_triangle_of_cliqueFree hHcf h01 h12 h
    have hn13 : ¬ H.Adj (v 1) (v 3) := fun h ↦ not_triangle_of_cliqueFree hHcf h12 h23 h
    have hH_conn : H.Connected := hH2.connected (by decide)
    -- Helper: opposite face corners `(a.fst, b.fst)` must be joined by a `3`-path in `H`.
    have hex_path3 : ∀ (a b : H.Dart), a.fst ≠ b.fst → ¬ H.Adj a.fst b.fst →
        P.facePerm.SameCycle a b →
        ∃ x y : U, H.Adj a.fst x ∧ H.Adj x y ∧ H.Adj y b.fst := by
      intro a b hab_ne hnadj hsc
      let Pplus := P.addFaceChord hab_ne hnadj hsc
      let Hplus : SimpleGraph U := H ⊔ SimpleGraph.fromEdgeSet {s(a.fst, b.fst)}
      have hadj_ab : Hplus.Adj a.fst b.fst := Or.inr ⟨rfl, hab_ne⟩
      let Hcon := Hplus.contractEdge s(a.fst, b.fst)
      have hcard_con : Nat.card (Quotient (edgeSetoid s(a.fst, b.fst))) < n := by
        have h := hadj_ab.natCard_quotient_edgeSetoid_add_one; omega
      have hHplus_conn : Hplus.Connected :=
        { preconnected := fun x y ↦
            let ⟨p⟩ := hH_conn.preconnected x y
            ⟨p.map ⟨id, fun h ↦ Or.inl h⟩⟩
          nonempty := hH_conn.nonempty }
      have hW_con : Hcon.IsWagnerPlanar :=
        (Pplus.isWagnerPlanar hHplus_conn ⟨⟨(a.fst, b.fst), hadj_ab⟩⟩).of_isMinor
          hadj_ab.isMinor_contractEdge
      have hnc_con : ¬ Hcon.Colorable 3 := by
        rintro ⟨c⟩
        refine hH.1 ⟨⟨fun z ↦ c (contractProj s(a.fst, b.fst) z), ?_⟩⟩
        intro x y hxy
        apply c.valid
        refine contractEdge_adj_iff.mpr ⟨?_, x, y, Or.inl hxy, rfl, rfl⟩
        intro heq
        rcases contractProj_eq_iff.mp heq with rfl | hpair
        · exact hxy.ne rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnadj hxy
          · exact hnadj hxy.symm
      have htri : ¬ Hcon.CliqueFree 3 := fun hcf_con ↦
        hnc_con (ih _ hcard_con rfl hW_con hcf_con)
      exact exists_path3_of_not_cliqueFree_contractEdge hHcf hab_ne htri
    have hsc02 : P.facePerm.SameCycle (f 0) (f 2) := ⟨2, rfl⟩
    have hsc13 : P.facePerm.SameCycle (f 1) (f 3) := by
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast]
      change (P.facePerm ^ (2 : ℕ)) ((P.facePerm ^ (1 : ℕ)) d₀) = (P.facePerm ^ (3 : ℕ)) d₀
      rw [← Perm.mul_apply, ← pow_add]
    obtain ⟨b, c, h0b, hbc, hc2⟩ := hex_path3 (f 0) (f 2) (hv_pair (by decide)) hn02 hsc02
    obtain ⟨p, q, h1p, hpq, hq3⟩ := hex_path3 (f 1) (f 3) (hv_pair (by decide)) hn13 hsc13
    -- All `8` vertices `v 0, v 1, v 2, v 3, b, c, p, q` are pairwise distinct by triangle-freeness.
    have hbv0 : b ≠ v 0 := h0b.ne.symm
    have hbv1 : b ≠ v 1 := fun h ↦ not_triangle_of_cliqueFree hHcf h12 hc2.symm (h ▸ hbc)
    have hbv2 : b ≠ v 2 := fun h ↦ hn02 (h ▸ h0b)
    have hbv3 : b ≠ v 3 := fun h ↦ not_triangle_of_cliqueFree hHcf h23.symm hc2.symm (h ▸ hbc)
    have hcv0 : c ≠ v 0 := fun h ↦ hn02 (h ▸ hc2)
    have hcv1 : c ≠ v 1 := fun h ↦ not_triangle_of_cliqueFree hHcf h01 (h ▸ hbc.symm) h0b
    have hcv2 : c ≠ v 2 := hc2.ne
    have hcv3 : c ≠ v 3 := fun h ↦ not_triangle_of_cliqueFree hHcf h30.symm (h ▸ hbc.symm) h0b
    have hpv0 : p ≠ v 0 := fun h ↦ not_triangle_of_cliqueFree hHcf h30.symm hq3.symm (h ▸ hpq)
    have hpv1 : p ≠ v 1 := h1p.ne.symm
    have hpv2 : p ≠ v 2 := fun h ↦ not_triangle_of_cliqueFree hHcf h23 hq3.symm (h ▸ hpq)
    have hpv3 : p ≠ v 3 := fun h ↦ hn13 (h ▸ h1p)
    have hqv0 : q ≠ v 0 := fun h ↦ not_triangle_of_cliqueFree hHcf h01.symm (h ▸ hpq.symm) h1p
    have hqv1 : q ≠ v 1 := fun h ↦ hn13 (h ▸ hq3)
    have hqv2 : q ≠ v 2 := fun h ↦ not_triangle_of_cliqueFree hHcf h12 (h ▸ hpq.symm) h1p
    have hqv3 : q ≠ v 3 := hq3.ne
    have hbp : b ≠ p := fun h ↦ not_triangle_of_cliqueFree hHcf h01 h1p (h ▸ h0b)
    have hbq : b ≠ q := fun h ↦ not_triangle_of_cliqueFree hHcf h30 (h ▸ h0b) hq3.symm
    have hcp : c ≠ p := fun h ↦ not_triangle_of_cliqueFree hHcf h12 (h ▸ hc2.symm) h1p
    have hcq : c ≠ q := fun h ↦ not_triangle_of_cliqueFree hHcf h23 hq3.symm (h ▸ hc2.symm)
    -- Insert a star vertex inside the `4`-face and exhibit a $K_5$ minor.
    let Hstar : SimpleGraph (Option U) := addStarVertex H (Set.range v)
    have hHstar_conn : Hstar.Connected := by
      refine { preconnected := fun x y ↦ ?_, nonempty := ⟨none⟩ }
      have hto : ∀ z : Option U, Hstar.Reachable none z := by
        rintro (_ | u)
        · exact .refl _
        · have h0 : Hstar.Adj none (some (v 0)) := ⟨0, rfl⟩
          obtain ⟨p⟩ := hH_conn.preconnected (v 0) u
          exact h0.reachable.trans ⟨p.map ⟨some, fun h ↦ h⟩⟩
      exact (hto x).symm.trans (hto y)
    have hW_star : Hstar.IsWagnerPlanar :=
      (P.insertStarFourFace d₀ hlen4 hv_pair).isWagnerPlanar hHstar_conn
        ⟨⟨(none, some (v 0)), ⟨0, rfl⟩⟩⟩
    let B : Fin 5 → Set (Option U) := fun
      | 0 => {none}
      | 1 => {some (v 0), some b}
      | 2 => {some (v 1), some p}
      | 3 => {some (v 2), some c}
      | 4 => {some (v 3), some q}
    have hdisj_pair : ∀ {a₁ a₂ b₁ b₂ : U}, a₁ ≠ b₁ → a₁ ≠ b₂ → a₂ ≠ b₁ → a₂ ≠ b₂ →
        Disjoint ({some a₁, some a₂} : Set (Option U)) {some b₁, some b₂} := by
      intro a₁ a₂ b₁ b₂ h1 h2 h3 h4
      rw [Set.disjoint_left]
      rintro z (rfl | rfl) (hz | hz)
      · exact h1 (Option.some.inj hz)
      · exact h2 (Option.some.inj hz)
      · exact h3 (Option.some.inj hz)
      · exact h4 (Option.some.inj hz)
    have hdisj_none : ∀ (a₁ a₂ : U),
        Disjoint ({none} : Set (Option U)) {some a₁, some a₂} := fun a₁ a₂ ↦ by
      rw [Set.disjoint_left]
      intro z hz h
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hz h
      subst hz
      rcases h with h | h <;> cases h
    have hK5 : IsMinor (completeGraph (Fin 5)) Hstar := by
      refine ⟨B, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · exact Set.singleton_nonempty none
        · exact ⟨some (v 0), Or.inl rfl⟩
        · exact ⟨some (v 1), Or.inl rfl⟩
        · exact ⟨some (v 2), Or.inl rfl⟩
        · exact ⟨some (v 3), Or.inl rfl⟩
      · intro i; fin_cases i
        · exact connected_induce_singleton_opt Hstar none
        · exact connected_induce_pair_of_adj (show Hstar.Adj (some (v 0)) (some b) from h0b)
        · exact connected_induce_pair_of_adj (show Hstar.Adj (some (v 1)) (some p) from h1p)
        · exact connected_induce_pair_of_adj (show Hstar.Adj (some (v 2)) (some c) from hc2.symm)
        · exact connected_induce_pair_of_adj (show Hstar.Adj (some (v 3)) (some q) from hq3.symm)
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          first
            | exact (hij rfl).elim
            | exact hdisj_none _ _
            | exact (hdisj_none _ _).symm
            | exact hdisj_pair (hv_pair (by decide)) hpv0.symm hbv1 hbp
            | exact hdisj_pair (hv_pair (by decide)) hcv0.symm hbv2 hbc.ne
            | exact hdisj_pair (hv_pair (by decide)) hqv0.symm hbv3 hbq
            | exact hdisj_pair (hv_pair (by decide)) hbv1.symm hpv0 hbp.symm
            | exact hdisj_pair (hv_pair (by decide)) hcv1.symm hpv2 hcp.symm
            | exact hdisj_pair (hv_pair (by decide)) hqv1.symm hpv3 hpq.ne
            | exact hdisj_pair (hv_pair (by decide)) hbv2.symm hcv0 hbc.ne.symm
            | exact hdisj_pair (hv_pair (by decide)) hpv2.symm hcv1 hcp
            | exact hdisj_pair (hv_pair (by decide)) hqv2.symm hcv3 hcq
            | exact hdisj_pair (hv_pair (by decide)) hbv3.symm hqv0 hbq.symm
            | exact hdisj_pair (hv_pair (by decide)) hpv3.symm hqv1 hpq.ne.symm
            | exact hdisj_pair (hv_pair (by decide)) hcv3.symm hqv2 hcq.symm
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact ⟨none, rfl, some (v 0), Or.inl rfl, ⟨0, rfl⟩⟩
        · exact ⟨none, rfl, some (v 1), Or.inl rfl, ⟨1, rfl⟩⟩
        · exact ⟨none, rfl, some (v 2), Or.inl rfl, ⟨2, rfl⟩⟩
        · exact ⟨none, rfl, some (v 3), Or.inl rfl, ⟨3, rfl⟩⟩
        · exact ⟨some (v 0), Or.inl rfl, none, rfl, ⟨0, rfl⟩⟩
        · exact (hij rfl).elim
        · exact ⟨some (v 0), Or.inl rfl, some (v 1), Or.inl rfl, h01⟩
        · exact ⟨some b, Or.inr rfl, some c, Or.inr rfl, hbc⟩
        · exact ⟨some (v 0), Or.inl rfl, some (v 3), Or.inl rfl, h30.symm⟩
        · exact ⟨some (v 1), Or.inl rfl, none, rfl, ⟨1, rfl⟩⟩
        · exact ⟨some (v 1), Or.inl rfl, some (v 0), Or.inl rfl, h01.symm⟩
        · exact (hij rfl).elim
        · exact ⟨some (v 1), Or.inl rfl, some (v 2), Or.inl rfl, h12⟩
        · exact ⟨some p, Or.inr rfl, some q, Or.inr rfl, hpq⟩
        · exact ⟨some (v 2), Or.inl rfl, none, rfl, ⟨2, rfl⟩⟩
        · exact ⟨some c, Or.inr rfl, some b, Or.inr rfl, hbc.symm⟩
        · exact ⟨some (v 2), Or.inl rfl, some (v 1), Or.inl rfl, h12.symm⟩
        · exact (hij rfl).elim
        · exact ⟨some (v 2), Or.inl rfl, some (v 3), Or.inl rfl, h23⟩
        · exact ⟨some (v 3), Or.inl rfl, none, rfl, ⟨3, rfl⟩⟩
        · exact ⟨some (v 3), Or.inl rfl, some (v 0), Or.inl rfl, h30⟩
        · exact ⟨some q, Or.inr rfl, some p, Or.inr rfl, hpq.symm⟩
        · exact ⟨some (v 3), Or.inl rfl, some (v 2), Or.inl rfl, h23.symm⟩
        · exact (hij rfl).elim
    exact hW_star.not_isMinor_completeGraph_fin5 hK5

/-- **Grötzsch's Three-Color Theorem** (Grötzsch 1959): every finite triangle-free Wagner-planar
simple graph is `3`-colorable. -/
theorem IsWagnerPlanar.colorable_three_of_cliqueFree_proof {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) : G.Colorable 3 :=
  colorable_three_aux (Nat.card V) rfl hG hcf

end GrotzschColoring

end SimpleGraph
