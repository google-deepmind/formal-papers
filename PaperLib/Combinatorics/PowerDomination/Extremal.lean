module

public import PaperLib.Combinatorics.PowerDomination.ExtremalCut

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card

/-!
# Extremal Power Domination: The Zhao–Kang–Chang Theorem

This module proves the sharp upper bound `3 * γ_P(G) ≤ |V(G)|` and the complete characterization of
equality for finite connected simple graphs of order at least `3`, due to Zhao, Kang, and Chang
(2006): equality holds if and only if `G` belongs to the Zhao–Kang–Chang family
(`SimpleGraph.IsZKCGraph`) or is isomorphic to `K_{3,3}`.

## Main declarations

- `SimpleGraph.three_mul_powerDomNumber_le_natCard`: for any finite connected graph `G` with
  `3 ≤ Nat.card V`, `3 * G.powerDomNumber ≤ Nat.card V`.
- `SimpleGraph.three_mul_powerDomNumber_eq_natCard_iff`: for any finite connected graph `G` with
  `3 ≤ Nat.card V`, `3 * G.powerDomNumber = Nat.card V` if and only if `G.IsZKCGraph` or
  `Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))`.

## References

* Beth Bjorkman, Esther Conrad, *Introduction to Robust Power Domination*, arXiv:2305.13430
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

universe u

variable {V : Type u}

/-! ### Finite set and connectivity helpers -/

private lemma exists_two_of_ncard_eq_two {S : Set V} (hS : S.ncard = 2) :
    ∃ a b : V, a ≠ b ∧ S = {a, b} := by
  have hne0 : S.ncard ≠ 0 := by omega
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero hne0
  have h1 : (S \ {a}).ncard = 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem ha]
    omega
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp h1
  have hbmem : b ∈ S \ {a} := hb ▸ Set.mem_singleton b
  have hab : a ≠ b := fun h ↦ hbmem.2 (h ▸ rfl)
  refine ⟨a, b, hab, ?_⟩
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    by_cases hva : v = a
    · exact Or.inl hva
    · have hmem : v ∈ S \ {a} := ⟨hv, hva⟩
      rw [hb] at hmem
      exact Or.inr hmem
  · rintro (rfl | rfl)
    · exact ha
    · exact hbmem.1

private lemma not_connected_of_closed_proper {G : SimpleGraph V} {X : Set V}
    (hXne : X.Nonempty) (hXlt : X.ncard < Nat.card V)
    (hclosed : ∀ u ∈ X, ∀ w : V, G.Adj u w → w ∈ X) : ¬ G.Connected := by
  intro hconn
  obtain ⟨a, haX⟩ := hXne
  have hnot_univ : X ≠ Set.univ := by
    intro heq
    rw [heq, Set.ncard_univ] at hXlt
    exact Nat.lt_irrefl _ hXlt
  obtain ⟨b, hbX⟩ : ∃ b : V, b ∉ X := by
    by_contra hall
    push Not at hall
    exact hnot_univ (Set.eq_univ_of_forall hall)
  obtain ⟨p⟩ := hconn a b
  have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ X → y ∈ X := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons x z y hxz _ ih => exact fun hx ↦ ih (hclosed x hx z hxz)
  exact hbX (hwalk p haX)

private lemma exists_edge_leaving {G : SimpleGraph V} (hconn : G.Connected)
    {A B : Set V} (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B)
    (hBclosed : ∀ u ∈ B, ∀ w ∉ A, G.Adj u w → w ∈ B) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨p⟩ := hconn b₀ a₀
  have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ B → y ∈ A →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hx (Set.disjoint_left.mp hdisj hy)
    | @cons x z y hxz _ ih =>
      intro hx hy
      by_cases hzA : z ∈ A
      · exact ⟨z, hzA, x, hx, hxz.symm⟩
      · exact ih (hBclosed x hx z hzA hxz) hy
  exact hwalk p hb₀ ha₀

private lemma small_comp_subset_closure [Finite V] {G : SimpleGraph V} {A C S : Set V}
    (hC : G.zeroForcingStep C = C) (hAC : A ⊆ C) (hScard : S.ncard ≤ 2)
    (hSconn : (G.induce S).Connected) (hSclosed : ∀ u ∈ S, ∀ w ∉ A, G.Adj u w → w ∈ S)
    (hmeet : (S ∩ C).Nonempty) : S ⊆ C := by
  obtain ⟨s₁, hs₁S, hs₁C⟩ := hmeet
  intro s₂ hs₂S
  by_cases heq : s₂ = s₁
  · exact heq ▸ hs₁C
  · have hpair_sub : ({s₁, s₂} : Set V) ⊆ S := by
      rintro z (hz1 | hz2)
      · exact hz1 ▸ hs₁S
      · exact hz2 ▸ hs₂S
    have hpair_card : ({s₁, s₂} : Set V).ncard = 2 := Set.ncard_pair (Ne.symm heq)
    have hSeq : S = {s₁, s₂} :=
      (Set.eq_of_subset_of_ncard_le hpair_sub (by omega) (Set.toFinite S)).symm
    obtain ⟨p⟩ := hSconn ⟨s₁, hs₁S⟩ ⟨s₂, hs₂S⟩
    have hadj : G.Adj s₁ s₂ := by
      cases p with
      | nil => exact absurd rfl (Ne.symm heq)
      | @cons _ w _ hs₁w _ =>
        have hw_pair : w.val ∈ ({s₁, s₂} : Set V) := hSeq ▸ w.property
        rcases hw_pair with hw1 | hw2
        · exact absurd (hw1 ▸ hs₁w : G.Adj s₁ s₁) (G.loopless.irrefl s₁)
        · exact hw2 ▸ hs₁w
    refine mem_of_zeroForcingStep_eq hC hs₁C hadj (fun w hs₁w hws₂ ↦ ?_)
    by_contra hwC
    have hwA : w ∉ A := fun h ↦ hwC (hAC h)
    have hwS : w ∈ ({s₁, s₂} : Set V) := hSeq ▸ hSclosed s₁ hs₁S w hwA hs₁w
    rcases hwS with hw1 | hw2
    · exact G.loopless.irrefl s₁ (hw1 ▸ hs₁w)
    · exact hws₂ hw2

/-! ### Consequences of having no single-vertex ZKC cut (`¬ HasZKCCut`) -/

private def HasZKCCut (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (D : Set V) (smallComps largeComps : Set (Set V)),
    ({v} : Set V) ⊆ D ∧
    smallComps.PairwiseDisjoint id ∧
    ⋃ S ∈ smallComps, S = D \ {v} ∧
    (∀ S ∈ smallComps, S.Nonempty ∧ S.ncard ≤ 2 ∧ (G.induce S).Connected ∧
      ∀ u ∈ S, ∀ w ∉ ({v} : Set V), G.Adj u w → w ∈ S) ∧
    largeComps.PairwiseDisjoint id ∧
    ⋃ K ∈ largeComps, K = Dᶜ ∧
    (∀ K ∈ largeComps, 3 ≤ K.ncard ∧ (G.induce K).Connected ∧
      ∀ u ∈ K, ∀ w ∉ D, G.Adj u w → w ∈ K) ∧
    (∀ u ∈ D, ∀ w ∉ D, G.Adj u w → u ∈ ({v} : Set V)) ∧
    3 ≤ D.ncard

private lemma subset_small_of_closed_outside [Finite V] {G : SimpleGraph V}
    {v : V} {D : Set V} {largeComps : Set (Set V)}
    (hvD : v ∈ D) (hlarge_union : ⋃ K ∈ largeComps, K = Dᶜ)
    (hlarge_props : ∀ K ∈ largeComps, 3 ≤ K.ncard ∧ (G.induce K).Connected ∧
      ∀ u ∈ K, ∀ w ∉ D, G.Adj u w → w ∈ K)
    {X : Set V} (hvX : v ∉ X) (hX2 : X.ncard ≤ 2)
    (hXclosed : ∀ x ∈ X, ∀ w : V, w ≠ v → G.Adj x w → w ∈ X) :
    X ⊆ D \ {v} := by
  intro x hxX
  refine ⟨?_, fun hxv ↦ hvX (hxv ▸ hxX)⟩
  by_contra hxD
  have hx_union : x ∈ ⋃ K ∈ largeComps, K := hlarge_union.symm ▸ hxD
  rw [Set.mem_iUnion₂] at hx_union
  obtain ⟨K, hK, hxK⟩ := hx_union
  obtain ⟨hK3, hKconn, _⟩ := hlarge_props K hK
  have hKsub_Dc : K ⊆ Dᶜ := hlarge_union ▸ Set.subset_biUnion_of_mem (u := id) hK
  have hK_sub_X : K ⊆ X := by
    intro y hyK
    obtain ⟨p⟩ := hKconn ⟨x, hxK⟩ ⟨y, hyK⟩
    have hwalk : ∀ {a b : K} (q : (G.induce K).Walk a b), a.val ∈ X → b.val ∈ X := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a c b hac _ ih =>
        intro haX
        have hcv : c.val ≠ v := fun h ↦ hKsub_Dc c.property (h ▸ hvD)
        exact ih (hXclosed a.val haX c.val hcv hac)
    exact hwalk p hxX
  have hle := Set.ncard_le_ncard hK_sub_X (Set.toFinite X)
  omega

private lemma no_cut_ext_nbhd_ge_two [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hn7 : 7 ≤ Nat.card V) (hno_cut : ¬ HasZKCCut G) {y₁ y₂ : V} (hy₁₂ : y₁ ≠ y₂) :
    2 ≤ ((G.neighborSet y₁ ∪ G.neighborSet y₂) \ {y₁, y₂}).ncard := by
  set B := (G.neighborSet y₁ ∪ G.neighborSet y₂) \ ({y₁, y₂} : Set V)
  by_contra hlt2
  have hle1 : B.ncard ≤ 1 := by omega
  by_cases hB0 : B.ncard = 0
  · have hBempty : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp hB0
    have hclosed : ∀ u ∈ ({y₁, y₂} : Set V), ∀ w : V, G.Adj u w → w ∈ ({y₁, y₂} : Set V) := by
      rintro u (hu1 | hu2) w huw
      · by_contra hw
        have : w ∈ B := ⟨Or.inl (hu1 ▸ huw), hw⟩
        rw [hBempty] at this; exact this
      · by_contra hw
        have : w ∈ B := ⟨Or.inr (hu2 ▸ huw), hw⟩
        rw [hBempty] at this; exact this
    have hc2 : ({y₁, y₂} : Set V).ncard = 2 := Set.ncard_pair hy₁₂
    exact not_connected_of_closed_proper ⟨y₁, Or.inl rfl⟩ (by omega) hclosed hconn
  · have hB1 : B.ncard = 1 := by omega
    obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp hB1
    have hvB : v ∈ B := hv_eq ▸ Set.mem_singleton v
    have hv_not : v ∉ ({y₁, y₂} : Set V) := hvB.2
    obtain ⟨D, sm, lg, hvD, hsm_d, hsm_u, hsm_p, hlg_d, hlg_u, hlg_p, hcut⟩ :=
      exists_small_large_components G {v}
    have hD_le2 : D.ncard ≤ 2 := by
      by_contra hgt
      exact hno_cut ⟨v, D, sm, lg, hvD, hsm_d, hsm_u, hsm_p, hlg_d, hlg_u, hlg_p, hcut, by omega⟩
    have hpair_sub : ({y₁, y₂} : Set V) ⊆ D \ {v} := by
      refine subset_small_of_closed_outside (hvD rfl) hlg_u hlg_p hv_not
        (le_of_eq (Set.ncard_pair hy₁₂)) ?_
      rintro x (hx1 | hx2) w hwv hxw
      · by_contra hw
        have hwB : w ∈ B := ⟨Or.inl (hx1 ▸ hxw), hw⟩
        rw [hv_eq, Set.mem_singleton_iff] at hwB
        exact hwv hwB
      · by_contra hw
        have hwB : w ∈ B := ⟨Or.inr (hx2 ▸ hxw), hw⟩
        rw [hv_eq, Set.mem_singleton_iff] at hwB
        exact hwv hwB
    have hdiff_le : (D \ {v}).ncard ≤ 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (hvD rfl)), Set.ncard_singleton]; omega
    have hc2 : ({y₁, y₂} : Set V).ncard = 2 := Set.ncard_pair hy₁₂
    have hle := Set.ncard_le_ncard hpair_sub (Set.toFinite _)
    omega

/-! ### Branch 3: Degree-2 twin pair (`|B₀| = 2`) -/

private def HasDeg2Twins (G : SimpleGraph V) : Prop :=
  ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧
    G.neighborSet y₁ \ {y₂} = G.neighborSet y₂ \ {y₁} ∧
    (G.neighborSet y₁ \ {y₂}).ncard = 2

private lemma branch_deg2_twins [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hno_cut : ¬ HasZKCCut G) (htwins : HasDeg2Twins G)
    (hIH : ∀ K : Set V, 3 ≤ K.ncard → K.ncard < Nat.card V → (G.induce K).Connected →
      3 * (G.induce K).powerDomNumber ≤ K.ncard) :
    3 * G.powerDomNumber < Nat.card V := by
  obtain ⟨y₁, y₂, hy₁₂, hB_eq, hB2⟩ := htwins
  obtain ⟨u₁, u₂, hu₁₂, hBu_eq⟩ := exists_two_of_ncard_eq_two hB2
  have hu₁_y₁ : u₁ ∈ G.neighborSet y₁ \ {y₂} := hBu_eq ▸ Or.inl rfl
  have hu₂_y₁ : u₂ ∈ G.neighborSet y₁ \ {y₂} := hBu_eq ▸ Or.inr rfl
  have hu₁_y₂ : u₁ ∈ G.neighborSet y₂ \ {y₁} := hB_eq ▸ hu₁_y₁
  have hy₁u₁ : G.Adj u₁ y₁ := hu₁_y₁.1.symm
  have hy₂u₁ : G.Adj u₁ y₂ := hu₁_y₂.1.symm
  have hy₁u₂ : G.Adj u₂ y₁ := hu₂_y₁.1.symm
  have hu₁_ne_y₁ : u₁ ≠ y₁ := G.ne_of_adj hy₁u₁
  have hu₁_ne_y₂ : u₁ ≠ y₂ := G.ne_of_adj hy₂u₁
  have hu₂_ne_y₁ : u₂ ≠ y₁ := G.ne_of_adj hy₁u₂
  have hu₂_ne_y₂ : u₂ ≠ y₂ := hu₂_y₁.2
  let A : Set V := {u₁, u₂, y₁, y₂}
  have hA4 : A.ncard = 4 := by
    change ({u₁, u₂, y₁, y₂} : Set V).ncard = 4
    rw [Set.ncard_insert_of_notMem (by simp [hu₁₂, hu₁_ne_y₁, hu₁_ne_y₂]),
      Set.ncard_insert_of_notMem (by simp [hu₂_ne_y₁, hu₂_ne_y₂]),
      Set.ncard_pair hy₁₂]
  have hy₁_nb : ∀ w : V, G.Adj y₁ w → w ∈ A := by
    intro w hyw
    by_cases hwy₂ : w = y₂
    · exact Or.inr (Or.inr (Or.inr hwy₂))
    · have hwB : w ∈ G.neighborSet y₁ \ {y₂} := ⟨hyw, hwy₂⟩
      rw [hBu_eq] at hwB
      rcases hwB with hw1 | hw2
      · exact Or.inl hw1
      · exact Or.inr (Or.inl hw2)
  have hy₂_nb : ∀ w : V, G.Adj y₂ w → w ∈ A := by
    intro w hyw
    by_cases hwy₁ : w = y₁
    · exact Or.inr (Or.inr (Or.inl hwy₁))
    · have hwB : w ∈ G.neighborSet y₂ \ {y₁} := ⟨hyw, hwy₁⟩
      rw [← hB_eq, hBu_eq] at hwB
      rcases hwB with hw1 | hw2
      · exact Or.inl hw1
      · exact Or.inr (Or.inl hw2)
  have hA_cl : A ⊆ G.zeroForcingClosure (G.setClosedNeighborSet {u₁}) := by
    set C₀ := G.zeroForcingClosure (G.setClosedNeighborSet {u₁})
    have hC₀step : G.zeroForcingStep C₀ = C₀ := G.zeroForcingStep_zeroForcingClosure _
    have hu₁C₀ : u₁ ∈ C₀ :=
      subset_zeroForcingClosure G _ ((mem_setClosedNeighborSet G {u₁} u₁).mpr (Or.inl rfl))
    have hy₁C₀ : y₁ ∈ C₀ := subset_zeroForcingClosure G _
      ((mem_setClosedNeighborSet G {u₁} y₁).mpr (Or.inr ⟨u₁, rfl, hy₁u₁⟩))
    have hy₂C₀ : y₂ ∈ C₀ := subset_zeroForcingClosure G _
      ((mem_setClosedNeighborSet G {u₁} y₂).mpr (Or.inr ⟨u₁, rfl, hy₂u₁⟩))
    have hu₂C₀ : u₂ ∈ C₀ :=
      mem_of_zeroForcingStep_eq hC₀step hy₁C₀ hy₁u₂.symm (fun w hyw hwu₂ ↦ by
        rcases hy₁_nb w hyw with hw1 | hw2 | hw3 | hw4
        · exact hw1 ▸ hu₁C₀
        · exact absurd hw2 hwu₂
        · exact absurd (hw3 ▸ hyw) (G.loopless.irrefl y₁)
        · exact hw4 ▸ hy₂C₀)
    rintro z (hz1 | hz2 | hz3 | hz4)
    · exact hz1 ▸ hu₁C₀
    · exact hz2 ▸ hu₂C₀
    · exact hz3 ▸ hy₁C₀
    · exact hz4 ▸ hy₂C₀
  obtain ⟨D, sm, lg, hAD, _, hsm_u, hsm_p, hlg_d, hlg_u, hlg_p, hcut⟩ :=
    exists_small_large_components G A
  have hD_ge4 : 4 ≤ D.ncard := by
    have := Set.ncard_le_ncard hAD (Set.toFinite D); omega
  set C := G.zeroForcingClosure (G.setClosedNeighborSet {u₁} ∪ Dᶜ)
  have hCstep : G.zeroForcingStep C = C := G.zeroForcingStep_zeroForcingClosure _
  have hAC : A ⊆ C := hA_cl.trans (G.zeroForcingClosure_mono Set.subset_union_left)
  obtain ⟨D₂, sm₂, lg₂, hu₂D₂, hsm₂_d, hsm₂_u, hsm₂_p, hlg₂_d, hlg₂_u, hlg₂_p, hcut₂⟩ :=
    exists_small_large_components G {u₂}
  have hD₂_le2 : D₂.ncard ≤ 2 := by
    by_contra hgt
    exact hno_cut
      ⟨u₂, D₂, sm₂, lg₂, hu₂D₂, hsm₂_d, hsm₂_u, hsm₂_p, hlg₂_d, hlg₂_u, hlg₂_p, hcut₂, by omega⟩
  have hcompl_sub : Set.univ \ C ⊆ D₂ \ {u₂} := by
    intro x hx
    have hxC : x ∉ C := hx.2
    have hxD : x ∈ D := by
      by_contra hxDc
      exact hxC (subset_zeroForcingClosure G _ (Or.inr hxDc))
    have hxA : x ∉ A := fun h ↦ hxC (hAC h)
    have hx_sm : x ∈ ⋃ S ∈ sm, S := hsm_u.symm ▸ ⟨hxD, hxA⟩
    rw [Set.mem_iUnion₂] at hx_sm
    obtain ⟨S, hS, hxS⟩ := hx_sm
    obtain ⟨_, hScard, hSconn, hSclosed⟩ := hsm_p S hS
    have hS_disj_C : ∀ z ∈ S, z ∉ C :=
      fun z hzS hzC ↦ hxC (small_comp_subset_closure hCstep hAC hScard hSconn hSclosed
        ⟨z, hzS, hzC⟩ hxS)
    have hS_sub_Ac : S ⊆ Aᶜ := fun z hzS hzA ↦ hS_disj_C z hzS (hAC hzA)
    have hu₂S : u₂ ∉ S := fun h ↦ hS_sub_Ac h (Or.inr (Or.inl rfl))
    refine subset_small_of_closed_outside (hu₂D₂ rfl) hlg₂_u hlg₂_p hu₂S hScard
      (fun z hzS w hwu₂ hzw ↦ ?_) hxS
    by_contra hwS
    have hwA : w ∈ A := by
      by_contra hwA
      exact hwS (hSclosed z hzS w hwA hzw)
    rcases hwA with hw1 | hw2 | hw3 | hw4
    · exact hS_disj_C z hzS (subset_zeroForcingClosure G _ (Or.inl
        ((mem_setClosedNeighborSet G {u₁} z).mpr (Or.inr ⟨u₁, rfl, (hw1 ▸ hzw).symm⟩))))
    · exact hwu₂ hw2
    · exact hS_sub_Ac hzS (hy₁_nb z (hw3 ▸ hzw).symm)
    · exact hS_sub_Ac hzS (hy₂_nb z (hw4 ▸ hzw).symm)
  have hsub_sing : (Set.univ \ C).Subsingleton := by
    have hdiff_le1 : (D₂ \ {u₂}).ncard ≤ 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (hu₂D₂ rfl)), Set.ncard_singleton]; omega
    have hle1 : (Set.univ \ C).ncard ≤ 1 :=
      (Set.ncard_le_ncard hcompl_sub (Set.toFinite _)).trans hdiff_le1
    exact Set.ncard_le_one_iff_subsingleton.mp hle1
  have hC_univ : C = Set.univ := by
    have hzf := (isZeroForcingSet_iff _ _).mp
      (isZeroForcingSet_of_compl_subsingleton hconn ⟨u₁, hAC (Or.inl rfl)⟩ hsub_sing)
    rwa [G.zeroForcingClosure_idem] at hzf
  have hsplit : D.ncard + Dᶜ.ncard = Nat.card V := by
    have h := Set.ncard_union_eq disjoint_compl_right (Set.toFinite D) (Set.toFinite Dᶜ)
    rw [Set.union_compl_self, Set.ncard_univ] at h
    exact h.symm
  have hK_lt : ∀ K ∈ lg, K.ncard < Nat.card V := by
    intro K hK
    have hKsub : K ⊆ Dᶜ := hlg_u ▸ Set.subset_biUnion_of_mem (u := id) hK
    have hle := Set.ncard_le_ncard hKsub (Set.toFinite Dᶜ)
    omega
  have hD_sub_C : D ⊆ G.zeroForcingClosure (G.setClosedNeighborSet {u₁} ∪ Dᶜ) := by
    change D ⊆ C; rw [hC_univ]; exact Set.subset_univ _
  have hcut_res := (three_mul_powerDomNumber_le_of_cut (S_D := {u₁}) hcut hlg_d hlg_u
    (fun K hK ↦ (hlg_p K hK).2.2) hA_cl hD_sub_C
    (fun K hK ↦ hIH K (hlg_p K hK).1 (hK_lt K hK) (hlg_p K hK).2.1)).1
  have hSD1 : ({u₁} : Set V).ncard = 1 := Set.ncard_singleton u₁
  omega

/-! ### Branch 4: Maximum degree `Δ ≥ 3` with no single-vertex cut and no degree-2 twins -/

private lemma branch_max_deg_ge_three [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hn7 : 7 ≤ Nat.card V) (hno_cut : ¬ HasZKCCut G) (hno_twins : ¬ HasDeg2Twins G)
    (hex_deg3 : ∃ w : V, 3 ≤ (G.neighborSet w).ncard)
    (hIH : ∀ K : Set V, 3 ≤ K.ncard → K.ncard < Nat.card V → (G.induce K).Connected →
      3 * (G.induce K).powerDomNumber ≤ K.ncard) :
    3 * G.powerDomNumber < Nat.card V := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨v₀, hv₀_max⟩ : ∃ v₀ : V, ∀ w : V, (G.neighborSet w).ncard ≤ (G.neighborSet v₀).ncard :=
    Finite.exists_max fun w : V ↦ (G.neighborSet w).ncard
  set Δ := (G.neighborSet v₀).ncard
  have hΔ3 : 3 ≤ Δ := by
    obtain ⟨w, hw3⟩ := hex_deg3
    exact hw3.trans (hv₀_max w)
  let A₁ : Set V := G.zeroForcingClosure (G.setClosedNeighborSet {v₀})
  have hv₀_A₁ : v₀ ∈ A₁ :=
    subset_zeroForcingClosure G _ ((mem_setClosedNeighborSet G {v₀} v₀).mpr (Or.inl rfl))
  have hcn_sub_A₁ : G.closedNeighborSet v₀ ⊆ A₁ := by
    rw [← setClosedNeighborSet_singleton]
    exact subset_zeroForcingClosure G _
  have hcn_card : (G.closedNeighborSet v₀).ncard = Δ + 1 := by
    have h : G.closedNeighborSet v₀ = insert v₀ (G.neighborSet v₀) := by
      ext x; simp [mem_closedNeighborSet, mem_neighborSet]
    rw [h, Set.ncard_insert_of_notMem (by simp [mem_neighborSet]) (Set.toFinite _)]
  have hA₁_ge4 : 4 ≤ A₁.ncard := by
    have := Set.ncard_le_ncard hcn_sub_A₁ (Set.toFinite A₁); omega
  obtain ⟨D₁, sm₁, lg₁, hA₁D₁, hsm₁_d, hsm₁_u, hsm₁_p, hlg₁_d, hlg₁_u, hlg₁_p, hcut₁⟩ :=
    exists_small_large_components G A₁
  have hv₀_D₁ : v₀ ∈ D₁ := hA₁D₁ hv₀_A₁
  have hD₁_ge4 : 4 ≤ D₁.ncard :=
    hA₁_ge4.trans (Set.ncard_le_ncard hA₁D₁ (Set.toFinite D₁))
  let C_of : Set V → Set V := fun S ↦ G.zeroForcingClosure (G.setClosedNeighborSet S ∪ D₁ᶜ)
  have hC_mono : ∀ {S₁ S₂ : Set V}, S₁ ⊆ S₂ → C_of S₁ ⊆ C_of S₂ := by
    intro S₁ S₂ hsub
    refine G.zeroForcingClosure_mono (Set.union_subset_union_left _ fun x hx ↦ ?_)
    rw [mem_setClosedNeighborSet] at hx ⊢
    rcases hx with hx | ⟨u, hu, hux⟩
    · exact Or.inl (hsub hx)
    · exact Or.inr ⟨u, hsub hu, hux⟩
  have hA₁_sub_C : ∀ {S : Set V}, v₀ ∈ S → A₁ ⊆ C_of S :=
    fun hv ↦ (hC_mono (Set.singleton_subset_iff.mpr hv)).trans'
      (G.zeroForcingClosure_mono Set.subset_union_left)
  have hA₁_sub_zf : ∀ {S : Set V}, v₀ ∈ S → A₁ ⊆ G.zeroForcingClosure (G.setClosedNeighborSet S) :=
    fun hv ↦ G.zeroForcingClosure_mono (fun x hx ↦ by
      rw [mem_setClosedNeighborSet] at hx ⊢
      rcases hx with hx0 | ⟨u, hu0, hux⟩
      · exact Or.inl (Set.mem_singleton_iff.mp hx0 ▸ hv)
      · exact Or.inr ⟨v₀, hv, Set.mem_singleton_iff.mp hu0 ▸ hux⟩)
  let Good : Set V → Prop := fun S ↦
    S ⊆ D₁ ∧ v₀ ∈ S ∧ A₁.ncard + 3 * (S.ncard - 1) ≤ (C_of S ∩ D₁).ncard
  have hGood_init : Good {v₀} := by
    refine ⟨Set.singleton_subset_iff.mpr hv₀_D₁, rfl, ?_⟩
    rw [Set.ncard_singleton]
    have hsub : A₁ ⊆ C_of {v₀} ∩ D₁ := Set.subset_inter (hA₁_sub_C rfl) hA₁D₁
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  let GoodFin : Finset (Finset V) :=
    Finset.univ.filter (fun s : Finset V ↦ Good (s : Set V))
  have hGoodFin_ne : GoodFin.Nonempty := by
    refine ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa using hGood_init
  obtain ⟨s_max, hs_mem, hs_max⟩ := GoodFin.exists_max_image Finset.card hGoodFin_ne
  let S : Set V := (s_max : Set V)
  obtain ⟨hSD₁, hv₀S, hS_ineq⟩ : Good S := (Finset.mem_filter.mp hs_mem).2
  have hS_pos : 1 ≤ S.ncard :=
    Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hv₀S (Set.toFinite S))
  have hmax_S : ∀ S' : Set V, Good S' → S'.ncard ≤ S.ncard := by
    intro S' hS'
    have hmem : S'.toFinset ∈ GoodFin := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using hS'
    have hle := hs_max S'.toFinset hmem
    have hc1 : S.ncard = s_max.card := Set.ncard_coe_finset s_max
    have hc2 : S'.ncard = S'.toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    omega
  have hsplit : D₁.ncard + D₁ᶜ.ncard = Nat.card V := by
    have h := Set.ncard_union_eq disjoint_compl_right (Set.toFinite D₁) (Set.toFinite D₁ᶜ)
    rw [Set.union_compl_self, Set.ncard_univ] at h
    exact h.symm
  have hK_lt : ∀ K ∈ lg₁, K.ncard < Nat.card V := by
    intro K hK
    have hKsub : K ⊆ D₁ᶜ := hlg₁_u ▸ Set.subset_biUnion_of_mem (u := id) hK
    have hle := Set.ncard_le_ncard hKsub (Set.toFinite D₁ᶜ)
    omega
  set C := C_of S
  have hS_ineq_lin : A₁.ncard + 3 * S.ncard ≤ (C ∩ D₁).ncard + 3 := by
    change A₁.ncard + 3 * (S.ncard - 1) ≤ (C ∩ D₁).ncard at hS_ineq
    omega
  have hCstep : G.zeroForcingStep C = C := G.zeroForcingStep_zeroForcingClosure _
  have hA₁C : A₁ ⊆ C := hA₁_sub_C hv₀S
  have hDcC : D₁ᶜ ⊆ C := fun x hx ↦ subset_zeroForcingClosure G _ (Or.inr hx)
  set R := Set.univ \ C
  have hR_sub_diff : R ⊆ D₁ \ A₁ := by
    intro x hx
    refine ⟨?_, fun hxA ↦ hx.2 (hA₁C hxA)⟩
    by_contra hxDc
    exact hx.2 (hDcC hxDc)
  by_cases hR_empty : R = ∅
  · have hC_univ : C = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      by_contra hx
      have : x ∈ R := ⟨trivial, hx⟩
      rw [hR_empty] at this; exact this
    have hCD₁ : (C ∩ D₁).ncard = D₁.ncard := by rw [hC_univ, Set.univ_inter]
    have hD₁_sub_C : D₁ ⊆ G.zeroForcingClosure (G.setClosedNeighborSet S ∪ D₁ᶜ) := by
      change D₁ ⊆ C; rw [hC_univ]; exact Set.subset_univ _
    have hcut_res := (three_mul_powerDomNumber_le_of_cut (S_D := S) hcut₁ hlg₁_d hlg₁_u
      (fun K hK ↦ (hlg₁_p K hK).2.2) (hA₁_sub_zf hv₀S) hD₁_sub_C
      (fun K hK ↦ hIH K (hlg₁_p K hK).1 (hK_lt K hK) (hlg₁_p K hK).2.1)).1
    omega
  · have hR_ne : R.Nonempty := Set.ne_empty_iff_nonempty.mp hR_empty
    have hgain_le2 : ∀ x ∈ D₁ \ S, (C_of (insert x S) ∩ R).ncard ≤ 2 := by
      intro x hx
      by_contra hgt
      have hge3 : 3 ≤ (C_of (insert x S) ∩ R).ncard := by omega
      have hGood' : Good (insert x S) := by
        refine ⟨Set.insert_subset hx.1 hSD₁, Set.mem_insert_of_mem x hv₀S, ?_⟩
        have hcS' : (insert x S).ncard = S.ncard + 1 :=
          Set.ncard_insert_of_notMem hx.2 (Set.toFinite S)
        have hpart : C_of (insert x S) ∩ D₁ = (C ∩ D₁) ∪ (C_of (insert x S) ∩ R) := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_union, R, Set.mem_sdiff, Set.mem_univ, true_and]
          constructor
          · intro ⟨hzC', hzD₁⟩
            by_cases hzC : z ∈ C
            · exact Or.inl ⟨hzC, hzD₁⟩
            · exact Or.inr ⟨hzC', hzC⟩
          · rintro (⟨hzC, hzD₁⟩ | ⟨hzC', hzR⟩)
            · exact ⟨hC_mono (Set.subset_insert x S) hzC, hzD₁⟩
            · exact ⟨hzC', (hR_sub_diff ⟨trivial, hzR⟩).1⟩
        have hdisj_part : Disjoint (C ∩ D₁) (C_of (insert x S) ∩ R) := by
          rw [Set.disjoint_left]
          intro z hz1 hz2
          exact hz2.2.2 hz1.1
        have hcard_part := Set.ncard_union_eq hdisj_part (Set.toFinite _) (Set.toFinite _)
        rw [← hpart] at hcard_part
        omega
      have hle := hmax_S (insert x S) hGood'
      have hcS' := Set.ncard_insert_of_notMem hx.2 (Set.toFinite S)
      omega
    have hsm_all_or : ∀ (S' : Set V), v₀ ∈ S' → ∀ T ∈ sm₁,
        (T ∩ C_of S').Nonempty → T ⊆ C_of S' := by
      intro S' hv₀S' T hT hmeet
      exact small_comp_subset_closure (G.zeroForcingStep_zeroForcingClosure _)
        (hA₁_sub_C hv₀S') (hsm₁_p T hT).2.1 (hsm₁_p T hT).2.2.1 (hsm₁_p T hT).2.2.2 hmeet
    have hsm_of_R : ∀ y ∈ R, ∃ T ∈ sm₁, y ∈ T ∧ T ⊆ R := by
      intro y hyR
      have hy_sm : y ∈ ⋃ T ∈ sm₁, T := hsm₁_u.symm ▸ hR_sub_diff hyR
      rw [Set.mem_iUnion₂] at hy_sm
      obtain ⟨T, hT, hyT⟩ := hy_sm
      refine ⟨T, hT, hyT, fun z hzT ↦ ⟨trivial, fun hzC ↦ ?_⟩⟩
      exact hyR.2 (hsm_all_or S hv₀S T hT ⟨z, hzT, hzC⟩ hyT)
    have hA₁_deg_R : ∀ u ∈ A₁, (G.neighborSet u ∩ R).Nonempty →
        u ∈ D₁ \ S ∧ (G.neighborSet u ∩ R).ncard = 2 := by
      intro u huA₁ ⟨y, hyu, hyR⟩
      have hu_notS : u ∉ S := fun huS ↦ hyR.2 (subset_zeroForcingClosure G _ (Or.inl
        ((mem_setClosedNeighborSet G S y).mpr (Or.inr ⟨u, huS, hyu⟩))))
      have huDS : u ∈ D₁ \ S := ⟨hA₁D₁ huA₁, hu_notS⟩
      refine ⟨huDS, ?_⟩
      have hsub_gain : G.neighborSet u ∩ R ⊆ C_of (insert u S) ∩ R := by
        intro z ⟨huz, hzR⟩
        refine ⟨subset_zeroForcingClosure G _ (Or.inl ?_), hzR⟩
        exact (mem_setClosedNeighborSet G (insert u S) z).mpr (Or.inr ⟨u, Or.inl rfl, huz⟩)
      have hle2 : (G.neighborSet u ∩ R).ncard ≤ 2 :=
        (Set.ncard_le_ncard hsub_gain (Set.toFinite _)).trans (hgain_le2 u huDS)
      have hne1 : (G.neighborSet u ∩ R).ncard ≠ 1 := by
        intro hc1
        obtain ⟨z₀, hz₀_eq⟩ := Set.ncard_eq_one.mp hc1
        have hy_z₀ : y = z₀ := Set.mem_singleton_iff.mp (hz₀_eq ▸ ⟨hyu, hyR⟩)
        subst hy_z₀
        have hyC : y ∈ C := mem_of_zeroForcingStep_eq hCstep (hA₁C huA₁) hyu
          (fun w huw hwy ↦ by
            by_contra hwC
            have hw_mem : w ∈ G.neighborSet u ∩ R := ⟨huw, ⟨trivial, hwC⟩⟩
            rw [hz₀_eq, Set.mem_singleton_iff] at hw_mem
            exact hwy hw_mem)
        exact hyR.2 hyC
      have hpos : 1 ≤ (G.neighborSet u ∩ R).ncard :=
        Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem ⟨hyu, hyR⟩ (Set.toFinite _))
      omega
    have hR_meets_A₁ : ∀ y ∈ R, (G.neighborSet y ∩ A₁).Nonempty := by
      intro y hyR
      by_contra hno
      have hno' : ∀ u ∈ A₁, ¬ G.Adj y u := fun u hu hyu ↦ hno ⟨u, hyu, hu⟩
      obtain ⟨T, hT, hyT, hTR⟩ := hsm_of_R y hyR
      obtain ⟨hTne, _, _, hTclosed⟩ := hsm₁_p T hT
      have hTdisj : Disjoint A₁ T := by
        rw [Set.disjoint_left]
        intro a haA haT
        exact (hR_sub_diff (hTR haT)).2 haA
      obtain ⟨u, huA₁, z, hzT, huz⟩ :=
        exists_edge_leaving hconn ⟨v₀, hv₀_A₁⟩ hTne hTdisj hTclosed
      have hzy : z ≠ y := fun h ↦ hno' u huA₁ (h ▸ huz.symm)
      have hzR : z ∈ R := hTR hzT
      obtain ⟨huDS, hc2⟩ := hA₁_deg_R u huA₁ ⟨z, huz, hzR⟩
      obtain ⟨a, b, hab, hab_eq⟩ := exists_two_of_ncard_eq_two hc2
      obtain ⟨w, hw_mem, hwu_ne_z⟩ : ∃ w ∈ G.neighborSet u ∩ R, w ≠ z := by
        by_cases hza : z = a
        · exact ⟨b, hab_eq ▸ Or.inr rfl, hza ▸ hab.symm⟩
        · exact ⟨a, hab_eq ▸ Or.inl rfl, Ne.symm hza⟩
      have hwy : w ≠ y := fun h ↦ hno' u huA₁ (h ▸ hw_mem.1.symm)
      have hzC' : z ∈ C_of (insert u S) := subset_zeroForcingClosure G _ (Or.inl
        ((mem_setClosedNeighborSet G (insert u S) z).mpr (Or.inr ⟨u, Or.inl rfl, huz⟩)))
      have hwC' : w ∈ C_of (insert u S) := subset_zeroForcingClosure G _ (Or.inl
        ((mem_setClosedNeighborSet G (insert u S) w).mpr (Or.inr ⟨u, Or.inl rfl, hw_mem.1⟩)))
      have hyC' : y ∈ C_of (insert u S) :=
        hsm_all_or (insert u S) (Set.mem_insert_of_mem u hv₀S) T hT ⟨z, hzT, hzC'⟩ hyT
      have h3_sub : ({y, z, w} : Set V) ⊆ C_of (insert u S) ∩ R := by
        rintro t (ht1 | ht2 | ht3)
        · exact ht1 ▸ ⟨hyC', hyR⟩
        · exact ht2 ▸ ⟨hzC', hzR⟩
        · exact ht3 ▸ ⟨hwC', hw_mem.2⟩
      have hc3 : ({y, z, w} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hzy.symm, hwy.symm]),
          Set.ncard_pair hwu_ne_z.symm]
      have hle := (Set.ncard_le_ncard h3_sub (Set.toFinite _)).trans (hgain_le2 u huDS)
      omega
    have hR_notS : ∀ y ∈ R, y ∈ D₁ \ S := fun y hyR ↦
      ⟨(hR_sub_diff hyR).1, fun hyS ↦
        hyR.2 (subset_zeroForcingClosure G _ (Or.inl
          ((mem_setClosedNeighborSet G S y).mpr (Or.inl hyS))))⟩
    have hpartner : ∀ y ∈ R, ∃ y' ∈ R, y' ≠ y ∧
        C_of (insert y S) ∩ R = {y, y'} ∧
        (∀ u ∈ G.neighborSet y ∩ A₁, G.neighborSet u ∩ R = {y, y'} ∧
          C_of (insert u S) ∩ R = {y, y'}) ∧
        G.neighborSet y \ {y'} = G.neighborSet y ∩ A₁ := by
      intro y hyR
      obtain ⟨u₀, hu₀y, hu₀A₁⟩ := hR_meets_A₁ y hyR
      obtain ⟨hu₀DS, hu₀c2⟩ := hA₁_deg_R u₀ hu₀A₁ ⟨y, hu₀y.symm, hyR⟩
      obtain ⟨a, b, hab, hab_eq⟩ := exists_two_of_ncard_eq_two hu₀c2
      have hy_ab : y = a ∨ y = b := by
        have : y ∈ G.neighborSet u₀ ∩ R := ⟨hu₀y.symm, hyR⟩
        rwa [hab_eq] at this
      obtain ⟨y', hy'y, hpair_u₀⟩ : ∃ y' : V, y' ≠ y ∧ G.neighborSet u₀ ∩ R = {y, y'} := by
        rcases hy_ab with hya | hyb
        · exact ⟨b, hya ▸ hab.symm, hya ▸ hab_eq⟩
        · exact ⟨a, hyb ▸ hab, by rw [hyb, Set.pair_comm]; exact hab_eq⟩
      have hy'_mem : y' ∈ G.neighborSet u₀ ∩ R := hpair_u₀ ▸ Or.inr rfl
      have hy'R : y' ∈ R := hy'_mem.2
      have hyDS := hR_notS y hyR
      have hy_in_Cy : y ∈ C_of (insert y S) := subset_zeroForcingClosure G _ (Or.inl
        ((mem_setClosedNeighborSet G (insert y S) y).mpr (Or.inl (Or.inl rfl))))
      have hy'_in_Cy : y' ∈ C_of (insert y S) := by
        refine mem_of_zeroForcingStep_eq (G.zeroForcingStep_zeroForcingClosure _)
          (hA₁_sub_C (Set.mem_insert_of_mem y hv₀S) hu₀A₁) hy'_mem.1 (fun w hu₀w hwy' ↦ ?_)
        by_cases hwC : w ∈ C
        · exact hC_mono (Set.subset_insert y S) hwC
        · have hw_in : w ∈ G.neighborSet u₀ ∩ R := ⟨hu₀w, ⟨trivial, hwC⟩⟩
          rw [hpair_u₀] at hw_in
          rcases hw_in with hwy | hw_y'
          · exact hwy ▸ hy_in_Cy
          · exact absurd hw_y' hwy'
      have hCy_eq : C_of (insert y S) ∩ R = {y, y'} := by
        have hsub : ({y, y'} : Set V) ⊆ C_of (insert y S) ∩ R := by
          rintro z (hz1 | hz2)
          · rw [hz1]; exact ⟨hy_in_Cy, hyR⟩
          · rw [hz2]; exact ⟨hy'_in_Cy, hy'R⟩
        exact (Set.eq_of_subset_of_ncard_le hsub
          (by rw [Set.ncard_pair hy'y.symm]; exact hgain_le2 y hyDS) (Set.toFinite _)).symm
      have hforall_u : ∀ u ∈ G.neighborSet y ∩ A₁,
          G.neighborSet u ∩ R = {y, y'} ∧ C_of (insert u S) ∩ R = {y, y'} := by
        intro u ⟨hyu, huA₁⟩
        obtain ⟨huDS, huc2⟩ := hA₁_deg_R u huA₁ ⟨y, hyu.symm, hyR⟩
        obtain ⟨c, d, hcd, hcd_eq⟩ := exists_two_of_ncard_eq_two huc2
        have hy_cd : y = c ∨ y = d := by
          have : y ∈ G.neighborSet u ∩ R := ⟨hyu.symm, hyR⟩
          rwa [hcd_eq] at this
        obtain ⟨z, hzy, hpair_u⟩ : ∃ z : V, z ≠ y ∧ G.neighborSet u ∩ R = {y, z} := by
          rcases hy_cd with hyc | hyd
          · exact ⟨d, hyc ▸ hcd.symm, hyc ▸ hcd_eq⟩
          · exact ⟨c, hyd ▸ hcd, by rw [hyd, Set.pair_comm]; exact hcd_eq⟩
        have hz_mem : z ∈ G.neighborSet u ∩ R := hpair_u ▸ Or.inr rfl
        have hz_in_Cy : z ∈ C_of (insert y S) := by
          refine mem_of_zeroForcingStep_eq (G.zeroForcingStep_zeroForcingClosure _)
            (hA₁_sub_C (Set.mem_insert_of_mem y hv₀S) huA₁) hz_mem.1 (fun w huw hwz ↦ ?_)
          by_cases hwC : w ∈ C
          · exact hC_mono (Set.subset_insert y S) hwC
          · have hw_in : w ∈ G.neighborSet u ∩ R := ⟨huw, ⟨trivial, hwC⟩⟩
            rw [hpair_u] at hw_in
            rcases hw_in with hwy | hw_z
            · exact hwy ▸ hy_in_Cy
            · exact absurd hw_z hwz
        have hz_pair : z ∈ ({y, y'} : Set V) := hCy_eq ▸ ⟨hz_in_Cy, hz_mem.2⟩
        have hzy' : z = y' := hz_pair.resolve_left hzy
        subst hzy'
        refine ⟨hpair_u, ?_⟩
        have hsub : ({y, z} : Set V) ⊆ C_of (insert u S) ∩ R := by
          have hsub' : G.neighborSet u ∩ R ⊆ C_of (insert u S) ∩ R := fun t ⟨hut, htR⟩ ↦
            ⟨subset_zeroForcingClosure G _ (Or.inl ((mem_setClosedNeighborSet G (insert u S) t).mpr
              (Or.inr ⟨u, Or.inl rfl, hut⟩))), htR⟩
          rwa [hpair_u] at hsub'
        exact (Set.eq_of_subset_of_ncard_le hsub
          (by rw [Set.ncard_pair hzy.symm]; exact hgain_le2 u huDS) (Set.toFinite _)).symm
      have hCu₀_eq : C_of (insert u₀ S) ∩ R = {y, y'} := (hforall_u u₀ ⟨hu₀y, hu₀A₁⟩).2
      obtain ⟨T, hT, hyT, hTR⟩ := hsm_of_R y hyR
      have hT_sub_pair : T ⊆ {y, y'} := by
        have hyCu₀_mem : y ∈ C_of (insert u₀ S) ∩ R := hCu₀_eq.symm ▸ Or.inl rfl
        have hTCu₀ := hsm_all_or (insert u₀ S) (Set.mem_insert_of_mem u₀ hv₀S) T hT
          ⟨y, hyT, hyCu₀_mem.1⟩
        exact hCu₀_eq ▸ Set.subset_inter hTCu₀ hTR
      have hnb_y : G.neighborSet y \ {y'} = G.neighborSet y ∩ A₁ := by
        ext w
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff]
        constructor
        · rintro ⟨hyw, hwy'⟩
          refine ⟨hyw, ?_⟩
          by_contra hwA₁
          have hwT := (hsm₁_p T hT).2.2.2 y hyT w hwA₁ hyw
          rcases hT_sub_pair hwT with hwy | hw_y'
          · exact G.loopless.irrefl y (hwy ▸ hyw)
          · exact hwy' hw_y'
        · rintro ⟨hyw, hwA₁⟩
          exact ⟨hyw, fun hwy' ↦ (hR_sub_diff hy'R).2 (hwy' ▸ hwA₁)⟩
      exact ⟨y', hy'R, hy'y, hCy_eq, hforall_u, hnb_y⟩
    let π : V → V := fun y ↦ if hy : y ∈ R then (hpartner y hy).choose else y
    have hπ_spec : ∀ y ∈ R, π y ∈ R ∧ π y ≠ y ∧
        C_of (insert y S) ∩ R = {y, π y} ∧
        (∀ u ∈ G.neighborSet y ∩ A₁, G.neighborSet u ∩ R = {y, π y}) ∧
        G.neighborSet y \ {π y} = G.neighborSet y ∩ A₁ := by
      intro y hy
      simp only [π, hy, ↓reduceDIte]
      obtain ⟨h1, h2, h3, h4, h5⟩ := (hpartner y hy).choose_spec
      exact ⟨h1, h2, h3, fun u hu ↦ (h4 u hu).1, h5⟩
    have hπ_invol : ∀ y ∈ R, π (π y) = y ∧
        G.neighborSet y ∩ A₁ = G.neighborSet (π y) ∩ A₁ := by
      intro y hyR
      obtain ⟨hπR, hπne, _, hπu, _⟩ := hπ_spec y hyR
      obtain ⟨u₀, hu₀y, hu₀A₁⟩ := hR_meets_A₁ y hyR
      have hu₀_pair := hπu u₀ ⟨hu₀y, hu₀A₁⟩
      have hπ_in_u₀ : π y ∈ G.neighborSet u₀ ∩ R := hu₀_pair ▸ Or.inr rfl
      obtain ⟨_, _, _, hπ2u, _⟩ := hπ_spec (π y) hπR
      have hu₀_pair2 := hπ2u u₀ ⟨hπ_in_u₀.1.symm, hu₀A₁⟩
      have hpairs_eq : ({y, π y} : Set V) = {π y, π (π y)} := hu₀_pair.symm.trans hu₀_pair2
      have hy_in2 : y ∈ ({π y, π (π y)} : Set V) := hpairs_eq ▸ Or.inl rfl
      have hinv : π (π y) = y := (hy_in2.resolve_left hπne.symm).symm
      refine ⟨hinv, ?_⟩
      ext u
      simp only [Set.mem_inter_iff]
      constructor
      · intro ⟨hyu, huA₁⟩
        have hmem : π y ∈ G.neighborSet u ∩ R := (hπu u ⟨hyu, huA₁⟩) ▸ Or.inr rfl
        exact ⟨hmem.1.symm, huA₁⟩
      · intro ⟨hπyu, huA₁⟩
        have hmem : π (π y) ∈ G.neighborSet u ∩ R := (hπ2u u ⟨hπyu, huA₁⟩) ▸ Or.inr rfl
        rw [hinv] at hmem
        exact ⟨hmem.1.symm, huA₁⟩
    let B_of : V → Set V := fun y ↦ G.neighborSet y ∩ A₁
    have hB_ge3 : ∀ y ∈ R, 3 ≤ (B_of y).ncard := by
      intro y hyR
      obtain ⟨hπR, hπne, _, _, hnb_y⟩ := hπ_spec y hyR
      obtain ⟨hinv, hB_symm⟩ := hπ_invol y hyR
      obtain ⟨_, _, _, _, hnb_π⟩ := hπ_spec (π y) hπR
      rw [hinv] at hnb_π
      have htwin_eq : G.neighborSet y \ {π y} = G.neighborSet (π y) \ {y} :=
        hnb_y.trans (hB_symm.trans hnb_π.symm)
      have hext_eq : (G.neighborSet y ∪ G.neighborSet (π y)) \ {y, π y} = B_of y := by
        ext w
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        have h1 : w ∈ G.neighborSet y ∧ w ≠ π y ↔ w ∈ B_of y := by
          change w ∈ G.neighborSet y \ {π y} ↔ w ∈ G.neighborSet y ∩ A₁; rw [hnb_y]
        have h2 : w ∈ G.neighborSet (π y) ∧ w ≠ y ↔ w ∈ B_of y := by
          change w ∈ G.neighborSet (π y) \ {y} ↔ w ∈ G.neighborSet y ∩ A₁
          rw [← htwin_eq, hnb_y]
        constructor
        · rintro ⟨hw_or, hwy, hwπ⟩
          rcases hw_or with hwy_adj | hwπ_adj
          · exact h1.mp ⟨hwy_adj, hwπ⟩
          · exact h2.mp ⟨hwπ_adj, hwy⟩
        · intro hwB
          exact ⟨Or.inl (h1.mpr hwB).1, fun h ↦ G.loopless.irrefl y (h ▸ hwB.1), (h1.mpr hwB).2⟩
      have hge2 := no_cut_ext_nbhd_ge_two hconn hn7 hno_cut hπne.symm
      rw [hext_eq] at hge2
      have hne2 : (B_of y).ncard ≠ 2 := by
        intro hc2
        exact hno_twins ⟨y, π y, hπne.symm, htwin_eq, hnb_y.symm ▸ hc2⟩
      omega
    have hv₀_not_B : ∀ y ∈ R, v₀ ∉ B_of y := by
      intro y hyR ⟨hyv₀, _⟩
      exact (hR_sub_diff hyR).2 (hcn_sub_A₁ ((mem_closedNeighborSet G v₀ y).mpr (Or.inr hyv₀.symm)))
    have hB_disj : ∀ y ∈ R, ∀ z ∈ R, z ≠ y → z ≠ π y → Disjoint (B_of y) (B_of z) := by
      intro y hyR z hzR hzy hzπ
      rw [Set.disjoint_left]
      intro u ⟨hyu, huA₁⟩ ⟨hzu, _⟩
      have hpair := (hπ_spec y hyR).2.2.2.1 u ⟨hyu, huA₁⟩
      have hz_in : z ∈ G.neighborSet u ∩ R := ⟨hzu.symm, hzR⟩
      rw [hpair] at hz_in
      rcases hz_in with h1 | h2
      · exact hzy h1
      · exact hzπ h2
    have hpart_ind : ∀ k : ℕ, ∀ Q : Set V, Q.ncard = k → Q ⊆ R → (∀ y ∈ Q, π y ∈ Q) →
        ∃ Y ⊆ Q, Q.ncard = 2 * Y.ncard ∧ Q ⊆ C_of (S ∪ Y) ∧
          3 * Y.ncard ≤ (⋃ y ∈ Q, B_of y).ncard := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro Q hQk hQR hQπ
        by_cases hQ_empty : Q = ∅
        · subst hQ_empty
          exact ⟨∅, Set.Subset.rfl, by simp, Set.empty_subset _, by simp⟩
        · obtain ⟨y, hyQ⟩ := Set.ne_empty_iff_nonempty.mp hQ_empty
          have hyR : y ∈ R := hQR hyQ
          have hπQ : π y ∈ Q := hQπ y hyQ
          obtain ⟨hπR, hπne, hCy_eq, _, _⟩ := hπ_spec y hyR
          obtain ⟨hinv, hB_symm⟩ := hπ_invol y hyR
          let Q' : Set V := Q \ {y, π y}
          have hpair_sub_Q : ({y, π y} : Set V) ⊆ Q := by
            rintro t (ht1 | ht2)
            · exact ht1 ▸ hyQ
            · exact ht2 ▸ hπQ
          have hQ'_card : Q'.ncard + 2 = k := by
            have hsdiff : Q'.ncard = Q.ncard - ({y, π y} : Set V).ncard :=
              Set.ncard_sdiff hpair_sub_Q
            have hle := Set.ncard_le_ncard hpair_sub_Q (Set.toFinite Q)
            have hc2 : ({y, π y} : Set V).ncard = 2 := Set.ncard_pair hπne.symm
            rw [hc2] at hsdiff hle
            omega
          have hQ'π : ∀ z ∈ Q', π z ∈ Q' := by
            intro z ⟨hzQ, hz_not⟩
            refine ⟨hQπ z hzQ, ?_⟩
            rintro (h1 | h2)
            · have : π (π z) = π y := congrArg π h1
              rw [(hπ_invol z (hQR hzQ)).1] at this
              exact hz_not (Or.inr this)
            · have : π (π z) = π (π y) := congrArg π h2
              rw [(hπ_invol z (hQR hzQ)).1, hinv] at this
              exact hz_not (Or.inl this)
          obtain ⟨Y', hY'Q', hQ'Y', hQ'C, hY'B⟩ :=
            ih Q'.ncard (by omega) Q' rfl (Set.sdiff_subset.trans hQR) hQ'π
          let Y : Set V := insert y Y'
          have hy_not_Y' : y ∉ Y' := fun h ↦ (hY'Q' h).2 (Or.inl rfl)
          have hY_card : Y.ncard = Y'.ncard + 1 :=
            Set.ncard_insert_of_notMem hy_not_Y' (Set.toFinite Y')
          refine ⟨Y, Set.insert_subset hyQ (hY'Q'.trans Set.sdiff_subset), by omega, ?_, ?_⟩
          · intro z hzQ
            by_cases hz_pair : z ∈ ({y, π y} : Set V)
            · have hzCy : z ∈ C_of (insert y S) := (hCy_eq ▸ hz_pair).1
              exact hC_mono (by intro t ht; rcases ht with rfl | htS
                                · exact Or.inr (Or.inl rfl)
                                · exact Or.inl htS) hzCy
            · exact hC_mono (Set.union_subset_union_right S (Set.subset_insert y Y'))
                (hQ'C ⟨hzQ, hz_pair⟩)
          · have hunion_split : (⋃ z ∈ Q, B_of z) = B_of y ∪ (⋃ z ∈ Q', B_of z) := by
              ext u
              simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
              constructor
              · rintro ⟨z, hzQ, huB⟩
                by_cases hz_pair : z ∈ ({y, π y} : Set V)
                · rcases hz_pair with hz1 | hz2
                  · exact Or.inl (hz1 ▸ huB)
                  · change u ∈ G.neighborSet z ∩ A₁ at huB
                    rw [hz2, ← hB_symm] at huB
                    exact Or.inl huB
                · exact Or.inr ⟨z, ⟨hzQ, hz_pair⟩, huB⟩
              · rintro (huB | ⟨z, hzQ', huB⟩)
                · exact ⟨y, hyQ, huB⟩
                · exact ⟨z, hzQ'.1, huB⟩
            have hdisj_B : Disjoint (B_of y) (⋃ z ∈ Q', B_of z) := by
              rw [Set.disjoint_iUnion₂_right]
              intro z ⟨hzQ, hz_not⟩
              exact hB_disj y hyR z (hQR hzQ)
                (fun h ↦ hz_not (Or.inl h)) (fun h ↦ hz_not (Or.inr h))
            rw [hunion_split, Set.ncard_union_eq hdisj_B (Set.toFinite _) (Set.toFinite _)]
            have h3 := hB_ge3 y hyR
            omega
    obtain ⟨Y, hYR, hR_card, hRC, hYB⟩ :=
      hpart_ind R.ncard R rfl Set.Subset.rfl (fun y hy ↦ (hπ_spec y hy).1)
    set m := Y.ncard
    have hm_pos : 1 ≤ m := by
      have hR_pos : 1 ≤ R.ncard :=
        Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hR_ne.some_mem (Set.toFinite R))
      omega
    have hB_sub_A₁ : (⋃ y ∈ R, B_of y) ⊆ A₁ \ {v₀} := by
      rintro u hu
      rw [Set.mem_iUnion₂] at hu
      obtain ⟨y, hyR, hyu⟩ := hu
      exact ⟨hyu.2, fun huv₀ ↦ hv₀_not_B y hyR (huv₀ ▸ hyu)⟩
    have hA₁_ge_3m1 : 3 * m + 1 ≤ A₁.ncard := by
      have hle := Set.ncard_le_ncard hB_sub_A₁ (Set.toFinite _)
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hv₀_A₁), Set.ncard_singleton] at hle
      omega
    let S_fin : Set V := S ∪ Y
    have hdisj_SY : Disjoint S Y := by
      rw [Set.disjoint_left]
      intro x hxS hxY
      exact (hR_notS x (hYR hxY)).2 hxS
    have hSfin_card : S_fin.ncard = S.ncard + m :=
      Set.ncard_union_eq hdisj_SY (Set.toFinite S) (Set.toFinite Y)
    have hCfin_univ : C_of S_fin = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      by_cases hxC : x ∈ C
      · exact hC_mono Set.subset_union_left hxC
      · exact hRC ⟨trivial, hxC⟩
    have hD₁_split : D₁.ncard = (C ∩ D₁).ncard + R.ncard := by
      have hpart : D₁ = (C ∩ D₁) ∪ R := by
        ext x
        simp only [Set.mem_union, Set.mem_inter_iff, R, Set.mem_sdiff, Set.mem_univ, true_and]
        constructor
        · intro hxD₁
          by_cases hxC : x ∈ C
          · exact Or.inl ⟨hxC, hxD₁⟩
          · exact Or.inr hxC
        · rintro (⟨_, hxD₁⟩ | hxR)
          · exact hxD₁
          · exact (hR_sub_diff ⟨trivial, hxR⟩).1
      have hdisj_CR : Disjoint (C ∩ D₁) R := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        exact hx2.2 hx1.1
      have hc := Set.ncard_union_eq hdisj_CR (Set.toFinite _) (Set.toFinite _)
      rwa [← hpart] at hc
    by_cases hcase_strict : 2 ≤ m ∨ 5 ≤ A₁.ncard
    · have hSfin_lt_D₁ : 3 * S_fin.ncard < D₁.ncard := by omega
      have hD₁_sub_Cfin : D₁ ⊆ G.zeroForcingClosure (G.setClosedNeighborSet S_fin ∪ D₁ᶜ) := by
        change D₁ ⊆ C_of S_fin; rw [hCfin_univ]; exact Set.subset_univ _
      have hcut_res := (three_mul_powerDomNumber_le_of_cut (S_D := S_fin) hcut₁ hlg₁_d hlg₁_u
        (fun K hK ↦ (hlg₁_p K hK).2.2) (hA₁_sub_zf (Or.inl hv₀S)) hD₁_sub_Cfin
        (fun K hK ↦ hIH K (hlg₁_p K hK).1 (hK_lt K hK) (hlg₁_p K hK).2.1)).1
      omega
    · exfalso
      have hm1 : m = 1 := by omega
      have hA₁_eq4 : A₁.ncard = 4 := by omega
      have hΔ_eq3 : Δ = 3 := by
        have := Set.ncard_le_ncard hcn_sub_A₁ (Set.toFinite A₁)
        omega
      have hA₁_eq_cn : A₁ = G.closedNeighborSet v₀ :=
        (Set.eq_of_subset_of_ncard_le hcn_sub_A₁ (by omega) (Set.toFinite A₁)).symm
      have hR2 : R.ncard = 2 := by omega
      obtain ⟨y₁, hy₁R⟩ := hR_ne
      obtain ⟨hπR, hπne, _, _, hnb_y₁⟩ := hπ_spec y₁ hy₁R
      obtain ⟨hinv, hB_symm⟩ := hπ_invol y₁ hy₁R
      obtain ⟨_, _, _, _, hnb_π⟩ := hπ_spec (π y₁) hπR
      rw [hinv] at hnb_π
      have hR_eq : R = {y₁, π y₁} := by
        have hsub : ({y₁, π y₁} : Set V) ⊆ R := by
          rintro t (ht1 | ht2)
          · exact ht1 ▸ hy₁R
          · exact ht2 ▸ hπR
        exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hπne.symm]; omega)
          (Set.toFinite R)).symm
      have hB_sub_nv₀ : B_of y₁ ⊆ G.neighborSet v₀ := by
        intro u ⟨hyu, huA₁⟩
        rw [hA₁_eq_cn, mem_closedNeighborSet] at huA₁
        rcases huA₁ with huv₀ | hvu
        · exact absurd ⟨huv₀ ▸ hyu, hv₀_A₁⟩ (hv₀_not_B y₁ hy₁R)
        · exact hvu
      have hB_eq_nv₀ : B_of y₁ = G.neighborSet v₀ :=
        Set.eq_of_subset_of_ncard_le hB_sub_nv₀
          (by have := hB_ge3 y₁ hy₁R; omega) (Set.toFinite _)
      let X : Set V := A₁ ∪ R
      have hdisj_AR : Disjoint A₁ R := by
        rw [Set.disjoint_left]
        intro a haA haR
        exact (hR_sub_diff haR).2 haA
      have hX6 : X.ncard = 6 := by
        rw [Set.ncard_union_eq hdisj_AR (Set.toFinite A₁) (Set.toFinite R), hA₁_eq4, hR2]
      have hX_closed : ∀ u ∈ X, ∀ w : V, G.Adj u w → w ∈ X := by
        rintro u (huA₁ | huR) w huw
        · rw [hA₁_eq_cn, mem_closedNeighborSet] at huA₁
          rcases huA₁ with huv₀ | hvu
          · exact Or.inl (hA₁_eq_cn ▸ (mem_closedNeighborSet G v₀ w).mpr (Or.inr (huv₀ ▸ huw)))
          · have huB₁ : u ∈ B_of y₁ := hB_eq_nv₀.symm ▸ hvu
            have huB₂ : u ∈ B_of (π y₁) := by
              change u ∈ G.neighborSet (π y₁) ∩ A₁
              exact hB_symm ▸ huB₁
            have hv₀_ne_y₁ : v₀ ≠ y₁ := fun h ↦ (hR_sub_diff hy₁R).2 (h ▸ hv₀_A₁)
            have hv₀_ne_π : v₀ ≠ π y₁ := fun h ↦ (hR_sub_diff hπR).2 (h ▸ hv₀_A₁)
            have h3_sub : ({v₀, y₁, π y₁} : Set V) ⊆ G.neighborSet u := by
              rintro t (ht0 | ht1 | ht2)
              · exact ht0 ▸ hvu.symm
              · exact ht1 ▸ huB₁.1.symm
              · exact ht2 ▸ huB₂.1.symm
            have hc3 : ({v₀, y₁, π y₁} : Set V).ncard = 3 := by
              rw [Set.ncard_insert_of_notMem (by simp [hv₀_ne_y₁, hv₀_ne_π]),
                Set.ncard_pair hπne.symm]
            have hnb_u : G.neighborSet u = {v₀, y₁, π y₁} :=
              (Set.eq_of_subset_of_ncard_le h3_sub
                (by have := hv₀_max u; omega) (Set.toFinite _)).symm
            have hw_mem : w ∈ ({v₀, y₁, π y₁} : Set V) := hnb_u ▸ huw
            rcases hw_mem with hw0 | hw1 | hw2
            · exact Or.inl (hw0 ▸ hv₀_A₁)
            · exact Or.inr (hw1 ▸ hy₁R)
            · exact Or.inr (hw2 ▸ hπR)
        · rw [hR_eq] at huR
          rcases huR with huy₁ | huπ
          · by_cases hwπ : w = π y₁
            · exact Or.inr (hwπ ▸ hπR)
            · have hwB : w ∈ G.neighborSet y₁ ∩ A₁ :=
                hnb_y₁ ▸ (⟨huy₁ ▸ huw, hwπ⟩ : w ∈ G.neighborSet y₁ \ {π y₁})
              exact Or.inl hwB.2
          · by_cases hwy₁ : w = y₁
            · exact Or.inr (hwy₁ ▸ hy₁R)
            · have hwB : w ∈ G.neighborSet (π y₁) ∩ A₁ :=
                hnb_π ▸ (⟨huπ ▸ huw, hwy₁⟩ : w ∈ G.neighborSet (π y₁) \ {y₁})
              exact Or.inl hwB.2
      exact not_connected_of_closed_proper ⟨v₀, Or.inl hv₀_A₁⟩ (by omega) hX_closed hconn

/-! ### Strong induction and main Zhao–Kang–Chang theorems -/

private lemma zkc_strong_induction :
    ∀ (n : ℕ) {W : Type u} [Finite W] {G : SimpleGraph W},
      Nat.card W = n → G.Connected → 3 ≤ n →
      3 * G.powerDomNumber ≤ n ∧
        (3 * G.powerDomNumber = n →
          G.IsZKCGraph ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ G hn_eq hconn hn3
    by_cases hn6 : n ≤ 6
    · have hbase := three_mul_powerDomNumber_of_natCard_le_six hconn
        (hn_eq ▸ hn3) (hn_eq ▸ hn6)
      rwa [hn_eq] at hbase
    · have hn7 : 7 ≤ Nat.card W := by omega
      have hIH : ∀ K : Set W, 3 ≤ K.ncard → K.ncard < Nat.card W → (G.induce K).Connected →
          3 * (G.induce K).powerDomNumber ≤ K.ncard ∧
            (3 * (G.induce K).powerDomNumber = K.ncard →
              (G.induce K).IsZKCGraph ∨
                Nonempty (G.induce K ≃g completeBipartiteGraph (Fin 3) (Fin 3))) := by
        intro K hK3 hKlt hKconn
        have _ : Finite K := Set.finite_coe_iff.mpr (Set.toFinite K)
        have hcK : Nat.card K = K.ncard := Nat.card_coe_set_eq K
        exact ih K.ncard (by omega) hcK hKconn hK3
      by_cases hdeg2 : ∀ v : W, (G.neighborSet v).encard ≤ 2
      · have h1 := powerDomNumber_eq_one_of_deg_le_two hconn hdeg2
        exact ⟨by omega, fun heq ↦ absurd heq (by omega)⟩
      · by_cases hcut : HasZKCCut G
        · obtain ⟨v, D, sm, lg, hvD, _, hsm_u, hsm_p, hlg_d, hlg_u, hlg_p, hcut_v, hD3⟩ := hcut
          have hres := three_mul_powerDomNumber_of_single_vertex_cut hconn hn7 hIH
            hvD hsm_u hsm_p hlg_d hlg_u hlg_p hcut_v hD3
          rw [hn_eq] at hres
          exact ⟨hres.1, fun heq ↦ Or.inl (hres.2 heq)⟩
        · by_cases htwins : HasDeg2Twins G
          · have hlt := branch_deg2_twins hconn hcut htwins
              (fun K h1 h2 h3 ↦ (hIH K h1 h2 h3).1)
            rw [hn_eq] at hlt
            exact ⟨by omega, fun heq ↦ absurd heq (by omega)⟩
          · push Not at hdeg2
            obtain ⟨w, hw_gt⟩ := hdeg2
            have hw3 : 3 ≤ (G.neighborSet w).ncard := by
              have hfin := Set.toFinite (G.neighborSet w)
              rw [← hfin.cast_ncard_eq] at hw_gt
              exact_mod_cast Order.add_one_le_of_lt hw_gt
            have hlt := branch_max_deg_ge_three hconn hn7 hcut htwins ⟨w, hw3⟩
              (fun K h1 h2 h3 ↦ (hIH K h1 h2 h3).1)
            rw [hn_eq] at hlt
            exact ⟨by omega, fun heq ↦ absurd heq (by omega)⟩

/-- **Zhao–Kang–Chang upper bound**: every finite connected simple graph `G` on at least `3`
vertices satisfies `3 * G.powerDomNumber ≤ Nat.card V`. -/
theorem three_mul_powerDomNumber_le_natCard [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Nat.card V) :
    3 * G.powerDomNumber ≤ Nat.card V :=
  (zkc_strong_induction (Nat.card V) rfl hconn hn).1

/-- **Zhao–Kang–Chang extremal characterization**: for a finite connected simple graph `G` on at
least `3` vertices, `3 * G.powerDomNumber = Nat.card V` holds if and only if `G` is a
Zhao–Kang–Chang graph (`G.IsZKCGraph`) or `G` is isomorphic to `K_{3,3}`. -/
theorem three_mul_powerDomNumber_eq_natCard_iff [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Nat.card V) :
    3 * G.powerDomNumber = Nat.card V ↔
      G.IsZKCGraph ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  constructor
  · exact (zkc_strong_induction (Nat.card V) rfl hconn hn).2
  · intro h
    cases h with
    | inl hzkc => exact three_mul_powerDomNumber_eq_natCard_of_isZKCGraph hzkc
    | inr hK33 =>
      cases hK33 with | intro e =>
      exact three_mul_powerDomNumber_eq_natCard_of_iso_completeBipartiteGraph_three e

end SimpleGraph
