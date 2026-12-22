module

public import PaperLib.Combinatorics.GeneralPosition.Basic

import PaperLib.Combinatorics.GeneralPosition.IsometricCoverExt
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# General Position Sets in Grid Graphs

This module establishes foundational general-position properties of finite grid graphs
`pathGraph r □ pathGraph s`:

1. **Corner and degree-two constraints (`SimpleGraph.ncard_le_three_of_zero_mem_pathGraph_boxProd`,
   `SimpleGraph.ncard_le_three_of_degree_eq_two_pathGraph_boxProd`,
   `SimpleGraph.ne_of_mem_isGeneralPositionSet_pathGraph_boxProd_zero`)**:
   any general position set containing a degree-two corner vertex has cardinality at most `3`, and
   its non-corner vertices have pairwise distinct coordinates.
2. **Exact general position numbers of grids
   (`SimpleGraph.generalPositionNumber_pathGraph_two_boxProd_two`,
   `SimpleGraph.generalPositionNumber_pathGraph_two_boxProd`,
   `SimpleGraph.ncard_le_four_of_isGeneralPositionSet_pathGraph_boxProd`,
   `SimpleGraph.generalPositionNumber_pathGraph_boxProd`)**:
   universal upper bound `≤ 4` on `pathGraph r □ pathGraph s` via the Erdős–Szekeres
   monotone-triple pigeonhole argument, together with exact values `gp(P_2 □ P_2) = 2`,
   `gp(P_2 □ P_s) = 3` (`3 ≤ s`), and `gp(P_r □ P_s) = 4` (`3 ≤ r, 3 ≤ s`).

## Main declarations

- **Corner & coordinate properties**: `SimpleGraph.ncard_le_three_of_zero_mem_pathGraph_boxProd`,
  `SimpleGraph.ncard_le_three_of_degree_eq_two_pathGraph_boxProd`,
  `SimpleGraph.ne_of_mem_isGeneralPositionSet_pathGraph_boxProd_zero`.
- **General position numbers**: `SimpleGraph.generalPositionNumber_pathGraph_two_boxProd_two`,
  `SimpleGraph.generalPositionNumber_pathGraph_two_boxProd`,
  `SimpleGraph.ncard_le_four_of_isGeneralPositionSet_pathGraph_boxProd`,
  `SimpleGraph.generalPositionNumber_pathGraph_boxProd_le_four`,
  `SimpleGraph.generalPositionNumber_pathGraph_boxProd`.

## References

* Sandi Klavžar, Balázs Patkós, Gregor Rus, Ismael G. Yero, *On general position sets in
  Cartesian products*, arXiv:1907.04535 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Grid Distance Helpers -/

section GridHelpers

private def boxProdCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) :
    G₁ □ G₂ ≃g H₁ □ H₂ where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {x y} := by
    simp [boxProd_adj, e₁.map_rel_iff, e₂.map_rel_iff, e₁.injective.eq_iff, e₂.injective.eq_iff]

private lemma connected_pathGraph_boxProd {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (pathGraph r □ pathGraph s).Connected :=
  (connected_pathGraph.mpr hr.ne').boxProd (connected_pathGraph.mpr hs.ne')

private lemma dist_pathGraph_boxProd {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (x y : Fin r × Fin s) :
    (pathGraph r □ pathGraph s).dist x y =
      Int.natAbs ((x.1.val : ℤ) - y.1.val) + Int.natAbs ((x.2.val : ℤ) - y.2.val) := by
  rw [(connected_pathGraph.mpr hr.ne').dist_boxProd_eq (connected_pathGraph.mpr hs.ne') x y,
    dist_pathGraph, dist_pathGraph]

private lemma not_mem_middle_of_between {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {S : Set (Fin r × Fin s)} (hS : (pathGraph r □ pathGraph s).IsGeneralPositionSet S)
    {u x v : Fin r × Fin s} (hu : u ∈ S) (hx : x ∈ S) (hv : v ∈ S)
    (hxu : x ≠ u) (hxv : x ≠ v)
    (h1 : (u.1.val ≤ x.1.val ∧ x.1.val ≤ v.1.val) ∨
      (v.1.val ≤ x.1.val ∧ x.1.val ≤ u.1.val))
    (h2 : (u.2.val ≤ x.2.val ∧ x.2.val ≤ v.2.val) ∨
      (v.2.val ≤ x.2.val ∧ x.2.val ≤ u.2.val)) : False := by
  have hgp :=
    (connected_pathGraph_boxProd hr hs).preconnected.isGeneralPositionSet_iff_dist_ne.mp hS
      hu hv hx hxu hxv
  rw [dist_pathGraph_boxProd hr hs u v, dist_pathGraph_boxProd hr hs u x,
    dist_pathGraph_boxProd hr hs x v] at hgp
  apply hgp
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> omega

private lemma exists_inj_fin_of_le_ncard {α : Type*} {S : Set α} (hfin : S.Finite) {k : ℕ}
    (hk : k ≤ S.ncard) : ∃ g : Fin k → α, Function.Injective g ∧ ∀ i, g i ∈ S := by
  classical
  let Sf : Finset α := hfin.toFinset
  have hcard : k ≤ Sf.card := by simpa [Sf, Set.ncard_eq_toFinset_card S hfin] using hk
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin k ≃ T := (T.equivFinOfCardEq hTcard).symm
  refine ⟨fun i ↦ (e i).val, fun i j hij ↦ e.injective (Subtype.ext hij), fun i ↦ ?_⟩
  exact hfin.mem_toFinset.mp (hTsub (e i).property)

private lemma erdos_szekeres_five (f : Fin 5 → ℕ) :
    ∃ j i k : Fin 5, j < i ∧ i < k ∧
      ((f j ≤ f i ∧ f i ≤ f k) ∨ (f k ≤ f i ∧ f i ≤ f j)) := by
  by_contra hno
  push Not at hno
  let inc2 : Fin 5 → Bool := fun i ↦ decide (∃ j : Fin 5, j < i ∧ f j ≤ f i)
  let dec2 : Fin 5 → Bool := fun i ↦ decide (∃ j : Fin 5, j < i ∧ f i ≤ f j)
  obtain ⟨a, b, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 5 ↦ (inc2 i, dec2 i)) (by decide)
  wlog hab : a < b generalizing a b
  · exact this b a hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hab) hne.symm)
  have hinc : inc2 a = inc2 b := congrArg Prod.fst heq
  have hdec : dec2 a = dec2 b := congrArg Prod.snd heq
  rcases le_total (f a) (f b) with hle | hge
  · have hb : inc2 b = true := decide_eq_true ⟨a, hab, hle⟩
    have ha : inc2 a = true := hinc.trans hb
    obtain ⟨j, hja, hjfa⟩ := of_decide_eq_true ha
    have hlt := (hno j a b hja hab).1 hjfa
    omega
  · have hb : dec2 b = true := decide_eq_true ⟨a, hab, hge⟩
    have ha : dec2 a = true := hdec.trans hb
    obtain ⟨j, hja, hjfa⟩ := of_decide_eq_true ha
    have hlt := (hno j a b hja hab).2 hge
    omega

end GridHelpers

/-! ### 2. Corner and Degree-Two General Position Constraints -/

section CornerAndDegreeTwo

/-- In a grid `pathGraph r □ pathGraph s`, any general position set containing the corner
`(0, 0)` has cardinality at most `3`. -/
theorem ncard_le_three_of_zero_mem_pathGraph_boxProd {r s : ℕ} [NeZero r] [NeZero s]
    {S : Set (Fin r × Fin s)} (hS : (pathGraph r □ pathGraph s).IsGeneralPositionSet S)
    (h0 : ((0 : Fin r), (0 : Fin s)) ∈ S) : S.ncard ≤ 3 := by
  have hr : 0 < r := NeZero.pos r
  have hs : 0 < s := NeZero.pos s
  by_contra hlt
  have h4 : 4 ≤ S.ncard := by omega
  let S' : Set (Fin r × Fin s) := S \ {((0 : Fin r), (0 : Fin s))}
  have hS'_ncard : 3 ≤ S'.ncard := by
    have hdiff := Set.ncard_sdiff_singleton_of_mem h0
    change S'.ncard = S.ncard - 1 at hdiff
    omega
  obtain ⟨g, hginj, hgmem⟩ := exists_inj_fin_of_le_ncard (Set.toFinite S') hS'_ncard
  let σ := Tuple.sort (fun i ↦ (g i).1)
  let x : Fin 3 → Fin r × Fin s := g ∘ σ
  have hxinj : Function.Injective x := hginj.comp σ.injective
  have hxmem : ∀ i, x i ∈ S := fun i ↦ (hgmem (σ i)).1
  have hxne0 : ∀ i, x i ≠ ((0 : Fin r), (0 : Fin s)) := fun i ↦ (hgmem (σ i)).2
  have hmono : Monotone (fun i ↦ (x i).1) := Tuple.monotone_sort (fun i ↦ (g i).1)
  have h01_1 : (x 0).1.val ≤ (x 1).1.val := hmono (by decide : (0 : Fin 3) ≤ 1)
  have h12_1 : (x 1).1.val ≤ (x 2).1.val := hmono (by decide : (1 : Fin 3) ≤ 2)
  rcases le_total (x 0).2.val (x 1).2.val with h01_2 | h10_2
  · exact not_mem_middle_of_between hr hs hS h0 (hxmem 0) (hxmem 1)
      (hxne0 0) (fun h ↦ absurd (hxinj h) (by decide))
      (Or.inl ⟨Nat.zero_le _, h01_1⟩) (Or.inl ⟨Nat.zero_le _, h01_2⟩)
  · rcases le_total (x 1).2.val (x 2).2.val with h12_2 | h21_2
    · exact not_mem_middle_of_between hr hs hS h0 (hxmem 1) (hxmem 2)
        (hxne0 1) (fun h ↦ absurd (hxinj h) (by decide))
        (Or.inl ⟨Nat.zero_le _, h12_1⟩) (Or.inl ⟨Nat.zero_le _, h12_2⟩)
    · exact not_mem_middle_of_between hr hs hS (hxmem 0) (hxmem 1) (hxmem 2)
        (fun h ↦ absurd (hxinj h) (by decide))
        (fun h ↦ absurd (hxinj h) (by decide))
        (Or.inl ⟨h01_1, h12_1⟩) (Or.inr ⟨h21_2, h10_2⟩)

private lemma ncard_le_two_of_le_one_left {r s : ℕ} (hr : r ≤ 1)
    {S : Set (Fin r × Fin s)} (hS : (pathGraph r □ pathGraph s).IsGeneralPositionSet S) :
    S.ncard ≤ 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp [Set.eq_empty_of_isEmpty S]
  · rcases Nat.eq_zero_or_pos s with rfl | hspos
    · simp [Set.eq_empty_of_isEmpty S]
    · by_contra hlt
      have h3 : 3 ≤ S.ncard := by omega
      obtain ⟨g, hginj, hgmem⟩ := exists_inj_fin_of_le_ncard (Set.toFinite S) h3
      let σ := Tuple.sort (fun i ↦ (g i).2)
      let x : Fin 3 → Fin r × Fin s := g ∘ σ
      have hxinj : Function.Injective x := hginj.comp σ.injective
      have hxmem : ∀ i, x i ∈ S := fun i ↦ hgmem (σ i)
      have hmono : Monotone (fun i ↦ (x i).2) := Tuple.monotone_sort (fun i ↦ (g i).2)
      have hr1 : r = 1 := by omega
      have hx1 : ∀ i, (x i).1.val = 0 := fun i ↦ by
        have hlt' := (x i).1.isLt
        omega
      exact not_mem_middle_of_between hrpos hspos hS (hxmem 0) (hxmem 1) (hxmem 2)
        (fun h ↦ absurd (hxinj h) (by decide))
        (fun h ↦ absurd (hxinj h) (by decide))
        (Or.inl ⟨by simp [hx1], by simp [hx1]⟩)
        (Or.inl ⟨hmono (by decide : (0 : Fin 3) ≤ 1), hmono (by decide : (1 : Fin 3) ≤ 2)⟩)

private lemma three_le_degree_of_two_le_of_interior {r s : ℕ} (hs : 2 ≤ s)
    (x : Fin r × Fin s) (hx1 : 0 < x.1.val ∧ x.1.val + 1 < r) :
    3 ≤ (pathGraph r □ pathGraph s).degree x := by
  let y₁ : Fin r × Fin s := (⟨x.1.val - 1, by omega⟩, x.2)
  let y₂ : Fin r × Fin s := (⟨x.1.val + 1, hx1.2⟩, x.2)
  let y₃ : Fin r × Fin s :=
    (x.1, if h : x.2.val = 0 then ⟨1, by omega⟩ else ⟨x.2.val - 1, by omega⟩)
  have h12 : y₁ ≠ y₂ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h
    dsimp [y₁, y₂] at this
    omega
  have h13 : y₁ ≠ y₃ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h
    dsimp [y₁, y₃] at this
    omega
  have h23 : y₂ ≠ y₃ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h
    dsimp [y₂, y₃] at this
    omega
  have ha₁ : (pathGraph r □ pathGraph s).Adj x y₁ := by
    simp [boxProd_adj, pathGraph_adj, y₁]
    omega
  have ha₂ : (pathGraph r □ pathGraph s).Adj x y₂ := by
    simp [boxProd_adj, pathGraph_adj, y₂]
  have ha₃ : (pathGraph r □ pathGraph s).Adj x y₃ := by
    dsimp [y₃]
    split_ifs with hb
    · simp [boxProd_adj, pathGraph_adj, hb]
    · simp [boxProd_adj, pathGraph_adj]
      omega
  have hsub : ({y₁, y₂, y₃} : Finset (Fin r × Fin s)) ⊆
      (pathGraph r □ pathGraph s).neighborFinset x := by
    intro y hy
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hcard : ({y₁, y₂, y₃} : Finset (Fin r × Fin s)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  rw [← card_neighborFinset_eq_degree]
  exact hcard ▸ Finset.card_le_card hsub

/-- If a general position set `S` in `pathGraph r □ pathGraph s` contains a vertex `x` of
degree `2`, then `S.ncard ≤ 3`. -/
theorem ncard_le_three_of_degree_eq_two_pathGraph_boxProd {r s : ℕ}
    {S : Set (Fin r × Fin s)} (hS : (pathGraph r □ pathGraph s).IsGeneralPositionSet S)
    {x : Fin r × Fin s} (hx : x ∈ S)
    (hdeg : (pathGraph r □ pathGraph s).degree x = 2) : S.ncard ≤ 3 := by
  by_cases hr1 : r ≤ 1
  · exact (ncard_le_two_of_le_one_left hr1 hS).trans (by decide)
  · by_cases hs1 : s ≤ 1
    · let e := boxProdComm (G := pathGraph r) (H := pathGraph s)
      have hS' : (pathGraph s □ pathGraph r).IsGeneralPositionSet (e '' S) :=
        e.isGeneralPositionSet_image_iff.mpr hS
      rw [← Set.ncard_image_of_injective S e.injective]
      exact (ncard_le_two_of_le_one_left hs1 hS').trans (by decide)
    · have hr2 : 2 ≤ r := by omega
      have hs2 : 2 ≤ s := by omega
      have hx1_end : x.1.val = 0 ∨ x.1.val + 1 = r := by
        by_contra hno
        have hx1 : 0 < x.1.val ∧ x.1.val + 1 < r := by
          have := x.1.isLt
          omega
        have h3 := three_le_degree_of_two_le_of_interior hs2 x hx1
        omega
      have hx2_end : x.2.val = 0 ∨ x.2.val + 1 = s := by
        by_contra hno
        have hx2 : 0 < x.2.val ∧ x.2.val + 1 < s := by
          have := x.2.isLt
          omega
        let e := boxProdComm (G := pathGraph r) (H := pathGraph s)
        have hdeg' : (pathGraph s □ pathGraph r).degree (e x) = 2 :=
          (e.degree_eq x).trans hdeg
        have h3 := three_le_degree_of_two_le_of_interior hr2 (e x) hx2
        omega
      let eR : pathGraph r ≃g pathGraph r :=
        if x.1.val = 0 then RelIso.refl _ else TauCeti.pathGraphRevIso r
      let eS : pathGraph s ≃g pathGraph s :=
        if x.2.val = 0 then RelIso.refl _ else TauCeti.pathGraphRevIso s
      let e : pathGraph r □ pathGraph s ≃g pathGraph r □ pathGraph s := boxProdCongr eR eS
      have hNeR : NeZero r := ⟨by omega⟩
      have hNeS : NeZero s := ⟨by omega⟩
      have hex1 : (e x).1 = (0 : Fin r) := by
        dsimp [e, boxProdCongr, eR]
        by_cases h0 : x.1.val = 0
        · simp [h0, Fin.ext_iff]
        · simp [h0, Fin.ext_iff, TauCeti.pathGraphRevIso_apply]
          omega
      have hex2 : (e x).2 = (0 : Fin s) := by
        dsimp [e, boxProdCongr, eS]
        by_cases h0 : x.2.val = 0
        · simp [h0, Fin.ext_iff]
        · simp [h0, Fin.ext_iff, TauCeti.pathGraphRevIso_apply]
          omega
      have hex : e x = ((0 : Fin r), (0 : Fin s)) := Prod.ext hex1 hex2
      have hS' : (pathGraph r □ pathGraph s).IsGeneralPositionSet (e '' S) :=
        e.isGeneralPositionSet_image_iff.mpr hS
      have h0mem : ((0 : Fin r), (0 : Fin s)) ∈ e '' S := hex ▸ ⟨x, hx, rfl⟩
      rw [← Set.ncard_image_of_injective S e.injective]
      exact ncard_le_three_of_zero_mem_pathGraph_boxProd hS' h0mem

/-- If `S` is a general position set in `pathGraph r □ pathGraph s` containing `(0, 0)`, then
any two distinct non-origin vertices `u, v ∈ S` differ in both coordinates. -/
theorem ne_of_mem_isGeneralPositionSet_pathGraph_boxProd_zero {r s : ℕ} [NeZero r] [NeZero s]
    {S : Set (Fin r × Fin s)} (hS : (pathGraph r □ pathGraph s).IsGeneralPositionSet S)
    (h0 : ((0 : Fin r), (0 : Fin s)) ∈ S) {u v : Fin r × Fin s} (hu : u ∈ S) (hv : v ∈ S)
    (hu0 : u ≠ ((0 : Fin r), (0 : Fin s))) (hv0 : v ≠ ((0 : Fin r), (0 : Fin s)))
    (huv : u ≠ v) : u.1 ≠ v.1 ∧ u.2 ≠ v.2 := by
  have hr : 0 < r := NeZero.pos r
  have hs : 0 < s := NeZero.pos s
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rcases le_total u.2.val v.2.val with hle | hge
    · exact not_mem_middle_of_between hr hs hS h0 hu hv hu0 huv
        (Or.inl ⟨Nat.zero_le _, by simp [h1]⟩) (Or.inl ⟨Nat.zero_le _, hle⟩)
    · exact not_mem_middle_of_between hr hs hS h0 hv hu hv0 huv.symm
        (Or.inl ⟨Nat.zero_le _, by simp [h1]⟩) (Or.inl ⟨Nat.zero_le _, hge⟩)
  · rcases le_total u.1.val v.1.val with hle | hge
    · exact not_mem_middle_of_between hr hs hS h0 hu hv hu0 huv
        (Or.inl ⟨Nat.zero_le _, hle⟩) (Or.inl ⟨Nat.zero_le _, by simp [h2]⟩)
    · exact not_mem_middle_of_between hr hs hS h0 hv hu hv0 huv.symm
        (Or.inl ⟨Nat.zero_le _, hge⟩) (Or.inl ⟨Nat.zero_le _, by simp [h2]⟩)

end CornerAndDegreeTwo

/-! ### 3. General Position Numbers of Grid Graphs -/

section GridNumbers

/-- The `2 × 2` grid `pathGraph 2 □ pathGraph 2` (isomorphic to `C_4`) has general position
number `2`. -/
theorem generalPositionNumber_pathGraph_two_boxProd_two :
    (pathGraph 2 □ pathGraph 2).generalPositionNumber = 2 := by
  let G := pathGraph 2 □ pathGraph 2
  have hconn : G.Connected := connected_pathGraph_boxProd (by decide) (by decide)
  have hB : G.IsBipartite :=
    ⟨Coloring.mk (fun p : Fin 2 × Fin 2 ↦ p.1 + p.2) fun {u v} huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [G, boxProd_adj, pathGraph_adj]⟩
  have hle : G.generalPositionNumber ≤ 2 := by
    obtain ⟨S, hS, hcard⟩ := G.exists_isGeneralPositionSet_ncard_eq
    rw [← hcard]
    by_contra hgt
    have h3 : 3 ≤ S.ncard := by omega
    have hind : G.IsIndepSet S := hconn.isIndepSet_of_isBipartite_of_three_le_ncard hB hS h3
    obtain ⟨g, hginj, hgmem⟩ := exists_inj_fin_of_le_ncard (Set.toFinite S) h3
    have htri : ∀ a b c : Fin 2 × Fin 2, a ≠ b → a ≠ c → b ≠ c →
        G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
      intro a b c hab hac hbc
      have hadj : ∀ u v : Fin 2 × Fin 2, (u.1.val + u.2.val) % 2 ≠ (v.1.val + v.2.val) % 2 →
          G.Adj u v := by
        intro u v huv
        rcases eq_or_ne u.1 v.1 with h1 | h1
        · have h2 : u.2 ≠ v.2 := fun h2 ↦ huv (by simp [h1, h2])
          exact Or.inr ⟨by simp [pathGraph_adj]; omega, h1⟩
        · have h2 : u.2 = v.2 := by
            have hu1 := u.1.isLt
            have hv1 := v.1.isLt
            have hu2 := u.2.isLt
            have hv2 := v.2.isLt
            by_contra hne
            apply huv
            omega
          exact Or.inl ⟨by simp [pathGraph_adj]; omega, h2⟩
      by_cases hab' : (a.1.val + a.2.val) % 2 = (b.1.val + b.2.val) % 2
      · by_cases hac' : (a.1.val + a.2.val) % 2 = (c.1.val + c.2.val) % 2
        · exfalso
          have ha1 := a.1.isLt
          have ha2 := a.2.isLt
          have hb1 := b.1.isLt
          have hb2 := b.2.isLt
          have hc1 := c.1.isLt
          have hc2 := c.2.isLt
          have : a = b ∨ a = c ∨ b = c := by
            simp only [Prod.ext_iff, Fin.ext_iff]
            omega
          rcases this with h | h | h
          · exact hab h
          · exact hac h
          · exact hbc h
        · exact Or.inr (Or.inl (hadj a c hac'))
      · exact Or.inl (hadj a b hab')
    have h01 : g 0 ≠ g 1 := fun h ↦ absurd (hginj h) (by decide)
    have h02 : g 0 ≠ g 2 := fun h ↦ absurd (hginj h) (by decide)
    have h12 : g 1 ≠ g 2 := fun h ↦ absurd (hginj h) (by decide)
    rcases htri (g 0) (g 1) (g 2) h01 h02 h12 with h | h | h
    · exact hind (hgmem 0) (hgmem 1) h01 h
    · exact hind (hgmem 0) (hgmem 2) h02 h
    · exact hind (hgmem 1) (hgmem 2) h12 h
  have hge : 2 ≤ G.generalPositionNumber := by
    simpa [Set.ncard_pair (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1))] using
      (G.isGeneralPositionSet_pair ((0 : Fin 2), (0 : Fin 2)) (1, 1)).ncard_le_generalPositionNumber
  exact le_antisymm hle hge

/-- For `3 ≤ s`, the ladder grid `pathGraph 2 □ pathGraph s` has general position number `3`. -/
theorem generalPositionNumber_pathGraph_two_boxProd {s : ℕ} (hs : 3 ≤ s) :
    (pathGraph 2 □ pathGraph s).generalPositionNumber = 3 := by
  let G := pathGraph 2 □ pathGraph s
  have hconn : G.Connected := connected_pathGraph_boxProd (by decide) (by omega)
  have hle : G.generalPositionNumber ≤ 3 := by
    obtain ⟨S, hS, hcard⟩ := G.exists_isGeneralPositionSet_ncard_eq
    rw [← hcard]
    by_contra hgt
    let Sf : Finset (Fin 2 × Fin s) := (Set.toFinite S).toFinset
    have hSf : G.IsGeneralPositionSet (Sf : Set (Fin 2 × Fin s)) := by
      simpa [Sf] using hS
    have h4 : 4 ≤ Sf.card := by
      rw [← Set.ncard_coe_finset]
      have h4s : 4 ≤ S.ncard := by omega
      simpa [Sf] using h4s
    let S0 := Sf.filter fun p : Fin 2 × Fin s ↦ p.1 = 0
    let S1 := Sf.filter fun p : Fin 2 × Fin s ↦ p.1 = 1
    have hsub : Sf ⊆ S0 ∪ S1 := fun p hp ↦ by
      rcases eq_or_ne p.1 0 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · have h1 : p.1 = 1 := Fin.ext (by have := p.1.isLt; omega)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
    have hcard_le : Sf.card ≤ S0.card + S1.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le S0 S1)
    have hS0_le : S0.card ≤ 2 := by
      by_contra h3
      have hnc : 3 ≤ (S0 : Set (Fin 2 × Fin s)).ncard := by
        rw [Set.ncard_coe_finset]
        omega
      obtain ⟨g, hginj, hgmem⟩ := exists_inj_fin_of_le_ncard (Set.toFinite _) hnc
      let σ := Tuple.sort (fun i ↦ (g i).2)
      let x : Fin 3 → Fin 2 × Fin s := g ∘ σ
      have hxinj : Function.Injective x := hginj.comp σ.injective
      have hxmem : ∀ i, x i ∈ (Sf : Set (Fin 2 × Fin s)) := fun i ↦ by
        have hm := Finset.mem_coe.mp (hgmem (σ i))
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp hm).1
      have hxfst : ∀ i, (x i).1.val = 0 := fun i ↦ by
        have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp (hgmem (σ i)))).2
        exact Fin.val_eq_zero_iff.mpr hm
      have hmono : Monotone (fun i ↦ (x i).2) := Tuple.monotone_sort (fun i ↦ (g i).2)
      exact not_mem_middle_of_between (by decide) (by omega) hSf (hxmem 0) (hxmem 1) (hxmem 2)
        (fun h ↦ absurd (hxinj h) (by decide)) (fun h ↦ absurd (hxinj h) (by decide))
        (Or.inl ⟨by simp [hxfst], by simp [hxfst]⟩)
        (Or.inl ⟨hmono (by decide : (0 : Fin 3) ≤ 1), hmono (by decide : (1 : Fin 3) ≤ 2)⟩)
    have hS1_le : S1.card ≤ 2 := by
      by_contra h3
      have hnc : 3 ≤ (S1 : Set (Fin 2 × Fin s)).ncard := by
        rw [Set.ncard_coe_finset]
        omega
      obtain ⟨g, hginj, hgmem⟩ := exists_inj_fin_of_le_ncard (Set.toFinite _) hnc
      let σ := Tuple.sort (fun i ↦ (g i).2)
      let x : Fin 3 → Fin 2 × Fin s := g ∘ σ
      have hxinj : Function.Injective x := hginj.comp σ.injective
      have hxmem : ∀ i, x i ∈ (Sf : Set (Fin 2 × Fin s)) := fun i ↦ by
        have hm := Finset.mem_coe.mp (hgmem (σ i))
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp hm).1
      have hxfst : ∀ i, (x i).1.val = 1 := fun i ↦ by
        have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp (hgmem (σ i)))).2
        exact congrArg Fin.val hm
      have hmono : Monotone (fun i ↦ (x i).2) := Tuple.monotone_sort (fun i ↦ (g i).2)
      exact not_mem_middle_of_between (by decide) (by omega) hSf (hxmem 0) (hxmem 1) (hxmem 2)
        (fun h ↦ absurd (hxinj h) (by decide)) (fun h ↦ absurd (hxinj h) (by decide))
        (Or.inl ⟨by simp [hxfst], by simp [hxfst]⟩)
        (Or.inl ⟨hmono (by decide : (0 : Fin 3) ≤ 1), hmono (by decide : (1 : Fin 3) ≤ 2)⟩)
    have hS0_eq : S0.card = 2 := by omega
    have hS1_eq : S1.card = 2 := by omega
    obtain ⟨u₁, u₂, hu12, hS0⟩ := Finset.card_eq_two.mp hS0_eq
    obtain ⟨v₁, v₂, hv12, hS1⟩ := Finset.card_eq_two.mp hS1_eq
    wlog hu_lt : u₁.2.val ≤ u₂.2.val generalizing u₁ u₂
    · exact this u₂ u₁ hu12.symm (hS0.trans (Finset.pair_comm u₁ u₂)) (Nat.le_of_not_ge hu_lt)
    wlog hv_lt : v₁.2.val ≤ v₂.2.val generalizing v₁ v₂
    · exact this v₂ v₁ hv12.symm (hS1.trans (Finset.pair_comm v₁ v₂)) (Nat.le_of_not_ge hv_lt)
    have hu₁_mem : u₁ ∈ (Sf : Set (Fin 2 × Fin s)) :=
      Finset.mem_coe.mpr (Finset.mem_filter.mp (hS0 ▸ Finset.mem_insert_self _ _)).1
    have hu₂_mem : u₂ ∈ (Sf : Set (Fin 2 × Fin s)) :=
      Finset.mem_coe.mpr (Finset.mem_filter.mp
        (hS0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    have hv₁_mem : v₁ ∈ (Sf : Set (Fin 2 × Fin s)) :=
      Finset.mem_coe.mpr (Finset.mem_filter.mp (hS1 ▸ Finset.mem_insert_self _ _)).1
    have hv₂_mem : v₂ ∈ (Sf : Set (Fin 2 × Fin s)) :=
      Finset.mem_coe.mpr (Finset.mem_filter.mp
        (hS1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    have hu₁_1 : u₁.1.val = 0 := by
      have h := (Finset.mem_filter.mp (hS0 ▸ Finset.mem_insert_self _ _)).2
      simp [h]
    have hu₂_1 : u₂.1.val = 0 := by
      have h := (Finset.mem_filter.mp
        (hS0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
      simp [h]
    have hv₁_1 : v₁.1.val = 1 := by
      have h := (Finset.mem_filter.mp (hS1 ▸ Finset.mem_insert_self _ _)).2
      simp [h]
    have hv₂_1 : v₂.1.val = 1 := by
      have h := (Finset.mem_filter.mp
        (hS1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
      simp [h]
    have huv₁ : u₁ ≠ v₁ := fun h ↦ by
      have := congrArg (fun p : Fin 2 × Fin s ↦ p.1.val) h
      omega
    rcases le_total v₁.2.val u₁.2.val with hvu | huv
    · exact not_mem_middle_of_between (by decide) (by omega) hSf hv₁_mem hu₁_mem hu₂_mem
        huv₁ hu12 (Or.inr ⟨by omega, by omega⟩) (Or.inl ⟨hvu, hu_lt⟩)
    · exact not_mem_middle_of_between (by decide) (by omega) hSf hu₁_mem hv₁_mem hv₂_mem
        huv₁.symm hv12 (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨huv, hv_lt⟩)
  let p₀ : Fin 2 × Fin s := ((0 : Fin 2), ⟨1, by omega⟩)
  let p₁ : Fin 2 × Fin s := ((1 : Fin 2), ⟨0, by omega⟩)
  let p₂ : Fin 2 × Fin s := ((1 : Fin 2), ⟨2, by omega⟩)
  let T : Finset (Fin 2 × Fin s) := {p₀, p₁, p₂}
  have hTgp : G.IsGeneralPositionSet (T : Set (Fin 2 × Fin s)) := by
    rw [hconn.preconnected.isGeneralPositionSet_iff_dist_ne]
    intro u v x hu hv hx hxu hxv heq
    rw [dist_pathGraph_boxProd (by decide) (by omega),
      dist_pathGraph_boxProd (by decide) (by omega),
      dist_pathGraph_boxProd (by decide) (by omega)] at heq
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, T] at hu hv hx
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hx with rfl | rfl | rfl <;> simp [p₀, p₁, p₂] at hxu hxv heq
  have hTcard : T.card = 3 := by
    have h01 : p₀ ≠ p₁ := fun h ↦ by
      have := congrArg (fun p : Fin 2 × Fin s ↦ p.1.val) h
      dsimp [p₀, p₁] at this
      omega
    have h02 : p₀ ≠ p₂ := fun h ↦ by
      have := congrArg (fun p : Fin 2 × Fin s ↦ p.1.val) h
      dsimp [p₀, p₂] at this
      omega
    have h12 : p₁ ≠ p₂ := fun h ↦ by
      have := congrArg (fun p : Fin 2 × Fin s ↦ p.2.val) h
      dsimp [p₁, p₂] at this
      omega
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hge : 3 ≤ G.generalPositionNumber := hTcard ▸ hTgp.card_le_generalPositionNumber
  exact le_antisymm hle hge

/-- Every general position set in any grid graph `pathGraph r □ pathGraph s` has cardinality at
most `4`. -/
theorem ncard_le_four_of_isGeneralPositionSet_pathGraph_boxProd {r s : ℕ}
    {S : Set (Fin r × Fin s)} (hS : (pathGraph r □ pathGraph s).IsGeneralPositionSet S) :
    S.ncard ≤ 4 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Set.eq_empty_of_isEmpty S]
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [Set.eq_empty_of_isEmpty S]
    · by_contra hgt
      have h5 : 5 ≤ S.ncard := by omega
      obtain ⟨g, hginj, hgmem⟩ := exists_inj_fin_of_le_ncard (Set.toFinite S) h5
      let σ := Tuple.sort (fun i ↦ (g i).1)
      let x : Fin 5 → Fin r × Fin s := g ∘ σ
      have hxinj : Function.Injective x := hginj.comp σ.injective
      have hxmem : ∀ i, x i ∈ S := fun i ↦ hgmem (σ i)
      have hmono : Monotone (fun i ↦ (x i).1) := Tuple.monotone_sort (fun i ↦ (g i).1)
      obtain ⟨j, i, k, hji, hik, hmon⟩ := erdos_szekeres_five (fun t ↦ (x t).2.val)
      have hij : i ≠ j := ne_of_gt hji
      have hik' : i ≠ k := ne_of_lt hik
      exact not_mem_middle_of_between hr hs hS (hxmem j) (hxmem i) (hxmem k)
        (fun h ↦ hij (hxinj h)) (fun h ↦ hik' (hxinj h))
        (Or.inl ⟨hmono (le_of_lt hji), hmono (le_of_lt hik)⟩) hmon

/-- Every grid graph `pathGraph r □ pathGraph s` satisfies `generalPositionNumber ≤ 4`. -/
theorem generalPositionNumber_pathGraph_boxProd_le_four (r s : ℕ) :
    (pathGraph r □ pathGraph s).generalPositionNumber ≤ 4 := by
  obtain ⟨S, hS, hcard⟩ := (pathGraph r □ pathGraph s).exists_isGeneralPositionSet_ncard_eq
  rw [← hcard]
  exact ncard_le_four_of_isGeneralPositionSet_pathGraph_boxProd hS

/-- **Manuel–Klavžar Grid Theorem**: for `3 ≤ r` and `3 ≤ s`, the grid graph
`pathGraph r □ pathGraph s` has general position number `4`. -/
theorem generalPositionNumber_pathGraph_boxProd {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (pathGraph r □ pathGraph s).generalPositionNumber = 4 := by
  let G := pathGraph r □ pathGraph s
  have hconn : G.Connected := connected_pathGraph_boxProd (by omega) (by omega)
  have hle : G.generalPositionNumber ≤ 4 := generalPositionNumber_pathGraph_boxProd_le_four r s
  let p₀ : Fin r × Fin s := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p₁ : Fin r × Fin s := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin r × Fin s := (⟨1, by omega⟩, ⟨2, by omega⟩)
  let p₃ : Fin r × Fin s := (⟨2, by omega⟩, ⟨1, by omega⟩)
  let T : Finset (Fin r × Fin s) := {p₀, p₁, p₂, p₃}
  have hTgp : G.IsGeneralPositionSet (T : Set (Fin r × Fin s)) := by
    rw [hconn.preconnected.isGeneralPositionSet_iff_dist_ne]
    intro u v x hu hv hx hxu hxv heq
    rw [dist_pathGraph_boxProd (by omega) (by omega),
      dist_pathGraph_boxProd (by omega) (by omega),
      dist_pathGraph_boxProd (by omega) (by omega)] at heq
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, T] at hu hv hx
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      rcases hx with rfl | rfl | rfl | rfl <;> simp [p₀, p₁, p₂, p₃] at hxu hxv heq
  have hTcard : T.card = 4 := by
    have h01 : p₀ ≠ p₁ := fun h ↦ by
      have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h
      dsimp [p₀, p₁] at this
      omega
    have h02 : p₀ ≠ p₂ := fun h ↦ by
      have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h
      dsimp [p₀, p₂] at this
      omega
    have h03 : p₀ ≠ p₃ := fun h ↦ by
      have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h
      dsimp [p₀, p₃] at this
      omega
    have h12 : p₁ ≠ p₂ := fun h ↦ by
      have := congrArg (fun p : Fin r × Fin s ↦ p.2.val) h
      dsimp [p₁, p₂] at this
      omega
    have h13 : p₁ ≠ p₃ := fun h ↦ by
      have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h
      dsimp [p₁, p₃] at this
      omega
    have h23 : p₂ ≠ p₃ := fun h ↦ by
      have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h
      dsimp [p₂, p₃] at this
      omega
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hge : 4 ≤ G.generalPositionNumber := hTcard ▸ hTgp.card_le_generalPositionNumber
  exact le_antisymm hle hge

end GridNumbers

end SimpleGraph
