module

public import PaperLib.Combinatorics.IntervalEdgeColoring.Thickness.Basic

import PaperLib.Combinatorics.EdgeColoring.Factorization
import PaperLib.Combinatorics.IntervalEdgeColoring.BipartiteSmallPart
import PaperLib.Combinatorics.IntervalEdgeColoring.CompleteEven
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# The Asratian–Casselgren–Petrosyan Bound on Interval Thickness

This module proves the Asratian–Casselgren–Petrosyan (`[ACP]`) theorem
`2 ≤ maxIntervalThickness n ≤ 2 * ⌈n / 5⌉` for `n ≥ 3`, together with the `5`-vertex threshold
`intervalThickness ≤ 2` and the `K₃`/`K₄` non-monotonicity witness for interval thickness.

## Main declarations

- `SimpleGraph.intervalThickness_le_two_of_card_le_five`,
  `SimpleGraph.intervalThickness_le_two_mul_ceil_div_five`,
  `SimpleGraph.two_le_maxIntervalThickness`,
  `SimpleGraph.two_le_maxIntervalThickness_and_le_two_mul`,
  `SimpleGraph.intervalThickness_completeGraph_fin_three`,
  `SimpleGraph.intervalThickness_completeGraph_fin_four`,
  `SimpleGraph.not_intervalThickness_mono`:
  the Asratian–Casselgren–Petrosyan (`[ACP]`) theorem and `K₃`/`K₄` non-monotonicity witnesses.

## References

* Maria Axenovich, Michael Zheng, *Interval colorings of graphs -- coordinated and unstable
  no-wait schedules*, arXiv:2205.05947 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 4. The Asratian–Casselgren–Petrosyan (`[ACP]`) Theorem -/

section ACPTheorem

variable {V : Type*}

private lemma arboricity_le_two_of_card_le_five_of_ncard_edgeSet_le_eight [Finite V]
    {G : SimpleGraph V} (hV : Nat.card V ≤ 5) (hE : G.edgeSet.ncard ≤ 8) :
    arboricity G ≤ 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  rw [arboricity_le_iff_maximalOneDensity_le, maximalOneDensity_def,
    maximalAlphaDensity_le_iff (by norm_num) (by norm_num)]
  intro S hS
  have hS_le : #S ≤ 5 := by
    have hcard := Finset.card_le_univ S
    rw [Fintype.card_eq_nat_card] at hcard
    exact hcard.trans hV
  have hch : (G.induce (S : Set V)).edgeSet.ncard ≤ (#S).choose 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    simpa [Fintype.card_coe] using (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
  have hsub : (G.induce (S : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
    refine Nat.card_le_card_of_injective
      (fun e ↦ ⟨e.val.map Subtype.val, by
        rcases e with ⟨⟨u, v⟩, he⟩
        exact he⟩) ?_
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp h))
  have hc2 : Nat.choose 2 2 = 1 := by decide
  have hc3 : Nat.choose 3 2 = 3 := by decide
  have hc4 : Nat.choose 4 2 = 6 := by decide
  have hnum : (G.induce (S : Set V)).edgeSet.ncard ≤ 2 * (#S - 1) := by
    interval_cases hcs : #S
    · rw [hc2] at hch; omega
    · rw [hc3] at hch; omega
    · rw [hc4] at hch; omega
    · omega
  rw [div_le_iff₀ (by have : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS; linarith)]
  have hcast : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ ((2 * (#S - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnum
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ #S), Nat.cast_one] at hcast
  exact hcast

private lemma isIntervalColorable_of_support_subset {G : SimpleGraph V} {s : Set V}
    (hs : G.support ⊆ s) (hind : (G.induce s).IsIntervalColorable) : G.IsIntervalColorable := by
  classical
  let f : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let G' : SimpleGraph V := (G.induce s).map f
  have hGG' : G = G' := by
    ext u v
    simp only [G', f, map_adj, comap_adj]
    constructor
    · intro huv
      exact ⟨⟨u, hs huv.mem_support_left⟩, ⟨v, hs huv.mem_support_right⟩, huv, rfl, rfl⟩
    · rintro ⟨⟨x, _⟩, ⟨y, _⟩, hxy, rfl, rfl⟩
      exact hxy
  rw [hGG']
  obtain ⟨t, ht, C, hC⟩ := hind
  let Cfun : ∀ x y : V, G'.Adj x y → ℕ := fun x y h ↦
    if hx : x ∈ s then if hy : y ∈ s then C.get ⟨x, hx⟩ ⟨y, hy⟩ (by
      rw [map_adj] at h
      obtain ⟨a, b, hab, ha, hb⟩ := h
      have hxa : a = ⟨x, hx⟩ := Subtype.ext (by simpa [f] using ha)
      have hyb : b = ⟨y, hy⟩ := Subtype.ext (by simpa [f] using hb)
      rwa [← hxa, ← hyb]) else 0 else 0
  have hsym : ∀ (x y : V) (h : G'.Adj x y), Cfun y x h.symm = Cfun x y h := by
    intro x y h
    dsimp only [Cfun]
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · rw [dite_eq_left hy, dite_eq_left hx, dite_eq_left hx, dite_eq_left hy,
        EdgeLabeling.get_comm]
    · rw [dite_eq_right hy, dite_eq_left hx, dite_eq_right hy]
    · rw [dite_eq_left hy, dite_eq_right hx, dite_eq_right hx]
    · rw [dite_eq_right hy, dite_eq_right hx]
  let C' : G'.EdgeLabeling ℕ := EdgeLabeling.mk Cfun hsym
  have hadj_mem : ∀ {x y : V}, G'.Adj x y → x ∈ s ∧ y ∈ s := by
    intro x y h
    rw [← hGG'] at h
    exact ⟨hs h.mem_support_left, hs h.mem_support_right⟩
  have hC'_get : ∀ {x y : s} (h : G'.Adj x.val y.val) (h' : (G.induce s).Adj x y),
      C'.get x.val y.val h = C.get x y h' := fun {x y} h h' ↦ by
    change Cfun x.val y.val h = C.get x y h'
    dsimp only [Cfun]
    rw [dite_eq_left x.property, dite_eq_left y.property]
  refine ⟨t, ht, C', ?_, ?_, ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ heq
    obtain ⟨hv, hw₁⟩ := hadj_mem h₁
    obtain ⟨_, hw₂⟩ := hadj_mem h₂
    have h₁' : (G.induce s).Adj ⟨v, hv⟩ ⟨w₁, hw₁⟩ := by rw [← hGG'] at h₁; exact h₁
    have h₂' : (G.induce s).Adj ⟨v, hv⟩ ⟨w₂, hw₂⟩ := by rw [← hGG'] at h₂; exact h₂
    change C'.get v w₁ h₁ = C'.get v w₂ h₂ at heq
    rw [hC'_get h₁ h₁', hC'_get h₂ h₂'] at heq
    have := isProperEdgeColoring_iff_forall_adj.mp hC.1 ⟨v, hv⟩ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h₁' h₂' heq
    exact congrArg Subtype.val this
  · obtain ⟨c₁, hc₁⟩ := hC.2.1
    refine ⟨c₁, ?_⟩
    rw [← hc₁]
    ext c
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ x y =>
      have he' : G'.Adj x y := he
      obtain ⟨hx, hy⟩ := hadj_mem he'
      have hind_adj : (G.induce s).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by rw [← hGG'] at he'; exact he'
      refine ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), hind_adj⟩, ?_⟩
      rw [← EdgeLabeling.get_eq (C := C') x y he',
        ← EdgeLabeling.get_eq (C := C) ⟨x, hx⟩ ⟨y, hy⟩ hind_adj]
      exact (hC'_get he' hind_adj).symm
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ x y =>
      have he' : (G.induce s).Adj x y := he
      have hG'_adj : G'.Adj x.val y.val := by rw [← hGG']; exact he'
      refine ⟨⟨s(x.val, y.val), hG'_adj⟩, ?_⟩
      rw [← EdgeLabeling.get_eq (C := C') x.val y.val hG'_adj,
        ← EdgeLabeling.get_eq (C := C) x y he']
      exact hC'_get hG'_adj he'
  · intro v
    by_cases hv : v ∈ s
    · have hinc : C'.incidentColorSet v = C.incidentColorSet ⟨v, hv⟩ := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff]
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨_, hw_s⟩ := hadj_mem hw
          have hind_adj : (G.induce s).Adj ⟨v, hv⟩ ⟨w, hw_s⟩ := by rw [← hGG'] at hw; exact hw
          exact ⟨⟨w, hw_s⟩, hind_adj, (hC'_get hw hind_adj).symm⟩
        · rintro ⟨w, hw, rfl⟩
          have hG'_adj : G'.Adj v w.val := by rw [← hGG']; exact hw
          exact ⟨w.val, hG'_adj, hC'_get (x := ⟨v, hv⟩) hG'_adj hw⟩
      rw [hinc]
      exact hC.2.2 ⟨v, hv⟩
    · have hiso : G'.IsIsolated v := fun w hw ↦ hv (hadj_mem hw).1
      rw [(C'.incidentColorSet_eq_empty_iff v).mpr hiso]
      exact Set.ordConnected_empty

private lemma intervalThickness_le_of_support_subset [Finite V] {G : SimpleGraph V} {s : Set V}
    (hs : G.support ⊆ s) : G.intervalThickness ≤ (G.induce s).intervalThickness := by
  obtain ⟨m, hm, F, hcol, hLe, hSup, hDisj⟩ :=
    intervalThickness_le_iff.mp (le_refl (G.induce s).intervalThickness)
  let f : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let F' : Fin m → SimpleGraph V := fun i ↦ (F i).map f
  refine le_trans (Nat.sInf_le ⟨F', fun i ↦ ?_, fun i u v huv ↦ ?_, ?_, fun i j hij ↦ ?_⟩) hm
  · have hiso : F i ≃g (F' i).induce s := ⟨Equiv.refl s, by
      intro x y
      simp only [Equiv.refl_apply, comap_adj, F', f]
      rw [map_adj]
      refine ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ?_, fun h ↦ ⟨x, y, h, rfl, rfl⟩⟩
      obtain rfl : a = x := Subtype.ext ha
      obtain rfl : b = y := Subtype.ext hb
      exact hab⟩
    have hsupp : (F' i).support ⊆ s := by
      intro u hu
      obtain ⟨v, huv⟩ := hu
      change ((F i).map f).Adj u v at huv
      rw [map_adj] at huv
      obtain ⟨x, _, _, rfl, _⟩ := huv
      exact x.property
    exact isIntervalColorable_of_support_subset hsupp (hiso.isIntervalColorable_iff.mp (hcol i))
  · rw [map_adj] at huv
    obtain ⟨x, y, hxy, rfl, rfl⟩ := huv
    exact hLe i hxy
  · ext u v
    rw [iSup_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun huv ↦ ?_⟩
    · rw [map_adj] at hi; obtain ⟨x, y, hxy, rfl, rfl⟩ := hi; exact hLe i hxy
    · have hu : u ∈ s := hs huv.mem_support_left
      have hv : v ∈ s := hs huv.mem_support_right
      have hind : (⨆ i, F i).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hSup.symm ▸ huv
      rw [iSup_adj] at hind
      obtain ⟨i, hi⟩ := hind
      exact ⟨i, by rw [map_adj]; exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hi, rfl, rfl⟩⟩
  · dsimp only
    rw [edgeSet_map, edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective f.injective) (hDisj hij)

/-- Every finite simple graph on at most `5` vertices has interval thickness at most `2`. -/
theorem intervalThickness_le_two_of_card_le_five [Finite V] {G : SimpleGraph V}
    (hV : Nat.card V ≤ 5) : G.intervalThickness ≤ 2 := by
  by_cases hE : G.edgeSet.ncard ≤ 8
  · exact (intervalThickness_le_arboricity G).trans
      (arboricity_le_two_of_card_le_five_of_ncard_edgeSet_le_eight hV hE)
  · let _ : Fintype V := Fintype.ofFinite V
    classical
    have hE9 : 9 ≤ G.edgeSet.ncard := by omega
    have hcard_le : Fintype.card V ≤ 5 := by rwa [Fintype.card_eq_nat_card]
    have hE_choose : G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
      exact G.card_edgeFinset_le_card_choose_two
    have hcard5 : Fintype.card V = 5 := by
      by_contra hne
      have hle4 : Fintype.card V ≤ 4 := by omega
      have hch : (Fintype.card V).choose 2 ≤ Nat.choose 4 2 := Nat.choose_le_choose 2 hle4
      have hc4 : Nat.choose 4 2 = 6 := by decide
      omega
    have hex_v0 : ∃ v₀ : V, ∀ x y : V, x ≠ y → x ≠ v₀ → y ≠ v₀ → G.Adj x y := by
      by_cases htop : G = ⊤
      · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        exact ⟨Classical.arbitrary V, fun x y hxy _ _ ↦ htop ▸ hxy⟩
      · have hex_nonedge : ∃ v₀ u₀ : V, v₀ ≠ u₀ ∧ ¬ G.Adj v₀ u₀ := by
          by_contra hnone
          push Not at hnone
          apply htop
          ext x y
          exact ⟨fun h ↦ h.ne, fun hxy ↦ hnone x y hxy⟩
        obtain ⟨v₀, u₀, hv₀u₀, hnotadj⟩ := hex_nonedge
        have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset.erase s(v₀, u₀) := by
          intro e he
          rw [Finset.mem_erase, mem_edgeFinset]
          refine ⟨fun heq ↦ hnotadj ?_, ?_⟩
          · rw [← mem_edgeSet, ← heq]; exact mem_edgeFinset.mp he
          · induction e using Sym2.ind with | _ a b => exact (mem_edgeFinset.mp he).ne
        have htop_card : #((⊤ : SimpleGraph V).edgeFinset) = 10 := by
          rw [card_edgeFinset_top_eq_card_choose_two, hcard5]; decide
        have herase_card : #((⊤ : SimpleGraph V).edgeFinset.erase s(v₀, u₀)) = 9 := by
          rw [Finset.card_erase_of_mem (mem_edgeFinset.mpr hv₀u₀), htop_card]
        have hcard_ge : 9 ≤ #G.edgeFinset := by
          rwa [← Set.ncard_coe_finset, coe_edgeFinset]
        have heq_finset : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset.erase s(v₀, u₀) :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        refine ⟨v₀, fun x y hxy hxv hyv ↦ ?_⟩
        rw [← mem_edgeSet, ← mem_edgeFinset, heq_finset, Finset.mem_erase, mem_edgeFinset]
        refine ⟨fun heq ↦ ?_, hxy⟩
        have hmem := Sym2.mem_mk_left v₀ u₀
        rw [← heq, Sym2.mem_iff] at hmem
        exact hmem.elim (fun h ↦ hxv h.symm) (fun h ↦ hyv h.symm)
    obtain ⟨v₀, hv₀⟩ := hex_v0
    let H₁ : SimpleGraph V := G.between ({v₀}ᶜ) ({v₀}ᶜ)
    let H₂ : SimpleGraph V := G.between ({v₀}) ({v₀}ᶜ)
    have hH₁_col : H₁.IsIntervalColorable := by
      have hcard4 : Fintype.card ({v₀}ᶜ : Set V) = 4 := by
        have hcongr : Fintype.card ({v₀}ᶜ : Set V) = Fintype.card {x : V // x ≠ v₀} :=
          Fintype.card_congr ⟨fun x ↦ ⟨x.val, x.property⟩, fun x ↦ ⟨x.val, x.property⟩, fun _ ↦
              rfl, fun _ ↦ rfl⟩
        rw [hcongr, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard5]
      have hiso : H₁.induce ({v₀}ᶜ : Set V) ≃g completeGraph ({v₀}ᶜ : Set V) := ⟨Equiv.refl _, by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        simp only [Equiv.refl_apply, comap_adj, H₁, between_adj, Set.mem_compl_iff,
          Set.mem_singleton_iff, completeGraph_eq_top, top_adj, ne_eq, Subtype.mk.injEq]
        refine ⟨fun hxy ↦ ⟨hv₀ x y hxy hx hy, Or.inl ⟨hx, hy⟩⟩, fun h ↦ h.1.ne⟩⟩
      have hsupp : H₁.support ⊆ ({v₀}ᶜ : Set V) := fun u hu ↦ by
        obtain ⟨w, hw⟩ := hu
        exact (hw.2).elim (fun h ↦ h.1) (fun h ↦ h.1)
      have hcomp := isIntervalColorable_completeGraph_even Nat.two_pos hcard4
      exact isIntervalColorable_of_support_subset hsupp (hiso.isIntervalColorable_iff.mpr hcomp)
    have hH₂_col : H₂ = ⊥ ∨ H₂.IsIntervalColorable := by
      by_cases hbot : H₂ = ⊥
      · exact Or.inl hbot
      · refine Or.inr (isIntervalColorable_of_isBipartiteWith_card_le_three hbot
          (between_isBipartiteWith disjoint_compl_right) ?_)
        simp
    let F : Fin 2 → SimpleGraph V := fun i ↦ if i = 0 then H₁ else H₂
    refine intervalThickness_le_of_cover_or_bot F (fun i ↦ ?_) (fun i ↦ ?_) ?_ (fun i j hij ↦ ?_)
    · fin_cases i
      · exact Or.inr hH₁_col
      · exact hH₂_col
    · fin_cases i <;> exact between_le
    · ext x y
      rw [iSup_adj]
      refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> exact between_le hi, fun hxy ↦ ?_⟩
      by_cases hx : x = v₀
      · subst hx
        exact ⟨1, hxy, Or.inl ⟨rfl, fun h ↦ hxy.ne (Eq.symm h)⟩⟩
      · by_cases hy : y = v₀
        · subst hy
          exact ⟨1, hxy, Or.inr ⟨hx, rfl⟩⟩
        · exact ⟨0, hxy, Or.inl ⟨hx, hy⟩⟩
    · fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      all_goals
        rw [Set.disjoint_left]
        intro e he₁ he₂
        induction e using Sym2.ind with | _ x y =>
        obtain ⟨_, hx1 | hx1⟩ := he₁ <;> obtain ⟨_, hx2 | hx2⟩ := he₂ <;> simp_all

/-- **Asratian–Casselgren–Petrosyan (`[ACP]`) upper bound**: every finite simple graph `G` on `n`
vertices has interval thickness at most `2 * ⌈n / 5⌉` (`2 * ((n + 4) / 5)`). -/
theorem intervalThickness_le_two_mul_ceil_div_five [Finite V] (G : SimpleGraph V) :
    G.intervalThickness ≤ 2 * ((Nat.card V + 4) / 5) := by
  let n := Nat.card V
  let q := (n + 4) / 5
  by_cases hn0 : n = 0
  · let _ : Fintype V := Fintype.ofFinite V
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by rw [Fintype.card_eq_nat_card]; exact hn0)
    have hbot : G = ⊥ := Subsingleton.elim _ _
    rw [hbot, intervalThickness_bot]
    exact Nat.zero_le _
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hq_pos : 0 < q := by dsimp only [q]; omega
    have hn_le_5q : n ≤ 5 * q := by dsimp only [q]; omega
    let _ : Fintype V := Fintype.ofFinite V
    classical
    let e : V ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_eq_nat_card])
    let blk (v : V) : Fin q := ⟨(e v).val / 5, by have := (e v).isLt; omega⟩
    let B (c : Fin q) : Set V := {v : V | blk v = c}
    let B₀ (c : Fin q) : Set V := {v : V | blk v = c ∧ (e v).val % 5 < 3}
    let B₁ (c : Fin q) : Set V := {v : V | blk v = c ∧ 3 ≤ (e v).val % 5}
    have hB_disj : ∀ {c₁ c₂ : Fin q}, c₁ ≠ c₂ → Disjoint (B c₁) (B c₂) := by
      intro c₁ c₂ hne
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
    have hB_card : ∀ c : Fin q, (B c).ncard ≤ 5 := fun c ↦ by
      rw [← Nat.card_coe_set_eq]
      have hle := Nat.card_le_card_of_injective
        (fun v : B c ↦ (⟨(e v.val).val % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5)) ?_
      · simpa only [Nat.card_fin] using hle
      · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
        have hdiv : (e v₁).val / 5 = (e v₂).val / 5 := congrArg Fin.val (hv₁.trans hv₂.symm)
        have hmod : (e v₁).val % 5 = (e v₂).val % 5 := by
          simpa using congrArg Fin.val h
        have heq : (e v₁).val = (e v₂).val := by omega
        exact Subtype.ext (e.injective (Fin.ext heq))
    have hB₀_card : ∀ c : Fin q, (B₀ c).ncard ≤ 3 := fun c ↦ by
      rw [← Nat.card_coe_set_eq]
      have hle := Nat.card_le_card_of_injective
        (fun v : B₀ c ↦ (⟨(e v.val).val % 5, v.property.2⟩ : Fin 3)) ?_
      · simpa only [Nat.card_fin] using hle
      · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
        have hdiv : (e v₁).val / 5 = (e v₂).val / 5 := congrArg Fin.val (hv₁.1.trans hv₂.1.symm)
        have hmod : (e v₁).val % 5 = (e v₂).val % 5 := by
          simpa using congrArg Fin.val h
        have heq : (e v₁).val = (e v₂).val := by omega
        exact Subtype.ext (e.injective (Fin.ext heq))
    have hB₁_card : ∀ c : Fin q, (B₁ c).ncard ≤ 3 := fun c ↦ by
      rw [← Nat.card_coe_set_eq]
      have hle := Nat.card_le_card_of_injective
        (fun v : B₁ c ↦ (⟨(e v.val).val % 5 - 3,
          by have := Nat.mod_lt (e v.val).val (by omega : 0 < 5); omega⟩ : Fin 3)) ?_
      · simpa only [Nat.card_fin] using hle
      · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
        have hdiv : (e v₁).val / 5 = (e v₂).val / 5 := congrArg Fin.val (hv₁.1.trans hv₂.1.symm)
        have hmod : (e v₁).val % 5 = (e v₂).val % 5 := by
          have h' : (e v₁).val % 5 - 3 = (e v₂).val % 5 - 3 := by
            simpa using congrArg Fin.val h
          have h1 := hv₁.2; have h2 := hv₂.2
          omega
        have heq : (e v₁).val = (e v₂).val := by omega
        exact Subtype.ext (e.injective (Fin.ext heq))
    have hI_ex : ∀ c : Fin q, ∃ I : Fin 2 → SimpleGraph V,
        (∀ b, I b = ⊥ ∨ (I b).IsIntervalColorable) ∧
        (∀ b, I b ≤ G.between (B c) (B c)) ∧
        (⨆ b, I b = G.between (B c) (B c)) ∧
        Pairwise (fun b₁ b₂ ↦ Disjoint (I b₁).edgeSet (I b₂).edgeSet) := by
      intro c
      rw [← intervalThickness_le_iff_exists_or_bot]
      have hsupp : (G.between (B c) (B c)).support ⊆ B c := fun u ⟨w, hw⟩ ↦
        hw.2.elim (fun h ↦ h.1) (fun h ↦ h.1)
      refine (intervalThickness_le_of_support_subset hsupp).trans
        (intervalThickness_le_two_of_card_le_five ?_)
      rw [Nat.card_coe_set_eq]; exact hB_card c
    let I : Fin q → Fin 2 → SimpleGraph V := fun c ↦ (hI_ex c).choose
    have hI : ∀ c, (∀ b, I c b = ⊥ ∨ (I c b).IsIntervalColorable) ∧
        (∀ b, I c b ≤ G.between (B c) (B c)) ∧ (⨆ b, I c b = G.between (B c) (B c)) ∧
        Pairwise (fun b₁ b₂ ↦ Disjoint (I c b₁).edgeSet (I c b₂).edgeSet) :=
      fun c ↦ (hI_ex c).choose_spec
    have hI_supp : ∀ c b u, ¬ (I c b).IsIsolated u → u ∈ B c := by
      intro c b u hu
      obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr hu
      have hw' := (hI c).2.1 b hw
      exact hw'.2.elim (fun h ↦ h.1) (fun h ↦ h.1)
    let Bpart (c : Fin q) (b : Fin 2) : Set V := if b = 0 then B₀ c else B₁ c
    let Hcross (c₁ c₂ : Fin q) (b : Fin 2) : SimpleGraph V := G.between (Bpart c₁ b) (B c₂)
    have hBpart_sub : ∀ c b, Bpart c b ⊆ B c := by
      intro c b v hv
      fin_cases b
      · exact hv.1
      · exact hv.1
    have hBpart_card : ∀ c b, (Bpart c b).ncard ≤ 3 := by
      intro c b; fin_cases b
      · exact hB₀_card c
      · exact hB₁_card c
    have hcross_col : ∀ {c₁ c₂ : Fin q}, c₁ ≠ c₂ → ∀ b,
        Hcross c₁ c₂ b = ⊥ ∨ (Hcross c₁ c₂ b).IsIntervalColorable := by
      intro c₁ c₂ hne b
      by_cases hbot : Hcross c₁ c₂ b = ⊥
      · exact Or.inl hbot
      · have hdisj : Disjoint (Bpart c₁ b) (B c₂) :=
          (hB_disj hne).mono_left (hBpart_sub c₁ b)
        exact Or.inr (isIntervalColorable_of_isBipartiteWith_card_le_three hbot
          (between_isBipartiteWith hdisj) (hBpart_card c₁ b))
    have hcross_supp : ∀ c₁ c₂ b u, ¬ (Hcross c₁ c₂ b).IsIsolated u → u ∈ B c₁ ∨ u ∈ B c₂ := by
      intro c₁ c₂ b u hu
      obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr hu
      rcases hw.2 with ⟨hu1, _⟩ | ⟨hu2, _⟩
      · exact Or.inl (hBpart_sub c₁ b hu1)
      · exact Or.inr hu2
    by_cases heven : Even q
    · have heven_card : Even (Fintype.card (Fin q)) := by simpa only [Fintype.card_fin] using heven
      obtain ⟨F₀, hF₀⟩ := exists_isKFactorization_top_of_even_card heven_card
      let eFin : Fin (q - 1) ≃ Fin (Fintype.card (Fin q) - 1) :=
        (Fin.castOrderIso (by rw [Fintype.card_fin])).toEquiv
      let F : Fin (q - 1) → SimpleGraph (Fin q) := F₀ ∘ eFin
      have hF : (⊤ : SimpleGraph (Fin q)).IsKFactorization 1 F := hF₀.comp_equiv eFin
      have hex_μ : ∀ r : Fin (q - 1),
          ∃ (μ : Fin q → Fin q) (hμ : (⊤ : SimpleGraph (Fin q)).IsOneFactor μ),
            hμ.toSimpleGraph = F r :=
        fun r ↦ isKFactor_one_iff_exists_isOneFactor.mp (hF.isKFactor r)
      let μ (r : Fin (q - 1)) : Fin q → Fin q := (hex_μ r).choose
      have hμ : ∀ r, ∃ hμ : (⊤ : SimpleGraph (Fin q)).IsOneFactor (μ r), hμ.toSimpleGraph = F r :=
        fun r ↦ (hex_μ r).choose_spec
      have hμ_inv : ∀ r c, μ r (μ r c) = c := fun r c ↦ (hμ r).choose.apply_apply c
      have hμ_ne : ∀ r c, μ r c ≠ c := fun r c ↦ (hμ r).choose.ne c
      have hF_adj : ∀ r c₁ c₂, (F r).Adj c₁ c₂ ↔ μ r c₁ = c₂ := fun r c₁ c₂ ↦ by
        rw [← (hμ r).choose_spec]; rfl
      let K : Fin 2 ⊕ (Fin (q - 1) × Fin 2) → SimpleGraph V
        | .inl b => ⨆ c : Fin q, I c b
        | .inr (r, b) => ⨆ c : {c : Fin q // c.val < (μ r c).val}, Hcross c.val (μ r c.val) b
      have hcol : ∀ idx, K idx = ⊥ ∨ (K idx).IsIntervalColorable := by
        rintro (b | ⟨r, b⟩)
        · by_cases hbot : K (.inl b) = ⊥
          · exact Or.inl hbot
          · refine Or.inr (isIntervalColorable_iSup_of_pairwise_disjoint_support
              (fun c₁ c₂ v hne hv ↦ fun w hw ↦ ?_) (fun c ↦ (hI c).1 b) ?_)
            · exact hne ((hI_supp c₁ b v hv).symm.trans (hI_supp c₂ b v hw.not_isIsolated_left))
            · by_contra hnone; push Not at hnone; apply hbot
              ext u v; simp only [K, iSup_adj, bot_adj, iff_false]
              rintro ⟨c, hc⟩; rw [hnone c] at hc; exact hc
        · by_cases hbot : K (.inr (r, b)) = ⊥
          · exact Or.inl hbot
          · refine Or.inr (isIntervalColorable_iSup_of_pairwise_disjoint_support
              (fun c₁ c₂ v hne hv ↦ fun w hw ↦ ?_)
              (fun c ↦ hcross_col (hμ_ne r c.val).symm b) ?_)
            · have hv1 := hcross_supp c₁.val (μ r c₁.val) b v hv
              have hv2 := hcross_supp c₂.val (μ r c₂.val) b v hw.not_isIsolated_left
              have hceq : ∀ x y : Fin q, v ∈ B x → v ∈ B y → x = y :=
                fun x y hx hy ↦ hx.symm.trans hy
              rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
              · exact hne (Subtype.ext (hceq _ _ h1 h2))
              · have heq := hceq _ _ h1 h2
                have hc1 := c₁.property; have hc2 := c₂.property; rw [heq, hμ_inv] at hc1; omega
              · have heq := hceq _ _ h1 h2
                have hc1 := c₁.property; have hc2 := c₂.property; rw [← heq, hμ_inv] at hc2; omega
              · exact hne (Subtype.ext (by
                  have heq := hceq _ _ h1 h2; rw [← hμ_inv r c₁.val, heq, hμ_inv]))
            · by_contra hnone; push Not at hnone; apply hbot
              ext u v; simp only [K, iSup_adj, bot_adj, iff_false]
              rintro ⟨c, hc⟩; rw [hnone c] at hc; exact hc
      have hLe : ∀ idx, K idx ≤ G := by
        rintro (b | ⟨r, b⟩)
        · exact iSup_le fun c ↦ ((hI c).2.1 b).trans between_le
        · exact iSup_le fun _ ↦ between_le
      have hSup : ⨆ idx, K idx = G := by
        refine le_antisymm (iSup_le hLe) fun u v huv ↦ ?_
        rw [iSup_adj]
        by_cases hblk : blk u = blk v
        · have huv_int : (G.between (B (blk u)) (B (blk u))).Adj u v :=
            ⟨huv, Or.inl ⟨rfl, hblk.symm⟩⟩
          rw [← (hI (blk u)).2.2.1, iSup_adj] at huv_int
          obtain ⟨b, hb⟩ := huv_int
          exact ⟨.inl b, iSup_adj.mpr ⟨blk u, hb⟩⟩
        · have htop_adj : (⊤ : SimpleGraph (Fin q)).Adj (blk u) (blk v) := hblk
          rw [← hF.iSup_eq, iSup_adj] at htop_adj
          obtain ⟨r, hr⟩ := htop_adj
          rw [hF_adj] at hr
          have hlt_or : (blk u).val < (blk v).val ∨ (blk v).val < (blk u).val := by
            have hne' : (blk u).val ≠ (blk v).val := fun h ↦ hblk (Fin.ext h)
            omega
          rcases hlt_or with hlt | hlt
          · have hpart : ∃ b : Fin 2, u ∈ Bpart (blk u) b := by
              by_cases hmod : (e u).val % 5 < 3
              · exact ⟨0, rfl, hmod⟩
              · exact ⟨1, rfl, by omega⟩
            obtain ⟨b, hb⟩ := hpart
            refine ⟨.inr (r, b), iSup_adj.mpr ⟨⟨blk u, by rwa [hr]⟩, ?_⟩⟩
            exact ⟨huv, Or.inl ⟨hb, hr.symm⟩⟩
          · have hvu_blk : μ r (blk v) = blk u := by rw [← hr, hμ_inv]
            have hpart : ∃ b : Fin 2, v ∈ Bpart (blk v) b := by
              by_cases hmod : (e v).val % 5 < 3
              · exact ⟨0, rfl, hmod⟩
              · exact ⟨1, rfl, by omega⟩
            obtain ⟨b, hb⟩ := hpart
            refine ⟨.inr (r, b), iSup_adj.mpr ⟨⟨blk v, by rwa [hvu_blk]⟩, ?_⟩⟩
            exact ⟨huv, Or.inr ⟨hvu_blk.symm, hb⟩⟩
      have hDisj : Pairwise (fun i j ↦ Disjoint (K i).edgeSet (K j).edgeSet) := by
        intro i j hij
        rw [Set.disjoint_left]
        intro ed he₁ he₂
        induction ed using Sym2.ind with | _ u v =>
        rw [mem_edgeSet] at he₁ he₂
        rcases i with b₁ | ⟨r₁, b₁⟩ <;> rcases j with b₂ | ⟨r₂, b₂⟩
        · rw [iSup_adj] at he₁ he₂
          obtain ⟨c₁, hc₁⟩ := he₁
          obtain ⟨c₂, hc₂⟩ := he₂
          have huc : u ∈ B c₁ := hI_supp c₁ b₁ u hc₁.not_isIsolated_left
          have huc₂ : u ∈ B c₂ := hI_supp c₂ b₂ u hc₂.not_isIsolated_left
          obtain rfl : c₁ = c₂ := huc.symm.trans huc₂
          have hbne : b₁ ≠ b₂ := fun h ↦ hij (congrArg Sum.inl h)
          exact Set.disjoint_left.mp ((hI c₁).2.2.2 hbne)
            ((I c₁ b₁).mem_edgeSet.mpr hc₁) ((I c₁ b₂).mem_edgeSet.mpr hc₂)
        · rw [iSup_adj] at he₁ he₂
          obtain ⟨c₁, hc₁⟩ := he₁
          obtain ⟨c₂, hc₂⟩ := he₂
          have huc : u ∈ B c₁ := ((hI c₁).2.1 b₁ hc₁).2.elim (fun h ↦ h.1) (fun h ↦ h.1)
          have hvc : v ∈ B c₁ := ((hI c₁).2.1 b₁ hc₁).2.elim (fun h ↦ h.2) (fun h ↦ h.2)
          have hblk_eq : blk u = blk v := huc.trans hvc.symm
          rcases hc₂.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact absurd (hBpart_sub _ _ hu |>.symm.trans (hblk_eq ▸ hv))
              (Ne.symm (hμ_ne r₂ c₂.val))
          · exact absurd (hu.symm.trans (hblk_eq ▸ hBpart_sub _ _ hv)) (hμ_ne r₂ c₂.val)
        · rw [iSup_adj] at he₁ he₂
          obtain ⟨c₁, hc₁⟩ := he₁
          obtain ⟨c₂, hc₂⟩ := he₂
          have huc : u ∈ B c₂ := ((hI c₂).2.1 b₂ hc₂).2.elim (fun h ↦ h.1) (fun h ↦ h.1)
          have hvc : v ∈ B c₂ := ((hI c₂).2.1 b₂ hc₂).2.elim (fun h ↦ h.2) (fun h ↦ h.2)
          have hblk_eq : blk u = blk v := huc.trans hvc.symm
          rcases hc₁.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact absurd (hBpart_sub _ _ hu |>.symm.trans (hblk_eq ▸ hv))
              (Ne.symm (hμ_ne r₁ c₁.val))
          · exact absurd (hu.symm.trans (hblk_eq ▸ hBpart_sub _ _ hv)) (hμ_ne r₁ c₁.val)
        · rw [iSup_adj] at he₁ he₂
          obtain ⟨c₁, hc₁⟩ := he₁
          obtain ⟨c₂, hc₂⟩ := he₂
          have hF1 : (F r₁).Adj (blk u) (blk v) := by
            rcases hc₁.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have hbu : blk u = c₁.val := hBpart_sub _ _ hu
              have hbv : blk v = μ r₁ c₁.val := hv
              rw [hbu, hbv, hF_adj]
            · have hbu : blk u = μ r₁ c₁.val := hu
              have hbv : blk v = c₁.val := hBpart_sub _ _ hv
              rw [hbu, hbv, adj_comm, hF_adj]
          have hF2 : (F r₂).Adj (blk u) (blk v) := by
            rcases hc₂.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have hbu : blk u = c₂.val := hBpart_sub _ _ hu
              have hbv : blk v = μ r₂ c₂.val := hv
              rw [hbu, hbv, hF_adj]
            · have hbu : blk u = μ r₂ c₂.val := hu
              have hbv : blk v = c₂.val := hBpart_sub _ _ hv
              rw [hbu, hbv, adj_comm, hF_adj]
          by_cases hr : r₁ = r₂
          · subst hr
            have hbne : b₁ ≠ b₂ := fun h ↦ hij (by rw [h])
            have hc12 : c₁ = c₂ := by
              rcases hc₁.2 with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ <;>
                rcases hc₂.2 with ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩
              · exact Subtype.ext ((hBpart_sub _ _ hu₁).symm.trans (hBpart_sub _ _ hu₂))
              · have := (hBpart_sub _ _ hu₁).symm.trans hu₂
                have := hv₁.symm.trans (hBpart_sub _ _ hv₂)
                have h1 := c₁.property; have h2 := c₂.property; omega
              · have := hu₁.symm.trans (hBpart_sub _ _ hu₂)
                have := (hBpart_sub _ _ hv₁).symm.trans hv₂
                have h1 := c₁.property; have h2 := c₂.property; omega
              · exact Subtype.ext ((hBpart_sub _ _ hv₁).symm.trans (hBpart_sub _ _ hv₂))
            subst hc12
            rcases hc₁.2 with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ <;>
              rcases hc₂.2 with ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩
            · fin_cases b₁ <;> fin_cases b₂ <;> try exact (hbne rfl).elim
              · exact absurd hu₁.2 (not_lt.mpr hu₂.2)
              · exact absurd hu₂.2 (not_lt.mpr hu₁.2)
            · exact (hB_disj (hμ_ne r₁ c₁.val)).le_bot ⟨hu₂, hBpart_sub _ _ hu₁⟩
            · exact (hB_disj (hμ_ne r₁ c₁.val)).le_bot ⟨hu₁, hBpart_sub _ _ hu₂⟩
            · fin_cases b₁ <;> fin_cases b₂ <;> try exact (hbne rfl).elim
              · exact absurd hv₁.2 (not_lt.mpr hv₂.2)
              · exact absurd hv₂.2 (not_lt.mpr hv₁.2)
          · have hbot : F r₁ ⊓ F r₂ = ⊥ := disjoint_iff.mp (hF.pairwise_disjoint hr)
            have hadj_inf : (F r₁ ⊓ F r₂).Adj (blk u) (blk v) := ⟨hF1, hF2⟩
            rw [hbot, bot_adj] at hadj_inf
            exact hadj_inf
      have hbd := intervalThickness_le_of_finite_partition_or_bot K hcol hLe hSup hDisj
      have hcard : Nat.card (Fin 2 ⊕ Fin (q - 1) × Fin 2) = 2 * q := by
        simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin]
        omega
      exact hbd.trans_eq hcard
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
      have hqm : q = 2 * m + 1 := hm
      let eZ : Fin q ≃ ZMod (2 * m + 1) :=
        (Fin.castOrderIso hqm).toEquiv.trans (ZMod.finEquiv (2 * m + 1)).symm.toEquiv
      have h2inv : (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) = 1 := by
        have h : ((2 * m + 2 : ℕ) : ZMod (2 * m + 1)) = 1 := by
          rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self,
            zero_add, Nat.cast_one]
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_add,
          mul_one] using h
      let K : (ZMod (2 * m + 1) × Fin 2) → SimpleGraph V := fun ⟨c, b⟩ ↦
        I (eZ.symm c) b ⊔
          ⨆ x : {x : ZMod (2 * m + 1) // x.val < (2 * c - x).val},
            Hcross (eZ.symm x.val) (eZ.symm (2 * c - x.val)) b
      have hcol : ∀ idx, K idx = ⊥ ∨ (K idx).IsIntervalColorable := by
        rintro ⟨c, b⟩
        by_cases hbot : K (c, b) = ⊥
        · exact Or.inl hbot
        · let F₀ : Option {x : ZMod (2 * m + 1) // x.val < (2 * c - x).val} → SimpleGraph V
            | none => I (eZ.symm c) b
            | some x => Hcross (eZ.symm x.val) (eZ.symm (2 * c - x.val)) b
          have hKF : K (c, b) = ⨆ o, F₀ o := by
            ext u v
            simp only [K, sup_adj, iSup_adj, Option.exists, F₀]
          rw [hKF]
          refine Or.inr (isIntervalColorable_iSup_of_pairwise_disjoint_support
            (fun o₁ o₂ v hne hv ↦ fun w hw ↦ ?_) (fun o ↦ ?_) ?_)
          · rcases o₁ with _ | x₁ <;> rcases o₂ with _ | x₂
            · exact (hne rfl).elim
            · have hv1 : v ∈ B (eZ.symm c) := hI_supp _ b v hv
              rcases hcross_supp _ _ b v hw.not_isIsolated_left with hv2 | hv2
              · have heq := eZ.symm.injective (hv1.symm.trans hv2)
                have hx := x₂.property; rw [← heq] at hx
                have heq2 : 2 * c - c = c := by ring
                rw [heq2] at hx; omega
              · have heq := eZ.symm.injective (hv1.symm.trans hv2)
                have hx := x₂.property; rw [← heq] at hx
                have heq2 : x₂.val = c := by
                  have : 2 * c - x₂.val = c := heq.symm
                  calc x₂.val = 2 * c - (2 * c - x₂.val) := by ring
                    _ = 2 * c - c := by rw [this]
                    _ = c := by ring
                rw [heq2] at hx; omega
            · have hv2 : v ∈ B (eZ.symm c) := hI_supp _ b v hw.not_isIsolated_left
              rcases hcross_supp _ _ b v hv with hv1 | hv1
              · have heq := eZ.symm.injective (hv2.symm.trans hv1)
                have hx := x₁.property; rw [← heq] at hx
                have heq2 : 2 * c - c = c := by ring
                rw [heq2] at hx; omega
              · have heq := eZ.symm.injective (hv2.symm.trans hv1)
                have hx := x₁.property; rw [← heq] at hx
                have heq2 : x₁.val = c := by
                  have : 2 * c - x₁.val = c := heq.symm
                  calc x₁.val = 2 * c - (2 * c - x₁.val) := by ring
                    _ = 2 * c - c := by rw [this]
                    _ = c := by ring
                rw [heq2] at hx; omega
            · have hx_ne : ∀ x : {x : ZMod (2 * m + 1) // x.val < (2 * c - x).val},
                  x.val ≠ 2 * c - x.val := fun x heq ↦ by
                have hlt := x.property; rw [← heq] at hlt; exact Nat.lt_irrefl _ hlt
              rcases hcross_supp _ _ b v hv with h1 | h1 <;>
                rcases hcross_supp _ _ b v hw.not_isIsolated_left with h2 | h2
              · exact hne (congrArg some (Subtype.ext (eZ.symm.injective (h1.symm.trans h2))))
              · have heq := eZ.symm.injective (h1.symm.trans h2)
                have hx2 : x₂.val = 2 * c - x₁.val := by
                  calc x₂.val = 2 * c - (2 * c - x₂.val) := by ring
                    _ = 2 * c - x₁.val := by rw [← heq]
                have hx1 := x₁.property; have hlt2 := x₂.property; rw [heq] at hx1; rw [hx2] at hlt2
                have h2c : 2 * c - (2 * c - x₁.val) = x₁.val := by ring
                rw [h2c] at hlt2; omega
              · have heq := eZ.symm.injective (h1.symm.trans h2)
                have hx1 : x₁.val = 2 * c - x₂.val := by
                  calc x₁.val = 2 * c - (2 * c - x₁.val) := by ring
                    _ = 2 * c - x₂.val := by rw [heq]
                have hlt1 := x₁.property; have hlt2 :=
                    x₂.property; rw [← heq] at hlt2; rw [hx1] at hlt1
                have h2c : 2 * c - (2 * c - x₂.val) = x₂.val := by ring
                rw [h2c] at hlt1; omega
              · have heq := eZ.symm.injective (h1.symm.trans h2)
                have heqx : x₁.val = x₂.val := by
                  calc x₁.val = 2 * c - (2 * c - x₁.val) := by ring
                    _ = 2 * c - (2 * c - x₂.val) := by rw [heq]
                    _ = x₂.val := by ring
                exact hne (congrArg some (Subtype.ext heqx))
          · rcases o with _ | x
            · exact (hI _).1 b
            · refine hcross_col (fun heq ↦ ?_) b
              have h1 : x.val = 2 * c - x.val := eZ.symm.injective heq
              have hlt := x.property; rw [← h1] at hlt; exact Nat.lt_irrefl _ hlt
          · by_contra hnone; push Not at hnone; apply hbot
            rw [hKF]; ext u v; simp only [iSup_adj, bot_adj, iff_false]
            rintro ⟨o, ho⟩; rw [hnone o] at ho; exact ho
      have hLe : ∀ idx, K idx ≤ G := by
        rintro ⟨c, b⟩
        exact sup_le (((hI _).2.1 b).trans between_le) (iSup_le fun _ ↦ between_le)
      have hSup : ⨆ idx, K idx = G := by
        refine le_antisymm (iSup_le hLe) fun u v huv ↦ ?_
        rw [iSup_adj]
        let x := eZ (blk u); let y := eZ (blk v)
        by_cases hxy : x = y
        · have hblk : blk u = blk v := eZ.injective hxy
          have huv_int : (G.between (B (blk u)) (B (blk u))).Adj u v :=
            ⟨huv, Or.inl ⟨rfl, hblk.symm⟩⟩
          rw [← (hI (blk u)).2.2.1, iSup_adj] at huv_int
          obtain ⟨b, hb⟩ := huv_int
          refine ⟨(x, b), Or.inl ?_⟩
          simpa [x] using hb
        · let c := ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (x + y)
          have h2c : 2 * c = x + y := by
            dsimp only [c]
            calc 2 * (((m + 1 : ℕ) : ZMod (2 * m + 1)) * (x + y))
                = (2 * ((m + 1 : ℕ) : ZMod (2 * m + 1))) * (x + y) := by ring
              _ = 1 * (x + y) := by rw [h2inv]
              _ = x + y := one_mul _
          have hy_eq : y = 2 * c - x := by rw [h2c]; ring
          have hx_eq : x = 2 * c - y := by rw [h2c]; ring
          have hval_ne : x.val ≠ y.val := fun h ↦ hxy (ZMod.val_injective (2 * m + 1) h)
          rcases (by omega : x.val < y.val ∨ y.val < x.val) with hlt | hlt
          · have hpart : ∃ b : Fin 2, u ∈ Bpart (blk u) b := by
              by_cases hmod : (e u).val % 5 < 3
              · exact ⟨0, rfl, hmod⟩
              · exact ⟨1, rfl, by omega⟩
            obtain ⟨b, hb⟩ := hpart
            refine ⟨(c, b), Or.inr (iSup_adj.mpr ⟨⟨x, by rwa [← hy_eq]⟩, ?_⟩)⟩
            have hx_blk : eZ.symm x = blk u := eZ.symm_apply_apply (blk u)
            have hy_blk : eZ.symm (2 * c - x) = blk v := by
              rw [← hy_eq]; exact eZ.symm_apply_apply _
            rw [hx_blk, hy_blk]
            exact ⟨huv, Or.inl ⟨hb, rfl⟩⟩
          · have hpart : ∃ b : Fin 2, v ∈ Bpart (blk v) b := by
              by_cases hmod : (e v).val % 5 < 3
              · exact ⟨0, rfl, hmod⟩
              · exact ⟨1, rfl, by omega⟩
            obtain ⟨b, hb⟩ := hpart
            refine ⟨(c, b), Or.inr (iSup_adj.mpr ⟨⟨y, by rwa [← hx_eq]⟩, ?_⟩)⟩
            have hy_blk : eZ.symm y = blk v := eZ.symm_apply_apply (blk v)
            have hx_blk : eZ.symm (2 * c - y) = blk u := by
              rw [← hx_eq]; exact eZ.symm_apply_apply _
            rw [hy_blk, hx_blk]
            exact ⟨huv, Or.inr ⟨rfl, hb⟩⟩
      have hDisj : Pairwise (fun i j ↦ Disjoint (K i).edgeSet (K j).edgeSet) := by
        rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ hij
        rw [Set.disjoint_left]
        intro ed he₁ he₂
        induction ed using Sym2.ind with | _ u v =>
        rw [mem_edgeSet] at he₁ he₂
        rcases he₁ with hI1 | hC1 <;> rcases he₂ with hI2 | hC2
        · have huc₁ : u ∈ B (eZ.symm c₁) := hI_supp _ b₁ u hI1.not_isIsolated_left
          have huc₂ : u ∈ B (eZ.symm c₂) := hI_supp _ b₂ u hI2.not_isIsolated_left
          have hc_eq : c₁ = c₂ := eZ.symm.injective (huc₁.symm.trans huc₂)
          subst hc_eq
          have hbne : b₁ ≠ b₂ := fun h ↦ hij (by rw [h])
          exact Set.disjoint_left.mp ((hI _).2.2.2 hbne)
            ((I _ b₁).mem_edgeSet.mpr hI1) ((I _ b₂).mem_edgeSet.mpr hI2)
        · rw [iSup_adj] at hC2
          obtain ⟨x, hx⟩ := hC2
          have huc : u ∈ B (eZ.symm c₁) := ((hI _).2.1 b₁ hI1).2.elim (fun h ↦ h.1) (fun h ↦ h.1)
          have hvc : v ∈ B (eZ.symm c₁) := ((hI _).2.1 b₁ hI1).2.elim (fun h ↦ h.2) (fun h ↦ h.2)
          have hblk_eq : blk u = blk v := huc.trans hvc.symm
          have hx_ne : x.val ≠ 2 * c₂ - x.val := fun h ↦ by
            have hlt := x.property; rw [← h] at hlt; exact Nat.lt_irrefl _ hlt
          rcases hx.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact absurd (eZ.symm.injective ((hBpart_sub _ _ hu).symm.trans (hblk_eq ▸ hv))) hx_ne
          · exact absurd (eZ.symm.injective (hu.symm.trans (hblk_eq ▸ hBpart_sub _ _ hv)))
              hx_ne.symm
        · rw [iSup_adj] at hC1
          obtain ⟨x, hx⟩ := hC1
          have huc : u ∈ B (eZ.symm c₂) := ((hI _).2.1 b₂ hI2).2.elim (fun h ↦ h.1) (fun h ↦ h.1)
          have hvc : v ∈ B (eZ.symm c₂) := ((hI _).2.1 b₂ hI2).2.elim (fun h ↦ h.2) (fun h ↦ h.2)
          have hblk_eq : blk u = blk v := huc.trans hvc.symm
          have hx_ne : x.val ≠ 2 * c₁ - x.val := fun h ↦ by
            have hlt := x.property; rw [← h] at hlt; exact Nat.lt_irrefl _ hlt
          rcases hx.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact absurd (eZ.symm.injective ((hBpart_sub _ _ hu).symm.trans (hblk_eq ▸ hv))) hx_ne
          · exact absurd (eZ.symm.injective (hu.symm.trans (hblk_eq ▸ hBpart_sub _ _ hv)))
              hx_ne.symm
        · rw [iSup_adj] at hC1 hC2
          obtain ⟨x₁, hx₁⟩ := hC1
          obtain ⟨x₂, hx₂⟩ := hC2
          have hsum1 : eZ (blk u) + eZ (blk v) = 2 * c₁ := by
            rcases hx₁.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have h1 := eZ.apply_symm_apply x₁.val
              have h2 := eZ.apply_symm_apply (2 * c₁ - x₁.val)
              rw [← hBpart_sub _ _ hu] at h1; rw [← hv] at h2
              rw [h1, h2]; ring
            · have h1 := eZ.apply_symm_apply x₁.val
              have h2 := eZ.apply_symm_apply (2 * c₁ - x₁.val)
              rw [← hBpart_sub _ _ hv] at h1; rw [← hu] at h2
              rw [h1, h2]; ring
          have hsum2 : eZ (blk u) + eZ (blk v) = 2 * c₂ := by
            rcases hx₂.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have h1 := eZ.apply_symm_apply x₂.val
              have h2 := eZ.apply_symm_apply (2 * c₂ - x₂.val)
              rw [← hBpart_sub _ _ hu] at h1; rw [← hv] at h2
              rw [h1, h2]; ring
            · have h1 := eZ.apply_symm_apply x₂.val
              have h2 := eZ.apply_symm_apply (2 * c₂ - x₂.val)
              rw [← hBpart_sub _ _ hv] at h1; rw [← hu] at h2
              rw [h1, h2]; ring
          have hc_eq : c₁ = c₂ := by
            have h2c : 2 * c₁ = 2 * c₂ := hsum1.symm.trans hsum2
            calc c₁ = (2 * ((m + 1 : ℕ) : ZMod (2 * m + 1))) * c₁ := by rw [h2inv, one_mul]
              _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * c₁) := by ring
              _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * c₂) := by rw [h2c]
              _ = (2 * ((m + 1 : ℕ) : ZMod (2 * m + 1))) * c₂ := by ring
              _ = c₂ := by rw [h2inv, one_mul]
          subst hc_eq
          have hbne : b₁ ≠ b₂ := fun h ↦ hij (by rw [h])
          have hx12 : x₁ = x₂ := by
            rcases hx₁.2 with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ <;>
              rcases hx₂.2 with ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩
            · exact Subtype.ext (eZ.symm.injective
                ((hBpart_sub _ _ hu₁).symm.trans (hBpart_sub _ _ hu₂)))
            · have h1 : x₁.val = 2 * c₁ - x₂.val :=
                eZ.symm.injective ((hBpart_sub _ _ hu₁).symm.trans hu₂)
              have h2 : 2 * c₁ - x₁.val = x₂.val :=
                eZ.symm.injective (hv₁.symm.trans (hBpart_sub _ _ hv₂))
              have hx1 := x₁.property; have hx2 := x₂.property
              rw [h2] at hx1
              rw [h1] at hx1
              omega
            · have h1 : 2 * c₁ - x₁.val = x₂.val :=
                eZ.symm.injective (hu₁.symm.trans (hBpart_sub _ _ hu₂))
              have h2 : x₁.val = 2 * c₁ - x₂.val :=
                eZ.symm.injective ((hBpart_sub _ _ hv₁).symm.trans hv₂)
              have hx1 := x₁.property; have hx2 := x₂.property
              rw [h1] at hx1
              rw [h2] at hx1
              omega
            · exact Subtype.ext (eZ.symm.injective
                ((hBpart_sub _ _ hv₁).symm.trans (hBpart_sub _ _ hv₂)))
          subst hx12
          have hne_end : eZ.symm x₁.val ≠ eZ.symm (2 * c₁ - x₁.val) := fun h ↦ by
            have hlt := x₁.property; rw [← eZ.symm.injective h] at hlt; exact Nat.lt_irrefl _ hlt
          rcases hx₁.2 with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ <;>
            rcases hx₂.2 with ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩
          · fin_cases b₁ <;> fin_cases b₂ <;> try exact (hbne rfl).elim
            · exact absurd hu₁.2 (not_lt.mpr hu₂.2)
            · exact absurd hu₂.2 (not_lt.mpr hu₁.2)
          · exact (hB_disj hne_end).le_bot ⟨hBpart_sub _ _ hu₁, hu₂⟩
          · exact (hB_disj hne_end).le_bot ⟨hBpart_sub _ _ hu₂, hu₁⟩
          · fin_cases b₁ <;> fin_cases b₂ <;> try exact (hbne rfl).elim
            · exact absurd hv₁.2 (not_lt.mpr hv₂.2)
            · exact absurd hv₂.2 (not_lt.mpr hv₁.2)
      have hbd := intervalThickness_le_of_finite_partition_or_bot K hcol hLe hSup hDisj
      have hcard : Nat.card (ZMod (2 * m + 1) × Fin 2) = 2 * q := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card,
          Fintype.card_fin, hqm]; ring
      exact hbd.trans_eq hcard

private def k3Fin (n : ℕ) (hn : 3 ≤ n) : SimpleGraph (Fin n) :=
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  fromEdgeSet {s(v0, v1), s(v1, v2), s(v0, v2)}

private lemma two_le_intervalThickness_k3Fin {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ (k3Fin n hn).intervalThickness := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have h01 : (k3Fin n hn).Adj v0 v1 := by
    simp only [k3Fin, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
      Fin.ext_iff]
    exact ⟨Or.inl rfl, fun h ↦ by dsimp only [v0, v1] at h; omega⟩
  have h12 : (k3Fin n hn).Adj v1 v2 := by
    simp only [k3Fin, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
      Fin.ext_iff]
    exact ⟨Or.inr (Or.inl rfl), fun h ↦ by dsimp only [v1, v2] at h; omega⟩
  have h02 : (k3Fin n hn).Adj v0 v2 := by
    simp only [k3Fin, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
      Fin.ext_iff]
    exact ⟨Or.inr (Or.inr rfl), fun h ↦ by dsimp only [v0, v2] at h; omega⟩
  have h1_le : 1 ≤ (k3Fin n hn).intervalThickness :=
    one_le_intervalThickness_iff.mpr ⟨s(v0, v1), h01⟩
  have hnot_icol : ¬ (k3Fin n hn).IsIntervalColorable := by
    intro hicol
    have hχ := hicol.chromaticNumber_lineGraph_eq_maxDegree
    have hmax_le : (k3Fin n hn).maxDegree ≤ 2 := by
      refine (k3Fin n hn).maxDegree_le_of_forall_degree_le 2 fun v ↦ ?_
      rw [← card_neighborFinset_eq_degree]
      have hsub : (k3Fin n hn).neighborFinset v ⊆ ({v0, v1, v2} : Finset (Fin n)).erase v := by
        intro w hw
        have hadj : (k3Fin n hn).Adj v w := (mem_neighborFinset (k3Fin n hn) v w).mp hw
        simp only [k3Fin, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hadj
        rw [Finset.mem_erase]
        refine ⟨hadj.2.symm, ?_⟩
        rcases hadj.1 with heq | heq | heq <;>
          have hmem := Sym2.mem_mk_right v w <;>
          rw [heq, Sym2.mem_iff] at hmem <;>
          rcases hmem with rfl | rfl <;> simp [v0, v1, v2]
      have hle := Finset.card_le_card hsub
      by_cases hv : v ∈ ({v0, v1, v2} : Finset (Fin n))
      · rw [Finset.card_erase_of_mem hv] at hle
        have h3 : #({v0, v1, v2} : Finset (Fin n)) ≤ 3 := Finset.card_le_three
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        obtain ⟨hv0, hv1, hv2⟩ := hv
        have hnot : (k3Fin n hn).neighborFinset v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have hadj : (k3Fin n hn).Adj v w := (mem_neighborFinset (k3Fin n hn) v w).mp hw
          simp only [k3Fin, fromEdgeSet_adj, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hadj
          rcases hadj.1 with heq | heq | heq <;>
            have hmem := Sym2.mem_mk_left v w <;>
            rw [heq, Sym2.mem_iff] at hmem <;>
            rcases hmem with h | h <;> first | exact hv0 h | exact hv1 h | exact hv2 h
        rw [hnot, Finset.card_empty]; omega
    let f : Fin 3 → (k3Fin n hn).edgeSet
      | 0 => ⟨s(v0, v1), h01⟩
      | 1 => ⟨s(v1, v2), h12⟩
      | 2 => ⟨s(v0, v2), h02⟩
    have hf : Pairwise (fun i j ↦ (k3Fin n hn).lineGraph.Adj (f i) (f j)) := by
      rintro i j hij
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      · exact ⟨fun h ↦ by
          have hs := congrArg Subtype.val h
          simp [f, v0, v1, v2, Fin.ext_iff] at hs, ⟨v1, by simp [f]⟩⟩
      · exact ⟨fun h ↦ by
          have hs := congrArg Subtype.val h
          simp [f, v0, v1, v2, Fin.ext_iff] at hs, ⟨v0, by simp [f]⟩⟩
      · exact ⟨fun h ↦ by
          have hs := congrArg Subtype.val h
          simp [f, v0, v1, v2, Fin.ext_iff] at hs, ⟨v1, by simp [f]⟩⟩
      · exact ⟨fun h ↦ by
          have hs := congrArg Subtype.val h
          simp [f, v0, v1, v2, Fin.ext_iff] at hs, ⟨v2, by simp [f]⟩⟩
      · exact ⟨fun h ↦ by
          have hs := congrArg Subtype.val h
          simp [f, v0, v1, v2, Fin.ext_iff] at hs, ⟨v0, by simp [f]⟩⟩
      · exact ⟨fun h ↦ by
          have hs := congrArg Subtype.val h
          simp [f, v0, v1, v2, Fin.ext_iff] at hs, ⟨v2, by simp [f]⟩⟩
    have hle_χ : (3 : ℕ∞) ≤ (k3Fin n hn).lineGraph.chromaticNumber :=
      le_chromaticNumber_of_pairwise_adj (by simp) f hf
    rw [hχ] at hle_χ
    have h3 : (3 : ℕ∞) ≤ (2 : ℕ∞) := hle_χ.trans (ENat.natCast_le_natCast.mpr hmax_le)
    exact absurd h3 (by decide)
  by_contra hlt
  have heq1 : (k3Fin n hn).intervalThickness = 1 := by omega
  exact hnot_icol (intervalThickness_eq_one_iff.mp heq1)

/-- For every `n ≥ 3`, `2 ≤ maxIntervalThickness n`, witnessed by `K₃ ⊔ ⊥` on `Fin n`. -/
theorem two_le_maxIntervalThickness {n : ℕ} (hn : 3 ≤ n) : 2 ≤ maxIntervalThickness n :=
  le_maxIntervalThickness_iff.mpr ⟨k3Fin n hn, two_le_intervalThickness_k3Fin hn⟩

/-- **Asratian–Casselgren–Petrosyan (`[ACP]`) theorem**: for every `n ≥ 3`,
`2 ≤ maxIntervalThickness n ≤ 2 * ⌈n / 5⌉`. -/
theorem two_le_maxIntervalThickness_and_le_two_mul {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ maxIntervalThickness n ∧ maxIntervalThickness n ≤ 2 * ((n + 4) / 5) :=
  ⟨two_le_maxIntervalThickness hn,
    maxIntervalThickness_le_iff.mpr fun G ↦ by
      simpa only [Nat.card_fin] using G.intervalThickness_le_two_mul_ceil_div_five⟩

/-- The complete graph `K₃` (`⊤ : SimpleGraph (Fin 3)`) has interval thickness `2`. -/
theorem intervalThickness_completeGraph_fin_three :
    (⊤ : SimpleGraph (Fin 3)).intervalThickness = 2 := by
  refine le_antisymm (intervalThickness_le_two_of_card_le_five (by simp)) ?_
  have htop : (⊤ : SimpleGraph (Fin 3)) = k3Fin 3 (le_refl 3) := by
    ext x y; fin_cases x <;> fin_cases y <;> simp [k3Fin, fromEdgeSet_adj]
  rw [htop]
  exact two_le_intervalThickness_k3Fin (le_refl 3)

/-- The complete graph `K₄` (`⊤ : SimpleGraph (Fin 4)`) has interval thickness `1`. -/
theorem intervalThickness_completeGraph_fin_four :
    (⊤ : SimpleGraph (Fin 4)).intervalThickness = 1 := by
  rw [intervalThickness_eq_one_iff, ← completeGraph_eq_top]
  exact isIntervalColorable_completeGraph_fin_four

/-- Counterexample showing `SimpleGraph.intervalThickness` is not monotone under subgraph inclusion:
`K₃` embeds as a subgraph of `K₄` with `intervalThickness K₃ = 2 > 1 = intervalThickness K₄`. -/
theorem not_intervalThickness_mono :
    ∃ (H G : SimpleGraph (Fin 4)), H ≤ G ∧ G.intervalThickness < H.intervalThickness := by
  let emb : Fin 3 ↪ Fin 4 := ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
  let H : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 3)).map emb
  have heq : H = k3Fin 4 (by omega) := by
    ext x y
    simp only [H, k3Fin, map_adj, top_adj, fromEdgeSet_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    fin_cases x <;> fin_cases y <;> decide
  have hH_eq : H.intervalThickness = 2 := by
    rw [heq]
    exact le_antisymm (intervalThickness_le_two_of_card_le_five (by simp))
      (two_le_intervalThickness_k3Fin (n := 4) (by omega))
  refine ⟨H, ⊤, le_top, ?_⟩
  rw [intervalThickness_completeGraph_fin_four, hH_eq]
  omega

end ACPTheorem

end SimpleGraph
