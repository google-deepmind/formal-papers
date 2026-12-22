module

public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.HalfEdgeCounting
public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.SixDimPath

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Small-Dimension Slack Bounds and Standard-2-Cycle CKR Bound

This module proves the three small-configuration slack bounds for `3`-core-free acyclic
Cherkashin–Kulikov–Raigorodskii families `V ⊆ {0, 1, -1}ⁿ` without twin `2`-cycles:
- `slack_three_std_one_degTwo`: `(c₂, d₂) = (3, 1)` gives `|twoCycleVecs V| + 1 ≤ 3(n - 2)`;
- `slack_seven_three_std_two_degTwo`: `(n, c₂, d₂) = (7, 3, 2)` gives
  `|twoCycleVecs V| + 2 ≤ 15 + |deadHalfEdges V|`;
- `slack_six_two_std_zero_degTwo`: `(n, c₂, d₂) = (6, 2, 0)` gives `|deadHalfEdges V| ≥ 4` when
  `|twoCycleVecs V| = 8` and `|deadHalfEdges V| ≥ 2` when `|twoCycleVecs V| = 7`.

Combining these with the `6`-dimensional path-of-length-`2` bound (`SixDimPath`) and
`no_core_std_le_ckrFormula_of_slacks` (`HalfEdgeCounting`) yields `no_core_std_le_ckrFormula`.
All results are proved under standard Lean axioms.
-/

namespace Combinatorics.CKR

open Finset

public section

/-! ## Private Combinatorial and Two-Cycle Helpers -/

private theorem twoCycle_l {n : ℕ} {V : Finset (Fin n → ℤ)} {l₁ l₂ : Lit n}
    (h : IsTwoCycle V l₁ l₂) : litKind V l₁ = .star l₂.1 := (isTwoCycle_iff.mp h).1

private theorem twoCycle_r {n : ℕ} {V : Finset (Fin n → ℤ)} {l₁ l₂ : Lit n}
    (h : IsTwoCycle V l₁ l₂) : litKind V l₂ = .star l₁.1 := (isTwoCycle_iff.mp h).2

private theorem finset_eq_triple {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (hc : S.card = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S) (hb : b ∈ S) (hc' : c ∈ S) : S = {a, b, c} :=
  (eq_of_subset_of_card_le (fun _ hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [hc, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc])).symm

private theorem exists_third {α : Type*} [DecidableEq α] {S : Finset α}
    (hc : S.card = 3) {i j : α} (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) :
    ∃ k : α, k ≠ i ∧ k ≠ j ∧ k ∈ S ∧ S = {i, j, k} := by
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  obtain ⟨k, hke⟩ := card_eq_one.mp (by rw [card_erase_of_mem hj', card_erase_of_mem hi, hc])
  obtain ⟨hkj, hker⟩ := mem_erase.mp (hke ▸ mem_singleton_self k)
  obtain ⟨hki, hk⟩ := mem_erase.mp hker
  exact ⟨k, hki, hkj, hk, finset_eq_triple hc hij hki.symm hkj.symm hi hj hk⟩

private theorem card_le_mul_fiber {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) {k : ℕ} (hmap : ∀ a ∈ s, f a ∈ t)
    (hf : ∀ b ∈ t, (s.filter fun a ↦ f a = b).card ≤ k) : s.card ≤ t.card * k := by
  rw [card_eq_sum_card_fiberwise hmap]; exact (sum_le_sum hf).trans (by simp)

private theorem mem_degTwoStdVerts_of_ne_of_fst_eq {n : ℕ} {V : Finset (Fin n → ℤ)}
    {e₁ e₂ : Finset (Lit n)} {l₁ l₂ : Lit n}
    (h₁ : e₁ ∈ stdTwoCycles V) (h₂ : e₂ ∈ stdTwoCycles V) (hne : e₁ ≠ e₂)
    (hl₁ : l₁ ∈ e₁) (hl₂ : l₂ ∈ e₂) (hfst : l₁.1 = l₂.1) : l₁.1 ∈ degTwoStdVerts V := by
  classical
  have hlne : l₁ ≠ l₂ := fun h ↦ hne (stdTwoCycles_eq_of_mem h₁ h₂ hl₁ (h ▸ hl₂))
  have hstd_mem : ∀ {e : Finset (Lit n)} {l : Lit n},
      e ∈ stdTwoCycles V → l ∈ e → ∃ p, IsStdTwoCycle V l p := fun {e l} he hl ↦ by
    obtain ⟨a, b, hab, rfl⟩ := mem_stdTwoCycles.mp he
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact ⟨b, hab⟩
    · exact ⟨a, isStdTwoCycle_symm hab⟩
  obtain ⟨p₁, hp₁⟩ := hstd_mem h₁ hl₁
  obtain ⟨p₂, hp₂⟩ := hstd_mem h₂ hl₂
  rcases l₁ with ⟨x, s₁⟩; rcases l₂ with ⟨y, s₂⟩; simp only at hfst; subst hfst
  rw [mem_degTwoStdVerts, isDegTwoStd_iff]
  cases s₁ <;> cases s₂
  · exact absurd rfl hlne
  · exact ⟨⟨p₂, hp₂⟩, ⟨p₁, hp₁⟩⟩
  · exact ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
  · exact absurd rfl hlne

private theorem twoCycleVecs_subset_biUnion_std {n : ℕ} {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V) (hNoTwin : twinPairs V = ∅) :
    twoCycleVecs V ⊆
      (stdTwoCycles V).biUnion fun e ↦ V.filter fun v ↦ ∀ l ∈ e, v ∈ litVecs V l := by
  classical
  intro v hv
  obtain ⟨hvV, l₁, l₂, h1, h2, hcyc⟩ := mem_twoCycleVecs.mp hv
  rcases twoCycle_cases hV hNoPair hcyc with hstd | htw1 | htw2
  · refine mem_biUnion.mpr ⟨{l₁, l₂}, mem_stdTwoCycles.mpr ⟨l₁, l₂, hstd, rfl⟩,
      mem_filter.mpr ⟨hvV, fun l hl ↦ ?_⟩⟩
    simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl <;> assumption
  · exact absurd (mem_twinPairs (p := (l₁.1, l₂.1, l₂.2)).mpr htw1) (by rw [hNoTwin]; simp)
  · exact absurd (mem_twinPairs (p := (l₂.1, l₁.1, l₁.2)).mpr htw2) (by rw [hNoTwin]; simp)

private theorem filter_pair_lit_eq {n : ℕ} {V : Finset (Fin n → ℤ)} (a b : Fin n) (sa sb : Bool) :
    (V.filter fun v ↦ ∀ l ∈ ({(a, sa), (b, sb)} : Finset (Lit n)), v ∈ litVecs V l) =
      V.filter fun v ↦ v a = litSign sa ∧ v b = litSign sb := by
  ext v; simp only [mem_filter, mem_insert, mem_singleton, mem_litVecs]
  refine ⟨fun ⟨hv, h⟩ ↦ ⟨hv, (h (a, sa) (Or.inl rfl)).2, (h (b, sb) (Or.inr rfl)).2⟩,
    fun ⟨hv, h1, h2⟩ ↦ ⟨hv, fun l hl ↦ ?_⟩⟩
  rcases hl with rfl | rfl <;> exact ⟨hv, by assumption⟩

private theorem card_filter_twoCycle_forbid {n : ℕ} {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V) {l₁ l₂ : Lit n} (hcyc : IsTwoCycle V l₁ l₂)
    {z : Fin n} (hz1 : z ≠ l₁.1) (hz2 : z ≠ l₂.1)
    (hforbid : ∀ v ∈ V, v l₁.1 = litSign l₁.2 → v l₂.1 = litSign l₂.2 → z ∉ vecSupp v) :
    (V.filter fun v ↦ v l₁.1 = litSign l₁.2 ∧ v l₂.1 = litSign l₂.2).card ≤ n - 3 := by
  classical
  set F := V.filter fun v ↦ v l₁.1 = litSign l₁.2 ∧ v l₂.1 = litSign l₂.2
  set S : Finset (Fin n) := ((univ.erase l₁.1).erase l₂.1).erase z
  have hScard : S.card = n - 3 := by
    have h1 : l₂.1 ∈ (univ : Finset (Fin n)).erase l₁.1 :=
      mem_erase.mpr ⟨hcyc.fst_ne.symm, mem_univ _⟩
    have h2 : z ∈ ((univ : Finset (Fin n)).erase l₁.1).erase l₂.1 :=
      mem_erase.mpr ⟨hz2, mem_erase.mpr ⟨hz1, mem_univ _⟩⟩
    rw [card_erase_of_mem h2, card_erase_of_mem h1, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  have h := card_le_mul_fiber (s := F) (t := S.image fun x ↦ ({l₁.1, l₂.1, x} : Finset (Fin n)))
    vecSupp (k := 1)
    (fun v hv ↦ by
      obtain ⟨hvV, h1, h2⟩ := mem_filter.mp hv
      obtain ⟨x, hx1, hx2, hxv, hsupp⟩ := exists_third (card_vecSupp_eq_three hV hvV) hcyc.fst_ne
        (mem_vecSupp.mpr (h1 ▸ litSign_ne_zero _)) (mem_vecSupp.mpr (h2 ▸ litSign_ne_zero _))
      have hxz : x ≠ z := fun h ↦ hforbid v hvV h1 h2 (h ▸ hxv)
      exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hxz, mem_erase.mpr ⟨hx2, mem_erase.mpr
        ⟨hx1, mem_univ _⟩⟩⟩, hsupp.symm⟩)
    (fun T hT ↦ by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hT
      exact (card_le_card fun v hv ↦ by
        simp only [F, mem_filter] at hv ⊢; exact ⟨hv.1.1, hv.2, hv.1.2.1, hv.1.2.2⟩).trans
        (card_filter_twoCycle_eq_triple_le_one hV hcyc x))
  have himg := card_image_le (s := S) (f := fun x ↦ ({l₁.1, l₂.1, x} : Finset (Fin n)))
  omega

private theorem card_twoCycleVecs_le_three_edges {n : ℕ} {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V) (hNoTwin : twinPairs V = ∅)
    {e₁ e₂ e₃ : Finset (Lit n)} (heq : stdTwoCycles V = {e₁, e₂, e₃})
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    (twoCycleVecs V).card ≤
      (V.filter fun v ↦ ∀ l ∈ e₁, v ∈ litVecs V l).card +
      (V.filter fun v ↦ ∀ l ∈ e₂, v ∈ litVecs V l).card +
      (V.filter fun v ↦ ∀ l ∈ e₃, v ∈ litVecs V l).card := by
  classical
  have h1 := (card_le_card (twoCycleVecs_subset_biUnion_std hV hNoPair hNoTwin)).trans
    card_biUnion_le
  rw [heq, sum_insert (by simp [h12, h13]), sum_pair h23] at h1
  omega

/-! ## Slack 1: Three Standard `2`-Cycles and One Degree-`2` Vertex -/

/-- When `c₂ = 3` and `d₂ = 1` with no twin `2`-cycles, the isolated standard `2`-cycle avoids the
unique degree-`2` vertex, giving `|twoCycleVecs V| + 1 ≤ 3(n - 2)`. -/
theorem slack_three_std_one_degTwo {n : ℕ} (hn : 5 ≤ n) {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V) (hNoTwin : twinPairs V = ∅)
    (hc3 : (stdTwoCycles V).card = 3) (hd1 : (degTwoStdVerts V).card = 1) :
    (twoCycleVecs V).card + 1 ≤ 3 * (n - 2) := by
  classical
  obtain ⟨b, hb_eq⟩ := card_eq_one.mp hd1
  have hb : b ∈ degTwoStdVerts V := hb_eq ▸ mem_singleton_self b
  obtain ⟨⟨⟨a, sa⟩, h1⟩, ⟨⟨c, sc⟩, h2⟩⟩ := mem_degTwoStdVerts.mp hb
  have hab : a ≠ b := h1.1.fst_ne.symm
  have hbc : b ≠ c := h2.1.fst_ne
  set e₁ : Finset (Lit n) := {(b, true), (a, sa)}
  set e₂ : Finset (Lit n) := {(b, false), (c, sc)}
  have he1 : e₁ ∈ stdTwoCycles V := mem_stdTwoCycles.mpr ⟨(b, true), (a, sa), h1, rfl⟩
  have he2 : e₂ ∈ stdTwoCycles V := mem_stdTwoCycles.mpr ⟨(b, false), (c, sc), h2, rfl⟩
  have h12 : e₁ ≠ e₂ := fun heq ↦ by
    have hm : (b, false) ∈ e₁ := heq ▸ by simp [e₂]
    simp only [e₁, mem_insert, mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨_, h⟩ | ⟨h, _⟩
    · exact Bool.noConfusion h
    · exact hab h.symm
  obtain ⟨e₃, he3_1, he3_2, he3_mem, hstd_eq⟩ := exists_third hc3 h12 he1 he2
  obtain ⟨⟨p, sp⟩, ⟨q, sq⟩, h3, rfl⟩ := mem_stdTwoCycles.mp he3_mem
  have hnot_abc : ∀ {l : Lit n}, l ∈ ({(p, sp), (q, sq)} : Finset (Lit n)) →
      l.1 ≠ b ∧ l.1 ≠ a ∧ l.1 ≠ c := fun {l} hl ↦ by
    refine ⟨fun hlb ↦ ?_, fun hla ↦ ?_, fun hlc ↦ ?_⟩
    · rcases l with ⟨x, s⟩; simp only at hlb; subst hlb
      cases s
      · exact he3_2 (stdTwoCycles_eq_of_mem he3_mem he2 hl (by simp [e₂]))
      · exact he3_1 (stdTwoCycles_eq_of_mem he3_mem he1 hl (by simp [e₁]))
    · have hdeg := mem_degTwoStdVerts_of_ne_of_fst_eq (l₂ := (a, sa))
        he3_mem he1 he3_1 hl (by simp [e₁]) hla
      rw [hb_eq, mem_singleton] at hdeg; exact hab (hla.symm.trans hdeg)
    · have hdeg := mem_degTwoStdVerts_of_ne_of_fst_eq (l₂ := (c, sc))
        he3_mem he2 he3_2 hl (by simp [e₂]) hlc
      rw [hb_eq, mem_singleton] at hdeg; exact hbc (hlc.symm.trans hdeg).symm
  obtain ⟨hpb, hpa, hpc⟩ := hnot_abc (l := (p, sp)) (by simp)
  obtain ⟨hqb, hqa, hqc⟩ := hnot_abc (l := (q, sq)) (by simp)
  have h3_le : (V.filter fun v ↦ v p = litSign sp ∧ v q = litSign sq).card ≤ n - 3 :=
    card_filter_twoCycle_forbid hV h3.1 hpb.symm hqb.symm fun v hv hpv hqv hbv ↦ by
      have hsupp : vecSupp v = {p, q, b} := finset_eq_triple (card_vecSupp_eq_three hV hv)
        h3.1.fst_ne hpb hqb (mem_vecSupp.mpr (hpv ▸ litSign_ne_zero _))
        (mem_vecSupp.mpr (hqv ▸ litSign_ne_zero _)) hbv
      rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) hbv with hvb | hvb
      · have hav := (litKind_star_mem_vecSupp (twoCycle_l h1.1)).2 v
          (mem_litVecs.mpr ⟨hv, by simpa using hvb⟩)
        rw [hsupp] at hav; simp only [mem_insert, mem_singleton] at hav
        rcases hav with rfl | rfl | rfl <;> [exact hpa rfl; exact hqa rfl; exact hab rfl]
      · have hcv := (litKind_star_mem_vecSupp (twoCycle_l h2.1)).2 v
          (mem_litVecs.mpr ⟨hv, by simpa using hvb⟩)
        rw [hsupp] at hcv; simp only [mem_insert, mem_singleton] at hcv
        rcases hcv with rfl | rfl | rfl <;> [exact hpc rfl; exact hqc rfl; exact hbc.symm rfl]
  have h1_le : (V.filter fun v ↦ v b = litSign true ∧ v a = litSign sa).card ≤ n - 2 :=
    card_filter_twoCycle_le hV h1.1
  have h2_le : (V.filter fun v ↦ v b = litSign false ∧ v c = litSign sc).card ≤ n - 2 :=
    card_filter_twoCycle_le hV h2.1
  have hsum := card_twoCycleVecs_le_three_edges hV hNoPair hNoTwin hstd_eq h12 he3_1.symm he3_2.symm
  rw [filter_pair_lit_eq, filter_pair_lit_eq, filter_pair_lit_eq] at hsum
  omega

/-! ## Slack 2: Dimension `7` Path of Three Standard `2`-Cycles -/

private theorem path_end_bound {n : ℕ} {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {v₀ v₁ v₂ v₃ : Fin n} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    {s₀ s₁ s₂ s₃ : Bool}
    (he₀ : IsStdTwoCycle V (v₀, s₀) (v₁, s₁))
    (he₁ : IsStdTwoCycle V (v₁, !s₁) (v₂, s₂))
    (he₂ : IsStdTwoCycle V (v₂, !s₂) (v₃, s₃))
    (hnd : ((v₀, s₀), (v₁, !s₁)) ∉ deadHalfEdges V) :
    (V.filter fun v ↦ v v₀ = litSign s₀ ∧ v v₁ = litSign s₁).card ≤ n - 3 := by
  classical
  have hnot2 : ¬ IsTwoCycle V (v₀, s₀) (v₁, !s₁) := fun h2 ↦
    h02 (LitKind.star.inj ((twoCycle_r h2).symm.trans (twoCycle_l he₁.1)))
  have hne : (V.filter fun v ↦ v v₀ = litSign s₀ ∧ v v₁ = litSign (!s₁)).Nonempty :=
    ne_empty_iff_nonempty.mp fun hempty ↦
      hnd (mem_deadHalfEdges.mpr ⟨by simpa using twoCycle_l he₀.1, hnot2, hempty⟩)
  obtain ⟨u, hu⟩ := hne
  obtain ⟨huV, hu0, hu1⟩ := mem_filter.mp hu
  have hu2m : v₂ ∈ vecSupp u :=
    (litKind_star_mem_vecSupp (twoCycle_l he₁.1)).2 u (mem_litVecs.mpr ⟨huV, hu1⟩)
  have husupp : vecSupp u = {v₀, v₁, v₂} := finset_eq_triple (card_vecSupp_eq_three hV huV)
    h01 h02 h12 (mem_vecSupp.mpr (hu0 ▸ litSign_ne_zero _))
    (mem_vecSupp.mpr (hu1 ▸ litSign_ne_zero _)) hu2m
  have hu2 : u v₂ = litSign s₂ := by
    simpa [Bool.not_not] using coord_eq_neg_of_star_not_mem hV huV hu2m (twoCycle_l he₂.1)
      (by rw [husupp]; simp [h03.symm, h13.symm, h23.symm])
  refine card_filter_twoCycle_forbid hV he₀.1 h02.symm h12.symm fun v hvV hv0 hv1 hv2m ↦ ?_
  have hvsupp : vecSupp v = {v₀, v₁, v₂} := finset_eq_triple (card_vecSupp_eq_three hV hvV)
    h01 h02 h12 (mem_vecSupp.mpr (hv0 ▸ litSign_ne_zero _))
    (mem_vecSupp.mpr (hv1 ▸ litSign_ne_zero _)) hv2m
  have hv2 : v v₂ = litSign s₂ := by
    simpa [Bool.not_not] using coord_eq_neg_of_star_not_mem hV hvV hv2m (twoCycle_l he₂.1)
      (by rw [hvsupp]; simp [h03.symm, h13.symm, h23.symm])
  have hne_vu : v ≠ u := fun h ↦ by
    have h1 := hv1.symm.trans ((congrFun h v₁).trans hu1)
    simp only [litSign_not] at h1
    exact litSign_ne_zero s₁ (by omega)
  have hdot : v ⬝ᵥ u = 1 := by
    rw [dotProduct_eq_sum_inter_vecSupp, hvsupp, husupp, inter_self,
      sum_insert (by simp [h01, h02]), sum_pair h12, hv0, hu0, hv1, hu1, hv2, hu2,
      litSign_not, mul_neg, litSign_mul_self, litSign_mul_self, litSign_mul_self]
    ring
  exact hV.dotProduct_ne_one hvV huV hne_vu hdot

/-- In dimension `7`, when `c₂ = 3` and `d₂ = 2` with no twin `2`-cycles, the three standard
`2`-cycles form a path of length `3` and satisfy `|twoCycleVecs V| + 2 ≤ 15 + |deadHalfEdges V|`. -/
theorem slack_seven_three_std_two_degTwo {V : Finset (Fin 7 → ℤ)}
    (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V) (hNoTwin : twinPairs V = ∅)
    (hc3 : (stdTwoCycles V).card = 3) (hd2 : (degTwoStdVerts V).card = 2) :
    (twoCycleVecs V).card + 2 ≤ 15 + (deadHalfEdges V).card := by
  classical
  obtain ⟨v₁, v₂, h12, hdeg_eq⟩ := card_eq_two.mp hd2
  have hv1 : v₁ ∈ degTwoStdVerts V := hdeg_eq ▸ by simp
  have hv2 : v₂ ∈ degTwoStdVerts V := hdeg_eq ▸ by simp
  obtain ⟨⟨⟨x₁, sx₁⟩, ht1⟩, ⟨⟨y₁, sy₁⟩, hf1⟩⟩ := mem_degTwoStdVerts.mp hv1
  obtain ⟨⟨⟨x₂, sx₂⟩, ht2⟩, ⟨⟨y₂, sy₂⟩, hf2⟩⟩ := mem_degTwoStdVerts.mp hv2
  set et1 : Finset (Lit 7) := {(v₁, true), (x₁, sx₁)}
  set ef1 : Finset (Lit 7) := {(v₁, false), (y₁, sy₁)}
  set et2 : Finset (Lit 7) := {(v₂, true), (x₂, sx₂)}
  set ef2 : Finset (Lit 7) := {(v₂, false), (y₂, sy₂)}
  have hne1 : et1 ≠ ef1 := fun h ↦ by
    have hm : (v₁, false) ∈ et1 := h ▸ by simp [ef1]
    simp only [et1, mem_insert, mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨_, hb⟩ | ⟨hx, _⟩ <;> [exact Bool.noConfusion hb; exact ht1.1.fst_ne hx]
  have hne2 : et2 ≠ ef2 := fun h ↦ by
    have hm : (v₂, false) ∈ et2 := h ▸ by simp [ef2]
    simp only [et2, mem_insert, mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨_, hb⟩ | ⟨hx, _⟩ <;> [exact Bool.noConfusion hb; exact ht2.1.fst_ne hx]
  have hshare : et1 = et2 ∨ et1 = ef2 ∨ ef1 = et2 ∨ ef1 = ef2 := by
    by_contra hnot; push Not at hnot; obtain ⟨h1, h2, h3, h4⟩ := hnot
    have hdisj : Disjoint ({et1, ef1} : Finset (Finset (Lit 7))) {et2, ef2} :=
      disjoint_left.mpr fun e ha hb ↦ by
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb <;>
          first | exact h1 (ha.symm.trans hb) | exact h2 (ha.symm.trans hb) |
            exact h3 (ha.symm.trans hb) | exact h4 (ha.symm.trans hb)
    have hsub : ({et1, ef1} : Finset (Finset (Lit 7))) ∪ {et2, ef2} ⊆ stdTwoCycles V :=
      union_subset (insert_subset (mem_stdTwoCycles.mpr ⟨_, _, ht1, rfl⟩)
          (singleton_subset_iff.mpr (mem_stdTwoCycles.mpr ⟨_, _, hf1, rfl⟩)))
        (insert_subset (mem_stdTwoCycles.mpr ⟨_, _, ht2, rfl⟩)
          (singleton_subset_iff.mpr (mem_stdTwoCycles.mpr ⟨_, _, hf2, rfl⟩)))
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_pair hne1, card_pair hne2, hc3] at hcard; omega
  have hpath : ∃ (v₀ v₃ : Fin 7) (s₀ s₁ s₂ s₃ : Bool),
      IsStdTwoCycle V (v₀, s₀) (v₁, s₁) ∧ IsStdTwoCycle V (v₁, !s₁) (v₂, s₂) ∧
      IsStdTwoCycle V (v₂, !s₂) (v₃, s₃) := by
    have hmid : ∀ {s₁' s₂' : Bool} {p₁ p₂ : Lit 7},
        IsStdTwoCycle V (v₁, s₁') p₁ → IsStdTwoCycle V (v₂, s₂') p₂ →
        ({(v₁, s₁'), p₁} : Finset (Lit 7)) = {(v₂, s₂'), p₂} →
        IsStdTwoCycle V (v₁, s₁') (v₂, s₂') := fun {s₁' s₂' p₁ p₂} ha _ heq ↦ by
      have hm : (v₂, s₂') ∈ ({(v₁, s₁'), p₁} : Finset (Lit 7)) := heq ▸ by simp
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨hv, _⟩ | rfl
      · exact absurd hv.symm h12
      · exact ha
    rcases hshare with h | h | h | h
    · exact ⟨y₁, y₂, sy₁, false, true, sy₂, isStdTwoCycle_symm hf1,
        by simpa using hmid ht1 ht2 h, hf2⟩
    · exact ⟨y₁, x₂, sy₁, false, false, sx₂, isStdTwoCycle_symm hf1,
        by simpa using hmid ht1 hf2 h, ht2⟩
    · exact ⟨x₁, y₂, sx₁, true, true, sy₂, isStdTwoCycle_symm ht1,
        by simpa using hmid hf1 ht2 h, hf2⟩
    · exact ⟨x₁, x₂, sx₁, true, false, sx₂, isStdTwoCycle_symm ht1,
        by simpa using hmid hf1 hf2 h, ht2⟩
  obtain ⟨v₀, v₃, s₀, s₁, s₂, s₃, he₀, he₁, he₂⟩ := hpath
  have h01 : v₀ ≠ v₁ := he₀.1.fst_ne
  have h23 : v₂ ≠ v₃ := he₂.1.fst_ne
  have h02 : v₀ ≠ v₂ := fun h ↦ he₁.2.1 (by
    simpa [litNeg_def, Bool.not_not, h] using twoCycle_r he₀.1)
  have h13 : v₁ ≠ v₃ := fun h ↦ he₁.2.2 (by
    simpa [litNeg_def, h] using twoCycle_l he₂.1)
  have h03 : v₀ ≠ v₃ := fun h ↦ by
    subst h
    by_cases hs : s₀ = s₃
    · subst hs
      exact h12 (congrArg Prod.fst (isStdTwoCycle_unique_right he₀ (isStdTwoCycle_symm he₂)))
    · have hdeg0 : v₀ ∈ degTwoStdVerts V := by
        rw [mem_degTwoStdVerts, isDegTwoStd_iff]
        cases s₀ <;> cases s₃
        · exact absurd rfl hs
        · exact ⟨⟨(v₂, !s₂), isStdTwoCycle_symm he₂⟩, ⟨(v₁, s₁), he₀⟩⟩
        · exact ⟨⟨(v₁, s₁), he₀⟩, ⟨(v₂, !s₂), isStdTwoCycle_symm he₂⟩⟩
        · exact absurd rfl hs
      rw [hdeg_eq] at hdeg0; simp only [mem_insert, mem_singleton] at hdeg0
      rcases hdeg0 with rfl | rfl <;> [exact h01 rfl; exact h02 rfl]
  set e₀ : Finset (Lit 7) := {(v₀, s₀), (v₁, s₁)}
  set e₁ : Finset (Lit 7) := {(v₁, !s₁), (v₂, s₂)}
  set e₂ : Finset (Lit 7) := {(v₂, !s₂), (v₃, s₃)}
  have h01_e : e₀ ≠ e₁ := fun h ↦ by
    have hm : (v₀, s₀) ∈ e₁ := h ▸ by simp [e₀]
    simp only [e₁, mem_insert, mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨ha, _⟩ | ⟨ha, _⟩ <;> [exact h01 ha; exact h02 ha]
  have h02_e : e₀ ≠ e₂ := fun h ↦ by
    have hm : (v₀, s₀) ∈ e₂ := h ▸ by simp [e₀]
    simp only [e₂, mem_insert, mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨ha, _⟩ | ⟨ha, _⟩ <;> [exact h02 ha; exact h03 ha]
  have h12_e : e₁ ≠ e₂ := fun h ↦ by
    have hm : (v₁, !s₁) ∈ e₂ := h ▸ by simp [e₁]
    simp only [e₂, mem_insert, mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨ha, _⟩ | ⟨ha, _⟩ <;> [exact h12 ha; exact h13 ha]
  have hstd_eq : stdTwoCycles V = {e₀, e₁, e₂} :=
    finset_eq_triple hc3 h01_e h02_e h12_e (mem_stdTwoCycles.mpr ⟨_, _, he₀, rfl⟩)
      (mem_stdTwoCycles.mpr ⟨_, _, he₁, rfl⟩) (mem_stdTwoCycles.mpr ⟨_, _, he₂, rfl⟩)
  have hsum := card_twoCycleVecs_le_three_edges hV hNoPair hNoTwin hstd_eq h01_e h02_e h12_e
  rw [filter_pair_lit_eq, filter_pair_lit_eq, filter_pair_lit_eq] at hsum
  have hcap0 : (V.filter fun v ↦ v v₀ = litSign s₀ ∧ v v₁ = litSign s₁).card ≤ 5 :=
    card_filter_twoCycle_le hV he₀.1
  have hcap1 : (V.filter fun v ↦ v v₁ = litSign (!s₁) ∧ v v₂ = litSign s₂).card ≤ 5 :=
    card_filter_twoCycle_le hV he₁.1
  have hcap2 : (V.filter fun v ↦ v v₂ = litSign (!s₂) ∧ v v₃ = litSign s₃).card ≤ 5 :=
    card_filter_twoCycle_le hV he₂.1
  set h₁ : Lit 7 × Lit 7 := ((v₀, s₀), (v₁, !s₁))
  set h₂ : Lit 7 × Lit 7 := ((v₃, s₃), (v₂, s₂))
  have hh_ne : h₁ ≠ h₂ := fun h ↦ h03 (congrArg (fun p : Lit 7 × Lit 7 ↦ p.1.1) h)
  have hbound2 : h₂ ∉ deadHalfEdges V →
      (V.filter fun v ↦ v v₂ = litSign (!s₂) ∧ v v₃ = litSign s₃).card ≤ 4 := fun hnd2 ↦ by
    have hrev := path_end_bound hV h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm
      (isStdTwoCycle_symm he₂) (by simpa [Bool.not_not] using isStdTwoCycle_symm he₁)
      (by simpa [Bool.not_not] using isStdTwoCycle_symm he₀) (by simpa [h₂,
        Bool.not_not] using hnd2)
    simpa [and_comm] using hrev
  by_cases hd_1 : h₁ ∈ deadHalfEdges V
  · by_cases hd_2 : h₂ ∈ deadHalfEdges V
    · have h2d : 2 ≤ (deadHalfEdges V).card := (card_pair hh_ne).symm.trans_le
        (card_le_card (insert_subset hd_1 (singleton_subset_iff.mpr hd_2)))
      omega
    · have h1d : 1 ≤ (deadHalfEdges V).card := card_pos.mpr ⟨h₁, hd_1⟩
      have h4 := hbound2 hd_2; omega
  · have h4_1 : (V.filter fun v ↦ v v₀ = litSign s₀ ∧ v v₁ = litSign s₁).card ≤ 4 :=
      path_end_bound hV h01 h02 h03 h12 h13 h23 he₀ he₁ he₂ hd_1
    by_cases hd_2 : h₂ ∈ deadHalfEdges V
    · have h1d : 1 ≤ (deadHalfEdges V).card := card_pos.mpr ⟨h₂, hd_2⟩
      omega
    · have h4_2 := hbound2 hd_2; omega

/-! ## Slack 3: Dimension `6` with Two Disjoint Standard `2`-Cycles -/

private theorem perm6_cdab {α : Type*} {a b c d p q : α}
    (hall : ∀ x : α, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = p ∨ x = q) :
    ∀ x : α, x = c ∨ x = d ∨ x = a ∨ x = b ∨ x = p ∨ x = q := fun x ↦ by
  rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem perm6_swap_pq {α : Type*} {a b c d p q : α}
    (hall : ∀ x : α, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = p ∨ x = q) :
    ∀ x : α, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = q ∨ x = p := fun x ↦ by
  rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem six_hit_card_ge {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b c d p q : Fin 6} (hab : a ≠ b)
    (hall : ∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = p ∨ x = q)
    {sa sb : Bool} (h1 : IsTwoCycle V (a, sa) (b, sb)) :
    (V.filter fun v ↦ v a = litSign sa ∧ v b = litSign sb).card ≤
      (({c, d, p, q} : Finset (Fin 6)).filter fun x ↦
        ∃ v ∈ V, v a = litSign sa ∧ v b = litSign sb ∧ vecSupp v = {a, b, x}).card := by
  classical
  set S := V.filter fun v ↦ v a = litSign sa ∧ v b = litSign sb
  set H := ({c, d, p, q} : Finset (Fin 6)).filter fun x ↦
    ∃ v ∈ V, v a = litSign sa ∧ v b = litSign sb ∧ vecSupp v = {a, b, x}
  have h := card_le_mul_fiber (s := S) (t := H.image fun x ↦ ({a, b, x} : Finset (Fin 6)))
    vecSupp (k := 1)
    (fun v hv ↦ by
      obtain ⟨hvV, hva, hvb⟩ := mem_filter.mp hv
      obtain ⟨x, hxa, hxb, _, hsupp⟩ := exists_third (card_vecSupp_eq_three hV hvV) hab
        (mem_vecSupp.mpr (hva ▸ litSign_ne_zero _)) (mem_vecSupp.mpr (hvb ▸ litSign_ne_zero _))
      have hx4 : x ∈ ({c, d, p, q} : Finset (Fin 6)) := by
        rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hxa
        · exact absurd rfl hxb
        all_goals simp
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx4, v, hvV, hva, hvb, hsupp⟩, hsupp.symm⟩)
    (fun T hT ↦ by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hT
      exact (card_le_card fun v hv ↦ by
        simp only [S, mem_filter] at hv ⊢; exact ⟨hv.1.1, hv.2, hv.1.2.1, hv.1.2.2⟩).trans
        (card_filter_twoCycle_eq_triple_le_one hV h1 x))
  have himg := card_image_le (s := H) (f := fun x ↦ ({a, b, x} : Finset (Fin 6)))
  omega

private theorem six_hits_all_of_card_four {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b c d p q : Fin 6} (hab : a ≠ b) (hcd : c ≠ d) (hcp : c ≠ p) (hcq : c ≠ q)
    (hdp : d ≠ p) (hdq : d ≠ q) (hpq : p ≠ q)
    (hall : ∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = p ∨ x = q)
    {sa sb : Bool} (h1 : IsTwoCycle V (a, sa) (b, sb))
    (h4 : (V.filter fun v ↦ v a = litSign sa ∧ v b = litSign sb).card = 4) :
    ∀ x ∈ ({c, d, p, q} : Finset (Fin 6)),
      ∃ v ∈ V, v a = litSign sa ∧ v b = litSign sb ∧ vecSupp v = {a, b, x} := by
  classical
  set H := ({c, d, p, q} : Finset (Fin 6)).filter fun x ↦
    ∃ v ∈ V, v a = litSign sa ∧ v b = litSign sb ∧ vecSupp v = {a, b, x}
  have hge : 4 ≤ H.card := h4 ▸ six_hit_card_ge hV hab hall h1
  have h4c : ({c, d, p, q} : Finset (Fin 6)).card = 4 := by
    rw [card_insert_of_notMem (by simp [hcd, hcp, hcq]),
      card_insert_of_notMem (by simp [hdp, hdq]), card_pair hpq]
  have heq : H = {c, d, p, q} := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  intro x hx; rw [← heq] at hx; exact (mem_filter.mp hx).2

private theorem six_opp_coord_neg {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b x : Fin 6} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) {sa sb : Bool}
    {u v : Fin 6 → ℤ} (huV : u ∈ V) (hvV : v ∈ V)
    (hsu : vecSupp u = {a, b, x}) (hsv : vecSupp v = {a, b, x})
    (hva : v a = litSign sa) (hvb : v b = litSign sb)
    (hopp : u a * litSign sa + u b * litSign sb = 0) : u x = -v x := by
  have hne : u ≠ v := fun h ↦ by
    subst h; rw [hva, hvb, litSign_mul_self, litSign_mul_self] at hopp; omega
  have hdot : u ⬝ᵥ v = u x * v x := by
    rw [dotProduct_eq_sum_inter_vecSupp, hsu, hsv, inter_self,
      sum_insert (by simp [hab, hax]), sum_pair hbx, hva, hvb]
    omega
  have hux := val_eq_one_or_neg_one_of_mem_vecSupp (i := x) (hV.isTernarySeq huV)
    (by rw [hsu]; simp)
  have hvx := val_eq_one_or_neg_one_of_mem_vecSupp (i := x) (hV.isTernarySeq hvV)
    (by rw [hsv]; simp)
  have hne1 : u ⬝ᵥ v ≠ 1 := hV.dotProduct_ne_one huV hvV hne
  rcases hux with h1 | h1 <;> rcases hvx with h2 | h2 <;> rw [h1, h2] at hdot ⊢ <;> omega

private theorem six_inter_singleton {a b c d x : Fin 6}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ({a, b, x} : Finset (Fin 6)) ∩ {c, d, x} = {x} := by
  ext y; simp only [mem_inter, mem_insert, mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, by rintro rfl; exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩⟩
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
  all_goals first | exact h | rfl | exact absurd h hac | exact absurd h had |
    exact absurd h hbc | exact absurd h hbd

private theorem six_opp_forbid_cases {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b c d p q : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hap : a ≠ p) (haq : a ≠ q)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbp : b ≠ p) (hbq : b ≠ q) (hcd : c ≠ d)
    (hall : ∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = p ∨ x = q)
    {sa sb sc sd : Bool} (h2 : IsStdTwoCycle V (c, sc) (d, sd))
    {u : Fin 6 → ℤ} (huV : u ∈ V) (hau : a ∈ vecSupp u) (hbu : b ∈ vecSupp u)
    (hopp : u a * litSign sa + u b * litSign sb = 0) :
    ∃ x : Fin 6, (x = c ∨ x = d ∨ x = p ∨ x = q) ∧ vecSupp u = {a, b, x} ∧
      (x = c → ¬ ∃ v ∈ V, v a = litSign sa ∧ v b = litSign sb ∧ vecSupp v = {a, b, c}) ∧
      (x = d → ¬ ∃ v ∈ V, v a = litSign sa ∧ v b = litSign sb ∧ vecSupp v = {a, b, d}) ∧
      (x = p → ¬ ((∃ v ∈ V, v a = litSign sa ∧ v b = litSign sb ∧ vecSupp v = {a, b, p}) ∧
        (∃ w ∈ V, w c = litSign sc ∧ w d = litSign sd ∧ vecSupp w = {c, d, p}))) ∧
      (x = q → ¬ ((∃ v ∈ V, v a = litSign sa ∧ v b = litSign sb ∧ vecSupp v = {a, b, q}) ∧
        (∃ w ∈ V, w c = litSign sc ∧ w d = litSign sd ∧ vecSupp w = {c, d, q}))) := by
  obtain ⟨x, hxa, hxb, _, hsu⟩ := exists_third (card_vecSupp_eq_three hV huV) hab hau hbu
  have hx4 : x = c ∨ x = d ∨ x = p ∨ x = q := by
    rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hxa
    · exact absurd rfl hxb
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  refine ⟨x, hx4, hsu, ?_, ?_, ?_, ?_⟩
  · rintro rfl ⟨v, hvV, hva, hvb, hsv⟩
    have hneg := six_opp_coord_neg hV hab hac hbc huV hvV hsu hsv hva hvb hopp
    have huc := coord_eq_neg_of_star_not_mem hV huV (by rw [hsu]; simp) (twoCycle_l h2.1)
      (by rw [hsu]; simp [had.symm, hbd.symm, hcd.symm])
    have hvc := coord_eq_neg_of_star_not_mem hV hvV (by rw [hsv]; simp) (twoCycle_l h2.1)
      (by rw [hsv]; simp [had.symm, hbd.symm, hcd.symm])
    have := litSign_ne_zero (!sc); omega
  · rintro rfl ⟨v, hvV, hva, hvb, hsv⟩
    have hneg := six_opp_coord_neg hV hab had hbd huV hvV hsu hsv hva hvb hopp
    have hud := coord_eq_neg_of_star_not_mem hV huV (by rw [hsu]; simp) (twoCycle_r h2.1)
      (by rw [hsu]; simp [hac.symm, hbc.symm, hcd])
    have hvd := coord_eq_neg_of_star_not_mem hV hvV (by rw [hsv]; simp) (twoCycle_r h2.1)
      (by rw [hsv]; simp [hac.symm, hbc.symm, hcd])
    have := litSign_ne_zero (!sd); omega
  · rintro rfl ⟨⟨v, hvV, hva, hvb, hsv⟩, ⟨w, hwV, _, _, hsw⟩⟩
    have hneg := six_opp_coord_neg hV hab hap hbp huV hvV hsu hsv hva hvb hopp
    have hvw := sign_neg_of_inter_vecSupp_eq_singleton hV hvV hwV
      (by rw [hsv, hsw]; exact six_inter_singleton hac had hbc hbd)
    have huw := sign_neg_of_inter_vecSupp_eq_singleton hV huV hwV
      (by rw [hsu, hsw]; exact six_inter_singleton hac had hbc hbd)
    have hvx0 : v x ≠ 0 := mem_vecSupp.mp (by rw [hsv]; simp)
    omega
  · rintro rfl ⟨⟨v, hvV, hva, hvb, hsv⟩, ⟨w, hwV, _, _, hsw⟩⟩
    have hneg := six_opp_coord_neg hV hab haq hbq huV hvV hsu hsv hva hvb hopp
    have hvw := sign_neg_of_inter_vecSupp_eq_singleton hV hvV hwV
      (by rw [hsv, hsw]; exact six_inter_singleton hac had hbc hbd)
    have huw := sign_neg_of_inter_vecSupp_eq_singleton hV huV hwV
      (by rw [hsu, hsw]; exact six_inter_singleton hac had hbc hbd)
    have hvx0 : v x ≠ 0 := mem_vecSupp.mp (by rw [hsv]; simp)
    omega

private theorem six_dead_pair_of_no_opp {V : Finset (Fin 6 → ℤ)}
    {a b : Fin 6} {sa sb : Bool} (h1 : IsStdTwoCycle V (a, sa) (b, sb))
    (hno : ∀ u ∈ V, a ∈ vecSupp u → b ∈ vecSupp u →
      u a * litSign sa + u b * litSign sb = 0 → False) :
    ((a, sa), (b, !sb)) ∈ deadHalfEdges V ∧ ((b, sb), (a, !sa)) ∈ deadHalfEdges V := by
  classical
  refine ⟨mem_deadHalfEdges.mpr ⟨by simpa using twoCycle_l h1.1,
      fun h ↦ h1.2.2 (by simpa [litNeg_def] using twoCycle_r h),
      filter_eq_empty_iff.mpr fun u hu ⟨hua, hub⟩ ↦ hno u hu
        (mem_vecSupp.mpr (hua ▸ litSign_ne_zero _)) (mem_vecSupp.mpr (hub ▸ litSign_ne_zero _))
        (by rw [hua, hub, litSign_not, neg_mul, litSign_mul_self, litSign_mul_self]; ring)⟩,
    mem_deadHalfEdges.mpr ⟨by simpa using twoCycle_r h1.1,
      fun h ↦ h1.2.1 (by simpa [litNeg_def] using twoCycle_r h),
      filter_eq_empty_iff.mpr fun u hu ⟨hub, hua⟩ ↦ hno u hu
        (mem_vecSupp.mpr (hua ▸ litSign_ne_zero _)) (mem_vecSupp.mpr (hub ▸ litSign_ne_zero _))
        (by rw [hua, hub, litSign_not, neg_mul, litSign_mul_self, litSign_mul_self]; ring)⟩⟩

private theorem six_dead_pair_of_hits {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b c d p q : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hap : a ≠ p) (haq : a ≠ q)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbp : b ≠ p) (hbq : b ≠ q) (hcd : c ≠ d)
    (hall : ∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = p ∨ x = q)
    {sa sb sc sd : Bool}
    (h1 : IsStdTwoCycle V (a, sa) (b, sb)) (h2 : IsStdTwoCycle V (c, sc) (d, sd))
    (hit1 : ∀ x ∈ ({c, d, p, q} : Finset (Fin 6)),
      ∃ v ∈ V, v a = litSign sa ∧ v b = litSign sb ∧ vecSupp v = {a, b, x})
    (hp2 : ∃ w ∈ V, w c = litSign sc ∧ w d = litSign sd ∧ vecSupp w = {c, d, p})
    (hq2 : ∃ w ∈ V, w c = litSign sc ∧ w d = litSign sd ∧ vecSupp w = {c, d, q}) :
    ((a, sa), (b, !sb)) ∈ deadHalfEdges V ∧ ((b, sb), (a, !sa)) ∈ deadHalfEdges V :=
  six_dead_pair_of_no_opp h1 fun u huV hau hbu hopp ↦ by
    obtain ⟨x, hx4, _, hnc, hnd, hnp, hnq⟩ := six_opp_forbid_cases hV hab hac had hap haq
      hbc hbd hbp hbq hcd hall h2 huV hau hbu hopp
    rcases hx4 with h | h | h | h
    · exact hnc h (hit1 c (by simp))
    · exact hnd h (hit1 d (by simp))
    · exact hnp h ⟨hit1 p (by simp), hp2⟩
    · exact hnq h ⟨hit1 q (by simp), hq2⟩

private theorem six_dead_ge_two_of_miss_p {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b c d p q : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hap : a ≠ p) (haq : a ≠ q)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbp : b ≠ p) (hbq : b ≠ q)
    (hcd : c ≠ d) (hcp : c ≠ p) (hcq : c ≠ q) (hdp : d ≠ p) (hdq : d ≠ q)
    (hall : ∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = p ∨ x = q)
    {sa sb sc sd : Bool}
    (h1 : IsStdTwoCycle V (a, sa) (b, sb)) (h2 : IsStdTwoCycle V (c, sc) (d, sd))
    (hit1 : ∀ x ∈ ({c, d, p, q} : Finset (Fin 6)),
      ∃ v ∈ V, v a = litSign sa ∧ v b = litSign sb ∧ vecSupp v = {a, b, x})
    (hit2 : ∀ x ∈ ({a, b, q} : Finset (Fin 6)),
      ∃ w ∈ V, w c = litSign sc ∧ w d = litSign sd ∧ vecSupp w = {c, d, x}) :
    2 ≤ (deadHalfEdges V).card := by
  classical
  have hpair : ∀ {x y : Fin 6} {sx sy : Bool}, x ≠ y →
      ((x, sx), (y, !sy)) ∈ deadHalfEdges V → ((y, sy), (x, !sx)) ∈ deadHalfEdges V →
      2 ≤ (deadHalfEdges V).card := fun {x y sx sy} hxy hx hy ↦
    (card_pair (fun h ↦ hxy (congrArg (fun r : Lit 6 × Lit 6 ↦ r.1.1) h))).symm.trans_le
      (card_le_card (insert_subset hx (singleton_subset_iff.mpr hy)))
  by_cases hex1 : ∃ u₁ ∈ V, a ∈ vecSupp u₁ ∧ b ∈ vecSupp u₁ ∧
      u₁ a * litSign sa + u₁ b * litSign sb = 0
  · obtain ⟨u₁, hu₁V, ha1, hb1, hopp1⟩ := hex1
    obtain ⟨x₁, hx1_4, hsu1, hnc, hnd, _, hnq⟩ := six_opp_forbid_cases hV hab hac had hap haq
      hbc hbd hbp hbq hcd hall h2 hu₁V ha1 hb1 hopp1
    have hx1_p : x₁ = p := by
      rcases hx1_4 with h | h | h | h
      · exact absurd (hit1 c (by simp)) (hnc h)
      · exact absurd (hit1 d (by simp)) (hnd h)
      · exact h
      · exact absurd ⟨hit1 q (by simp), hit2 q (by simp)⟩ (hnq h)
    rw [hx1_p] at hsu1
    obtain ⟨vp, hvpV, hvpa, hvpb, hsvp⟩ := hit1 p (by simp)
    have hu1_p := six_opp_coord_neg hV hab hap hbp hu₁V hvpV hsu1 hsvp hvpa hvpb hopp1
    have hno2 : ∀ u₂ ∈ V, c ∈ vecSupp u₂ → d ∈ vecSupp u₂ →
        u₂ c * litSign sc + u₂ d * litSign sd = 0 → False := fun u₂ hu₂V hc2 hd2 hopp2 ↦ by
      obtain ⟨x₂, hx2_4, hsu2, hna, hnb, _, hnq2⟩ := six_opp_forbid_cases hV hcd hac.symm hbc.symm
        hcp hcq had.symm hbd.symm hdp hdq hab (perm6_cdab hall) h1 hu₂V hc2 hd2 hopp2
      have hx2_p : x₂ = p := by
        rcases hx2_4 with h | h | h | h
        · exact absurd (hit2 a (by simp)) (hna h)
        · exact absurd (hit2 b (by simp)) (hnb h)
        · exact h
        · exact absurd ⟨hit2 q (by simp), hit1 q (by simp)⟩ (hnq2 h)
      rw [hx2_p] at hsu2
      have hu2_p := sign_neg_of_inter_vecSupp_eq_singleton hV hu₂V hvpV
        (by rw [hsu2, hsvp]; exact six_inter_singleton hac.symm hbc.symm had.symm hbd.symm)
      have hu12 := sign_neg_of_inter_vecSupp_eq_singleton hV hu₁V hu₂V
        (by rw [hsu1, hsu2]; exact six_inter_singleton hac had hbc hbd)
      have hvp0 : vp p ≠ 0 := mem_vecSupp.mp (by rw [hsvp]; simp)
      omega
    obtain ⟨hc_d, hd_d⟩ := six_dead_pair_of_no_opp h2 hno2
    exact hpair hcd hc_d hd_d
  · push Not at hex1
    obtain ⟨ha_d, hb_d⟩ := six_dead_pair_of_no_opp h1 hex1
    exact hpair hab ha_d hb_d

private theorem six_dead_ge_two_of_four_three {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b c d p q : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hap : a ≠ p) (haq : a ≠ q)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbp : b ≠ p) (hbq : b ≠ q)
    (hcd : c ≠ d) (hcp : c ≠ p) (hcq : c ≠ q) (hdp : d ≠ p) (hdq : d ≠ q) (hpq : p ≠ q)
    (hall : ∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = p ∨ x = q)
    {sa sb sc sd : Bool}
    (h1 : IsStdTwoCycle V (a, sa) (b, sb)) (h2 : IsStdTwoCycle V (c, sc) (d, sd))
    (hS1 : (V.filter fun v ↦ v a = litSign sa ∧ v b = litSign sb).card = 4)
    (hS2 : 3 ≤ (V.filter fun v ↦ v c = litSign sc ∧ v d = litSign sd).card) :
    2 ≤ (deadHalfEdges V).card := by
  classical
  have hit1 := six_hits_all_of_card_four hV hab hcd hcp hcq hdp hdq hpq hall h1.1 hS1
  set H₂ := ({a, b, p, q} : Finset (Fin 6)).filter fun x ↦
    ∃ v ∈ V, v c = litSign sc ∧ v d = litSign sd ∧ vecSupp v = {c, d, x}
  have hH2_ge : 3 ≤ H₂.card := hS2.trans (six_hit_card_ge hV hcd (perm6_cdab hall) h2.1)
  by_cases hp : p ∈ H₂
  · by_cases hq : q ∈ H₂
    · obtain ⟨ha_d, hb_d⟩ := six_dead_pair_of_hits hV hab hac had hap haq hbc hbd hbp hbq hcd
        hall h1 h2 hit1 (mem_filter.mp hp).2 (mem_filter.mp hq).2
      exact (card_pair (fun h ↦ hab (congrArg (fun r : Lit 6 × Lit 6 ↦ r.1.1) h))).symm.trans_le
        (card_le_card (insert_subset ha_d (singleton_subset_iff.mpr hb_d)))
    · have hsub : H₂ ⊆ {a, b, p} := fun x hx ↦ by
        have h4 := (mem_filter.mp hx).1; simp only [mem_insert, mem_singleton] at h4 ⊢
        rcases h4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hx hq
      have h3c : ({a, b, p} : Finset (Fin 6)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hab, hap]), card_pair hbp]
      have hH2_eq : H₂ = {a, b, p} := eq_of_subset_of_card_le hsub (by omega)
      exact six_dead_ge_two_of_miss_p hV hab hac had haq hap hbc hbd hbq hbp hcd hcq hcp hdq hdp
        (perm6_swap_pq hall) h1 h2
        (fun x hx ↦ hit1 x (by
          simp only [mem_insert, mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl <;> simp))
        (fun x hx ↦ by rw [← hH2_eq] at hx; exact (mem_filter.mp hx).2)
  · have hsub : H₂ ⊆ {a, b, q} := fun x hx ↦ by
      have h4 := (mem_filter.mp hx).1; simp only [mem_insert, mem_singleton] at h4 ⊢
      rcases h4 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hx hp
      · exact Or.inr (Or.inr rfl)
    have h3c : ({a, b, q} : Finset (Fin 6)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab, haq]), card_pair hbq]
    have hH2_eq : H₂ = {a, b, q} := eq_of_subset_of_card_le hsub (by omega)
    exact six_dead_ge_two_of_miss_p hV hab hac had hap haq hbc hbd hbp hbq hcd hcp hcq hdp hdq
      hall h1 h2 hit1 (fun x hx ↦ by rw [← hH2_eq] at hx; exact (mem_filter.mp hx).2)

/-- In dimension `6`, when `c₂ = 2` and `d₂ = 0` with no twin `2`-cycles, full `2`-cycle
occupation forces at least `4` dead half-edges, and near-full occupation (`7`) forces at least
`2` dead half-edges. -/
theorem slack_six_two_std_zero_degTwo {V : Finset (Fin 6 → ℤ)}
    (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V) (hNoTwin : twinPairs V = ∅)
    (hc2 : (stdTwoCycles V).card = 2) (hd0 : (degTwoStdVerts V).card = 0) :
    ((twoCycleVecs V).card = 8 → 4 ≤ (deadHalfEdges V).card) ∧
    ((twoCycleVecs V).card = 7 → 2 ≤ (deadHalfEdges V).card) := by
  classical
  have hdeg_empty : degTwoStdVerts V = ∅ := card_eq_zero.mp hd0
  obtain ⟨e₁, e₂, he12, hstd_eq⟩ := card_eq_two.mp hc2
  have he1 : e₁ ∈ stdTwoCycles V := hstd_eq ▸ by simp
  have he2 : e₂ ∈ stdTwoCycles V := hstd_eq ▸ by simp
  obtain ⟨⟨a, sa⟩, ⟨b, sb⟩, h1, rfl⟩ := mem_stdTwoCycles.mp he1
  obtain ⟨⟨c, sc⟩, ⟨d, sd⟩, h2, rfl⟩ := mem_stdTwoCycles.mp he2
  have hab : a ≠ b := h1.1.fst_ne
  have hcd : c ≠ d := h2.1.fst_ne
  have hdisj : ∀ l₁ ∈ ({(a, sa), (b, sb)} : Finset (Lit 6)),
      ∀ l₂ ∈ ({(c, sc), (d, sd)} : Finset (Lit 6)), l₁.1 ≠ l₂.1 := fun l₁ hl1 l₂ hl2 hfst ↦
    notMem_empty l₁.1 (hdeg_empty ▸ mem_degTwoStdVerts_of_ne_of_fst_eq he1 he2 he12 hl1 hl2 hfst)
  have hac : a ≠ c := hdisj (a, sa) (by simp) (c, sc) (by simp)
  have had : a ≠ d := hdisj (a, sa) (by simp) (d, sd) (by simp)
  have hbc : b ≠ c := hdisj (b, sb) (by simp) (c, sc) (by simp)
  have hbd : b ≠ d := hdisj (b, sb) (by simp) (d, sd) (by simp)
  set Q : Finset (Fin 6) := {a, b, c, d}
  have hQcard : Q.card = 4 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had]),
      card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
  have hRcard : (univ \ Q).card = 2 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hQcard]
  obtain ⟨p, q, hpq, hReq⟩ := card_eq_two.mp hRcard
  have hnotQ : ∀ {x : Fin 6}, x ∈ ({p, q} : Finset (Fin 6)) →
      x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := fun {x} hx ↦ by
    have hns := (mem_sdiff.mp (hReq ▸ hx)).2
    exact ⟨fun h ↦ hns (by simp [Q, h]), fun h ↦ hns (by simp [Q, h]),
      fun h ↦ hns (by simp [Q, h]), fun h ↦ hns (by simp [Q, h])⟩
  obtain ⟨hpa, hpb, hpc, hpd⟩ := hnotQ (x := p) (by simp)
  obtain ⟨hqa, hqb, hqc, hqd⟩ := hnotQ (x := q) (by simp)
  have hall : ∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = p ∨ x = q := fun x ↦ by
    by_cases hxQ : x ∈ Q
    · simp only [Q, mem_insert, mem_singleton] at hxQ
      rcases hxQ with rfl | rfl | rfl | rfl <;> simp
    · have hxR : x ∈ ({p, q} : Finset (Fin 6)) := hReq ▸ mem_sdiff.mpr ⟨mem_univ x, hxQ⟩
      simp only [mem_insert, mem_singleton] at hxR; rcases hxR with rfl | rfl <;> simp
  set S₁ := V.filter fun v ↦ v a = litSign sa ∧ v b = litSign sb
  set S₂ := V.filter fun v ↦ v c = litSign sc ∧ v d = litSign sd
  have hS1_le : S₁.card ≤ 4 := card_filter_twoCycle_le hV h1.1
  have hS2_le : S₂.card ≤ 4 := card_filter_twoCycle_le hV h2.1
  have hsum : (twoCycleVecs V).card ≤ S₁.card + S₂.card := by
    have hcov := (card_le_card (twoCycleVecs_subset_biUnion_std hV hNoPair hNoTwin)).trans
      card_biUnion_le
    rw [hstd_eq, sum_pair he12, filter_pair_lit_eq, filter_pair_lit_eq] at hcov
    exact hcov
  refine ⟨fun h8 ↦ ?_, fun h7 ↦ ?_⟩
  · have hS1_4 : S₁.card = 4 := by omega
    have hS2_4 : S₂.card = 4 := by omega
    have hit1 := six_hits_all_of_card_four hV hab hcd hpc.symm hqc.symm hpd.symm hqd.symm
      hpq hall h1.1 hS1_4
    have hit2 := six_hits_all_of_card_four hV hcd hab hpa.symm hqa.symm hpb.symm hqb.symm
      hpq (perm6_cdab hall) h2.1 hS2_4
    obtain ⟨ha_d, hb_d⟩ := six_dead_pair_of_hits hV hab hac had hpa.symm hqa.symm hbc hbd
      hpb.symm hqb.symm hcd hall h1 h2 hit1 (hit2 p (by simp)) (hit2 q (by simp))
    obtain ⟨hc_d, hd_d⟩ := six_dead_pair_of_hits hV hcd hac.symm hbc.symm hpc.symm hqc.symm
      had.symm hbd.symm hpd.symm hqd.symm hab (perm6_cdab hall) h2 h1 hit2
      (hit1 p (by simp)) (hit1 q (by simp))
    set D4 : Finset (Lit 6 × Lit 6) :=
      {((a, sa), (b, !sb)), ((b, sb), (a, !sa)), ((c, sc), (d, !sd)), ((d, sd), (c, !sc))}
    have hD4_sub : D4 ⊆ deadHalfEdges V :=
      insert_subset ha_d (insert_subset hb_d (insert_subset hc_d (singleton_subset_iff.mpr hd_d)))
    have hD4_card : D4.card = 4 := by
      rw [card_insert_of_notMem (by simp [hab, hac, had]),
        card_insert_of_notMem (by simp [hbc, hbd]),
        card_pair (fun h ↦ hcd (congrArg (fun r : Lit 6 × Lit 6 ↦ r.1.1) h))]
    exact hD4_card ▸ card_le_card hD4_sub
  · have hcases : (S₁.card = 4 ∧ 3 ≤ S₂.card) ∨ (S₂.card = 4 ∧ 3 ≤ S₁.card) := by omega
    rcases hcases with ⟨h4, h3⟩ | ⟨h4, h3⟩
    · exact six_dead_ge_two_of_four_three hV hab hac had hpa.symm hqa.symm hbc hbd hpb.symm
        hqb.symm hcd hpc.symm hqc.symm hpd.symm hqd.symm hpq hall h1 h2 h4 h3
    · exact six_dead_ge_two_of_four_three hV hcd hac.symm hbc.symm hpc.symm hqc.symm had.symm
        hbd.symm hpd.symm hqd.symm hab hpa.symm hqa.symm hpb.symm hqb.symm hpq
        (perm6_cdab hall) h2 h1 h4 h3

/-! ## Standard-2-Cycle Zero-3-Core Upper Bound -/

/-- Zero-`3`-core upper bound when the standard `2`-cycle graph is acyclic and there are no twin
`2`-cycles, proving both `≤ ckrFormula n` for `5 ≤ n` and `≤ 28` at `n = 8`. -/
theorem no_core_std_le_ckrFormula {n : ℕ} (hn : 5 ≤ n) {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A) (hNoPair : ¬ HasPairedCoord V)
    (hTri : ∀ l T, litKind V l = .triangle T → (litVecs V l).card ≤ 4)
    (hAcyc : ¬ HasStdCycle V) (hNoTwin : twinPairs V = ∅) :
    (V.card : ℤ) ≤ ckrFormula n ∧ (n = 8 → V.card ≤ 28) := by
  by_cases h6d : n = 6 ∧ (degTwoStdVerts V).Nonempty
  · obtain ⟨rfl, ⟨b, hb⟩⟩ := h6d
    obtain ⟨⟨⟨a, sa⟩, h1⟩, ⟨⟨c, sc⟩, h2⟩⟩ := mem_degTwoStdVerts.mp hb
    have hab : a ≠ b := h1.1.fst_ne.symm
    have hbc : b ≠ c := h2.1.fst_ne
    have hac : a ≠ c := fun h ↦ by
      subst h; exact h1.2.1 (by simpa [litNeg_def] using twoCycle_l h2.1)
    have hno1 : litKind V (a, !sa) ≠ .star b := by simpa [litNeg_def] using h1.2.2
    have hno2 : litKind V (c, !sc) ≠ .star b := by simpa [litNeg_def] using h2.2.2
    have hle : V.card ≤ 16 := card_le_sixteen_of_six_path_two hV hab hbc hac h1.1.symm h2.1
      hno1 hno2 fun l ⟨T, hT⟩ ↦ hTri l T hT
    refine ⟨?_, fun h ↦ absurd h (by decide)⟩
    rw [ckrFormula_def]
    exact le_trans (Int.ofNat_le.mpr hle) (by decide)
  · exact no_core_std_le_ckrFormula_of_slacks hn hV hNoCore hNoPair hTri hAcyc hNoTwin h6d
      (fun ⟨hc3, hd1⟩ ↦ slack_three_std_one_degTwo hn hV hNoPair hNoTwin hc3 hd1)
      (fun ⟨hn7, hc3, hd2⟩ ↦ by
        subst hn7; exact slack_seven_three_std_two_degTwo hV hNoPair hNoTwin hc3 hd2)
      (fun ⟨hn6, hc2, hd0⟩ ↦ by
        subst hn6; exact slack_six_two_std_zero_degTwo hV hNoPair hNoTwin hc2 hd0)

end

end Combinatorics.CKR
