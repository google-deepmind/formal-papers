module

public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.HalfEdgeStructure

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Triangle Literal Counting and `k₃` Split for Cherkashin–Kulikov–Raigorodskii Families

This module establishes counting and structural bounds on triangle literals and two-cycle vectors
with a triangle third literal (vectors in `tcPart V 2`, counted by `y₃`) for `3`-core-free
Cherkashin–Kulikov–Raigorodskii families `V ⊆ {0, 1, -1}ⁿ`:

- `card_tri_le_three_of_forced`: size bound `|litVecs V l| ≤ 3` when every edge of a triangle
  link forces the sign of one of its endpoints.
- `triPart_counts`: partition of triangle literals by their `tcPart V 2`-incidence into
  `triPart V 0`, `triPart V 1`, `triPart V 2` (`t₀, t₁, t₂`), yielding `y₃ = 2 t₂ + t₁`.
- `bound_t2`: degree-`2` bound `t₂ ≤ 2 d₂` in terms of `degTwoStdVerts V`.
- `bound_B_of_small`: triangle-literal budget inequality incorporating subsets of
  size-at-most-`3` triangle literals.
- `y3OfCyc_analysis` and `split_k3_bounds`: per-cycle classification of `tcPart V 2`-incidences
  on standard `2`-cycles and the resulting `k₃a` / `k₃b` split.
-/

namespace Combinatorics.CKR

open Finset

public section

variable {n : ℕ} {V : Finset (Fin n → ℤ)}

/-! ## Private Finset and `2`-Cycle Helpers -/

private theorem finset_pair_of_subset {α : Type*} [DecidableEq α] {s : Finset α} {x y : α}
    (hs : s.card = 2) (hxy : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) : s = {x, y} :=
  (eq_of_subset_of_card_le (fun _ h ↦ by
    simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl <;> assumption)
    (by rw [hs, card_pair hxy])).symm

private theorem finset_pair_of_sub_triple {α : Type*} [DecidableEq α] {e : Finset α} {x y z : α}
    (he : e ⊆ {x, y, z}) (he2 : e.card = 2) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    e = {x, y} ∨ e = {x, z} ∨ e = {y, z} := by
  by_cases hz : z ∈ e
  · by_cases hx : x ∈ e
    · exact Or.inr (Or.inl (finset_pair_of_subset he2 hxz hx hz))
    · right; right; refine finset_pair_of_subset he2 hyz ?_ hz
      by_contra hy; have : e ⊆ {z} := fun w hw ↦ by
        have := he hw; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl <;> [exact absurd hw hx; exact absurd hw hy; rfl]
      have := card_le_card this; simp at this; omega
  · left; refine eq_of_subset_of_card_le (fun w hw ↦ ?_) (by rw [he2, card_pair hxy])
    have := he hw; simp only [mem_insert, mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd hw hz]

private theorem finset_eq_triple_aux {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (hc : S.card = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S) (hb : b ∈ S) (hc' : c ∈ S) : S = {a, b, c} :=
  (eq_of_subset_of_card_le (fun _ hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [hc, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc])).symm

private theorem exists_third_aux {α : Type*} [DecidableEq α] {S : Finset α}
    (hc : S.card = 3) {i j : α} (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) :
    ∃ k : α, k ≠ i ∧ k ≠ j ∧ k ∈ S ∧ S = {i, j, k} := by
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  obtain ⟨k, hke⟩ := card_eq_one.mp (by rw [card_erase_of_mem hj', card_erase_of_mem hi, hc])
  obtain ⟨hkj, hker⟩ := mem_erase.mp (hke ▸ mem_singleton_self k); obtain ⟨hki, hk⟩ :=
    mem_erase.mp hker
  exact ⟨k, hki, hkj, hk, finset_eq_triple_aux hc hij hki.symm hkj.symm hi hj hk⟩

private theorem card_le_mul_aux {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) {k : ℕ} (hmap : ∀ a ∈ s, f a ∈ t)
    (hf : ∀ b ∈ t, (s.filter fun a ↦ f a = b).card ≤ k) : s.card ≤ t.card * k := by
  rw [card_eq_sum_card_fiberwise hmap]; exact (sum_le_sum hf).trans (by simp)

private theorem double_count {α β : Type*} (A : Finset α) (B : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ a ∈ A, (B.filter (P a)).card = ∑ b ∈ B, (A.filter fun a ↦ P a b).card := by
  simp only [card_eq_sum_ones, sum_filter]; rw [sum_comm]

private theorem twoCycle_l {l₁ l₂ : Lit n} (h : IsTwoCycle V l₁ l₂) :
    litKind V l₁ = .star l₂.1 := (isTwoCycle_iff.mp h).1

private theorem twoCycle_r {l₁ l₂ : Lit n} (h : IsTwoCycle V l₁ l₂) :
    litKind V l₂ = .star l₁.1 := (isTwoCycle_iff.mp h).2

private theorem mkTwoCycle {l₁ l₂ : Lit n} (h1 : litKind V l₁ = .star l₂.1)
    (h2 : litKind V l₂ = .star l₁.1) : IsTwoCycle V l₁ l₂ := isTwoCycle_iff.mpr ⟨h1, h2⟩

private theorem star_at_bool_eq {a b : Fin n} (s : Bool)
    (ht : litKind V (a, true) = .star b) (hf : litKind V (a, false) = .star b) :
    litKind V (a, s) = .star b := by cases s <;> assumption

/-! ## Triangle Literal `y₃`-Counts, `t₂ ≤ 2 d₂`, and Base Triangle Bound -/

/-- If every edge in a triangle link forces the sign of one of its endpoints, then the triangle
literal contains at most `3` vectors. -/
theorem card_tri_le_three_of_forced (hV : IsCKRFamily V) {l : Lit n} {T : Finset (Fin n)}
    (hT : litKind V l = .triangle T)
    (hf : ∀ e ∈ T.powersetCard 2, ∃ z ∈ e, ∃ sz : ℤ,
      ∀ w ∈ litVecs V l, (vecSupp w).erase l.1 = e → w z = sz) : (litVecs V l).card ≤ 3 := by
  classical
  obtain ⟨hT3, hlT, hTeq, _, _⟩ := litKind_triangle_spec hV hT
  have h := card_le_mul_aux (s := litVecs V l) (t := T.powersetCard 2)
    (fun w ↦ (vecSupp w).erase l.1) (k := 1) (fun w hw ↦ hTeq ▸ mem_litEdges.mpr ⟨w, hw, rfl⟩)
    fun e he ↦ by
      obtain ⟨z, hze, sz, hfz⟩ := hf e he
      have hlz : l.1 ≠ z := fun h ↦ hlT (h ▸ (mem_powersetCard.mp he).1 hze)
      refine (card_le_card fun w hw ↦ ?_).trans
        (card_filter_vecSupp_eq_and_two_coords_le_one hV (insert l.1 e) hlz (mem_insert_self _ _)
          (mem_insert_of_mem hze) (litSign l.2) sz)
      obtain ⟨hwl, hwe⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_litVecs.mp hwl).1,
        by rw [← insert_erase (mem_vecSupp_of_lit hwl), hwe], (mem_litVecs.mp hwl).2, hfz w hwl hwe⟩
  simpa [card_powersetCard, hT3] using h

private theorem tcPart2_spec (hV : IsCKRFamily V) {v : Fin n → ℤ} (hv : v ∈ tcPart V 2) :
    ∃ l₁ l₂ l₃ : Lit n, ∃ T : Finset (Fin n), IsTwoCycle V l₁ l₂ ∧ l₃ ≠ l₁ ∧ l₃ ≠ l₂ ∧
      vecLits v = {l₁, l₂, l₃} ∧ IsThirdLit V v l₃ ∧ litKind V l₃ = .triangle T := by
  classical
  obtain ⟨hv2, hcl⟩ := mem_tcPart.mp hv
  obtain ⟨l₁, l₂, l₃, hcyc, h31, h32, htri, huniq⟩ := twoCycleVec_spec hV hv2
  obtain ⟨l, hl, T, hT⟩ := twoCycClass_eq_two_iff.mp hcl
  obtain rfl := (huniq l).mp hl; exact ⟨l₁, l₂, l, T, hcyc, h31, h32, htri, hl, hT⟩

private theorem tcPart2_tri_eq (hV : IsCKRFamily V) {v : Fin n → ℤ} {l₁ l₂ l₃ l : Lit n}
    {T : Finset (Fin n)} (hcyc : IsTwoCycle V l₁ l₂) (htri : vecLits v = {l₁, l₂, l₃})
    (hl : v ∈ litVecs V l) (hT : litKind V l = .triangle T) : l = l₃ := by
  have hm := (mem_vecLits_iff hV (mem_litVecs.mp hl).1).mpr hl; rw [htri] at hm
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · rw [twoCycle_l hcyc] at hT; cases hT
  · rw [twoCycle_r hcyc] at hT; cases hT
  · rfl

private theorem tcPart2_isStdTwoCycle (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V)
    {v : Fin n → ℤ} {l₁ l₂ l₃ : Lit n} {T : Finset (Fin n)}
    (h1 : v ∈ litVecs V l₁) (h2 : v ∈ litVecs V l₂) (h3 : v ∈ litVecs V l₃)
    (hcyc : IsTwoCycle V l₁ l₂) (hT : litKind V l₃ = .triangle T) : IsStdTwoCycle V l₁ l₂ := by
  have hnot_tw : ∀ a b : Fin n, ∀ sb : Bool, IsTwinTwoCycle V a b sb →
      a ∈ vecSupp v → b ∈ vecSupp v → a ≠ l₃.1 → b ≠ l₃.1 → False := by
    intro a b sb htw hav hbv hal hbl
    obtain ⟨hT3, hl3T, hTeq, _, _⟩ := litKind_triangle_spec hV hT
    have hev : (vecSupp v).erase l₃.1 ∈ T.powersetCard 2 := hTeq ▸ mem_litEdges.mpr ⟨v, h3, rfl⟩
    have haT := (mem_powersetCard.mp hev).1 (mem_erase.mpr ⟨hal, hav⟩)
    have hbT := (mem_powersetCard.mp hev).1 (mem_erase.mpr ⟨hbl, hbv⟩)
    obtain ⟨c, hca, hcb, hcT, _⟩ := exists_third_aux hT3 htw.1 haT hbT
    obtain ⟨w, hw, hwe⟩ := mem_litEdges.mp (hTeq ▸ mem_powersetCard.mpr ⟨fun _ hx ↦ by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption,
      card_pair hca.symm⟩ : ({a, c} : Finset (Fin n)) ∈ litEdges V l₃)
    obtain ⟨sa, hsa⟩ := exists_lit_of_mem_vecSupp hV (mem_litVecs.mp hw).1
      (erase_subset l₃.1 (vecSupp w) (show a ∈ (vecSupp w).erase l₃.1 by rw [hwe]; simp))
    have hb_er : b ∈ ({a, c} : Finset (Fin n)) := hwe ▸ mem_erase.mpr
      ⟨fun h ↦ hl3T (h ▸ hbT),
        (litKind_star_mem_vecSupp (star_at_bool_eq sa htw.2.1 htw.2.2.1)).2 w hsa⟩
    simp only [mem_insert, mem_singleton] at hb_er
    rcases hb_er with h | h <;> [exact htw.1 h.symm; exact hcb h.symm]
  have h1ne : l₁.1 ≠ l₃.1 := fun h ↦ by
    rw [← lit_eq_of_mem_litVecs_fst_eq h1 h3 h, twoCycle_l hcyc] at hT; cases hT
  have h2ne : l₂.1 ≠ l₃.1 := fun h ↦ by
    rw [← lit_eq_of_mem_litVecs_fst_eq h2 h3 h, twoCycle_r hcyc] at hT; cases hT
  rcases twoCycle_cases hV hNoPair hcyc with hstd | htw1 | htw2
  · exact hstd
  · exact absurd (hnot_tw _ _ _ htw1 (mem_vecSupp_of_lit h1) (mem_vecSupp_of_lit h2) h1ne h2ne) id
  · exact absurd (hnot_tw _ _ _ htw2 (mem_vecSupp_of_lit h2) (mem_vecSupp_of_lit h1) h2ne h1ne) id

/-- The two-cycle vectors with a triangle third literal (`tcPart V 2`) containing literal `l`. -/
noncomputable def y3OfLit (V : Finset (Fin n → ℤ)) (l : Lit n) : Finset (Fin n → ℤ) := by
  classical exact (tcPart V 2).filter fun v ↦ v ∈ litVecs V l

/-- Membership characterization for `y3OfLit`. -/
@[simp] theorem mem_y3OfLit {l : Lit n} {v : Fin n → ℤ} :
    v ∈ y3OfLit V l ↔ v ∈ tcPart V 2 ∧ v ∈ litVecs V l := by
  classical simp [y3OfLit]

/-- Every `y₃`-vector of a literal belongs to `tcPart V 2`. -/
theorem y3OfLit_subset_tcPart_two {l : Lit n} : y3OfLit V l ⊆ tcPart V 2 :=
  fun _ hv ↦ (mem_y3OfLit.mp hv).1

private theorem sum_card_y3OfLit (hV : IsCKRFamily V) :
    ∑ l ∈ triLits V, (y3OfLit V l).card = (tcPart V 2).card := by
  classical
  have h := double_count (tcPart V 2) (triLits V) fun v l ↦ v ∈ litVecs V l
  change ∑ v ∈ tcPart V 2, _ = ∑ l ∈ triLits V, (y3OfLit V l).card at h; rw [← h]
  have h1 : ∀ v ∈ tcPart V 2, ((triLits V).filter fun l ↦ v ∈ litVecs V l).card = 1 := fun v hv ↦ by
    obtain ⟨l₁, l₂, l₃, T, hcyc, _, _, htri, h3t, hT⟩ := tcPart2_spec hV hv
    have heq : (triLits V).filter (fun l ↦ v ∈ litVecs V l) = {l₃} := by
      ext l; simp only [mem_filter, mem_triLits, mem_singleton]
      exact ⟨fun ⟨⟨_, hT'⟩, hlm⟩ ↦ tcPart2_tri_eq hV hcyc htri hlm hT',
        fun h ↦ h ▸ ⟨⟨T, hT⟩, h3t.1⟩⟩
    rw [heq, card_singleton]
  rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]

private theorem y3OfLit_edge_std (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V)
    {l : Lit n} {T : Finset (Fin n)} (hT : litKind V l = .triangle T) {v : Fin n → ℤ}
    (hv : v ∈ y3OfLit V l) {a b : Fin n} (he : (vecSupp v).erase l.1 = {a, b}) :
    ∃ sa sb : Bool, v ∈ litVecs V (a, sa) ∧ v ∈ litVecs V (b, sb) ∧
      IsStdTwoCycle V (a, sa) (b, sb) := by
  obtain ⟨hvt, hvl⟩ := mem_filter.mp hv; have hvV := (mem_litVecs.mp hvl).1
  obtain ⟨l₁, l₂, l₃, _, hcyc, _, _, htri, _, _⟩ := tcPart2_spec hV hvt
  obtain rfl := tcPart2_tri_eq hV hcyc htri hvl hT
  have h1m : v ∈ litVecs V l₁ := (mem_vecLits_iff hV hvV).mp (by rw [htri]; simp)
  have h2m : v ∈ litVecs V l₂ := (mem_vecLits_iff hV hvV).mp (by rw [htri]; simp)
  have hstd := tcPart2_isStdTwoCycle hV hNoPair h1m h2m hvl hcyc hT
  have h1in : l₁.1 ∈ ({a, b} : Finset (Fin n)) := he ▸ mem_erase.mpr
    ⟨fun h ↦ (by rw [← lit_eq_of_mem_litVecs_fst_eq h1m hvl h, twoCycle_l hcyc] at hT; cases hT),
      mem_vecSupp_of_lit h1m⟩
  have h2in : l₂.1 ∈ ({a, b} : Finset (Fin n)) := he ▸ mem_erase.mpr
    ⟨fun h ↦ (by rw [← lit_eq_of_mem_litVecs_fst_eq h2m hvl h, twoCycle_r hcyc] at hT; cases hT),
      mem_vecSupp_of_lit h2m⟩
  simp only [mem_insert, mem_singleton] at h1in h2in
  rcases l₁ with ⟨x₁, s₁⟩; rcases l₂ with ⟨x₂, s₂⟩; simp only at h1in h2in
  rcases h1in with rfl | rfl <;> rcases h2in with rfl | rfl
  · exact absurd rfl hcyc.fst_ne
  · exact ⟨s₁, s₂, h1m, h2m, hstd⟩
  · exact ⟨s₂, s₁, h2m, h1m, isStdTwoCycle_symm hstd⟩
  · exact absurd rfl hcyc.fst_ne

private theorem y3OfLit_edge_inj (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V)
    {l : Lit n} {T : Finset (Fin n)} (hT : litKind V l = .triangle T)
    {v₁ v₂ : Fin n → ℤ} (h1 : v₁ ∈ y3OfLit V l) (h2 : v₂ ∈ y3OfLit V l)
    (he : (vecSupp v₁).erase l.1 = (vecSupp v₂).erase l.1) : v₁ = v₂ := by
  by_contra hne
  have hv1l := (mem_filter.mp h1).2; have hv2l := (mem_filter.mp h2).2
  have hl1 := mem_vecSupp_of_lit hv1l; have hl2 := mem_vecSupp_of_lit hv2l
  have hsupp : vecSupp v₁ = vecSupp v₂ := by rw [← insert_erase hl1, ← insert_erase hl2, he]
  obtain ⟨a, b, _, he1⟩ :=
    card_eq_two.mp (litEdges_card_eq_two hV (mem_litEdges.mpr ⟨v₁, hv1l, rfl⟩)).1
  obtain ⟨sa1, _, h1a, _, hstd1⟩ := y3OfLit_edge_std hV hNoPair hT h1 he1
  obtain ⟨sa2, _, h2a, _, hstd2⟩ := y3OfLit_edge_std hV hNoPair hT h2 (he.symm.trans he1)
  have hneg := neg_of_vecSupp_eq_of_coord_eq_of_ne hV
    (mem_litVecs.mp hv1l).1 (mem_litVecs.mp hv2l).1
    hne rfl hsupp.symm hl1 ((mem_litVecs.mp hv1l).2.trans (mem_litVecs.mp hv2l).2.symm)
    (mem_vecSupp_of_lit h1a) (mem_erase.mp (he1.symm ▸ by simp : a ∈ (vecSupp v₁).erase l.1)).1
  have hsa : sa2 = !sa1 := by
    have ha1 : v₁ a = litSign sa1 := (mem_litVecs.mp h1a).2
    have ha2 : v₂ a = litSign sa2 := (mem_litVecs.mp h2a).2
    cases sa1 <;> cases sa2 <;> simp [ha1, ha2] at hneg ⊢
  exact hstd1.2.1 (by simpa [litNeg_def, hsa] using twoCycle_l hstd2.1)

private theorem y3OfLit_card_le_two (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    (hNoPair : ¬ HasPairedCoord V) {l : Lit n} {T : Finset (Fin n)}
    (hT : litKind V l = .triangle T) : (y3OfLit V l).card ≤ 2 := by
  classical
  obtain ⟨hT3, _, hTeq, _, _⟩ := litKind_triangle_spec hV hT
  have him : ((y3OfLit V l).image fun v ↦ (vecSupp v).erase l.1) ⊆ T.powersetCard 2 := by
    intro _ he; obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    exact hTeq ▸ mem_litEdges.mpr ⟨v, (mem_filter.mp hv).2, rfl⟩
  have hce : (y3OfLit V l).card = ((y3OfLit V l).image fun v ↦ (vecSupp v).erase l.1).card :=
    (card_image_of_injOn fun _ h₁ _ h₂ he ↦ y3OfLit_edge_inj hV hNoPair hT h₁ h₂ he).symm
  have hle3 : (y3OfLit V l).card ≤ 3 :=
    hce ▸ (card_le_card him).trans (by simp [card_powersetCard, hT3])
  by_contra hgt
  have hpow : ((y3OfLit V l).image fun v ↦ (vecSupp v).erase l.1) = T.powersetCard 2 :=
    eq_of_subset_of_card_le him (by rw [← hce, card_powersetCard, hT3]; change 3 ≤ _; omega)
  refine hNoCore T (isThreeCore_iff.mpr ⟨hT3, fun a ha ↦ ?_⟩)
  obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha, hT3]; omega : 0 < (T.erase a).card)
  obtain ⟨hba, hbT⟩ := mem_erase.mp hb
  obtain ⟨c, hca, hcb, hcT, _⟩ := exists_third_aux hT3 hba.symm ha hbT
  have hps : ∀ x ∈ T, a ≠ x → ∃ sa sx, IsStdTwoCycle V (a, sa) (x, sx) := fun x hxT hax ↦ by
    obtain ⟨v, hv, hve⟩ := mem_image.mp (hpow.symm ▸ mem_powersetCard.mpr ⟨fun _ hz ↦ by
      simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
      card_pair hax⟩)
    obtain ⟨sa, sx, _, _, hstd⟩ := y3OfLit_edge_std hV hNoPair hT hv hve; exact ⟨sa, sx, hstd⟩
  obtain ⟨sa1, sb, h1⟩ := hps b hbT hba.symm; obtain ⟨sa2, sc, h2⟩ := hps c hcT hca.symm
  have hsa : sa1 ≠ sa2 := fun h ↦ by
    subst h; exact hcb (LitKind.star.inj ((twoCycle_l h1.1).symm.trans (twoCycle_l h2.1))).symm
  cases sa1 <;> cases sa2
  · exact absurd rfl hsa
  · exact ⟨c, b, sc, sb, hcT, hbT, hcb, h2.1, h1.1⟩
  · exact ⟨b, c, sb, sc, hbT, hcT, hcb.symm, h1.1, h2.1⟩
  · exact absurd rfl hsa

private theorem tri2_spec (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V)
    {l : Lit n} {T : Finset (Fin n)} (hT : litKind V l = .triangle T)
    (h2 : (y3OfLit V l).card = 2) :
    ∃ b a c : Fin n, ∃ sa sc : Bool, b ∈ degTwoStdVerts V ∧ T = {b, a, c} ∧
      IsStdTwoCycle V (b, true) (a, sa) ∧ IsStdTwoCycle V (b, false) (c, sc) ∧
      (litVecs V l).card ≤ 3 := by
  classical
  obtain ⟨hT3, hlT, hTeq, _, _⟩ := litKind_triangle_spec hV hT
  obtain ⟨v₁, v₂, hv12, hve⟩ := card_eq_two.mp h2
  have hv1 : v₁ ∈ y3OfLit V l := hve ▸ by simp
  have hv2 : v₂ ∈ y3OfLit V l := hve ▸ by simp
  set e₁ := (vecSupp v₁).erase l.1; set e₂ := (vecSupp v₂).erase l.1
  have he1T : e₁ ∈ T.powersetCard 2 := hTeq ▸ mem_litEdges.mpr ⟨v₁, (mem_filter.mp hv1).2, rfl⟩
  have he2T : e₂ ∈ T.powersetCard 2 := hTeq ▸ mem_litEdges.mpr ⟨v₂, (mem_filter.mp hv2).2, rfl⟩
  obtain ⟨b, hb⟩ := litEdges_intersecting hV (hTeq.symm ▸ he1T) (hTeq.symm ▸ he2T)
  obtain ⟨hb1, hb2⟩ := mem_inter.mp hb
  obtain ⟨a, hae⟩ := card_eq_one.mp (by rw [card_erase_of_mem hb1, (mem_powersetCard.mp he1T).2])
  obtain ⟨hab, ha1⟩ := mem_erase.mp (hae ▸ mem_singleton_self a)
  obtain ⟨c, hce⟩ := card_eq_one.mp (by rw [card_erase_of_mem hb2, (mem_powersetCard.mp he2T).2])
  obtain ⟨hcb, hc2⟩ := mem_erase.mp (hce ▸ mem_singleton_self c)
  have he1_eq : e₁ = {b, a} := (eq_of_subset_of_card_le (fun _ hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [(mem_powersetCard.mp he1T).2, card_pair hab.symm])).symm
  have he2_eq : e₂ = {b, c} := (eq_of_subset_of_card_le (fun _ hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [(mem_powersetCard.mp he2T).2, card_pair hcb.symm])).symm
  have hac : a ≠ c :=
    fun h ↦ hv12 (y3OfLit_edge_inj hV hNoPair hT hv1 hv2 (he1_eq.trans (h ▸ he2_eq).symm))
  have hTeq3 : T = {b, a, c} := finset_eq_triple_aux hT3 hab.symm hcb.symm hac
    ((mem_powersetCard.mp he1T).1 hb1) ((mem_powersetCard.mp he1T).1 ha1)
      ((mem_powersetCard.mp he2T).1 hc2)
  obtain ⟨sb1, sa, _, _, hstd1⟩ := y3OfLit_edge_std hV hNoPair hT hv1 he1_eq
  obtain ⟨sb2, sc, _, _, hstd2⟩ := y3OfLit_edge_std hV hNoPair hT hv2 he2_eq
  have hsb : sb1 ≠ sb2 := fun h ↦ by
    subst h; exact hac (LitKind.star.inj ((twoCycle_l hstd1.1).symm.trans (twoCycle_l hstd2.1)))
  have hle3 : ∀ (p q : Fin n) (sp sq : Bool), b ≠ p → b ≠ q → p ≠ q → T = {b, p, q} →
      IsStdTwoCycle V (b, true) (p, sp) → IsStdTwoCycle V (b, false) (q, sq) →
      (litVecs V l).card ≤ 3 := fun p q sp sq hbp hbq hpq hTpq hp hq ↦
    card_tri_le_three_of_forced hV hT fun e he ↦ by
      obtain ⟨heT, he2⟩ := mem_powersetCard.mp he
      have hfs : ∀ z ∈ e, ∀ y ∉ insert l.1 e, ∀ sz : Bool, litKind V (z, sz) = .star y →
          ∃ z ∈ e, ∃ sz : ℤ, ∀ w ∈ litVecs V l, (vecSupp w).erase l.1 = e → w z = sz :=
        fun z hze y hy sz hst ↦ ⟨z, hze, litSign (!sz), fun w hwl hwe ↦ by
          have hws : vecSupp w = insert l.1 e := by
            rw [← insert_erase (mem_vecSupp_of_lit hwl), hwe]
          exact coord_eq_neg_of_star_not_mem hV (mem_litVecs.mp hwl).1
            (hws.symm ▸ mem_insert_of_mem hze) hst (hws.symm ▸ hy)⟩
      by_cases hbe : b ∈ e
      · by_cases hpe : p ∈ e
        · refine hfs b hbe q (fun hq' ↦ ?_) false (twoCycle_l hq.1)
          have heq : e = {b, p} := (eq_of_subset_of_card_le (fun _ hx ↦ by
            simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [he2, card_pair hbp])).symm
          rw [heq] at hq'; simp only [mem_insert, mem_singleton] at hq'
          rcases hq' with h1 | h1 | h1
          · exact hlT (h1 ▸ hTpq.symm ▸ by simp)
          · exact hbq h1.symm
          · exact hpq h1.symm
        · exact hfs b hbe p (fun hp' ↦ (mem_insert.mp hp').elim
            (fun h ↦ hlT (h ▸ hTpq.symm ▸ by simp)) hpe) true (twoCycle_l hp.1)
      · have hpe : p ∈ e := by_contra fun hnp ↦ by
          have h1 : e.card ≤ 1 := (card_le_card fun x hx ↦ by
            have hxT := heT hx; rw [hTpq] at hxT; simp only [mem_insert, mem_singleton] at hxT
            rcases hxT with rfl | rfl | rfl
            · exact absurd hx hbe
            · exact absurd hx hnp
            · exact mem_singleton_self x).trans (by simp)
          omega
        exact hfs p hpe b (fun hb' ↦ (mem_insert.mp hb').elim
          (fun h ↦ hlT (h ▸ hTpq.symm ▸ by simp)) hbe) sp (twoCycle_r hp.1)
  cases sb1 <;> cases sb2
  · exact absurd rfl hsb
  · have hT' : T = {b, c, a} := by rw [hTeq3]; ext x; simp; tauto
    exact ⟨b, c, a, sc, sa, mem_degTwoStdVerts.mpr ⟨⟨(c, sc), hstd2⟩, ⟨(a, sa), hstd1⟩⟩,
      hT', hstd2, hstd1, hle3 c a sc sa hcb.symm hab.symm hac.symm hT' hstd2 hstd1⟩
  · exact ⟨b, a, c, sa, sc, mem_degTwoStdVerts.mpr ⟨⟨(a, sa), hstd1⟩, ⟨(c, sc), hstd2⟩⟩,
      hTeq3, hstd1, hstd2, hle3 a c sa sc hab.symm hcb.symm hac hTeq3 hstd1 hstd2⟩
  · exact absurd rfl hsb

/-- Triangle literals of `V` incident to exactly `k` vectors of `tcPart V 2`. -/
noncomputable def triPart (V : Finset (Fin n → ℤ)) (k : ℕ) : Finset (Lit n) := by
  classical exact (triLits V).filter fun l ↦ (y3OfLit V l).card = k

/-- Membership characterization for `triPart`. -/
@[simp] theorem mem_triPart {k : ℕ} {l : Lit n} :
    l ∈ triPart V k ↔ l ∈ triLits V ∧ (y3OfLit V l).card = k := by
  classical simp [triPart]

/-- Partition of triangle literals into `triPart V 0`, `triPart V 1`, `triPart V 2` and the
resulting double-counting identity `y₃ = 2 t₂ + t₁`. -/
theorem triPart_counts (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    (hNoPair : ¬ HasPairedCoord V) :
    (triPart V 2).card + (triPart V 1).card + (triPart V 0).card = (triLits V).card ∧
      (tcPart V 2).card = 2 * (triPart V 2).card + (triPart V 1).card := by
  classical
  have hle : ∀ l ∈ triLits V, (y3OfLit V l).card ∈ ({0, 1, 2} : Finset ℕ) := fun l hl ↦ by
    obtain ⟨T, hT⟩ := mem_triLits.mp hl; have := y3OfLit_card_le_two hV hNoCore hNoPair hT
    simp only [mem_insert, mem_singleton]; omega
  have h1 := card_eq_sum_card_fiberwise (f := fun l ↦ (y3OfLit V l).card) (t := {0, 1, 2}) hle
  have h2 := sum_card_y3OfLit hV
  rw [← sum_fiberwise_of_maps_to hle (fun l ↦ (y3OfLit V l).card)] at h2
  simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton] at h1 h2
  have hs : ∀ k : ℕ, ∑ l ∈ (triLits V).filter (fun l ↦ (y3OfLit V l).card = k),
      (y3OfLit V l).card = k * (triPart V k).card := fun k ↦ by
    rw [sum_congr rfl (fun _ hl ↦ (mem_filter.mp hl).2), sum_const, smul_eq_mul, mul_comm]; rfl
  rw [hs 0, hs 1, hs 2] at h2
  change (triLits V).card = (triPart V 0).card + ((triPart V 1).card + (triPart V 2).card) at h1
  omega

/-- Each degree-`2` vertex in the standard `2`-cycle graph accounts for at most `2` literals in
`triPart V 2`, giving `t₂ ≤ 2 d₂`. -/
theorem bound_t2 (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    (hNoPair : ¬ HasPairedCoord V) : (triPart V 2).card ≤ 2 * (degTwoStdVerts V).card := by
  classical
  let F : Fin n → Finset (Lit n) := fun b ↦ (triPart V 2).filter fun l ↦
    ∃ a c : Fin n, ∃ sa sc : Bool, litKind V l = .triangle {b, a, c} ∧
      IsStdTwoCycle V (b, true) (a, sa) ∧ IsStdTwoCycle V (b, false) (c, sc)
  have hcov : triPart V 2 ⊆ (degTwoStdVerts V).biUnion F := fun l hl ↦ by
    obtain ⟨hlT, h2⟩ := mem_triPart.mp hl; obtain ⟨T, hT⟩ := mem_triLits.mp hlT
    obtain ⟨b, a, c, sa, sc, hb, hTeq, h1, h2', _⟩ := tri2_spec hV hNoPair hT h2
    exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hl, a, c, sa, sc, hTeq ▸ hT, h1, h2'⟩⟩
  have hfib : ∀ b ∈ degTwoStdVerts V, (F b).card ≤ 2 := fun b hb ↦ by
    obtain ⟨⟨⟨a, sa⟩, h1⟩, ⟨⟨c, sc⟩, h2⟩⟩ := mem_degTwoStdVerts.mp hb
    have hba := h1.1.fst_ne; have hbc := h2.1.fst_ne
    have hac : a ≠ c :=
      fun h ↦ by subst h; exact h1.2.1 (by simpa [litNeg_def] using twoCycle_l h2.1)
    have hwit : ∀ l ∈ F b, l.1 ∉ ({b, a, c} : Finset (Fin n)) ∧
        ∃ w ∈ litVecs V l, vecSupp w = {l.1, a, c} ∧ w a = litSign (!sa) ∧ w c = litSign (!sc) := by
      intro l hl; obtain ⟨_, a', c', sa', sc', hT, h1', h2'⟩ := mem_filter.mp hl
      cases isStdTwoCycle_unique_right h1 h1'; cases isStdTwoCycle_unique_right h2 h2'
      obtain ⟨_, hnot, hTeq, _, _⟩ := litKind_triangle_spec hV hT
      obtain ⟨w, hwl, hwe⟩ := mem_litEdges.mp (hTeq ▸ mem_powersetCard.mpr
        ⟨fun _ hx ↦ by simp only [mem_insert, mem_singleton] at hx ⊢; tauto, card_pair hac⟩ :
        ({a, c} : Finset (Fin n)) ∈ litEdges V l)
      have hws : vecSupp w = {l.1, a, c} := by rw [← insert_erase (mem_vecSupp_of_lit hwl), hwe]
      have hbnot : b ∉ vecSupp w := fun h ↦ by
        rw [hws] at h; simp only [mem_insert, mem_singleton] at h
        rcases h with h | h | h
        · exact hnot (by simp [h])
        · exact hba h
        · exact hbc h
      exact ⟨hnot, w, hwl, hws,
        coord_eq_neg_of_star_not_mem hV (mem_litVecs.mp hwl).1 (hws.symm ▸ by simp)
          (twoCycle_r h1.1) hbnot,
        coord_eq_neg_of_star_not_mem hV (mem_litVecs.mp hwl).1 (hws.symm ▸ by simp)
          (twoCycle_r h2.1) hbnot⟩
    have hinj : ∀ l₁ ∈ F b, ∀ l₂ ∈ F b, l₁.1 = l₂.1 → l₁ = l₂ := fun l₁ h₁ l₂ h₂ hfst ↦ by
      obtain ⟨_, w₁, hw1, hs1, ha1, hc1⟩ := hwit l₁ h₁; obtain ⟨_, w₂, hw2, hs2, ha2, hc2⟩ :=
        hwit l₂ h₂
      exact lit_eq_of_mem_litVecs_fst_eq hw1 (eq_of_vecSupp_eq_of_eq_on_two hV
        (mem_litVecs.mp hw1).1 (mem_litVecs.mp hw2).1 (hs1.trans (hfst ▸ hs2.symm)) hac
        (by rw [hs1]; simp) (by rw [hs1]; simp) (ha1.trans ha2.symm) (hc1.trans hc2.symm) ▸ hw2)
        hfst
    by_contra hgt; have h3 : 3 ≤ (F b).card := by omega
    have hmk : ∀ x y sx, x ≠ y → (x = a ∧ y = c ∧ sx = sa ∨ x = c ∧ y = a ∧ sx = sc) →
        litKind V (x, !sx) = .star y := fun x y sx hxy hc ↦
      litKind_star_of_three_edges_containing hV (E' :=
        (F b).image fun l ↦ ({l.1, y} : Finset (Fin n)))
        (fun e he ↦ by
          obtain ⟨l, hl, rfl⟩ := mem_image.mp he; obtain ⟨hnot, w, hwl, hws, hwa, hwc⟩ := hwit l hl
          have hx : w x = litSign (!sx) ∧ vecSupp w = {l.1, x, y} ∧ l.1 ≠ x := by
            rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact ⟨hwa, hws, fun h ↦ hnot (by simp [h])⟩
            · exact ⟨hwc, by rw [hws]; ext z; simp; tauto, fun h ↦ hnot (by simp [h])⟩
          refine mem_litEdges.mpr ⟨w, mem_litVecs.mpr ⟨(mem_litVecs.mp hwl).1, hx.1⟩, ?_⟩
          rw [hx.2.1]; ext z; simp only [mem_erase, mem_insert, mem_singleton]
          exact ⟨fun ⟨hzx, h⟩ ↦ by rcases h with rfl | rfl | rfl <;> simp_all,
            fun h ↦ by rcases h with rfl | rfl <;> simp [hx.2.2, hxy.symm]⟩)
        (by rw [card_image_of_injOn]; · exact h3
            intro l₁ h₁ l₂ h₂ heq; dsimp only at heq
            have h1in : l₁.1 ∈ ({l₂.1, y} : Finset (Fin n)) := heq ▸ by simp
            simp only [mem_insert, mem_singleton] at h1in
            rcases h1in with h | h
            · exact hinj l₁ h₁ l₂ h₂ h
            · exact absurd (by rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [h])
                (hwit l₁ h₁).1)
        (fun _ he ↦ by obtain ⟨_, _, rfl⟩ := mem_image.mp he; simp)
    have hka := hmk a c sa hac (Or.inl ⟨rfl, rfl, rfl⟩)
    have hkc := hmk c a sc hac.symm (Or.inr ⟨rfl, rfl, rfl⟩)
    refine hNoCore {b, a, c} (isThreeCore_iff.mpr
      ⟨by rw [card_insert_of_notMem (by simp [hba, hbc]), card_pair hac], fun x hx ↦ ?_⟩)
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨a, c, sa, sc, by simp, by simp, hac, h1.1, h2.1⟩
    · cases sa
      · exact ⟨c, b, !sc, true, by simp, by simp, hbc.symm, mkTwoCycle hka hkc, h1.1.symm⟩
      · exact ⟨b, c, true, !sc, by simp, by simp, hbc, h1.1.symm, mkTwoCycle hka hkc⟩
    · cases sc
      · exact ⟨a, b, !sa, false, by simp, by simp, hba.symm, mkTwoCycle hkc hka, h2.1.symm⟩
      · exact ⟨b, a, false, !sa, by simp, by simp, hba, h2.1.symm, mkTwoCycle hkc hka⟩
  exact ((card_le_card hcov).trans card_biUnion_le).trans
    ((sum_le_sum hfib).trans (by simp [mul_comm]))

/-- Base triangle-literal budget inequality incorporating subsets `S0 ⊆ triPart V 0` and
`S1 ⊆ triPart V 1` of size-at-most-`3` triangle literals. -/
theorem bound_B_of_small (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    (hNoPair : ¬ HasPairedCoord V)
    (hTri : ∀ l T, litKind V l = .triangle T → (litVecs V l).card ≤ 4)
    {S0 S1 : Finset (Lit n)} (hS0 : S0 ⊆ triPart V 0) (hS1 : S1 ⊆ triPart V 1)
    (hsm : ∀ l ∈ S0 ∪ S1, (litVecs V l).card ≤ 3) :
    3 * (remPart V 4).card + 2 * (remPart V 3).card + (remPart V 1).card + (remPart V 2).card +
      S0.card + S1.card ≤
    (triPart V 2).card + 3 * (triPart V 1).card + 4 * (triPart V 0).card := by
  classical
  have hdc := double_count (V \ twoCycleVecs V) (triLits V) fun v l ↦ v ∈ litVecs V l
  have hlhs_v : ∀ v ∈ V \ twoCycleVecs V, ((triLits V).filter fun l ↦ v ∈ litVecs V l).card +
      ((vecLits v).filter (· ∈ starLits V)).card = 3 := fun v hv ↦ by
    have hvV := (mem_sdiff.mp hv).1
    have hte : (triLits V).filter (fun l ↦ v ∈ litVecs V l) =
        (vecLits v).filter (· ∈ triLits V) := by
      ext l; simp only [mem_filter, mem_vecLits_iff hV hvV]; exact and_comm
    rw [hte, ← card_union_of_disjoint (disjoint_left.mpr fun l h1 h2 ↦ by
      obtain ⟨T, hT⟩ := mem_triLits.mp (mem_filter.mp h1).2
      obtain ⟨c, hc⟩ := mem_starLits.mp (mem_filter.mp h2).2; rw [hc] at hT; cases hT)]
    have hu : (vecLits v).filter (· ∈ triLits V) ∪ (vecLits v).filter (· ∈ starLits V) =
        vecLits v := by
      ext l; simp only [mem_union, mem_filter]
      refine ⟨fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun hl ↦ ?_⟩
      cases hk : litKind V l with
      | empty =>
        exact absurd ((litKind_empty_iff hV).mp hk)
          (ne_empty_iff_nonempty.mpr ⟨v, (mem_vecLits_iff hV hvV).mp hl⟩)
      | star c => exact Or.inr ⟨hl, mem_starLits.mpr ⟨c, hk⟩⟩
      | triangle T => exact Or.inl ⟨hl, mem_triLits.mpr ⟨T, hk⟩⟩
    rw [hu, card_vecLits_eq_three hV hvV]
  have hlhs : 3 * (remPart V 4).card + 2 * (remPart V 3).card + (remPart V 1).card +
      (remPart V 2).card ≤ ∑ v ∈ V \ twoCycleVecs V,
        ((triLits V).filter fun l ↦ v ∈ litVecs V l).card := by
    have hsum := sum_weighted_remPart (V := V)
      (fun v ↦ ((triLits V).filter fun l ↦ v ∈ litVecs V l).card) 0 1 1 2 3
      (fun _ _ ↦ Nat.zero_le _)
      (fun v hv ↦ by
        obtain ⟨hvr, hcl⟩ := mem_remPart.mp hv
        have := hlhs_v v hvr; have := ((remClass_spec hV (mem_sdiff.mp hvr).1).2.1 hcl).1; omega)
      (fun v hv ↦ by
        obtain ⟨hvr, hcl⟩ := mem_remPart.mp hv
        have := hlhs_v v hvr; have := ((remClass_spec hV (mem_sdiff.mp hvr).1).2.2.1 hcl).1; omega)
      (fun v hv ↦ by
        obtain ⟨hvr, hcl⟩ := mem_remPart.mp hv
        have := hlhs_v v hvr; have := (remClass_spec hV (mem_sdiff.mp hvr).1).2.2.2.1 hcl; omega)
      (fun v hv ↦ by
        obtain ⟨hvr, hcl⟩ := mem_remPart.mp hv
        have := hlhs_v v hvr; have := (remClass_spec hV (mem_sdiff.mp hvr).1).2.2.2.2 hcl; omega)
    omega
  have hrhs_l : ∀ l ∈ triLits V, ((V \ twoCycleVecs V).filter fun v ↦ v ∈ litVecs V l).card +
      (y3OfLit V l).card = (litVecs V l).card := fun l hl ↦ by
    obtain ⟨T, hT⟩ := mem_triLits.mp hl
    have hd : Disjoint ((V \ twoCycleVecs V).filter fun v ↦ v ∈ litVecs V l) (y3OfLit V l) :=
      disjoint_left.mpr fun _ h1 h2 ↦
        (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_tcPart.mp (mem_y3OfLit.mp h2).1).1
    rw [← card_union_of_disjoint hd]; congr 1; ext v
    simp only [mem_union, mem_filter, mem_sdiff, mem_y3OfLit, mem_tcPart]
    refine ⟨fun h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h, fun hvl ↦ ?_⟩
    by_cases hv2 : v ∈ twoCycleVecs V
    · right; refine ⟨⟨hv2, twoCycClass_eq_two_iff.mpr ?_⟩, hvl⟩
      obtain ⟨l₁, l₂, l₃, hcyc, _, _, htri, hu⟩ := twoCycleVec_spec hV hv2
      exact ⟨l, (hu l).mpr (tcPart2_tri_eq hV hcyc htri hvl hT), T, hT⟩
    · exact Or.inl ⟨⟨(mem_litVecs.mp hvl).1, hv2⟩, hvl⟩
  have hle : ∀ l ∈ triLits V, (y3OfLit V l).card ∈ ({0, 1, 2} : Finset ℕ) := fun l hl ↦ by
    obtain ⟨T, hT⟩ := mem_triLits.mp hl; have := y3OfLit_card_le_two hV hNoCore hNoPair hT
    simp only [mem_insert, mem_singleton]; omega
  have hrhs : (∑ l ∈ triLits V, ((V \ twoCycleVecs V).filter fun v ↦ v ∈ litVecs V l).card) +
      S0.card + S1.card ≤ (triPart V 2).card + 3 * (triPart V 1).card + 4 * (triPart V 0).card := by
    rw [← sum_fiberwise_of_maps_to hle]
    simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton]
    have h2 : ∑ l ∈ triPart V 2, ((V \ twoCycleVecs V).filter fun v ↦ v ∈ litVecs V l).card ≤
        (triPart V 2).card := (sum_le_sum (g := fun _ ↦ 1) fun l hl ↦ by
      obtain ⟨hlT, h2l⟩ := mem_triPart.mp hl; obtain ⟨T, hT⟩ := mem_triLits.mp hlT
      obtain ⟨_, _, _, _, _, _, _, _, _, hle3⟩ := tri2_spec hV hNoPair hT h2l
      have := hrhs_l l hlT; omega).trans (by simp)
    have hsm_p : ∀ k c (Sk : Finset (Lit n)), Sk ⊆ triPart V k →
      (∀ l ∈ Sk, (litVecs V l).card ≤ 3) →
        k + c = 4 → (∑ l ∈ triPart V k,
          ((V \ twoCycleVecs V).filter fun v ↦ v ∈ litVecs V l).card) +
          Sk.card ≤ c * (triPart V k).card := fun k c Sk hSk hSk3 hkc ↦ by
      have hsum := sum_le_sum (s := triPart V k)
        (f := fun l ↦ ((V \ twoCycleVecs V).filter fun v ↦ v ∈ litVecs V l).card +
          if l ∈ Sk then 1 else 0) (g := fun _ ↦ c) fun l hl ↦ by
        obtain ⟨hlT, hkl⟩ := mem_triPart.mp hl; obtain ⟨T, hT⟩ := mem_triLits.mp hlT
        have h4 := hTri l T hT; have he := hrhs_l l hlT
        split_ifs with hs; · have h3 := hSk3 l hs; omega
        · omega
      rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hSk, Nat.cast_id,
        sum_const, smul_eq_mul, mul_comm] at hsum; exact hsum
    have h0 := hsm_p 0 4 S0 hS0 (fun l hl ↦ hsm l (mem_union_left _ hl)) rfl
    have h1 := hsm_p 1 3 S1 hS1 (fun l hl ↦ hsm l (mem_union_right _ hl)) rfl
    change ((∑ l ∈ triPart V 0, _) + ((∑ l ∈ triPart V 1, _) + (∑ l ∈ triPart V 2, _))) +
      S0.card + S1.card ≤ _; omega
  omega

/-! ## `y₃`-Vectors per Standard `2`-Cycle and `k₃a` / `k₃b` Split -/

private theorem inter_eq_sing {α : Type*} [DecidableEq α] {x : α} {s t : Finset α}
    (hx : x ∈ s ∧ x ∈ t) (h : ∀ z ∈ s, z ∈ t → z = x) : s ∩ t = {x} := by
  ext z; simp only [mem_inter, mem_singleton]; exact ⟨fun ⟨h1, h2⟩ ↦ h z h1 h2, fun h ↦ h ▸ hx⟩

/-- The `y₃`-vectors in `tcPart V 2` containing every literal of `e`. -/
noncomputable def y3OfCyc (V : Finset (Fin n → ℤ)) (e : Finset (Lit n)) :
    Finset (Fin n → ℤ) := by
  classical exact (tcPart V 2).filter fun v ↦ ∀ l ∈ e, v ∈ litVecs V l

/-- Membership characterization for `y3OfCyc`. -/
@[simp] theorem mem_y3OfCyc {e : Finset (Lit n)} {v : Fin n → ℤ} :
    v ∈ y3OfCyc V e ↔ v ∈ tcPart V 2 ∧ ∀ l ∈ e, v ∈ litVecs V l := by
  classical simp [y3OfCyc]

private theorem y3OfCyc_unique_edge (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V)
    {v : Fin n → ℤ} (hv : v ∈ tcPart V 2) :
    ∃ e ∈ stdTwoCycles V, (∀ l ∈ e, v ∈ litVecs V l) ∧
      ∀ e' ∈ stdTwoCycles V, (∀ l ∈ e', v ∈ litVecs V l) → e' = e := by
  obtain ⟨l₁, l₂, l₃, T, hcyc, _, _, htri, _, hT⟩ := tcPart2_spec hV hv
  have hvV := (mem_twoCycleVecs.mp (mem_tcPart.mp hv).1).1
  have h1m : v ∈ litVecs V l₁ := (mem_vecLits_iff hV hvV).mp (by rw [htri]; simp)
  have h2m : v ∈ litVecs V l₂ := (mem_vecLits_iff hV hvV).mp (by rw [htri]; simp)
  have h3m : v ∈ litVecs V l₃ := (mem_vecLits_iff hV hvV).mp (by rw [htri]; simp)
  have hstd := tcPart2_isStdTwoCycle hV hNoPair h1m h2m h3m hcyc hT
  refine ⟨{l₁, l₂}, mem_stdTwoCycles.mpr ⟨l₁, l₂, hstd, rfl⟩,
    fun l hl ↦ by
      simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl <;> assumption,
    fun e' he' hve' ↦ ?_⟩
  obtain ⟨a₁, a₂, ha, rfl⟩ := mem_stdTwoCycles.mp he'
  have hmem : ∀ a ∈ ({a₁, a₂} : Finset (Lit n)), a = l₁ ∨ a = l₂ := fun a hma ↦ by
    have hm := (mem_vecLits_iff hV hvV).mpr (hve' a hma)
    rw [htri] at hm; simp only [mem_insert, mem_singleton] at hm hma
    rcases hm with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hma with rfl | rfl <;> [have h := twoCycle_l ha.1; have h := twoCycle_r ha.1] <;>
        rw [h] at hT <;> cases hT
  have ha12 : a₁ ≠ a₂ := fun h ↦ ha.1.fst_ne (congrArg Prod.fst h)
  rcases hmem a₁ (by simp) with rfl | rfl <;> rcases hmem a₂ (by simp) with rfl | rfl <;>
    first | rfl | exact pair_comm _ _ | exact absurd rfl ha12

/-- Partition of `|tcPart V 2|` across the standard `2`-cycles of `V`. -/
theorem sum_card_y3OfCyc (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V) :
    ∑ e ∈ stdTwoCycles V, (y3OfCyc V e).card = (tcPart V 2).card := by
  classical
  have h := double_count (tcPart V 2) (stdTwoCycles V) fun v e ↦ ∀ l ∈ e, v ∈ litVecs V l
  change ∑ v ∈ tcPart V 2, _ = ∑ e ∈ stdTwoCycles V, (y3OfCyc V e).card at h; rw [← h]
  have h1 : ∀ v ∈ tcPart V 2,
      ((stdTwoCycles V).filter fun e ↦ ∀ l ∈ e, v ∈ litVecs V l).card = 1 := fun v hv ↦ by
    obtain ⟨e, he, hve, huniq⟩ := y3OfCyc_unique_edge hV hNoPair hv
    have heq : (stdTwoCycles V).filter (fun e' ↦ ∀ l ∈ e', v ∈ litVecs V l) = {e} := by
      ext e'; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ huniq e' h1 h2, fun h ↦ h ▸ ⟨he, hve⟩⟩
    rw [heq, card_singleton]
  rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]

/-- Structural specification of a `y₃`-vector supported on a standard `2`-cycle `{(a, sa), (b, sb)}`
producing its triangle third literal `(x, sx)` and companion vectors on `{a, x, u}` and
`{b, x, u}`. -/
theorem y3OfCyc_elem_spec (hV : IsCKRFamily V) {a b : Fin n} {sa sb : Bool}
    (hstd : IsStdTwoCycle V (a, sa) (b, sb)) {v : Fin n → ℤ}
    (hv : v ∈ y3OfCyc V {(a, sa), (b, sb)}) :
    ∃ x u : Fin n, ∃ sx : Bool, x ≠ a ∧ x ≠ b ∧ u ≠ a ∧ u ≠ b ∧ x ≠ u ∧
      v ∈ litVecs V (x, sx) ∧ litKind V (x, sx) = .triangle {a, b, u} ∧ vecSupp v = {a, b, x} ∧
      (∃ wa ∈ litVecs V (x, sx), vecSupp wa = {a, x, u} ∧ wa a = litSign (!sa)) ∧
      (∃ wb ∈ litVecs V (x, sx), vecSupp wb = {b, x, u} ∧ wb b = litSign (!sb)) := by
  obtain ⟨hv2, hve⟩ := mem_y3OfCyc.mp hv
  have ha : v ∈ litVecs V (a, sa) := hve _ (by simp)
  have hb : v ∈ litVecs V (b, sb) := hve _ (by simp)
  have hvV := (mem_litVecs.mp ha).1; have hab := hstd.1.fst_ne
  obtain ⟨_, _, ⟨x, sx⟩, T, _, _, _, _, h3t, hT⟩ := tcPart2_spec hV hv2
  have hxa : x ≠ a := fun h ↦ by
    rw [lit_eq_of_mem_litVecs_fst_eq h3t.1 ha h, twoCycle_l hstd.1] at hT; cases hT
  have hxb : x ≠ b := fun h ↦ by
    rw [lit_eq_of_mem_litVecs_fst_eq h3t.1 hb h, twoCycle_r hstd.1] at hT; cases hT
  have hvs : vecSupp v = {a, b, x} := finset_eq_triple_aux (card_vecSupp_eq_three hV hvV) hab
    hxa.symm hxb.symm (mem_vecSupp_of_lit ha) (mem_vecSupp_of_lit hb) (mem_vecSupp_of_lit h3t.1)
  obtain ⟨hT3, hxT, hTeq, _, _⟩ := litKind_triangle_spec hV hT
  have her : (vecSupp v).erase x ∈ T.powersetCard 2 := hTeq ▸ mem_litEdges.mpr ⟨v, h3t.1, rfl⟩
  have haT : a ∈ T := (mem_powersetCard.mp her).1 (mem_erase.mpr ⟨hxa.symm, mem_vecSupp_of_lit ha⟩)
  have hbT : b ∈ T := (mem_powersetCard.mp her).1 (mem_erase.mpr ⟨hxb.symm, mem_vecSupp_of_lit hb⟩)
  obtain ⟨u, hua, hub, huT, hTu⟩ := exists_third_aux hT3 hab haT hbT
  have hmk : ∀ (p q : Fin n) (sp : Bool), p ∈ T → p ≠ u → q ≠ p → q ≠ x → q ≠ u →
      litKind V (p, sp) = .star q →
      ∃ w ∈ litVecs V (x, sx), vecSupp w = {p, x, u} ∧ w p = litSign (!sp) := by
    intro p q sp hpT hpu hqp hqx hqu hst
    obtain ⟨w, hw, hwe⟩ := mem_litEdges.mp (hTeq ▸ mem_powersetCard.mpr ⟨fun z hz ↦ by
      simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
      card_pair hpu⟩ : ({p, u} : Finset (Fin n)) ∈ litEdges V (x, sx))
    have hws : vecSupp w = {p, x, u} := by
      rw [← insert_erase (mem_vecSupp_of_lit hw), hwe]; ext z; simp; tauto
    exact ⟨w, hw, hws, coord_eq_neg_of_star_not_mem hV (mem_litVecs.mp hw).1
      (hws.symm ▸ by simp) hst (by rw [hws]; simp [hqp, hqx, hqu])⟩
  exact ⟨x, u, sx, hxa, hxb, hua, hub, fun h ↦ hxT (h ▸ huT), h3t.1, hTu ▸ hT, hvs,
    hmk a b sa haT hua.symm hab.symm hxb.symm hub.symm (twoCycle_l hstd.1),
    hmk b a sb hbT hub.symm hab hxa.symm hua.symm (twoCycle_r hstd.1)⟩

private theorem y3OfCyc_no_star_three (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    {a b c : Fin n} {sa sb : Bool} (hstd : IsStdTwoCycle V (a, sa) (b, sb))
    {E' : Finset (Finset (Fin n))} (hE3 : 3 ≤ E'.card)
    (hEc : ∀ f ∈ E', f.card = 2 ∧ c ∈ f ∧ a ∉ f ∧ b ∉ f ∧
      (∃ wa ∈ V, vecSupp wa = insert a f ∧ wa a = litSign (!sa)) ∧
      (∃ wb ∈ V, vecSupp wb = insert b f ∧ wb b = litSign (!sb))) : False := by
  classical
  have hab := hstd.1.fst_ne
  have hka : litKind V (a, !sa) = .star c := litKind_star_of_three_edges_containing hV
    (fun f hf ↦ by
      obtain ⟨_, _, haf, _, ⟨w, hwV, hws, hwa⟩, _⟩ := hEc f hf
      exact mem_litEdges.mpr ⟨w, mem_litVecs.mpr ⟨hwV, hwa⟩, by rw [hws, erase_insert haf]⟩)
    hE3 fun f hf ↦ (hEc f hf).2.1
  have hkb : litKind V (b, !sb) = .star c := litKind_star_of_three_edges_containing hV
    (fun f hf ↦ by
      obtain ⟨_, _, _, hbf, _, ⟨w, hwV, hws, hwb⟩⟩ := hEc f hf
      exact mem_litEdges.mpr ⟨w, mem_litVecs.mpr ⟨hwV, hwb⟩, by rw [hws, erase_insert hbf]⟩)
    hE3 fun f hf ↦ (hEc f hf).2.1
  have hca : c ≠ a := (litKind_star_mem_vecSupp hka).1
  have hcb : c ≠ b := (litKind_star_mem_vecSupp hkb).1
  have hwa : ∀ f ∈ E', ∃ wa ∈ V, vecSupp wa = insert a f ∧ wa a = litSign (!sa) :=
    fun f hf ↦ (hEc f hf).2.2.2.2.1
  have hwb : ∀ f ∈ E', ∃ wb ∈ V, vecSupp wb = insert b f ∧ wb b = litSign (!sb) :=
    fun f hf ↦ (hEc f hf).2.2.2.2.2
  have hneg : ∀ (f₁ : Finset (Fin n)) (h1 : f₁ ∈ E') (f₂ : Finset (Fin n)) (h2 : f₂ ∈ E'),
      f₁ ≠ f₂ → (hwa f₁ h1).choose c = - (hwb f₂ h2).choose c := fun f₁ h1 f₂ h2 hne ↦ by
    refine sign_neg_of_inter_vecSupp_eq_singleton hV (hwa f₁ h1).choose_spec.1
      (hwb f₂ h2).choose_spec.1 ?_
    rw [(hwa f₁ h1).choose_spec.2.1, (hwb f₂ h2).choose_spec.2.1]
    refine inter_eq_sing ⟨mem_insert_of_mem (hEc f₁ h1).2.1, mem_insert_of_mem (hEc f₂ h2).2.1⟩
      fun z hz1 hz2 ↦ ?_
    simp only [mem_insert] at hz1 hz2
    rcases hz1 with rfl | hz1
    · rcases hz2 with h | h <;> [exact absurd h hab; exact absurd h (hEc f₂ h2).2.2.1]
    · rcases hz2 with rfl | hz2
      · exact absurd hz1 (hEc f₁ h1).2.2.2.1
      · by_contra hzc
        exact hne ((finset_pair_of_subset (hEc f₁ h1).1 (Ne.symm hzc) (hEc f₁ h1).2.1 hz1).trans
          (finset_pair_of_subset (hEc f₂ h2).1 (Ne.symm hzc) (hEc f₂ h2).2.1 hz2).symm)
  obtain ⟨f₁, hf₁⟩ := card_pos.mp (by omega : 0 < E'.card)
  obtain ⟨f₂, hf₂'⟩ := card_pos.mp (by rw [card_erase_of_mem hf₁]; omega : 0 < (E'.erase f₁).card)
  obtain ⟨h21, hf₂⟩ := mem_erase.mp hf₂'
  obtain ⟨f₃, hf₃'⟩ := card_pos.mp (by
    rw [card_erase_of_mem hf₂', card_erase_of_mem hf₁]; omega : 0 < ((E'.erase f₁).erase f₂).card)
  obtain ⟨h32, hf₃''⟩ := mem_erase.mp hf₃'; obtain ⟨h31, hf₃⟩ := mem_erase.mp hf₃''
  obtain ⟨sc, hsc⟩ := exists_lit_of_mem_vecSupp hV (hwa f₁ hf₁).choose_spec.1
    ((hwa f₁ hf₁).choose_spec.2.1.symm ▸ mem_insert_of_mem (hEc f₁ hf₁).2.1)
  have hsc_val : (hwa f₁ hf₁).choose c = litSign sc := (mem_litVecs.mp hsc).2
  have hb_all : ∀ (f : Finset (Fin n)) (hf : f ∈ E'), (hwb f hf).choose c = litSign (!sc) := by
    intro f hf; by_cases hfe : f = f₁
    · have := hneg f₁ hf₁ f₂ hf₂ h21.symm; have := hneg f₃ hf₃ f₂ hf₂ h32
      have := hneg f₃ hf₃ f₁ hf₁ h31; subst hfe; rw [litSign_not sc]; omega
    · have := hneg f₁ hf₁ f hf (Ne.symm hfe); rw [litSign_not sc]; omega
  have ha_all : ∀ (f : Finset (Fin n)) (hf : f ∈ E'), (hwa f hf).choose c = litSign sc := by
    intro f hf
    obtain ⟨f', hf', hne⟩ : ∃ f' ∈ E', f' ≠ f :=
      if h : f = f₁ then ⟨f₂, hf₂, h ▸ h21⟩ else ⟨f₁, hf₁, Ne.symm h⟩
    have := hneg f hf f' hf' hne.symm; have := hb_all f' hf'; rw [litSign_not sc] at this; omega
  have hkc : ∀ (p : Fin n) (s : Bool), p ≠ c →
      (∀ f ∈ E', p ∉ f ∧ ∃ w ∈ V, vecSupp w = insert p f ∧ w c = litSign s) →
      litKind V (c, s) = .star p := fun p s hpc hwp ↦
    litKind_star_of_three_edges_containing hV (E' := E'.image fun f ↦ insert p (f.erase c))
      (fun e he ↦ by
        obtain ⟨f, hf, rfl⟩ := mem_image.mp he; obtain ⟨_, w, hwV, hws, hwc⟩ := hwp f hf
        exact mem_litEdges.mpr ⟨w, mem_litVecs.mpr ⟨hwV, hwc⟩, by
          change (vecSupp w).erase c = _; rw [hws, erase_insert_of_ne hpc]⟩)
      (by rw [card_image_of_injOn]; · exact hE3
          intro f₁ h₁ f₂ h₂ heq; dsimp only at heq
          have h1' := congrArg (fun S ↦ S.erase p) heq
          rw [erase_insert (fun h ↦ (hwp f₁ h₁).1 (erase_subset _ _ h)),
            erase_insert (fun h ↦ (hwp f₂ h₂).1 (erase_subset _ _ h))] at h1'
          rw [← insert_erase (hEc f₁ h₁).2.1, ← insert_erase (hEc f₂ h₂).2.1, h1'])
      (fun _ he ↦ by obtain ⟨_, _, rfl⟩ := mem_image.mp he; simp)
  have hkca := hkc a sc hca.symm fun f hf ↦
    ⟨(hEc f hf).2.2.1, (hwa f hf).choose, (hwa f hf).choose_spec.1, (hwa f hf).choose_spec.2.1,
      ha_all f hf⟩
  have hkcb := hkc b (!sc) hcb.symm fun f hf ↦
    ⟨(hEc f hf).2.2.2.1, (hwb f hf).choose, (hwb f hf).choose_spec.1, (hwb f hf).choose_spec.2.1,
      hb_all f hf⟩
  refine hNoCore {a, b, c} (isThreeCore_iff.mpr
    ⟨by rw [card_insert_of_notMem (by simp [hab, hca.symm]), card_pair hcb.symm], fun x hx ↦ ?_⟩)
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · cases sa
    · exact ⟨c, b, sc, sb, by simp, by simp, hcb, mkTwoCycle hka hkca, hstd.1⟩
    · exact ⟨b, c, sb, sc, by simp, by simp, hcb.symm, hstd.1, mkTwoCycle hka hkca⟩
  · cases sb
    · exact ⟨c, a, !sc, sa, by simp, by simp, hca, mkTwoCycle hkb hkcb, hstd.1.symm⟩
    · exact ⟨a, c, sa, !sc, by simp, by simp, hca.symm, hstd.1.symm, mkTwoCycle hkb hkcb⟩
  · cases sc
    · exact ⟨b, a, !sb, !sa, by simp, by simp, hab.symm, mkTwoCycle hkcb hkb, mkTwoCycle hkca hka⟩
    · exact ⟨a, b, !sa, !sb, by simp, by simp, hab, mkTwoCycle hkca hka, mkTwoCycle hkcb hkb⟩

private structure Y3CycData (V : Finset (Fin n → ℤ)) (a b : Fin n) (sa sb : Bool) where
  xv : (Fin n → ℤ) → Fin n
  uv : (Fin n → ℤ) → Fin n
  sv : (Fin n → ℤ) → Bool
  F : Finset (Finset (Fin n))
  hspec : ∀ v ∈ y3OfCyc V {(a, sa), (b, sb)}, xv v ≠ a ∧ xv v ≠ b ∧ uv v ≠ a ∧ uv v ≠ b ∧
    xv v ≠ uv v ∧ v ∈ litVecs V (xv v, sv v) ∧ litKind V (xv v, sv v) = .triangle {a, b, uv v} ∧
    vecSupp v = {a, b, xv v} ∧
    (∃ wa ∈ litVecs V (xv v, sv v), vecSupp wa = {a, xv v, uv v} ∧ wa a = litSign (!sa)) ∧
    (∃ wb ∈ litVecs V (xv v, sv v), vecSupp wb = {b, xv v, uv v} ∧ wb b = litSign (!sb))
  hx_inj : Set.InjOn xv (y3OfCyc V {(a, sa), (b, sb)} : Set (Fin n → ℤ))
  hF_eq : F = (y3OfCyc V {(a, sa), (b, sb)}).image fun v ↦ ({xv v, uv v} : Finset (Fin n))
  hF_prop : ∀ f ∈ F, f.card = 2 ∧ a ∉ f ∧ b ∉ f ∧ f ∈ litEdges V (a, !sa) ∧
    f ∈ litEdges V (b, !sb) ∧
    (∃ wa ∈ V, vecSupp wa = insert a f ∧ wa a = litSign (!sa)) ∧
    (∃ wb ∈ V, vecSupp wb = insert b f ∧ wb b = litSign (!sb))

private theorem y3OfCyc_case_star (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V)
    {a b c : Fin n} {sa sb : Bool} (hstd : IsStdTwoCycle V (a, sa) (b, sb))
    (D : Y3CycData V a b sa sb) (hY3 : (y3OfCyc V {(a, sa), (b, sb)}).card = 3)
    (hF2 : D.F.card = 2) (hc : ∀ f ∈ D.F, c ∈ f) :
    ∃ l₁ l₂ : Lit n, l₁ ≠ l₂ ∧ l₁ ∈ triPart V 1 ∧ l₂ ∈ triPart V 1 ∧
      (litVecs V l₁).card ≤ 3 ∧ (litVecs V l₂).card ≤ 3 ∧
      (∃ v₁ ∈ y3OfLit V l₁, v₁ ∈ y3OfCyc V {(a, sa), (b, sb)}) ∧
      (∃ v₂ ∈ y3OfLit V l₂, v₂ ∈ y3OfCyc V {(a, sa), (b, sb)}) ∧
      (((a, !sa) ∈ starLits V \ (stdTwoCycleLits V ∪ twinTwoCycleLits V) ∧
        (b, !sb) ∈ starLits V \ (stdTwoCycleLits V ∪ twinTwoCycleLits V)) ∨
        4 ≤ (triLits V).card) := by
  classical
  set Y := y3OfCyc V {(a, sa), (b, sb)}; have hab := hstd.1.fst_ne
  obtain ⟨f₁, f₂, hf12, hFeq⟩ := card_eq_two.mp hF2
  have hf1 : f₁ ∈ D.F := hFeq ▸ by simp
  have hf2 : f₂ ∈ D.F := hFeq ▸ by simp
  obtain ⟨y₁, hy1e⟩ := card_eq_one.mp (by rw [card_erase_of_mem (hc f₁ hf1), (D.hF_prop f₁ hf1).1])
  obtain ⟨hy1c, hy1f⟩ := mem_erase.mp (hy1e ▸ mem_singleton_self y₁)
  obtain ⟨y₂, hy2e⟩ := card_eq_one.mp (by rw [card_erase_of_mem (hc f₂ hf2), (D.hF_prop f₂ hf2).1])
  obtain ⟨hy2c, hy2f⟩ := mem_erase.mp (hy2e ▸ mem_singleton_self y₂)
  have hf1_eq : f₁ = {c, y₁} :=
    finset_pair_of_subset (D.hF_prop f₁ hf1).1 hy1c.symm (hc f₁ hf1) hy1f
  have hf2_eq : f₂ = {c, y₂} :=
    finset_pair_of_subset (D.hF_prop f₂ hf2).1 hy2c.symm (hc f₂ hf2) hy2f
  have hy12 : y₁ ≠ y₂ := fun h ↦ hf12 (hf1_eq.trans (h ▸ hf2_eq).symm)
  have hUeq : D.F.biUnion id = {c, y₁, y₂} := by
    rw [hFeq, biUnion_insert, singleton_biUnion, id_eq, id_eq, hf1_eq, hf2_eq]; ext z; simp
  have hXeq : Y.image D.xv = {c, y₁, y₂} := eq_of_subset_of_card_le
    (fun x hx ↦ hUeq ▸ by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨{D.xv v, D.uv v}, D.hF_eq ▸ mem_image_of_mem _ hv, by simp⟩)
    (by rw [card_image_of_injOn D.hx_inj, hY3,
        card_insert_of_notMem (by simp [hy1c.symm, hy2c.symm]), card_pair hy12])
  obtain ⟨vc, hvc, hxvc⟩ := mem_image.mp (hXeq.symm ▸ by simp : c ∈ Y.image D.xv)
  obtain ⟨v₁, hv₁, hxv1⟩ := mem_image.mp (hXeq.symm ▸ by simp : y₁ ∈ Y.image D.xv)
  obtain ⟨v₂, hv₂, hxv2⟩ := mem_image.mp (hXeq.symm ▸ by simp : y₂ ∈ Y.image D.xv)
  have hsc := D.hspec vc hvc; have hs1 := D.hspec v₁ hv₁; have hs2 := D.hspec v₂ hv₂
  have hmemF : ∀ {v}, v ∈ Y → ({D.xv v, D.uv v} : Finset (Fin n)) = {c, y₁} ∨
      ({D.xv v, D.uv v} : Finset (Fin n)) = {c, y₂} := fun {v} hv ↦ by
    have hm : ({D.xv v, D.uv v} : Finset (Fin n)) ∈ ({f₁, f₂} : Finset (Finset (Fin n))) :=
      hFeq ▸ D.hF_eq ▸ mem_image_of_mem _ hv
    simpa [hf1_eq, hf2_eq] using hm
  have hu1 : D.uv v₁ = c := by
    have hcin : c ∈ ({y₁, D.uv v₁} : Finset (Fin n)) := by
      rcases hmemF hv₁ with h | h <;> rw [← hxv1, h] <;> simp
    simp only [mem_insert, mem_singleton] at hcin; exact (hcin.resolve_left hy1c.symm).symm
  have hu2 : D.uv v₂ = c := by
    have hcin : c ∈ ({y₂, D.uv v₂} : Finset (Fin n)) := by
      rcases hmemF hv₂ with h | h <;> rw [← hxv2, h] <;> simp
    simp only [mem_insert, mem_singleton] at hcin; exact (hcin.resolve_left hy2c.symm).symm
  have huc : D.uv vc = y₁ ∨ D.uv vc = y₂ := by
    have hne := hxvc ▸ hsc.2.2.2.2.1.symm
    rcases hmemF hvc with h | h
    · left; have : D.uv vc ∈ ({c, y₁} : Finset (Fin n)) := h ▸ by simp
      simpa [hne] using this
    · right; have : D.uv vc ∈ ({c, y₂} : Finset (Fin n)) := h ▸ by simp
      simpa [hne] using this
  obtain ⟨wac, hwac, hwacs, _⟩ := hsc.2.2.2.2.2.2.2.2.1
  obtain ⟨wbc, hwbc, hwbcs, _⟩ := hsc.2.2.2.2.2.2.2.2.2
  obtain ⟨wa1, hwa1, hwa1s, hwa1a⟩ := hs1.2.2.2.2.2.2.2.2.1
  obtain ⟨wb1, hwb1, hwb1s, _⟩ := hs1.2.2.2.2.2.2.2.2.2
  obtain ⟨wa2, hwa2, hwa2s, hwa2a⟩ := hs2.2.2.2.2.2.2.2.2.1
  obtain ⟨wb2, hwb2, hwb2s, _⟩ := hs2.2.2.2.2.2.2.2.2.2
  have hca' : c ≠ a := hxvc ▸ hsc.1; have hcb' : c ≠ b := hxvc ▸ hsc.2.1
  have hnot_c_star : litKind V (c, !D.sv vc) ≠ .star a ∧ litKind V (c, !D.sv vc) ≠ .star b := by
    have hne_c : ∀ (y' p q : Fin n) (wp wq : Fin n → ℤ),
        y' ≠ D.uv vc → y' ≠ c → p ≠ q → p ≠ D.uv vc → q ≠ y' → c ≠ p → c ≠ q →
        wp ∈ V → vecSupp wp = {p, y', c} → wq ∈ litVecs V (c, D.sv vc) →
        vecSupp wq = {q, c, D.uv vc} → litKind V (c, !D.sv vc) ≠ .star q := by
      intro y' p q wp wq hyu hyc hpq hpu hqy hcp hcq hwpV hwps hwq hwqs hkq
      have hcuv : c ≠ D.uv vc := hxvc ▸ hsc.2.2.2.2.1
      have hint : vecSupp wp ∩ vecSupp wq = {c} := by
        rw [hwps, hwqs]; refine inter_eq_sing ⟨by simp, by simp⟩ fun z h1 h2 ↦ ?_; grind
      have hn := sign_neg_of_inter_vecSupp_eq_singleton hV hwpV (mem_litVecs.mp hwq).1 hint
      rw [(mem_litVecs.mp hwq).2] at hn
      have hqm := (litKind_star_mem_vecSupp hkq).2 wp
        (mem_litVecs.mpr ⟨hwpV, by simpa [litSign_not] using hn⟩)
      rw [hwps] at hqm; grind
    rcases huc with h | h
    · exact ⟨hne_c y₂ b a wb2 wac (h ▸ hy12.symm) hy2c hab.symm hsc.2.2.2.1.symm (hxv2 ▸ hs2.1).symm
          hcb' hca' (mem_litVecs.mp hwb2).1 (by rw [hwb2s, hxv2, hu2]) (hxvc ▸ hwac) (hxvc ▸ hwacs),
        hne_c y₂ a b wa2 wbc (h ▸ hy12.symm) hy2c hab hsc.2.2.1.symm (hxv2 ▸ hs2.2.1).symm hca' hcb'
          (mem_litVecs.mp hwa2).1 (by rw [hwa2s, hxv2, hu2]) (hxvc ▸ hwbc) (hxvc ▸ hwbcs)⟩
    · exact ⟨hne_c y₁ b a wb1 wac (h ▸ hy12) hy1c hab.symm hsc.2.2.2.1.symm (hxv1 ▸ hs1.1).symm hcb'
          hca' (mem_litVecs.mp hwb1).1 (by rw [hwb1s, hxv1, hu1]) (hxvc ▸ hwac) (hxvc ▸ hwacs),
        hne_c y₁ a b wa1 wbc (h ▸ hy12) hy1c hab hsc.2.2.1.symm (hxv1 ▸ hs1.2.1).symm hca' hcb'
          (mem_litVecs.mp hwa1).1 (by rw [hwa1s, hxv1, hu1]) (hxvc ▸ hwbc) (hxvc ▸ hwbcs)⟩
  have hy_prop : ∀ (y y' : Fin n) (vy way' : Fin n → ℤ),
      vy ∈ Y → D.xv vy = y → D.uv vy = c → y ≠ y' → y' ≠ a → y' ≠ b → y' ≠ c →
      way' ∈ V → vecSupp way' = {a, y', c} → way' a = litSign (!sa) →
      (y, D.sv vy) ∈ triPart V 1 ∧ (litVecs V (y, D.sv vy)).card ≤ 3 := by
    intro y y' vy way' hvy hxvy huvy hyy' hy'a hy'b hy'c hway'V hway's hway'a
    have hsy := D.hspec vy hvy; have hya : y ≠ a := hxvy ▸ hsy.1; have hyb : y ≠ b := hxvy ▸ hsy.2.1
    have hyc : y ≠ c := hxvy ▸ huvy ▸ hsy.2.2.2.2.1
    have hTy : litKind V (y, D.sv vy) = .triangle {a, b, c} := by
      rw [← hxvy, ← huvy]; exact hsy.2.2.2.2.2.2.1
    have hvy_lit : vy ∈ y3OfLit V (y, D.sv vy) :=
      mem_y3OfLit.mpr ⟨(mem_y3OfCyc.mp hvy).1, hxvy ▸ hsy.2.2.2.2.2.1⟩
    have h1 : y3OfLit V (y, D.sv vy) = {vy} := by
      ext w; simp only [mem_singleton]; refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ hvy_lit⟩
      have hwe := (litKind_triangle_spec hV hTy).2.2.1 ▸
        mem_litEdges.mpr ⟨w, (mem_y3OfLit.mp hw).2, rfl⟩
      have hno_c : ∀ p : Fin n, litKind V (c, !D.sv vc) ≠ .star p →
          (vecSupp w).erase y = {p, c} → False := fun p hnc hew ↦ by
        obtain ⟨_, sc', _, _, hst'⟩ := y3OfLit_edge_std hV hNoPair hTy hw hew
        have hkc := twoCycle_r hst'.1
        rcases Bool.eq_or_eq_not sc' (D.sv vc) with rfl | rfl
        · rw [← hxvc, hsc.2.2.2.2.2.2.1] at hkc; cases hkc
        · exact hnc hkc
      rcases finset_pair_of_sub_triple (mem_powersetCard.mp hwe).1 (mem_powersetCard.mp hwe).2
          hab hca'.symm hcb'.symm with hew | hew | hew
      · have hevy : (vecSupp vy).erase y = {a, b} := by
          rw [hsy.2.2.2.2.2.2.2.1, hxvy]; ext z; simp only [mem_erase, mem_insert, mem_singleton]
          grind
        exact y3OfLit_edge_inj hV hNoPair hTy hw hvy_lit (hew.trans hevy.symm)
      · exact (hno_c a hnot_c_star.1 hew).elim
      · exact (hno_c b hnot_c_star.2 hew).elim
    refine ⟨mem_triPart.mpr ⟨mem_triLits.mpr ⟨{a, b, c}, hTy⟩, by rw [h1, card_singleton]⟩,
      card_tri_le_three_of_forced hV hTy fun e he ↦ ?_⟩
    obtain ⟨heT, he2⟩ := mem_powersetCard.mp he
    rcases finset_pair_of_sub_triple heT he2 hab hca'.symm hcb'.symm with rfl | rfl | rfl
    · refine ⟨a, by simp, litSign sa, fun w hwl hwe ↦ ?_⟩
      have hws : vecSupp w = {y, a, b} := by rw [← insert_erase (mem_vecSupp_of_lit hwl), hwe]
      have hint : vecSupp w ∩ vecSupp way' = {a} := by
        rw [hws, hway's]; refine inter_eq_sing ⟨by simp, by simp⟩ fun z h1 h2 ↦ ?_; grind
      have hn := sign_neg_of_inter_vecSupp_eq_singleton hV (mem_litVecs.mp hwl).1 hway'V hint
      rw [hway'a, litSign_not] at hn; omega
    · refine ⟨a, by simp, litSign (!sa), fun w hwl hwe ↦ ?_⟩
      have hws : vecSupp w = {y, a, c} := by rw [← insert_erase (mem_vecSupp_of_lit hwl), hwe]
      exact coord_eq_neg_of_star_not_mem hV (mem_litVecs.mp hwl).1 (hws.symm ▸ by simp)
        (twoCycle_l hstd.1) (by rw [hws]; simp [hyb.symm, hab.symm, hcb'.symm])
    · refine ⟨b, by simp, litSign (!sb), fun w hwl hwe ↦ ?_⟩
      have hws : vecSupp w = {y, b, c} := by rw [← insert_erase (mem_vecSupp_of_lit hwl), hwe]
      exact coord_eq_neg_of_star_not_mem hV (mem_litVecs.mp hwl).1 (hws.symm ▸ by simp)
        (twoCycle_r hstd.1) (by rw [hws]; simp [hya.symm, hab, hca'.symm])
  have h1p := hy_prop y₁ y₂ v₁ wa2 hv₁ hxv1 hu1 hy12 (hxv2 ▸ hs2.1) (hxv2 ▸ hs2.2.1) hy2c
    (mem_litVecs.mp hwa2).1 (by rw [hwa2s, hxv2, hu2]) hwa2a
  have h2p := hy_prop y₂ y₁ v₂ wa1 hv₂ hxv2 hu2 hy12.symm (hxv1 ▸ hs1.1) (hxv1 ▸ hs1.2.1) hy1c
    (mem_litVecs.mp hwa1).1 (by rw [hwa1s, hxv1, hu1]) hwa1a
  refine ⟨(y₁, D.sv v₁), (y₂, D.sv v₂), fun h ↦ hy12 (congrArg Prod.fst h), h1p.1, h2p.1, h1p.2,
    h2p.2, ⟨v₁, mem_y3OfLit.mpr ⟨(mem_y3OfCyc.mp hv₁).1, hxv1 ▸ hs1.2.2.2.2.2.1⟩, hv₁⟩,
    ⟨v₂, mem_y3OfLit.mpr ⟨(mem_y3OfCyc.mp hv₂).1, hxv2 ▸ hs2.2.2.2.2.2.1⟩, hv₂⟩, ?_⟩
  have hnot2 : ∀ (p : Fin n) (sp : Bool), (p = a ∧ sp = sa ∨ p = b ∧ sp = sb) →
      (p, !sp) ∈ starLits V → (p, !sp) ∉ stdTwoCycleLits V ∪ twinTwoCycleLits V := by
    intro p sp hcase hps hm; obtain ⟨z, hz⟩ := mem_starLits.mp hps
    have hzc : z = c := by
      have h1z := (litKind_star_spec hz).2.2.1 f₁ (by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (D.hF_prop f₁ hf1).2.2.2.1
        · exact (D.hF_prop f₁ hf1).2.2.2.2.1)
      have h2z := (litKind_star_spec hz).2.2.1 f₂ (by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (D.hF_prop f₂ hf2).2.2.2.1
        · exact (D.hF_prop f₂ hf2).2.2.2.2.1)
      rw [hf1_eq] at h1z; rw [hf2_eq] at h2z; grind
    subst z
    have ⟨sc', hsc'⟩ : ∃ sc', litKind V (c, sc') = .star p := by
      simp only [mem_union, mem_stdTwoCycleLits, mem_twinTwoCycleLits] at hm
      rcases hm with ⟨l', hst'⟩ | ⟨a', b', sb', htw, h | h | h⟩
      · exact ⟨l'.2, (LitKind.star.inj ((twoCycle_l hst'.1).symm.trans hz)) ▸ twoCycle_r hst'.1⟩
      · have h1 : p = a' := congrArg Prod.fst h
        have h2 : c = b' :=
          LitKind.star.inj (hz.symm.trans (h1 ▸ star_at_bool_eq (!sp) htw.2.1 htw.2.2.1))
        exact ⟨sb', h1 ▸ h2 ▸ htw.2.2.2.1⟩
      · have h1 : p = a' := congrArg Prod.fst h
        have h2 : c = b' :=
          LitKind.star.inj (hz.symm.trans (h1 ▸ star_at_bool_eq (!sp) htw.2.1 htw.2.2.1))
        exact ⟨sb', h1 ▸ h2 ▸ htw.2.2.2.1⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨true, (LitKind.star.inj (hz.symm.trans htw.2.2.2.1)) ▸ htw.2.1⟩
    rcases Bool.eq_or_eq_not sc' (D.sv vc) with rfl | rfl
    · rw [← hxvc, hsc.2.2.2.2.2.2.1] at hsc'; cases hsc'
    · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl,
      rfl⟩ <;> [exact hnot_c_star.1 hsc'; exact hnot_c_star.2 hsc']
  by_cases hst_ab : (a, !sa) ∈ starLits V ∧ (b, !sb) ∈ starLits V
  · exact Or.inl ⟨mem_sdiff.mpr ⟨hst_ab.1, hnot2 a sa (Or.inl ⟨rfl, rfl⟩) hst_ab.1⟩,
      mem_sdiff.mpr ⟨hst_ab.2, hnot2 b sb (Or.inr ⟨rfl, rfl⟩) hst_ab.2⟩⟩
  · right
    have htri_of : ∀ (p : Fin n) (sp : Bool), (litVecs V (p, !sp)).Nonempty →
        (p, !sp) ∉ starLits V → (p, !sp) ∈ triLits V := fun p sp hne hns ↦ by
      cases hk : litKind V (p, !sp) with
      | empty => exact absurd ((litKind_empty_iff hV).mp hk) (ne_empty_iff_nonempty.mpr hne)
      | star z => exact absurd (mem_starLits.mpr ⟨z, hk⟩) hns
      | triangle T => exact mem_triLits.mpr ⟨T, hk⟩
    have htri_one : ∃ l : Lit n, (l = (a, !sa) ∨ l = (b, !sb)) ∧ l ∈ triLits V := by
      by_cases ha_s : (a, !sa) ∈ starLits V
      · obtain ⟨w, hw, _, hwb⟩ := (D.hF_prop f₁ hf1).2.2.2.2.2.2
        exact ⟨(b, !sb), Or.inr rfl,
          htri_of b sb ⟨w, mem_litVecs.mpr ⟨hw, hwb⟩⟩ fun hb_s ↦ hst_ab ⟨ha_s, hb_s⟩⟩
      · obtain ⟨w, hw, _, hwa⟩ := (D.hF_prop f₁ hf1).2.2.2.2.2.1
        exact ⟨(a, !sa), Or.inl rfl, htri_of a sa ⟨w, mem_litVecs.mpr ⟨hw, hwa⟩⟩ ha_s⟩
    obtain ⟨l0, hl0ab, hl0T⟩ := htri_one
    have h4sub : ({l0, (c, D.sv vc), (y₁, D.sv v₁), (y₂,
      D.sv v₂)} : Finset (Lit n)) ⊆ triLits V := by
      intro l hl; simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact hl0T
      · exact mem_triLits.mpr ⟨{a, b, D.uv vc}, hxvc ▸ hsc.2.2.2.2.2.2.1⟩
      · exact (mem_triPart.mp h1p.1).1
      · exact (mem_triPart.mp h2p.1).1
    have hne_l0 : ∀ z ∈ ({c, y₁, y₂} : Finset (Fin n)), l0.1 ≠ z := fun z hz ↦ by
      have ha1 := hxv1 ▸ hs1.1; have ha2 := hxv2 ▸ hs2.1
      have hb1 := hxv1 ▸ hs1.2.1; have hb2 := hxv2 ▸ hs2.2.1
      rcases hl0ab with rfl | rfl <;> grind
    have hc4 : ({l0, (c, D.sv vc), (y₁, D.sv v₁), (y₂, D.sv v₂)} : Finset (Lit n)).card = 4 := by
      rw [card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton]; rintro (h | h | h)
            · exact hne_l0 c (by simp) (congrArg Prod.fst h)
            · exact hne_l0 y₁ (by simp) (congrArg Prod.fst h)
            · exact hne_l0 y₂ (by simp) (congrArg Prod.fst h)),
        card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton]; rintro (h | h)
            · exact hy1c.symm (congrArg Prod.fst h)
            · exact hy2c.symm (congrArg Prod.fst h)),
        card_pair (fun h ↦ hy12 (congrArg Prod.fst h))]
    exact hc4 ▸ card_le_card h4sub

private theorem y3OfCyc_case_tri (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V)
    {a b : Fin n} {sa sb : Bool} (hstd : IsStdTwoCycle V (a, sa) (b, sb))
    (D : Y3CycData V a b sa sb) {K : Finset (Fin n)} (hK3 : K.card = 3)
    (hKeq : D.F = K.powersetCard 2) :
    (a, !sa) ∈ triPart V 0 ∧ (b, !sb) ∈ triPart V 0 ∧
      (litVecs V (a, !sa)).card ≤ 3 ∧ (litVecs V (b, !sb)).card ≤ 3 := by
  classical
  have hab := hstd.1.fst_ne
  have hSide : ∀ (p q : Fin n) (sp sq : Bool), (p = a ∧ q = b ∧ sp = sa ∧ sq = sb ∨
      p = b ∧ q = a ∧ sp = sb ∧ sq = sa) →
      (p, !sp) ∈ triPart V 0 ∧ (litVecs V (p, !sp)).card ≤ 3 := by
    intro p q sp sq hcase
    have hFsub : K.powersetCard 2 ⊆ litEdges V (p, !sp) := fun f hf ↦ by
      rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact (D.hF_prop f (hKeq ▸ hf)).2.2.2.1
      · exact (D.hF_prop f (hKeq ▸ hf)).2.2.2.2.1
    have hTp : litKind V (p, !sp) = .triangle K := by
      cases hk : litKind V (p, !sp) with
      | empty =>
        obtain ⟨f, hf⟩ :=
          card_pos.mp (by rw [card_powersetCard, hK3]; decide : 0 < (K.powersetCard 2).card)
        obtain ⟨w, hw, _⟩ := mem_litEdges.mp (hFsub hf)
        rw [(litKind_empty_iff hV).mp hk] at hw; exact absurd hw (notMem_empty _)
      | star c =>
        have hc2 : 2 ≤ (K.erase c).card := by
          by_cases hcK : c ∈ K
          · rw [card_erase_of_mem hcK, hK3]
          · rw [erase_eq_of_notMem hcK, hK3]; omega
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (K.erase c).card)
        obtain ⟨y, hy⟩ :=
          card_pos.mp (by rw [card_erase_of_mem hx]; omega : 0 < ((K.erase c).erase x).card)
        obtain ⟨hyx, hy'⟩ := mem_erase.mp hy; obtain ⟨hyc, hyK⟩ := mem_erase.mp hy'
        obtain ⟨hxc, hxK⟩ := mem_erase.mp hx
        have hc_in := (litKind_star_spec hk).2.2.1 {x,
          y} (hFsub (mem_powersetCard.mpr ⟨fun z hz ↦ by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
          card_pair hyx.symm⟩))
        grind
      | triangle K' =>
        obtain ⟨hK'3, _, hK'eq, _, _⟩ := litKind_triangle_spec hV hk
        have hpeq : K.powersetCard 2 = K'.powersetCard 2 :=
          eq_of_subset_of_card_le (hK'eq ▸ hFsub) (by simp [card_powersetCard, hK3, hK'3])
        have hsub : ∀ {A B : Finset (Fin n)}, A.card = 3 → A.powersetCard 2 = B.powersetCard 2 →
            A ⊆ B := fun {A B} hA3 hAB z hz ↦ by
          obtain ⟨w, hw⟩ :=
            card_pos.mp (by rw [card_erase_of_mem hz, hA3]; decide : 0 < (A.erase z).card)
          obtain ⟨hwz, hwA⟩ := mem_erase.mp hw
          exact (mem_powersetCard.mp (hAB ▸ mem_powersetCard.mpr ⟨fun t ht ↦ by
            simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption,
            card_pair hwz.symm⟩)).1 (by simp)
        rw [Subset.antisymm (hsub hK3 hpeq) (hsub hK'3 hpeq.symm)]
    have huniq_e : ∀ e ∈ K.powersetCard 2, ∃ z ∈ e, ∃ sz : ℤ,
        ∀ w ∈ litVecs V (p, !sp), (vecSupp w).erase p = e → w z = sz := fun e he ↦ by
      obtain ⟨heK, he2⟩ := mem_powersetCard.mp he; obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
      obtain ⟨z, hzx, hzy, hzK, _⟩ := exists_third_aux hK3 hxy (heK (by simp)) (heK (by simp))
      have hf_xz : ({x, z} : Finset (Fin n)) ∈ D.F := hKeq.symm ▸ mem_powersetCard.mpr
        ⟨fun t ht ↦ by
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact heK (by simp)
          · exact hzK, card_pair hzx.symm⟩
      have ⟨wq, hwqV, hwqs, _⟩ : ∃ wq ∈ V, vecSupp wq = insert q {x, z} ∧ wq q = litSign (!sq) := by
        rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact (D.hF_prop {x, z} hf_xz).2.2.2.2.2.2
        · exact (D.hF_prop {x, z} hf_xz).2.2.2.2.2.1
      have hpq : p ≠ q := by
        rcases hcase with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> [exact hab; exact hab.symm]
      have hp_not : p ∉ ({x, z} : Finset (Fin n)) := by
        rcases hcase with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;>
          [exact (D.hF_prop _ hf_xz).2.1; exact (D.hF_prop _ hf_xz).2.2.1]
      have hq_not : q ∉ ({x, y} : Finset (Fin n)) := by
        rcases hcase with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;>
          [exact (D.hF_prop _ (hKeq ▸ he)).2.2.1; exact (D.hF_prop _ (hKeq ▸ he)).2.1]
      refine ⟨x, by simp, -wq x, fun w hwl hwe ↦ ?_⟩
      refine sign_neg_of_inter_vecSupp_eq_singleton hV (mem_litVecs.mp hwl).1 hwqV ?_
      rw [← insert_erase (mem_vecSupp_of_lit hwl), hwe, hwqs]
      refine inter_eq_sing ⟨by simp, by simp⟩ fun t h1 h2 ↦ ?_; grind
    have hy0 : y3OfLit V (p, !sp) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro w hw; have hwl := (mem_y3OfLit.mp hw).2
      have hwe : (vecSupp w).erase p ∈ K.powersetCard 2 :=
        (litKind_triangle_spec hV hTp).2.2.1 ▸ mem_litEdges.mpr ⟨w, hwl, rfl⟩
      obtain ⟨v, hv, hfv⟩ := mem_image.mp (D.hF_eq ▸ hKeq.symm ▸ hwe); have hsv := D.hspec v hv
      obtain ⟨wp, hwp, hwps, hwpp⟩ : ∃ wp ∈ litVecs V (D.xv v, D.sv v),
          vecSupp wp = insert p {D.xv v, D.uv v} ∧ wp p = litSign (!sp) := by
        rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact hsv.2.2.2.2.2.2.2.2.1
        · exact hsv.2.2.2.2.2.2.2.2.2
      have hwp_p : wp ∈ litVecs V (p, !sp) := mem_litVecs.mpr ⟨(mem_litVecs.mp hwp).1, hwpp⟩
      have hpnot : p ∉ ({D.xv v, D.uv v} : Finset (Fin n)) := by
        rcases hcase with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;>
          simp [hsv.1.symm, hsv.2.1.symm, hsv.2.2.1.symm, hsv.2.2.2.1.symm]
      have hwe_wp : (vecSupp wp).erase p = (vecSupp w).erase p := by
        rw [hwps, erase_insert hpnot, hfv]
      obtain ⟨z, hze, sz, hfz⟩ := huniq_e ((vecSupp w).erase p) hwe
      have hlp : p ≠ z := fun h ↦
        (litKind_triangle_spec hV hTp).2.1 (h ▸ (mem_powersetCard.mp hwe).1 hze)
      have hweq : w = wp := eq_of_vecSupp_eq_of_eq_on_two hV (mem_litVecs.mp hwl).1
        (mem_litVecs.mp hwp).1 (by rw [← insert_erase (mem_vecSupp_of_lit hwl),
          ← insert_erase (mem_vecSupp_of_lit hwp_p), hwe_wp]) hlp
        (mem_vecSupp_of_lit hwl) (erase_subset _ _ hze)
        ((mem_litVecs.mp hwl).2.trans hwpp.symm) ((hfz w hwl rfl).trans (hfz wp hwp_p hwe_wp).symm)
      obtain ⟨sx1, _, hx1, _, hstd'⟩ := y3OfLit_edge_std hV hNoPair hTp hw hfv.symm
      have heq_l := lit_eq_of_mem_litVecs_fst_eq
        (hweq ▸ hx1 : wp ∈ litVecs V (D.xv v, sx1)) hwp rfl
      have hst_l := twoCycle_l hstd'.1; rw [heq_l, hsv.2.2.2.2.2.2.1] at hst_l; cases hst_l
    exact ⟨mem_triPart.mpr ⟨mem_triLits.mpr ⟨K, hTp⟩, by rw [hy0, card_empty]⟩,
      card_tri_le_three_of_forced hV hTp huniq_e⟩
  have hA := hSide a b sa sb (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  have hB := hSide b a sb sa (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  exact ⟨hA.1, hB.1, hA.2, hB.2⟩

/-- Every standard `2`-cycle carries at most `3` vectors of `tcPart V 2`, and whenever equality
`|y3OfCyc V {(a, sa), (b, sb)}| = 3` holds, either both opposite literals belong to `triPart V 0`
with size at most `3`, or two distinct `triPart V 1` literals of size at most `3` witness the
excess alongside either two free star literals or at least `4` triangle literals. -/
theorem y3OfCyc_analysis (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    (hNoPair : ¬ HasPairedCoord V) {a b : Fin n} {sa sb : Bool}
    (hstd : IsStdTwoCycle V (a, sa) (b, sb)) :
    (y3OfCyc V {(a, sa), (b, sb)}).card ≤ 3 ∧ ((y3OfCyc V {(a, sa), (b, sb)}).card = 3 →
      ((a, !sa) ∈ triPart V 0 ∧ (b, !sb) ∈ triPart V 0 ∧
        (litVecs V (a, !sa)).card ≤ 3 ∧ (litVecs V (b, !sb)).card ≤ 3) ∨
      (∃ l₁ l₂ : Lit n, l₁ ≠ l₂ ∧ l₁ ∈ triPart V 1 ∧ l₂ ∈ triPart V 1 ∧
        (litVecs V l₁).card ≤ 3 ∧ (litVecs V l₂).card ≤ 3 ∧
        (∃ v₁ ∈ y3OfLit V l₁, v₁ ∈ y3OfCyc V {(a, sa), (b, sb)}) ∧
        (∃ v₂ ∈ y3OfLit V l₂, v₂ ∈ y3OfCyc V {(a, sa), (b, sb)}) ∧
        (((a, !sa) ∈ starLits V \ (stdTwoCycleLits V ∪ twinTwoCycleLits V) ∧
          (b, !sb) ∈ starLits V \ (stdTwoCycleLits V ∪ twinTwoCycleLits V)) ∨
          4 ≤ (triLits V).card))) := by
  classical
  set Y := y3OfCyc V {(a, sa), (b, sb)}; have hab := hstd.1.fst_ne
  let xv : (Fin n → ℤ) → Fin n := fun v ↦
    if h : v ∈ Y then (y3OfCyc_elem_spec hV hstd h).choose else a
  let uv : (Fin n → ℤ) → Fin n := fun v ↦
    if h : v ∈ Y then (y3OfCyc_elem_spec hV hstd h).choose_spec.choose else b
  let sv : (Fin n → ℤ) → Bool := fun v ↦
    if h : v ∈ Y then (y3OfCyc_elem_spec hV hstd h).choose_spec.choose_spec.choose else true
  have hspec : ∀ v ∈ Y, xv v ≠ a ∧ xv v ≠ b ∧ uv v ≠ a ∧ uv v ≠ b ∧ xv v ≠ uv v ∧
      v ∈ litVecs V (xv v, sv v) ∧ litKind V (xv v, sv v) = .triangle {a, b, uv v} ∧
      vecSupp v = {a, b, xv v} ∧
      (∃ wa ∈ litVecs V (xv v, sv v), vecSupp wa = {a, xv v, uv v} ∧ wa a = litSign (!sa)) ∧
      (∃ wb ∈ litVecs V (xv v, sv v), vecSupp wb = {b, xv v, uv v} ∧ wb b = litSign (!sb)) :=
    fun v hv ↦ by
      simp only [xv, uv, sv, hv, ↓reduceDIte]
      exact (y3OfCyc_elem_spec hV hstd hv).choose_spec.choose_spec.choose_spec
  have hx_inj : Set.InjOn xv (Y : Set (Fin n → ℤ)) := fun v₁ h1 v₂ h2 heq ↦ by
    have s1 := hspec v₁ h1; have s2 := hspec v₂ h2
    have ha1 : v₁ ∈ litVecs V (a, sa) := (mem_y3OfCyc.mp h1).2 _ (by simp)
    have hb1 : v₁ ∈ litVecs V (b, sb) := (mem_y3OfCyc.mp h1).2 _ (by simp)
    have ha2 : v₂ ∈ litVecs V (a, sa) := (mem_y3OfCyc.mp h2).2 _ (by simp)
    have hb2 : v₂ ∈ litVecs V (b, sb) := (mem_y3OfCyc.mp h2).2 _ (by simp)
    exact eq_of_vecSupp_eq_of_eq_on_two hV (mem_litVecs.mp ha1).1 (mem_litVecs.mp ha2).1
      (s1.2.2.2.2.2.2.2.1.trans (heq ▸ s2.2.2.2.2.2.2.2.1.symm)) hab
      (mem_vecSupp_of_lit ha1) (mem_vecSupp_of_lit hb1)
      ((mem_litVecs.mp ha1).2.trans (mem_litVecs.mp ha2).2.symm)
      ((mem_litVecs.mp hb1).2.trans (mem_litVecs.mp hb2).2.symm)
  set F : Finset (Finset (Fin n)) := Y.image fun v ↦ ({xv v, uv v} : Finset (Fin n))
  have hF_prop : ∀ f ∈ F, f.card = 2 ∧ a ∉ f ∧ b ∉ f ∧ f ∈ litEdges V (a, !sa) ∧
      f ∈ litEdges V (b, !sb) ∧
      (∃ wa ∈ V, vecSupp wa = insert a f ∧ wa a = litSign (!sa)) ∧
      (∃ wb ∈ V, vecSupp wb = insert b f ∧ wb b = litSign (!sb)) := fun f hf ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hf; have s := hspec v hv
    obtain ⟨wa, hwa, hwas, hwaa⟩ := s.2.2.2.2.2.2.2.2.1
    obtain ⟨wb, hwb, hwbs, hwbb⟩ := s.2.2.2.2.2.2.2.2.2
    have haf : a ∉ ({xv v, uv v} : Finset (Fin n)) := by simp [s.1.symm, s.2.2.1.symm]
    have hbf : b ∉ ({xv v, uv v} : Finset (Fin n)) := by simp [s.2.1.symm, s.2.2.2.1.symm]
    exact ⟨card_pair s.2.2.2.2.1, haf, hbf,
      mem_litEdges.mpr ⟨wa, mem_litVecs.mpr ⟨(mem_litVecs.mp hwa).1, hwaa⟩,
        by rw [hwas, erase_insert haf]⟩,
      mem_litEdges.mpr ⟨wb, mem_litVecs.mpr ⟨(mem_litVecs.mp hwb).1, hwbb⟩,
        by rw [hwbs, erase_insert hbf]⟩,
      ⟨wa, (mem_litVecs.mp hwa).1, hwas, hwaa⟩, ⟨wb, (mem_litVecs.mp hwb).1, hwbs, hwbb⟩⟩
  let D : Y3CycData V a b sa sb := ⟨xv, uv, sv, F, hspec, hx_inj, rfl, hF_prop⟩
  have hno_star3 : ∀ c, (∀ f ∈ F, c ∈ f) → F.card ≤ 2 := fun c hc ↦ by
    by_contra hgt
    exact y3OfCyc_no_star_three hV hNoCore hstd (by omega : 3 ≤ F.card) fun f hf ↦
      ⟨(hF_prop f hf).1, hc f hf, (hF_prop f hf).2.1, (hF_prop f hf).2.2.1,
        (hF_prop f hf).2.2.2.2.2.1, (hF_prop f hf).2.2.2.2.2.2⟩
  have htrich := intersecting_two_sets_trichotomy F (fun f hf ↦ (hF_prop f hf).1)
    (fun f₁ h₁ f₂ h₂ ↦ litEdges_intersecting hV (hF_prop f₁ h₁).2.2.2.1 (hF_prop f₂ h₂).2.2.2.1)
  have hY_le_U : Y.card ≤ (F.biUnion id).card := by
    rw [← card_image_of_injOn hx_inj]
    exact card_le_card fun x hx ↦ by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨{xv v, uv v}, mem_image_of_mem _ hv, by simp⟩
  have hU_le : (F.biUnion id).card ≤ 3 := by
    rcases htrich with hF0 | ⟨c, hc⟩ | ⟨K, hK3, hKeq, _⟩
    · simp [hF0]
    · have hF2 := hno_star3 c hc
      have hsub : F.biUnion id ⊆ insert c (F.biUnion fun f ↦ f.erase c) := fun z hz ↦ by
        obtain ⟨f, hf, hzf⟩ := mem_biUnion.mp hz; simp only [id_eq] at hzf
        exact if hzc : z = c then hzc ▸ mem_insert_self _ _
          else mem_insert_of_mem (mem_biUnion.mpr ⟨f, hf, mem_erase.mpr ⟨hzc, hzf⟩⟩)
      have h1 : (F.biUnion fun f ↦ f.erase c).card ≤ F.card := card_biUnion_le.trans
        ((sum_le_sum (g := fun _ ↦ 1) fun f hf ↦ by
          rw [card_erase_of_mem (hc f hf), (hF_prop f hf).1]).trans (by simp))
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    · exact (card_le_card fun z hz ↦ by
        obtain ⟨f, hf, hzf⟩ := mem_biUnion.mp hz; simp only [id_eq] at hzf
        exact (mem_powersetCard.mp (hKeq ▸ hf)).1 hzf).trans hK3.le
  refine ⟨hY_le_U.trans hU_le, fun hY3 ↦ ?_⟩
  by_cases hstar : ∃ c, ∀ f ∈ F, c ∈ f
  · obtain ⟨c, hc⟩ := hstar
    have hF2 : F.card = 2 := by
      have hle := hno_star3 c hc
      have hge : 2 ≤ F.card := by
        by_contra hlt
        have hF1 : (F.biUnion id).card ≤ 2 := by
          interval_cases hFc : F.card
          · rw [card_eq_zero.mp hFc]; simp
          · obtain ⟨f, hf_eq⟩ := card_eq_one.mp hFc
            rw [hf_eq]; simpa using (hF_prop f (hf_eq ▸ by simp)).1.le
        omega
      omega
    exact Or.inr (y3OfCyc_case_star hV hNoPair hstd D hY3 hF2 hc)
  · have hFne : F ≠ ∅ := fun h0 ↦ by
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < Y.card)
      have hm : ({xv v, uv v} : Finset (Fin n)) ∈ F := mem_image_of_mem _ hv
      rw [h0] at hm; exact notMem_empty _ hm
    obtain ⟨K, hK3, hKeq, _⟩ := (htrich.resolve_left hFne).resolve_left hstar
    exact Or.inl (y3OfCyc_case_tri hV hNoPair hstd D hK3 hKeq)

/-- Decomposition of full `y₃`-cycles into `k₃a` (triangle-type) and `k₃b` (star-type) counts with
coupled triangle-budget and star-budget bounds. -/
theorem split_k3_bounds (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    (hNoPair : ¬ HasPairedCoord V)
    (hTri : ∀ l T, litKind V l = .triangle T → (litVecs V l).card ≤ 4) :
    ∃ k3a k3b : ℕ, (tcPart V 2).card ≤ 2 * (stdTwoCycles V).card + k3a + k3b ∧
      2 * k3a ≤ (triPart V 0).card ∧ 2 * k3b ≤ (triPart V 1).card ∧
      3 * (remPart V 4).card + 2 * (remPart V 3).card + (remPart V 1).card + (remPart V 2).card +
        2 * (k3a + k3b) ≤ (triPart V 2).card + 3 * (triPart V 1).card + 4 * (triPart V 0).card ∧
      (2 * (stdTwoCycles V).card + 3 * (twinPairs V).card + 2 * k3b ≤ (starLits V).card ∨
        (4 ≤ (triLits V).card ∧ 2 ≤ (triPart V 1).card ∧ 1 ≤ k3b)) := by
  classical
  set K3 := (stdTwoCycles V).filter fun e ↦ (y3OfCyc V e).card = 3
  set K3a := K3.filter fun e ↦ ∀ l ∈ e, litNeg l ∈ triPart V 0 ∧ (litVecs V (litNeg l)).card ≤ 3
  set K3b := K3 \ K3a
  have hK3_eq : K3a.card + K3b.card = K3.card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have hy3_k3 : (tcPart V 2).card ≤ 2 * (stdTwoCycles V).card + K3a.card + K3b.card := by
    rw [← sum_card_y3OfCyc hV hNoPair]
    have hsum := sum_le_sum (s := stdTwoCycles V) (f := fun e ↦ (y3OfCyc V e).card)
      (g := fun e ↦ 2 + if e ∈ K3 then 1 else 0) fun e he ↦ by
        obtain ⟨⟨a, sa⟩, ⟨b, sb⟩, hstd, rfl⟩ := mem_stdTwoCycles.mp he
        have hle := (y3OfCyc_analysis hV hNoCore hNoPair hstd).1
        split_ifs with h3
        · omega
        · have : (y3OfCyc V {(a, sa), (b, sb)}).card ≠ 3 := fun h ↦ h3 (mem_filter.mpr ⟨he, h⟩)
          omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, filter_mem_eq_inter,
      inter_eq_right.mpr (filter_subset _ _), Nat.cast_id] at hsum
    change ∑ e ∈ stdTwoCycles V, (y3OfCyc V e).card ≤ 2 * (stdTwoCycles V).card + K3.card at hsum
    omega
  have hdisj_neg : ∀ S : Finset (Finset (Lit n)), S ⊆ stdTwoCycles V →
      (S.biUnion fun e ↦ e.image litNeg).card = 2 * S.card := fun S hS ↦ by
    rw [card_biUnion]
    · rw [sum_congr rfl (g := fun _ ↦ 2) fun e he ↦ by
        obtain ⟨l₁, l₂, hstd, rfl⟩ := mem_stdTwoCycles.mp (hS he)
        rw [card_image_of_injective _
            (fun _ _ h ↦ by simpa [litNeg_litNeg] using congrArg litNeg h),
          card_pair (fun h ↦ hstd.1.fst_ne (congrArg Prod.fst h))],
        sum_const, smul_eq_mul, mul_comm]
    · intro e₁ h₁ e₂ h₂ hne; refine disjoint_left.mpr fun l hl1 hl2 ↦ hne ?_
      obtain ⟨x₁, hx1, rfl⟩ := mem_image.mp hl1; obtain ⟨x₂, hx2, hx12⟩ := mem_image.mp hl2
      have hxeq : x₁ = x₂ := by simpa [litNeg_litNeg] using congrArg litNeg hx12.symm
      exact stdTwoCycles_eq_of_mem (hS h₁) (hS h₂) hx1 (hxeq ▸ hx2)
  set S0 := K3a.biUnion fun e ↦ e.image litNeg
  have hS0_sub : S0 ⊆ triPart V 0 := fun l hl ↦ by
    obtain ⟨e, he, hle⟩ := mem_biUnion.mp hl; obtain ⟨x, hx, rfl⟩ := mem_image.mp hle
    exact ((mem_filter.mp he).2 x hx).1
  have hS0_card : S0.card = 2 * K3a.card :=
    hdisj_neg K3a ((filter_subset _ _).trans (filter_subset _ _))
  set S1 := K3b.biUnion fun e ↦ (triPart V 1).filter fun l ↦
    (litVecs V l).card ≤ 3 ∧ ∃ v ∈ y3OfLit V l, v ∈ y3OfCyc V e
  have hS1_sub : S1 ⊆ triPart V 1 := fun l hl ↦ by
    obtain ⟨_, _, hle⟩ := mem_biUnion.mp hl; exact (mem_filter.mp hle).1
  have hK3b_spec : ∀ e ∈ K3b, ∃ l₁ l₂ : Lit n, l₁ ≠ l₂ ∧ l₁ ∈ triPart V 1 ∧ l₂ ∈ triPart V 1 ∧
      (litVecs V l₁).card ≤ 3 ∧ (litVecs V l₂).card ≤ 3 ∧
      (∃ v₁ ∈ y3OfLit V l₁, v₁ ∈ y3OfCyc V e) ∧ (∃ v₂ ∈ y3OfLit V l₂, v₂ ∈ y3OfCyc V e) ∧
      ((∀ l ∈ e, litNeg l ∈ starLits V \ (stdTwoCycleLits V ∪ twinTwoCycleLits V)) ∨
        4 ≤ (triLits V).card) := fun e he ↦ by
    obtain ⟨he3, hna⟩ := mem_sdiff.mp he; obtain ⟨heS, hc3⟩ := mem_filter.mp he3
    obtain ⟨⟨a, sa⟩, ⟨b, sb⟩, hstd, rfl⟩ := mem_stdTwoCycles.mp heS
    rcases (y3OfCyc_analysis hV hNoCore hNoPair hstd).2 hc3 with
      hA | ⟨l₁, l₂, h12, h1t, h2t, h1c, h2c, hv1, hv2, hrest⟩
    · exfalso; refine hna (mem_filter.mpr ⟨he3, fun l hl ↦ ?_⟩)
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl <;> rw [litNeg_def] <;>
        [exact ⟨hA.1, hA.2.2.1⟩; exact ⟨hA.2.1, hA.2.2.2⟩]
    · exact ⟨l₁, l₂, h12, h1t, h2t, h1c, h2c, hv1, hv2, hrest.imp_left fun hs l hl ↦ by
        simp only [mem_insert, mem_singleton] at hl
        rcases hl with rfl | rfl <;> rw [litNeg_def] <;> [exact hs.1; exact hs.2]⟩
  have hS1_card : 2 * K3b.card ≤ S1.card := by
    rw [card_biUnion]
    · exact (by simp [mul_comm] : 2 * K3b.card = ∑ _e ∈ K3b, 2) ▸ sum_le_sum fun e he ↦ by
        obtain ⟨l₁, l₂, h12, h1t, h2t, h1c, h2c, hv1, hv2, _⟩ := hK3b_spec e he
        exact (card_pair h12).symm.trans_le (card_le_card fun l hl ↦ by
          simp only [mem_insert, mem_singleton] at hl
          rcases hl with rfl | rfl <;> exact mem_filter.mpr ⟨‹_›, ‹_›, ‹_›⟩)
    · intro e₁ h₁ e₂ h₂ hne; refine disjoint_left.mpr fun l hl1 hl2 ↦ hne ?_
      obtain ⟨ht1, _, v₁, hv1l, hv1e⟩ := mem_filter.mp hl1
      obtain ⟨_, _, v₂, hv2l, hv2e⟩ := mem_filter.mp hl2
      have hv12 : v₁ = v₂ := card_le_one.mp (mem_filter.mp ht1).2.le v₁ hv1l v₂ hv2l
      subst hv12
      obtain ⟨_, _, _, huniq⟩ := y3OfCyc_unique_edge hV hNoPair (mem_filter.mp hv1e).1
      exact (huniq e₁ (mem_filter.mp (mem_sdiff.mp h₁).1).1 (mem_filter.mp hv1e).2).trans
        (huniq e₂ (mem_filter.mp (mem_sdiff.mp h₂).1).1 (mem_filter.mp hv2e).2).symm
  have hsm : ∀ l ∈ S0 ∪ S1, (litVecs V l).card ≤ 3 := fun l hl ↦ by
    rcases mem_union.mp hl with h0 | h1
    · obtain ⟨e, he, hle⟩ := mem_biUnion.mp h0; obtain ⟨x, hx, rfl⟩ := mem_image.mp hle
      exact ((mem_filter.mp he).2 x hx).2
    · obtain ⟨_, _, hle⟩ := mem_biUnion.mp h1; exact (mem_filter.mp hle).2.1
  have hB := bound_B_of_small hV hNoCore hNoPair hTri hS0_sub hS1_sub hsm
  refine ⟨K3a.card, K3b.card, hy3_k3, hS0_card ▸ card_le_card hS0_sub,
    hS1_card.trans (card_le_card hS1_sub), by omega, ?_⟩
  by_cases hall : ∀ e ∈ K3b, ∀ l ∈ e,
      litNeg l ∈ starLits V \ (stdTwoCycleLits V ∪ twinTwoCycleLits V)
  · left
    have hsub : K3b.biUnion (fun e ↦ e.image litNeg) ⊆
        starLits V \ (stdTwoCycleLits V ∪ twinTwoCycleLits V) := fun l hl ↦ by
      obtain ⟨e, he, hle⟩ := mem_biUnion.mp hl; obtain ⟨x, hx, rfl⟩ := mem_image.mp hle
      exact hall e he x hx
    have hRc := card_sdiff_add_card_eq_card (twoCycleLits_subset_starLits (V := V))
    rw [card_union_of_disjoint disjoint_std_twin_lits, card_stdTwoCycleLits,
      card_twinTwoCycleLits] at hRc
    have h2b := hdisj_neg K3b (sdiff_subset.trans (filter_subset _ _)) ▸ card_le_card hsub
    omega
  · right; push Not at hall; obtain ⟨e, he, l, hl, hnot⟩ := hall
    obtain ⟨_, _, _, _, _, _, _, _, _, hrest⟩ := hK3b_spec e he
    have h4 : 4 ≤ (triLits V).card := hrest.elim (fun h ↦ absurd (h l hl) hnot) id
    have h1b : 1 ≤ K3b.card := card_pos.mpr ⟨e, he⟩
    have h2t1 : 2 ≤ (triPart V 1).card := by
      have := hS1_card.trans (card_le_card hS1_sub); omega
    exact ⟨h4, h2t1, h1b⟩


end

end Combinatorics.CKR
