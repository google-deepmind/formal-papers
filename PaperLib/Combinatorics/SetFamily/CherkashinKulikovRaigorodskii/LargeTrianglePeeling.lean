module

public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.PeelingBounds

/-!
# Large-Triangle, Standard-Cycle, and Multiple-Three-Core Peeling Bounds

This module proves the remaining structural peeling reductions for the
Cherkashin–Kulikov–Raigorodskii theorem on norm-`3` ternary families avoiding dot product `1`:
large-triangle peeling (both universal and full `ckrFormula` bounds, including the single-`3`-core
residual case), standard `2`-cycle peeling, and multiple-`3`-core peeling.

All results are proved under standard Lean axioms.
-/

namespace Combinatorics.CKR

open Finset

public section

variable {n : ℕ}

/-! ## Local Combinatorial Helpers -/

private abbrev UnivLT (N : ℕ) : Prop :=
  ∀ m < N, ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
    (∀ A, ¬ IsThreeCore W A) → W.card + 2 * emptyCoordCount W ≤ 4 * m

private theorem eq_empty_of_le_two {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V) (hn : n ≤ 2) :
    V = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
  have := card_vecSupp_eq_three hV hv
  have : (vecSupp v).card ≤ n := (card_le_univ _).trans (by simp)
  omega

private theorem card_univ_sdiff {S : Finset (Fin n)} : (univ \ S).card + S.card = n := by
  simpa [card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ S)

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem card_le_union3 {α : Type*} [DecidableEq α] {A B C D : Finset α}
    (h : A ⊆ B ∪ C ∪ D) : A.card ≤ B.card + C.card + D.card :=
  (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))

private theorem triple_eq_of_card_three {α : Type*} [DecidableEq α] {S : Finset α}
    (hc : S.card = 3) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S) (hb : b ∈ S) (hc' : c ∈ S) : S = {a, b, c} :=
  (eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [hc, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc])).symm

private theorem exists_third_of_three {α : Type*} [DecidableEq α] {S : Finset α}
    (hc : S.card = 3) {a b : α} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ c : α, c ≠ a ∧ c ≠ b ∧ c ∈ S ∧ S = {a, b, c} := by
  obtain ⟨c, hce⟩ := card_eq_one.mp
    (by rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hc])
  obtain ⟨hcb, hcer⟩ := mem_erase.mp (hce ▸ mem_singleton_self c)
  obtain ⟨hca, hcS⟩ := mem_erase.mp hcer
  exact ⟨c, hca, hcb, hcS, triple_eq_of_card_three hc hab hca.symm hcb.symm ha hb hcS⟩

private theorem inter_eq_singleton_of_triple {α : Type*} [DecidableEq α] {S T : Finset α}
    {a b c : α} (hS : S = {a, b, c}) (ha : a ∈ T) (hb : b ∉ T) (hc : c ∉ T) : S ∩ T = {a} := by
  rw [hS]; ext y; simp only [mem_inter, mem_insert, mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id (fun h ↦ h.elim (fun h ↦ absurd (h ▸ h2) hb)
    (fun h ↦ absurd (h ▸ h2) hc)), by rintro rfl; exact ⟨Or.inl rfl, ha⟩⟩

private theorem val_eq_litSign {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V) {v : Fin n → ℤ}
    (hv : v ∈ V) {i : Fin n} (hi : i ∈ vecSupp v) : ∃ b : Bool, v i = litSign b := by
  rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) hi with h | h
  exacts [⟨true, by simpa using h⟩, ⟨false, by simpa using h⟩]

private theorem val_eq_neg_litSign_of_empty {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {v : Fin n → ℤ} (hv : v ∈ V) {i : Fin n} (hi : i ∈ vecSupp v) {b : Bool}
    (he : litVecs V (i, b) = ∅) : v i = litSign (!b) := by
  have hne : v i ≠ litSign b := fun h ↦ notMem_empty v (he ▸ mem_litVecs.mpr ⟨hv, h⟩)
  rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) hi with h | h <;>
    cases b <;> simp at hne ⊢ <;> omega

private theorem litVecs_empty_of_subset {V W : Finset (Fin n → ℤ)} (hsub : W ⊆ V) {l : Lit n}
    (he : litVecs V l = ∅) : litVecs W l = ∅ := by
  rw [litVecs_def, filter_eq_empty_iff] at he ⊢; exact fun v hv ↦ he (hsub hv)

private theorem sum_sdiff_split {α : Type*} [DecidableEq α] {S U : Finset α} (hU : U ⊆ S)
    (f : α → ℕ) : ∑ x ∈ S, f x = (∑ x ∈ U, f x) + ∑ x ∈ S \ U, f x := by
  rw [add_comm, ← sum_union Finset.sdiff_disjoint, sdiff_union_of_subset hU]

private theorem filter_subset_sdiff_unused {V : Finset (Fin n → ℤ)} {S : Finset (Fin n)} :
    V.filter (fun v ↦ vecSupp v ⊆ S \ S.filter fun x ↦
      ∀ w ∈ V.filter fun v ↦ vecSupp v ⊆ S, x ∉ vecSupp w) =
    V.filter fun v ↦ vecSupp v ⊆ S := by
  ext v; simp only [mem_filter]
  exact ⟨fun ⟨hv, h⟩ ↦ ⟨hv, h.trans sdiff_subset⟩, fun ⟨hv, h⟩ ↦ ⟨hv, fun x hx ↦
    mem_sdiff.mpr ⟨h hx, fun hxU ↦ (mem_filter.mp hxU).2 v (mem_filter.mpr ⟨hv, h⟩) hx⟩⟩⟩

private theorem not_empty_of_both_nonempty {V : Finset (Fin n → ℤ)} {i : Fin n} {s : Bool}
    (h1 : (litVecs V (i, s)).Nonempty) (h2 : (litVecs V (i, !s)).Nonempty) :
    ¬ ∃ b : Bool, litVecs V (i, b) = ∅ := fun ⟨b, hb⟩ ↦ by
  by_cases hbs : b = s; exacts [absurd (hbs ▸ hb) (ne_empty_iff_nonempty.mpr h1),
    absurd (bool_eq_not_of_ne hbs ▸ hb) (ne_empty_iff_nonempty.mpr h2)]

private theorem emptyCoord_eq_sdiff {V : Finset (Fin n → ℤ)}
    [DecidablePred fun x : Fin n ↦ ∃ b, litVecs V (x, b) = ∅] {Q : Finset (Fin n)}
    (hQ : ∀ x ∈ Q, ¬ ∃ b, litVecs V (x, b) = ∅) :
    emptyCoordCount V = ((univ \ Q).filter fun x ↦ ∃ b, litVecs V (x, b) = ∅).card := by
  rw [emptyCoordCount_def]; congr 1; ext x; simp only [mem_filter, mem_univ, true_and, mem_sdiff]
  exact ⟨fun h ↦ ⟨fun hxQ ↦ hQ x hxQ h, h⟩, fun h ↦ h.2⟩

/-! ## Large-Triangle Peeling -/

private theorem large_triangle_struct {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {i : Fin n} {s : Bool} {T : Finset (Fin n)} (htri : litKind V (i, s) = .triangle T)
    (h5 : 5 ≤ (litVecs V (i, s)).card) :
    (insert i T).card = 4 ∧ (∀ x ∈ T, ∀ σ : Bool, (litVecs V (x, σ)).Nonempty) ∧
    (∀ v ∈ V, ¬ vecSupp v ⊆ univ \ insert i T → ¬ vecSupp v ⊆ insert i T →
      v ∈ litVecs V (i, !s)) ∧
    (∀ v ∈ V, ¬ vecSupp v ⊆ univ \ insert i T →
      v ∈ litVecs V (i, s) ∨ v ∈ litVecs V (i, !s) ∨ vecSupp v = T) := by
  classical
  obtain ⟨hTc, hiT, hTeq, _, _⟩ := litKind_triangle_spec hV htri
  set Q := insert i T; have hQc : Q.card = 4 := by rw [card_insert_of_notMem hiT, hTc]
  let F : Finset (Fin n) → Finset (Fin n → ℤ) :=
    fun e ↦ (litVecs V (i, s)).filter fun w ↦ (vecSupp w).erase i = e
  have hF_le2 : ∀ e ∈ T.powersetCard 2, (F e).card ≤ 2 := fun e _ ↦
    (card_le_card fun w hw ↦ by
      rw [mem_filter] at hw ⊢; have hlw := mem_litVecs.mp hw.1
      exact ⟨hlw.1, by rw [← hw.2, insert_erase (mem_vecSupp.mpr (hlw.2 ▸ litSign_ne_zero s))],
        hlw.2⟩).trans
      (card_filter_vecSupp_eq_and_coord_le_two hV (insert i e) (by simp) (litSign s))
  have hF_sum : ∑ e ∈ T.powersetCard 2, (F e).card = (litVecs V (i, s)).card :=
    (card_eq_sum_card_fiberwise fun w hw ↦ hTeq ▸ mem_litEdges.mpr ⟨w, hw, rfl⟩).symm
  have hpair_ge2 : ∀ {a b c : Fin n}, a ∈ T → b ∈ T → c ∈ T → a ≠ b → a ≠ c → b ≠ c →
      2 ≤ (F {a, b}).card ∨ 2 ≤ (F {a, c}).card := fun {a b c} ha hb hc hab hac hbc ↦ by
    by_contra h; push Not at h
    have hbc_m : ({b, c} : Finset (Fin n)) ∈ T.powersetCard 2 := mem_powersetCard.mpr
      ⟨fun x hx ↦ by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
        assumption, card_pair hbc⟩
    have hsum := sum_erase_add (T.powersetCard 2) (fun e ↦ (F e).card) hbc_m
    have her : ∑ e ∈ (T.powersetCard 2).erase {b, c}, (F e).card ≤ 2 :=
      (sum_le_sum (g := fun _ ↦ 1) fun e he ↦ by
        obtain ⟨hne, heP⟩ :=
          mem_erase.mp he; rw [triple_eq_of_card_three hTc hab hac hbc ha hb hc] at heP
        obtain ⟨hs, hc2⟩ := mem_powersetCard.mp heP; obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hc2
        have hu := hs (by simp : u ∈ ({u, v} : Finset _)); have hv :=
          hs (by simp : v ∈ ({u, v} : Finset _))
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact absurd rfl huv | exact absurd rfl hne | exact absurd (pair_comm _ _) hne
                | omega | (rw [pair_comm]; omega)).trans
        (by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hbc_m, card_powersetCard,
          hTc]; decide)
    have := hF_le2 {b, c} hbc_m; omega
  have htwo_signs : ∀ {a b : Fin n}, a ∈ T → b ∈ T → a ≠ b → 2 ≤ (F {a, b}).card → ∀ σ : Bool,
      ∃ w ∈ F {a, b}, vecSupp w = {i, a, b} ∧ w a = litSign σ := fun {a b} ha _ _ h2 σ ↦ by
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := one_lt_card.mp (by omega : 1 < (F {a, b}).card)
    have hsupp : ∀ {w}, w ∈ F {a, b} → w ∈ V ∧ vecSupp w = {i, a, b} ∧ w i = litSign s :=
      fun hw ↦ by
      obtain ⟨hlw, her⟩ := mem_filter.mp hw; obtain ⟨hwV, hwi⟩ := mem_litVecs.mp hlw
      exact ⟨hwV, by rw [← her, insert_erase (mem_vecSupp.mpr (hwi ▸ litSign_ne_zero s))], hwi⟩
    obtain ⟨hw₁V, hs₁, hi₁⟩ := hsupp hw₁; obtain ⟨hw₂V, hs₂, hi₂⟩ := hsupp hw₂
    have hneg := neg_of_vecSupp_eq_of_coord_eq_of_ne hV hw₁V hw₂V hne hs₁ hs₂
      (by simp) (hi₁.trans hi₂.symm) (by simp) (fun h ↦ hiT (h ▸ ha))
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hw₁V)
        (show a ∈ vecSupp w₁ by rw [hs₁]; simp) with h1 | h1 <;> cases σ
    · exact ⟨w₂, hw₂, hs₂, by rw [h1] at hneg; rw [litSign_false]; omega⟩
    · exact ⟨w₁, hw₁, hs₁, by simpa using h1⟩
    · exact ⟨w₁, hw₁, hs₁, by simpa using h1⟩
    · exact ⟨w₂, hw₂, hs₂, by rw [h1] at hneg; rw [litSign_true]; omega⟩
  have hTne : ∀ x ∈ T, ∀ σ : Bool, (litVecs V (x, σ)).Nonempty := fun x hx σ ↦ by
    obtain ⟨y, z, hyz, heq⟩ :=
      card_eq_two.mp (by rw [card_erase_of_mem hx, hTc] : (T.erase x).card = 2)
    have hy := mem_erase.mp (heq ▸ by simp : y ∈ T.erase x); have hz :=
      mem_erase.mp (heq ▸ by simp : z ∈ T.erase x)
    rcases hpair_ge2 hx hy.2 hz.2 hy.1.symm hz.1.symm hyz with hc | hc
    · obtain ⟨w, hw, _, hwx⟩ := htwo_signs hx hy.2 hy.1.symm hc σ
      exact ⟨w, mem_litVecs.mpr ⟨(mem_litVecs.mp (mem_filter.mp hw).1).1, hwx⟩⟩
    · obtain ⟨w, hw, _, hwx⟩ := htwo_signs hx hz.2 hz.1.symm hc σ
      exact ⟨w, mem_litVecs.mpr ⟨(mem_litVecs.mp (mem_filter.mp hw).1).1, hwx⟩⟩
  have hcross_i : ∀ v ∈ V, ¬ vecSupp v ⊆ univ \ Q → ¬ vecSupp v ⊆ Q → i ∈ vecSupp v := by
    intro v hv hnotS hnotQ; by_contra hiv
    have hcontra : ∀ {a b : Fin n}, a ∈ T → b ∈ T → a ≠ b → 2 ≤ (F {a, b}).card →
        a ∈ vecSupp v → b ∉ vecSupp v → False := fun {a b} ha hb hab h2 hav hbv ↦ by
      obtain ⟨σ, hσ⟩ := val_eq_litSign hV hv hav; obtain ⟨w, hw, hws, hwa⟩ :=
        htwo_signs ha hb hab h2 σ
      have hsing : vecSupp v ∩ vecSupp w = {a} := by
        rw [inter_comm]
        exact inter_eq_singleton_of_triple (by rw [hws]; ext y; simp; tauto) hav hiv hbv
      have hneg := sign_neg_of_inter_vecSupp_eq_singleton hV hv
        (mem_litVecs.mp (mem_filter.mp hw).1).1 hsing
      rw [hσ, hwa] at hneg; have := litSign_ne_zero σ; omega
    obtain ⟨x, hxv, hxT⟩ : ∃ x ∈ vecSupp v, x ∈ T := by
      rw [subset_iff] at hnotS; push Not at hnotS; obtain ⟨x, hxv, hxS⟩ := hnotS
      exact ⟨x, hxv, (by simpa [Q] using hxS : ¬ x = i → x ∈ T) fun h ↦ hiv (h ▸ hxv)⟩
    obtain ⟨z, hzT, hzv⟩ : ∃ z ∈ T, z ∉ vecSupp v := by_contra fun hall ↦ by
      push Not at hall
      exact hnotQ ((eq_of_subset_of_card_le hall (by rw [card_vecSupp_eq_three hV hv,
        hTc])) ▸ subset_insert i T)
    have hxz : x ≠ z := fun h ↦ hzv (h ▸ hxv)
    obtain ⟨y, hyx, hyz, hyT, _⟩ := exists_third_of_three hTc hxz hxT hzT
    by_cases hyv : y ∈ vecSupp v
    · rcases hpair_ge2 hzT hxT hyT hxz.symm hyz.symm hyx.symm with hc | hc
      · exact hcontra hxT hzT hxz (by rwa [pair_comm]) hxv hzv
      · exact hcontra hyT hzT hyz (by rwa [pair_comm]) hyv hzv
    · rcases hpair_ge2 hxT hyT hzT hyx.symm hxz hyz with hc | hc
      · exact hcontra hxT hyT hyx.symm hc hxv hyv
      · exact hcontra hxT hzT hxz hc hxv hzv
  have hcross : ∀ v ∈ V, ¬ vecSupp v ⊆ univ \ Q → ¬ vecSupp v ⊆ Q → v ∈ litVecs V (i, !s) := by
    intro v hv hnotS hnotQ; obtain ⟨b, hb⟩ := val_eq_litSign hV hv (hcross_i v hv hnotS hnotQ)
    by_cases hbs : b = s
    · exfalso; apply hnotQ
      have hedg : (vecSupp v).erase i ∈ T.powersetCard 2 :=
        hTeq ▸ mem_litEdges.mpr ⟨v, mem_litVecs.mpr ⟨hv, hbs ▸ hb⟩, rfl⟩
      intro x hx; by_cases hxi : x = i; · exact hxi ▸ mem_insert_self i T
      · exact mem_insert_of_mem ((mem_powersetCard.mp hedg).1 (mem_erase.mpr ⟨hxi, hx⟩))
    · exact mem_litVecs.mpr ⟨hv, bool_eq_not_of_ne hbs ▸ hb⟩
  refine ⟨hQc, hTne, hcross, fun v hv hnotS ↦ ?_⟩
  by_cases hiv : i ∈ vecSupp v
  · obtain ⟨b, hb⟩ := val_eq_litSign hV hv hiv
    by_cases hbs : b = s; exacts [Or.inl (mem_litVecs.mpr ⟨hv, hbs ▸ hb⟩),
      Or.inr (Or.inl (mem_litVecs.mpr ⟨hv, bool_eq_not_of_ne hbs ▸ hb⟩))]
  · have hsubQ : vecSupp v ⊆ Q := by_contra fun hnotQ ↦ hiv (hcross_i v hv hnotS hnotQ)
    exact Or.inr (Or.inr (eq_of_subset_of_card_le (fun x hx ↦
      (by simpa [Q] using hsubQ hx : x = i ∨ x ∈ T).resolve_left fun h ↦ hiv (h ▸ hx))
      (by rw [hTc, card_vecSupp_eq_three hV hv])))

private theorem large_triangle_out_le_ten_of_empty {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {i : Fin n} {s : Bool} {T : Finset (Fin n)} (htri : litKind V (i, s) = .triangle T)
    (h5 : 5 ≤ (litVecs V (i, s)).card) (hemp : litVecs V (i, !s) = ∅) :
    (V.filter fun v ↦ ¬ vecSupp v ⊆ univ \ insert i T).card ≤ 10 := by
  obtain ⟨hQc, _, hcross, _⟩ := large_triangle_struct hV htri h5
  exact (card_le_card fun v hv ↦ mem_filter.mpr ⟨(mem_filter.mp hv).1, by_contra fun hnotQ ↦
      notMem_empty v (hemp ▸ hcross v (mem_filter.mp hv).1 (mem_filter.mp hv).2 hnotQ)⟩).trans
    (card_filter_vecSupp_subset_four_le_ten_of_empty_lit hV hQc (mem_insert_self i T)
      (litSign_eq_one_or_neg_one (!s)) fun v hv _ hval ↦ notMem_empty v (hemp ▸ mem_litVecs.mpr ⟨hv,
        hval⟩))

private theorem large_triangle_out_le_sixteen_of_tri {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {i : Fin n} {s : Bool} {T T' : Finset (Fin n)} (htri : litKind V (i, s) = .triangle T)
    (h5 : 5 ≤ (litVecs V (i, s)).card) (htri' : litKind V (i, !s) = .triangle T') :
    (V.filter fun v ↦ ¬ vecSupp v ⊆ univ \ insert i T).card ≤ 16 := by
  obtain ⟨_, _, _, hnotS_mem⟩ := large_triangle_struct hV htri h5
  have hle := card_le_union3 (show (V.filter fun v ↦ ¬ vecSupp v ⊆ univ \ insert i T) ⊆
      litVecs V (i, s) ∪ litVecs V (i, !s) ∪ V.filter (fun v ↦ vecSupp v = T) from fun v hv ↦ by
    obtain ⟨hvV, hnotS⟩ := mem_filter.mp hv
    rcases hnotS_mem v hvV hnotS with h | h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hvV, h⟩))
  have := (litKind_triangle_spec hV htri).2.2.2.2; have := (litKind_triangle_spec hV htri').2.2.2.2
  have := card_filter_vecSupp_eq_le_four hV T; omega

private theorem large_triangle_hemp_S3 {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {i : Fin n} {s : Bool} {T : Finset (Fin n)} (htri : litKind V (i, s) = .triangle T) :
    litVecs (V.filter fun v ↦ vecSupp v ⊆ univ \ T) (i, s) = ∅ := by
  rw [litVecs_def, filter_eq_empty_iff]; intro w hw hval; dsimp only at hval
  have hedg : (vecSupp w).erase i ∈ T.powersetCard 2 :=
    (litKind_triangle_spec hV htri).2.2.1 ▸ mem_litEdges.mpr ⟨w,
      mem_litVecs.mpr ⟨(mem_filter.mp hw).1, hval⟩, rfl⟩
  obtain ⟨y, hy⟩ :=
    card_pos.mp (by rw [(mem_powersetCard.mp hedg).2]; omega : 0 < ((vecSupp w).erase i).card)
  exact (mem_sdiff.mp ((mem_filter.mp hw).2 (erase_subset _ _ hy))).2
    ((mem_powersetCard.mp hedg).1 hy)

private theorem large_triangle_empty_bound {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    (hNoCore : ∀ A, ¬ IsThreeCore V A) {i : Fin n} {s : Bool} {T : Finset (Fin n)}
    (htri : litKind V (i, s) = .triangle T) (h5 : 5 ≤ (litVecs V (i, s)).card)
    (hemp_k : litKind V (i, !s) = .empty) (hUnivLT : UnivLT n) :
    V.card + 2 * emptyCoordCount V + 4 ≤ 4 * n := by
  classical
  obtain ⟨hQc, hTne, _, _⟩ := large_triangle_struct hV htri h5
  set Q := insert i T; set S := univ \ Q
  have hScard : S.card + 4 = n := by rw [← hQc]; exact card_univ_sdiff
  have hVout : (V.filter fun v ↦ ¬ vecSupp v ⊆ S).card ≤ 10 :=
    large_triangle_out_le_ten_of_empty hV htri h5 ((litKind_empty_iff hV).mp hemp_k)
  have := (card_filter_add_card_filter_not (s := V) (fun v ↦ vecSupp v ⊆ S)).symm
  have := universal_restrict_of_no_threeCore hV hNoCore hUnivLT (S := S) (by omega)
  have he_le : emptyCoordCount V ≤
      1 + (S.filter fun z ↦ ∃ b, litVecs (V.filter fun v ↦ vecSupp v ⊆ S) (z, b) = ∅).card := by
    rw [emptyCoordCount_def]
    set E2 := S.filter fun z ↦ ∃ b, litVecs (V.filter fun v ↦ vecSupp v ⊆ S) (z, b) = ∅
    refine (card_le_card (show (univ.filter fun z : Fin n ↦ ∃ b, litVecs V (z, b) = ∅) ⊆
        insert i E2 from fun z hz ↦ by
      obtain ⟨b, hb⟩ := (mem_filter.mp hz).2
      by_cases hzi : z = i; · exact hzi ▸ mem_insert_self i E2
      · have hzT : z ∉ T := fun hzT ↦ absurd hb (ne_empty_iff_nonempty.mpr (hTne z hzT b))
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, by simp [Q, hzi, hzT]⟩,
          ⟨b, litVecs_empty_of_subset (filter_subset _ _) hb⟩⟩))).trans
      ((card_insert_le i E2).trans (by omega))
  omega

/-- Large-triangle peeling when the opposite literal `(i, !s)` is empty, a triangle, or a star
centered inside `T` with all vectors supported inside `insert i T`. -/
theorem peel_large_triangle_of_small_Q_union_cross {n : ℕ} (hn : 5 ≤ n)
    {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {i : Fin n} {s : Bool} {T : Finset (Fin n)}
    (htri : litKind V (i, s) = .triangle T) (h5 : 5 ≤ (litVecs V (i, s)).card)
    (hIH : ∀ m, 1 ≤ m → m < n →
      (∀ W : Finset (Fin m → ℤ), IsCKRFamily W → (W.card : ℤ) ≤ ckrFormula m) ∧
      (m = 8 → ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
        (∃ l₀, litVecs W l₀ = ∅) → W.card ≤ 28))
    (hcase : litKind V (i, !s) = .empty ∨ (∃ T', litKind V (i, !s) = .triangle T') ∨
      (∃ a ∈ T, litKind V (i, !s) = .star a ∧ ∀ v ∈ litVecs V (i, !s), vecSupp v ⊆ insert i T)) :
    (V.card : ℤ) ≤ ckrFormula n ∧ (n = 8 → (∃ l₀, litVecs V l₀ = ∅) → V.card ≤ 28) := by
  classical
  obtain ⟨hQc, hTne, hcross, _⟩ := large_triangle_struct hV htri h5
  set Q := insert i T; set S := univ \ Q
  have hScard : S.card = n - 4 := by have : S.card + Q.card = n := card_univ_sdiff; omega
  have hVsum := (card_filter_add_card_filter_not (s := V) (fun v ↦ vecSupp v ⊆ S)).symm
  have hVout_le16 : (V.filter fun v ↦ ¬ vecSupp v ⊆ S).card ≤ 16 := by
    rcases hcase with hemp | ⟨T', htri'⟩ | ⟨_, _, _, hsubQ⟩
    · have : (V.filter fun v ↦ ¬ vecSupp v ⊆ S).card ≤ 10 :=
        large_triangle_out_le_ten_of_empty hV htri h5 ((litKind_empty_iff hV).mp hemp)
      omega
    · exact large_triangle_out_le_sixteen_of_tri hV htri h5 htri'
    · exact (card_le_card fun v hv ↦ mem_filter.mpr ⟨(mem_filter.mp hv).1, by_contra fun hnotQ ↦
        hnotQ (hsubQ v (hcross v (mem_filter.mp hv).1 (mem_filter.mp hv).2 hnotQ))⟩).trans
        (card_filter_vecSupp_subset_four_le_sixteen hV hQc)
  obtain ⟨W, hW, hWc⟩ := restrict_isCKRFamily hV hScard
  have := (hIH (n - 4) (by omega) (by omega)).1 W hW; have := ckrFormula_add_sixteen_le hn
  refine ⟨by omega, fun hn8 ⟨l₀, hl₀⟩ ↦ ?_⟩; subst hn8
  by_cases hlQ : l₀.1 ∈ Q
  · rcases (by simpa [Q] using hlQ : l₀.1 = i ∨ l₀.1 ∈ T) with hi_eq | hlT
    · have hne_s : l₀.2 ≠ s := fun hs_eq ↦ by
        rw [show l₀ = (i, s) from Prod.ext hi_eq hs_eq] at hl₀; rw [hl₀, card_empty] at h5; omega
      have : (V.filter fun v ↦ ¬ vecSupp v ⊆ S).card ≤ 10 :=
        large_triangle_out_le_ten_of_empty hV htri h5
          ((Prod.ext hi_eq (bool_eq_not_of_ne hne_s) : l₀ = (i, !s)) ▸ hl₀)
      have := card_filter_vecSupp_subset_four_le_sixteen hV (by omega : S.card = 4); omega
    · exact absurd hl₀ (ne_empty_iff_nonempty.mpr (hTne l₀.1 hlT l₀.2))
  · obtain ⟨W', _, hW', hW'c, hW'e⟩ :=
      restrict_isCKRFamily_of_empty_lit hV hScard (mem_sdiff.mpr ⟨mem_univ l₀.1, hlQ⟩) hl₀
    have := card_le_ten_of_fin_four_empty_lit hW' hW'e; omega

private theorem large_triangle_star_a {n : ℕ} {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    {i a : Fin n} {s : Bool} {T : Finset (Fin n)} (htri : litKind V (i, s) = .triangle T)
    (h5 : 5 ≤ (litVecs V (i, s)).card) (haT : a ∈ T) (hst : litKind V (i, !s) = .star a)
    (hUnivLT : UnivLT n) :
    (V.card + 2 * emptyCoordCount V ≤ 4 * n) ∧
    (((litVecs V (i, !s)).filter fun v ↦ ¬ vecSupp v ⊆ insert i T).Nonempty →
      V.card + ((litVecs V (i, !s)).filter fun v ↦ ¬ vecSupp v ⊆ insert i T).card +
        2 * emptyCoordCount V + 4 ≤ 4 * n ∧
      V.card ≤ 12 + ((litVecs V (i, !s)).filter fun v ↦ ¬ vecSupp v ⊆ insert i T).card +
        (V.filter fun v ↦ vecSupp v ⊆ univ \ insert i T).card) := by
  classical
  obtain ⟨hQc, hTne, hcross, hnotS_mem⟩ := large_triangle_struct hV htri h5
  obtain ⟨hTc, hiT, _, _, h6⟩ := litKind_triangle_spec hV htri
  obtain ⟨hne_ns, hai, _, ha_mem⟩ := litKind_star_spec hst
  set Q := insert i T; set S := univ \ Q
  set V_cross := (litVecs V (i, !s)).filter fun v ↦ ¬ vecSupp v ⊆ Q
  have hScard : S.card + 4 = n := by rw [← hQc]; exact card_univ_sdiff
  have hC : ∀ v ∈ V_cross, v i = litSign (!s) ∧ ∃ x ∈ S, vecSupp v = {i, a, x} := fun v hv ↦ by
    obtain ⟨hlv, hnotQ⟩ := mem_filter.mp hv; obtain ⟨hvV, hvi⟩ := mem_litVecs.mp hlv
    obtain ⟨x, _, _, _, hs⟩ := exists_third_of_three (card_vecSupp_eq_three hV hvV) hai.symm
      (mem_vecSupp.mpr (hvi ▸ litSign_ne_zero (!s))) (ha_mem v hlv)
    have hxQ : x ∉ Q := fun hxQ ↦ hnotQ fun y hy ↦ by
      rw [hs] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl; exacts [mem_insert_self y T, mem_insert_of_mem haT, hxQ]
    exact ⟨hvi, x, mem_sdiff.mpr ⟨mem_univ x, hxQ⟩, hs⟩
  have hV_split : V.card ≤ (V.filter fun v ↦ vecSupp v ⊆ Q).card + V_cross.card +
      (V.filter fun v ↦ vecSupp v ⊆ S).card := card_le_union3 fun v hv ↦ by
    by_cases hR : vecSupp v ⊆ S; · exact mem_union_right _ (mem_filter.mpr ⟨hv, hR⟩)
    · by_cases hQ : vecSupp v ⊆ Q
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv, hQ⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hcross v hv hR hQ, hQ⟩))
  have heV_eq : emptyCoordCount V = (S.filter fun x ↦ ∃ b, litVecs V (x, b) = ∅).card := by
    rw [emptyCoordCount_def]; congr 1; ext x; simp only [mem_filter, mem_univ, true_and, S,
      mem_sdiff]
    refine ⟨fun hex ↦ ⟨fun hxQ ↦ ?_, hex⟩, fun h ↦ h.2⟩
    rcases (by simpa [Q] using hxQ : x = i ∨ x ∈ T) with rfl | hxT
    · exact not_empty_of_both_nonempty (card_pos.mp (by omega)) hne_ns hex
    · obtain ⟨b, hb⟩ := hex; exact absurd hb (ne_empty_iff_nonempty.mpr (hTne x hxT b))
  have := peel_fixed_pair_cross hV hNoCore hUnivLT (C := V_cross) (S := S) (by omega)
    (fun v hv ↦ (mem_litVecs.mp (mem_filter.mp hv).1).1) (by simp [S, Q]) (by simp [S, Q, haT])
    (litSign (!s)) hC
  have hVQ_ns : ((litVecs V (i, !s)).filter fun v ↦ vecSupp v ⊆ Q).card ≤ 4 := by
    obtain ⟨b, c, _, hTer⟩ :=
      card_eq_two.mp (by rw [card_erase_of_mem haT, hTc] : (T.erase a).card = 2)
    refine (card_le_card fun v hv ↦ by
      obtain ⟨hlv, hsubQ⟩ := mem_filter.mp hv; obtain ⟨hvV, hvi⟩ := mem_litVecs.mp hlv
      obtain ⟨x, hxi, hxa, hxv, hs⟩ := exists_third_of_three (card_vecSupp_eq_three hV hvV)
        hai.symm (mem_vecSupp.mpr (hvi ▸ litSign_ne_zero (!s))) (ha_mem v hlv)
      have hxbc : x ∈ ({b, c} : Finset _) := hTer ▸ mem_erase.mpr
        ⟨hxa, (by simpa [Q] using hsubQ hxv : x = i ∨ x ∈ T).resolve_left hxi⟩
      simp only [mem_insert, mem_singleton] at hxbc; rcases hxbc with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hvV, hs, hvi⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hvV, hs, hvi⟩)).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_filter_vecSupp_eq_and_coord_le_two hV _ (by simp) _)
        (card_filter_vecSupp_eq_and_coord_le_two hV _ (by simp) _)))
  have hVQ_split : (V.filter fun v ↦ vecSupp v ⊆ Q).card ≤ 10 + (V.filter fun v ↦ vecSupp v =
    T).card := by
    have hle := card_le_union3 (show (V.filter fun v ↦ vecSupp v ⊆ Q) ⊆ litVecs V (i, s) ∪
        ((litVecs V (i, !s)).filter fun v ↦ vecSupp v ⊆ Q) ∪ (V.filter fun v ↦ vecSupp v = T) from
      fun v hv ↦ by
        obtain ⟨hvV, hsubQ⟩ := mem_filter.mp hv
        have hnotS : ¬ vecSupp v ⊆ S := fun hS ↦ by
          obtain ⟨x, hxv⟩ :=
            card_pos.mp (by rw [card_vecSupp_eq_three hV hvV]; omega : 0 < (vecSupp v).card)
          exact (mem_sdiff.mp (hS hxv)).2 (hsubQ hxv)
        rcases hnotS_mem v hvV hnotS with h | h | h
        · exact mem_union_left _ (mem_union_left _ h)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h, hsubQ⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hvV, h⟩))
    omega
  have := card_filter_vecSupp_eq_le_four hV T
  refine ⟨by omega, fun ⟨v₀, hv₀⟩ ↦ ?_⟩
  obtain ⟨_, x₀, hx₀S, hs₀⟩ := hC v₀ hv₀; have hv₀V := (mem_litVecs.mp (mem_filter.mp hv₀).1).1
  have hVT2 : (V.filter fun v ↦ vecSupp v = T).card ≤ 2 :=
    (card_le_card fun w hw ↦ by
      obtain ⟨hwV, hws⟩ := mem_filter.mp hw
      have hsing : vecSupp v₀ ∩ vecSupp w = {a} := inter_eq_singleton_of_triple
        (by rw [hs₀]; ext y; simp; tauto) (hws ▸ haT) (hws ▸ hiT)
        (fun h ↦ (mem_sdiff.mp hx₀S).2 (mem_insert_of_mem (hws ▸ h)))
      have := sign_neg_of_inter_vecSupp_eq_singleton hV hv₀V hwV hsing
      exact mem_filter.mpr ⟨hwV, hws, by omega⟩).trans
      (card_filter_vecSupp_eq_and_coord_le_two hV T haT (-v₀ a))
  exact ⟨by omega, by omega⟩

private theorem large_triangle_star_c {n : ℕ} {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    {i c : Fin n} {s : Bool} {T : Finset (Fin n)} (htri : litKind V (i, s) = .triangle T)
    (h5 : 5 ≤ (litVecs V (i, s)).card) (hcQ : c ∉ insert i T) (hst : litKind V (i, !s) = .star c)
    (hUnivLT : UnivLT n) :
    (V.card + 2 * emptyCoordCount V + 4 ≤ 4 * n) ∧
    ((V.filter fun v ↦ ¬ vecSupp v ⊆ univ \ T).card ≤ 10 ∨
      V.card + 2 * emptyCoordCount V + 8 ≤ 4 * n) := by
  classical
  obtain ⟨hQc, hTne, _, hnotS_mem⟩ := large_triangle_struct hV htri h5
  obtain ⟨hTc, hiT, _, _, h6⟩ := litKind_triangle_spec hV htri
  obtain ⟨hne_ns, hci, _, hc_mem⟩ := litKind_star_spec hst
  set Q := insert i T; set S₃ := univ \ T
  set V_cT := (litVecs V (i, !s)).filter fun v ↦ (vecSupp v ∩ T).Nonempty
  have hS₃card : S₃.card + 3 = n := by rw [← hTc]; exact card_univ_sdiff
  have hVout_le : (V.filter fun v ↦ ¬ vecSupp v ⊆ S₃).card ≤
      6 + V_cT.card + (V.filter fun v ↦ vecSupp v = T).card := by
    have hle := card_le_union3 (show (V.filter fun v ↦ ¬ vecSupp v ⊆ S₃) ⊆
        litVecs V (i, s) ∪ V_cT ∪ V.filter (fun v ↦ vecSupp v = T) from fun v hv ↦ by
      obtain ⟨hvV, hnotS₃⟩ := mem_filter.mp hv
      have hnotS : ¬ vecSupp v ⊆ univ \ Q := fun h ↦ hnotS₃ (h.trans fun y hy ↦
        mem_sdiff.mpr ⟨mem_univ y, fun hyT ↦ (mem_sdiff.mp hy).2 (mem_insert_of_mem hyT)⟩)
      rcases hnotS_mem v hvV hnotS with h | h | h
      · exact mem_union_left _ (mem_union_left _ h)
      · rw [subset_iff] at hnotS₃; push Not at hnotS₃; obtain ⟨y, hyv, hyS₃⟩ := hnotS₃
        exact mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨h, y, mem_inter.mpr ⟨hyv, by simpa [S₃] using hyS₃⟩⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hvV, h⟩))
    omega
  have hVcT_supp : ∀ v ∈ V_cT, ∃ x ∈ T, vecSupp v = {i, c, x} := fun v hv ↦ by
    obtain ⟨hlv, ⟨y, hy⟩⟩ := mem_filter.mp hv; obtain ⟨hvV, hvi⟩ := mem_litVecs.mp hlv
    obtain ⟨_, _, _, _, hs⟩ := exists_third_of_three (card_vecSupp_eq_three hV hvV) hci.symm
      (mem_vecSupp.mpr (hvi ▸ litSign_ne_zero (!s))) (hc_mem v hlv)
    rw [mem_inter, hs] at hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy.1 with rfl | rfl | rfl
    exacts [absurd hy.2 hiT, absurd (mem_insert_of_mem hy.2) hcQ, ⟨y, hy.2, hs⟩]
  have hVcT_sing : ∀ v ∈ V_cT, ∀ x ∈ T, vecSupp v = {i, c, x} →
      ∀ w ∈ V.filter (fun w ↦ vecSupp w = T), w x = -v x := fun v hv x hxT hs w hw ↦ by
    obtain ⟨hwV, hws⟩ := mem_filter.mp hw
    have hsing : vecSupp v ∩ vecSupp w = {x} := inter_eq_singleton_of_triple
      (by rw [hs]; ext y; simp; tauto) (hws ▸ hxT) (hws ▸ hiT)
      (fun h ↦ hcQ (mem_insert_of_mem (hws ▸ h)))
    have := sign_neg_of_inter_vecSupp_eq_singleton hV
      (mem_litVecs.mp (mem_filter.mp hv).1).1 hwV hsing
    omega
  have := (card_filter_add_card_filter_not (s := V) (fun v ↦ vecSupp v ⊆ S₃)).symm
  by_cases h2same : ∃ x ∈ T, 2 ≤ (V_cT.filter fun v ↦ x ∈ vecSupp v).card
  · obtain ⟨x, hxT, hx2⟩ := h2same; set S₅ := univ \ insert c Q
    have hS₅card : S₅.card + 5 = n := by
      rw [← (by rw [card_insert_of_notMem hcQ, hQc] : (insert c Q).card = 5)]; exact card_univ_sdiff
    obtain ⟨v₁, hv₁, v₂, hv₂, hne12⟩ :=
      one_lt_card.mp (by omega : 1 < (V_cT.filter fun v ↦ x ∈ vecSupp v).card)
    have hsupp_v : ∀ {v}, v ∈ V_cT.filter (fun v ↦ x ∈ vecSupp v) →
        v ∈ V ∧ vecSupp v = {i, c, x} ∧ v i = litSign (!s) := fun {v} hv ↦ by
      obtain ⟨hvC, hxv⟩ := mem_filter.mp hv; obtain ⟨y, _, hs⟩ := hVcT_supp v hvC
      rw [hs] at hxv; simp only [mem_insert, mem_singleton] at hxv
      have hxy : x = y := by
        rcases hxv with rfl | rfl | rfl
        exacts [absurd hxT hiT, absurd (mem_insert_of_mem hxT) hcQ, rfl]
      exact ⟨(mem_litVecs.mp (mem_filter.mp hvC).1).1, hxy ▸ hs,
        (mem_litVecs.mp (mem_filter.mp hvC).1).2⟩
    obtain ⟨hv₁V, hs₁, hi₁⟩ := hsupp_v hv₁; obtain ⟨hv₂V, hs₂, hi₂⟩ := hsupp_v hv₂
    have hnegx := neg_of_vecSupp_eq_of_coord_eq_of_ne hV hv₁V hv₂V hne12 hs₁ hs₂
      (by simp) (hi₁.trans hi₂.symm) (by simp) (fun h ↦ hiT (h ▸ hxT))
    have hnegc := neg_of_vecSupp_eq_of_coord_eq_of_ne hV hv₁V hv₂V hne12 hs₁ hs₂
      (by simp) (hi₁.trans hi₂.symm) (by simp) hci
    have hVT0 : (V.filter fun w ↦ vecSupp w = T) = ∅ := filter_eq_empty_iff.mpr fun w hw hws ↦ by
      have e1 := hVcT_sing v₁ (mem_filter.mp hv₁).1 x hxT hs₁ w (mem_filter.mpr ⟨hw, hws⟩)
      have e2 := hVcT_sing v₂ (mem_filter.mp hv₂).1 x hxT hs₂ w (mem_filter.mpr ⟨hw, hws⟩)
      have := mem_vecSupp.mp (show x ∈ vecSupp v₁ by rw [hs₁]; simp); omega
    have hVcT6 : V_cT.card ≤ 6 := (card_le_card (show V_cT ⊆ T.biUnion fun y ↦ V.filter fun v ↦
        vecSupp v = {i, c, y} ∧ v i = litSign (!s) from fun v hv ↦ by
      obtain ⟨y, hyT, hsy⟩ := hVcT_supp v hv
      exact mem_biUnion.mpr ⟨y, hyT, mem_filter.mpr ⟨(mem_litVecs.mp (mem_filter.mp hv).1).1, hsy,
        (mem_litVecs.mp (mem_filter.mp hv).1).2⟩⟩)).trans (card_biUnion_le.trans
        ((sum_le_sum fun y _ ↦ card_filter_vecSupp_eq_and_coord_le_two hV _ (by simp) _).trans
          (by simp [hTc])))
    rw [hVT0, card_empty] at hVout_le
    have hS₃_c_imp_i : ∀ w ∈ V.filter (fun v ↦ vecSupp v ⊆ S₃), c ∈ vecSupp w → i ∈ vecSupp w :=
      fun w hw hcw ↦ by_contra fun hiw ↦ by
        have hsing : ∀ {v}, vecSupp v = {i, c, x} → vecSupp v ∩ vecSupp w = {c} := fun hsv ↦
          inter_eq_singleton_of_triple (by rw [hsv]; ext y; simp; tauto) hcw hiw
            (fun h ↦ (mem_sdiff.mp ((mem_filter.mp hw).2 h)).2 hxT)
        have e1 := sign_neg_of_inter_vecSupp_eq_singleton hV hv₁V (mem_filter.mp hw).1 (hsing hs₁)
        have e2 := sign_neg_of_inter_vecSupp_eq_singleton hV hv₂V (mem_filter.mp hw).1 (hsing hs₂)
        have := mem_vecSupp.mp (show c ∈ vecSupp v₁ by rw [hs₁]; simp); omega
    set C₅ := (V.filter fun v ↦ vecSupp v ⊆ S₃).filter fun w ↦ i ∈ vecSupp w
    have hC₅ : ∀ w ∈ C₅, w i = litSign (!s) ∧ ∃ z ∈ S₅, vecSupp w = {i, c, z} := fun w hw ↦ by
      obtain ⟨hwS₃, hiw⟩ := mem_filter.mp hw
      have hwi := val_eq_neg_litSign_of_empty (hV.subset (filter_subset _ _)) hwS₃ hiw
        (large_triangle_hemp_S3 hV htri)
      obtain ⟨z, hzi, hzc, hzw, hs⟩ := exists_third_of_three
        (card_vecSupp_eq_three hV (mem_filter.mp hwS₃).1) hci.symm hiw
        (hc_mem w (mem_litVecs.mpr ⟨(mem_filter.mp hwS₃).1, hwi⟩))
      exact ⟨hwi, z, mem_sdiff.mpr ⟨mem_univ z, fun h ↦ by
        simp only [Q, mem_insert] at h; rcases h with h | h | h
        exacts [hzc h, hzi h, (mem_sdiff.mp ((mem_filter.mp hwS₃).2 hzw)).2 h]⟩, hs⟩
    have hS₃_split : (V.filter fun v ↦ vecSupp v ⊆ S₃).card ≤
        C₅.card + (V.filter fun v ↦ vecSupp v ⊆ S₅).card := (card_le_card fun w hw ↦ by
      by_cases hiw : i ∈ vecSupp w; · exact mem_union_left _ (mem_filter.mpr ⟨hw, hiw⟩)
      · refine mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, fun y hy ↦
          mem_sdiff.mpr ⟨mem_univ y, fun hy5 ↦ ?_⟩⟩)
        simp only [Q, mem_insert] at hy5; rcases hy5 with hyc | hyi | hyT
        exacts [hiw (hS₃_c_imp_i w hw (hyc ▸ hy)), hiw (hyi ▸ hy),
          (mem_sdiff.mp ((mem_filter.mp hw).2 hy)).2 hyT]).trans (card_union_le _ _)
    have heV_eq : emptyCoordCount V = (S₅.filter fun z ↦ ∃ b, litVecs V (z, b) = ∅).card :=
      emptyCoord_eq_sdiff fun z hz5 ↦ by
        simp only [Q, mem_insert] at hz5; rcases hz5 with rfl | rfl | hzT
        · obtain ⟨b₁, hb₁⟩ := val_eq_litSign hV hv₁V (show z ∈ vecSupp v₁ by rw [hs₁]; simp)
          exact not_empty_of_both_nonempty ⟨v₁, mem_litVecs.mpr ⟨hv₁V, hb₁⟩⟩
            ⟨v₂, mem_litVecs.mpr ⟨hv₂V, by dsimp only; rw [litSign_not]; omega⟩⟩
        · exact not_empty_of_both_nonempty (card_pos.mp (by omega)) hne_ns
        · exact fun ⟨b, hb⟩ ↦ absurd hb (ne_empty_iff_nonempty.mpr (hTne z hzT b))
    have := peel_fixed_pair_cross hV hNoCore hUnivLT (C := C₅) (S := S₅) (by omega)
      (fun w hw ↦ (mem_filter.mp (mem_filter.mp hw).1).1) (by simp [S₅, Q]) (by simp [S₅])
      (litSign (!s)) hC₅
    exact ⟨by omega, Or.inr (by omega)⟩
  · push Not at h2same
    have hVcT_le3 : V_cT.card ≤ 3 := (card_le_card (show V_cT ⊆ T.biUnion fun x ↦
        V_cT.filter fun v ↦ x ∈ vecSupp v from fun v hv ↦ by
      obtain ⟨x, hxT, hs⟩ := hVcT_supp v hv
      exact mem_biUnion.mpr ⟨x, hxT, mem_filter.mpr ⟨hv, by rw [hs]; simp⟩⟩)).trans
      (card_biUnion_le.trans ((sum_le_sum (g := fun _ ↦ 1) fun x hx ↦ by
        have := h2same x hx; omega).trans (by simp [hTc])))
    have hVT_VcT : V_cT.card + (V.filter fun w ↦ vecSupp w = T).card ≤ 4 := by
      by_cases hc0 : V_cT.card = 0; · have := card_filter_vecSupp_eq_le_four hV T; omega
      by_cases hc1 : V_cT.card = 1
      · obtain ⟨v₁, hv₁⟩ := card_pos.mp (by omega : 0 < V_cT.card)
        obtain ⟨x₁, hx₁T, hs₁⟩ := hVcT_supp v₁ hv₁
        have := (card_le_card fun w hw ↦ mem_filter.mpr ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2,
          hVcT_sing v₁ hv₁ x₁ hx₁T hs₁ w hw⟩).trans
          (card_filter_vecSupp_eq_and_coord_le_two hV T hx₁T (-v₁ x₁)); omega
      · obtain ⟨v₁, hv₁, v₂, hv₂, hne12⟩ := one_lt_card.mp (by omega : 1 < V_cT.card)
        obtain ⟨x₁, hx₁T, hs₁⟩ := hVcT_supp v₁ hv₁; obtain ⟨x₂, hx₂T, hs₂⟩ := hVcT_supp v₂ hv₂
        have hx12 : x₁ ≠ x₂ := fun h ↦ by
          subst h
          have := (card_pair hne12).symm.trans_le (card_le_card (show ({v₁, v₂} : Finset _) ⊆
            V_cT.filter fun v ↦ x₁ ∈ vecSupp v from fun v hv ↦ by
              simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl
              exacts [mem_filter.mpr ⟨hv₁, by rw [hs₁]; simp⟩,
                mem_filter.mpr ⟨hv₂, by rw [hs₂]; simp⟩]))
          have := h2same x₁ hx₁T; omega
        have := (card_le_card fun w hw ↦ mem_filter.mpr ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2,
          hVcT_sing v₁ hv₁ x₁ hx₁T hs₁ w hw, hVcT_sing v₂ hv₂ x₂ hx₂T hs₂ w hw⟩).trans
          (card_filter_vecSupp_eq_and_two_coords_le_one hV T hx12 hx₁T hx₂T _ _); omega
    have hVout10 : (V.filter fun v ↦ ¬ vecSupp v ⊆ S₃).card ≤ 10 := by omega
    have := universal_restrict_of_no_threeCore hV hNoCore hUnivLT (S := S₃) (by omega)
    have he_le : emptyCoordCount V + 1 ≤
        (S₃.filter fun z ↦ ∃ b, litVecs (V.filter fun v ↦ vecSupp v ⊆ S₃) (z, b) = ∅).card := by
      rw [emptyCoordCount_def]; set E1 := univ.filter fun z : Fin n ↦ ∃ b, litVecs V (z, b) = ∅
      have hiE1 : i ∉ E1 := fun hi' ↦
        not_empty_of_both_nonempty (card_pos.mp (by omega)) hne_ns (mem_filter.mp hi').2
      rw [← card_insert_of_notMem hiE1]
      exact card_le_card fun z hz ↦ by
        simp only [mem_insert] at hz; rcases hz with rfl | hzE1
        · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hiT⟩, ⟨s,
          large_triangle_hemp_S3 hV htri⟩⟩
        · obtain ⟨b, hb⟩ := (mem_filter.mp hzE1).2
          have hzT : z ∉ T := fun hzT ↦ absurd hb (ne_empty_iff_nonempty.mpr (hTne z hzT b))
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, hzT⟩,
            ⟨b, litVecs_empty_of_subset (filter_subset _ _) hb⟩⟩
    exact ⟨by omega, Or.inl hVout10⟩

/-- Universal linear bound `V.card + 2 * emptyCoordCount V ≤ 4 * n` in the presence of a large
triangle literal in a zero-`3`-core CKR family. -/
theorem peel_large_triangle_universal {n : ℕ}
    {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    {i : Fin n} {s : Bool} {T : Finset (Fin n)}
    (htri : litKind V (i, s) = .triangle T) (h5 : 5 ≤ (litVecs V (i, s)).card)
    (hUnivLT : ∀ m < n, ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (∀ A, ¬ IsThreeCore W A) → W.card + 2 * emptyCoordCount W ≤ 4 * m) :
    V.card + 2 * emptyCoordCount V ≤ 4 * n := by
  classical
  obtain ⟨hQc, hTne, _, _⟩ := large_triangle_struct hV htri h5
  set Q := insert i T; set S := univ \ Q
  have hScard : S.card + 4 = n := by rw [← hQc]; exact card_univ_sdiff
  cases hk : litKind V (i, !s) with
  | empty => have := large_triangle_empty_bound hV hNoCore htri h5 hk hUnivLT; omega
  | triangle T' =>
    have : (V.filter fun v ↦ ¬ vecSupp v ⊆ S).card ≤ 16 :=
      large_triangle_out_le_sixteen_of_tri hV htri h5 hk
    have := (card_filter_add_card_filter_not (s := V) (fun v ↦ vecSupp v ⊆ S)).symm
    have := universal_restrict_of_no_threeCore hV hNoCore hUnivLT (S := S) (by omega)
    have hne_ns : (litVecs V (i, !s)).Nonempty := ne_empty_iff_nonempty.mp fun h0 ↦
      absurd (hk.symm.trans ((litKind_empty_iff hV).mpr h0)) (by simp)
    have he_le : emptyCoordCount V ≤
        (S.filter fun z ↦ ∃ b, litVecs (V.filter fun v ↦ vecSupp v ⊆ S) (z, b) = ∅).card := by
      rw [emptyCoordCount_def]; refine card_le_card fun z hz ↦ ?_; have hex := (mem_filter.mp hz).2
      have hzQ : z ∉ Q := fun hzQ ↦ by
        rcases (by simpa [Q] using hzQ : z = i ∨ z ∈ T) with rfl | hzT
        · exact not_empty_of_both_nonempty (card_pos.mp (by omega)) hne_ns hex
        · obtain ⟨b, hb⟩ := hex; exact absurd hb (ne_empty_iff_nonempty.mpr (hTne z hzT b))
      obtain ⟨b, hb⟩ := hex
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, hzQ⟩, ⟨b,
        litVecs_empty_of_subset (filter_subset _ _) hb⟩⟩
    omega
  | star c =>
    by_cases hcT : c ∈ T; · exact (large_triangle_star_a hV hNoCore htri h5 hcT hk hUnivLT).1
    · have hcQ : c ∉ Q := fun h ↦
        (by simpa [Q] using h : c = i ∨ c ∈ T).elim (fun h ↦ (litKind_star_mem_vecSupp hk).1 h) hcT
      have := (large_triangle_star_c hV hNoCore htri h5 hcQ hk hUnivLT).1; omega

/-- Full `ckrFormula` and `n = 8` empty-literal bound in the presence of a large triangle literal
in a zero-`3`-core CKR family. -/
theorem peel_large_triangle_ckr {n : ℕ} (hn : 5 ≤ n)
    {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    {i : Fin n} {s : Bool} {T : Finset (Fin n)}
    (htri : litKind V (i, s) = .triangle T) (h5 : 5 ≤ (litVecs V (i, s)).card)
    (hIH : ∀ m, 1 ≤ m → m < n →
      (∀ W : Finset (Fin m → ℤ), IsCKRFamily W → (W.card : ℤ) ≤ ckrFormula m) ∧
      (m = 8 → ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
        (∃ l₀, litVecs W l₀ = ∅) → W.card ≤ 28))
    (hUniv : ∀ m ≤ n, ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (∀ A, ¬ IsThreeCore W A) → W.card + 2 * emptyCoordCount W ≤ 4 * m) :
    (V.card : ℤ) ≤ ckrFormula n ∧ (n = 8 → (∃ l₀, litVecs V l₀ = ∅) → V.card ≤ 28) := by
  classical
  have hUnivLT : UnivLT n := fun m hm ↦ hUniv m (le_of_lt hm)
  cases hk : litKind V (i, !s) with
  | empty => exact peel_large_triangle_of_small_Q_union_cross hn hV htri h5 hIH (Or.inl hk)
  | triangle T' =>
    exact peel_large_triangle_of_small_Q_union_cross hn hV htri h5 hIH (Or.inr (Or.inl ⟨T', hk⟩))
  | star c =>
    by_cases hcT : c ∈ T
    · by_cases hcross : ∃ v ∈ litVecs V (i, !s), ¬ vecSupp v ⊆ insert i T
      · have hst_a := (large_triangle_star_a hV hNoCore htri h5 hcT hk hUnivLT).2
          (by obtain ⟨v, hv, hnot⟩ := hcross; exact ⟨v, mem_filter.mpr ⟨hv, hnot⟩⟩)
        set Q := insert i T; set S := univ \ Q
        have hQc : Q.card = 4 := (large_triangle_struct hV htri h5).1
        have hScard : S.card = n - 4 := by have : S.card + Q.card = n := card_univ_sdiff; omega
        refine ⟨?_, fun hn8 _ ↦ by have := hst_a.1; omega⟩
        by_cases h4 : ((litVecs V (i, !s)).filter fun v ↦ ¬ vecSupp v ⊆ Q).card ≤ 4
        · obtain ⟨W, hW, hWc⟩ := restrict_isCKRFamily hV hScard
          have := (hIH (n - 4) (by omega) (by omega)).1 W hW
          have := ckrFormula_add_sixteen_le hn; have := hst_a.2; omega
        · have := four_mul_sub_eight_le_ckrFormula n; have := hst_a.1; omega
      · push Not at hcross
        exact peel_large_triangle_of_small_Q_union_cross hn hV htri h5 hIH (Or.inr (Or.inr ⟨c, hcT,
          hk, hcross⟩))
    · have hcQ : c ∉ insert i T := fun h ↦
        (by simpa using h : c = i ∨ c ∈ T).elim (fun h ↦ (litKind_star_mem_vecSupp hk).1 h) hcT
      rcases (large_triangle_star_c hV hNoCore htri h5 hcQ hk hUnivLT).2 with h10 | h8
      · set S₃ := univ \ T
        have hTc := (litKind_triangle_spec hV htri).1; have hiT :=
          (litKind_triangle_spec hV htri).2.1
        have hS₃card : S₃.card = n - 3 := by have : S₃.card + T.card = n := card_univ_sdiff; omega
        have := (card_filter_add_card_filter_not (s := V) (fun v ↦ vecSupp v ⊆ S₃)).symm
        obtain ⟨W, l₁, hW, hWc, hWe⟩ := restrict_isCKRFamily_of_empty_lit
          (V := V.filter fun v ↦ vecSupp v ⊆ S₃) (hV.subset (filter_subset _ _))
          (S := S₃) hS₃card (l₀ :=
            (i, s)) (mem_sdiff.mpr ⟨mem_univ i, hiT⟩) (large_triangle_hemp_S3 hV htri)
        rw [filter_true_of_mem fun _ hv ↦ (mem_filter.mp hv).2] at hWc
        refine ⟨?_, fun hn8 _ ↦ by
          subst hn8; have := (hIH 5 (by omega) (by omega)).1 W hW
          have : ckrFormula 5 = 16 := by rw [ckrFormula_def]; decide
          omega⟩
        by_cases hn5 : n = 5
        · subst hn5; have : W.card = 0 := by rw [eq_empty_of_le_two hW (by omega), card_empty]
          have : ckrFormula 5 = 16 := by rw [ckrFormula_def]; decide
          omega
        by_cases hn7 : n = 7
        · subst hn7; have := card_le_ten_of_fin_four_empty_lit hW hWe
          have : ckrFormula 7 = 20 := by rw [ckrFormula_def]; decide
          omega
        by_cases hn11 : n = 11
        · subst hn11; have := (hIH 8 (by omega) (by omega)).2 rfl W hW ⟨l₁, hWe⟩
          have : ckrFormula 11 = 38 := by rw [ckrFormula_def]; decide
          omega
        · have := (hIH (n - 3) (by omega) (by omega)).1 W hW
          have := ckrFormula_add_ten_le (by omega) hn7 hn11; omega
      · have := four_mul_sub_eight_le_ckrFormula n
        exact ⟨by omega, fun hn8 _ ↦ by omega⟩

/-- Single-`3`-core residual bound when the zero-`3`-core residual family `W` contains a large
triangle literal whose opposite literal does not split cleanly inside `insert i T`. -/
theorem peel_large_triangle_one_core_rest {n n0 n1 n2 m : ℕ}
    (hsplit : 3 + n0 + n1 + n2 = n) (hn1 : 1 ≤ n1) (hm : m = n0 + n1)
    {W : Finset (Fin m → ℤ)} (hW : IsCKRFamily W) (hNoCore : ∀ A, ¬ IsThreeCore W A)
    {Z1 : Finset (Fin m)} (hZ1c : Z1.card = n1)
    (hZ1e : ∀ z ∈ Z1, ∃ b, litVecs W (z, b) = ∅)
    {i : Fin m} {s : Bool} {T : Finset (Fin m)}
    (htri : litKind W (i, s) = .triangle T) (h5 : 5 ≤ (litVecs W (i, s)).card)
    (hUnivLT : ∀ m' < m, ∀ W' : Finset (Fin m' → ℤ), IsCKRFamily W' →
      (∀ A, ¬ IsThreeCore W' A) → W'.card + 2 * emptyCoordCount W' ≤ 4 * m')
    (hnot_split : (∀ T', litKind W (i, !s) ≠ .triangle T') ∧
      (∀ a ∈ T, litKind W (i, !s) = .star a →
        ∃ v ∈ litVecs W (i, !s), ¬ vecSupp v ⊆ insert i T)) :
    ((4 + 3 * n1 + 3 * n2 + W.card : ℕ) : ℤ) ≤ ckrFormula n ∧
      (n = 8 → 4 + 3 * n1 + 3 * n2 + W.card ≤ 28) := by
  classical
  obtain ⟨_, hTne, _, _⟩ := large_triangle_struct hW htri h5
  have hTc := (litKind_triangle_spec hW htri).1
  have hn1_le : n1 ≤ emptyCoordCount W := by
    rw [emptyCoordCount_def, ← hZ1c]; exact card_le_card fun z hz ↦ mem_filter.mpr ⟨mem_univ z,
      hZ1e z hz⟩
  have hn0_ge3 : 3 ≤ n0 := by
    have hdisj : Disjoint Z1 T := disjoint_left.mpr fun z hzZ hzT ↦ by
      obtain ⟨b, hb⟩ := hZ1e z hzZ; exact absurd hb (ne_empty_iff_nonempty.mpr (hTne z hzT b))
    have hle : (Z1 ∪ T).card ≤ m := (card_le_univ _).trans (by simp)
    rw [card_union_of_disjoint hdisj, hZ1c, hTc] at hle; omega
  have hslack4 : W.card + 2 * emptyCoordCount W + 4 ≤ 4 * m := by
    cases hk : litKind W (i, !s) with
    | empty => exact large_triangle_empty_bound hW hNoCore htri h5 hk hUnivLT
    | triangle T' => exact absurd hk (hnot_split.1 T')
    | star c =>
      by_cases hcT : c ∈ T
      · obtain ⟨v, hv, hnotQ⟩ := hnot_split.2 c hcT hk
        have hst_a := (large_triangle_star_a hW hNoCore htri h5 hcT hk hUnivLT).2 ⟨v,
          mem_filter.mpr ⟨hv, hnotQ⟩⟩
        have : 1 ≤ ((litVecs W (i, !s)).filter fun v ↦ ¬ vecSupp v ⊆ insert i T).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hnotQ⟩⟩
        have := hst_a.1; omega
      · have hcQ : c ∉ insert i T := fun h ↦
          (by simpa using h : c = i ∨ c ∈ T).elim (fun h ↦ (litKind_star_mem_vecSupp hk).1 h) hcT
        exact (large_triangle_star_c hW hNoCore htri h5 hcQ hk hUnivLT).1
  have h5n : 4 + 3 * n1 + 3 * n2 + W.card + 18 ≤ 5 * n := by omega
  have hn7 : 7 ≤ n := by omega
  refine ⟨?_, fun hn8 ↦ by omega⟩; rw [ckrFormula_def]; split_ifs <;> omega

/-! ## Standard-Cycle and Multiple-Three-Core Peeling -/

/-- Peeling a standard `2`-cycle component `C` (a nonempty `2`-regular closed set of `2`-cycles)
in a zero-`3`-core CKR family gives `V.card + 12 ≤ 4 * n`, the full `ckrFormula` bound, and
`V.card ≤ 28` for `n = 8`. -/
theorem peel_std_cycle {n : ℕ} {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    {C : Finset (Fin n)} (hCne : C.Nonempty)
    (hC : ∀ a ∈ C, ∃ c₁ c₂ : Fin n, ∃ s₁ s₂ : Bool,
      c₁ ∈ C ∧ c₂ ∈ C ∧ c₁ ≠ c₂ ∧
      IsTwoCycle V (a, true) (c₁, s₁) ∧ IsTwoCycle V (a, false) (c₂, s₂))
    (hUnivLT : ∀ m < n, ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (∀ A, ¬ IsThreeCore W A) → W.card + 2 * emptyCoordCount W ≤ 4 * m) :
    V.card + 12 ≤ 4 * n ∧ ((V.card : ℤ) ≤ ckrFormula n ∧ (n = 8 → V.card ≤ 28)) := by
  classical
  have hinj_st : ∀ {a b c : Fin n} {s}, litKind V (a, s) = .star b →
      litKind V (a, s) = .star c → b = c := fun h1 h2 ↦ LitKind.star.inj (h1.symm.trans h2)
  have hno_tri : ∀ {x y w : Fin n}, x ≠ y → x ≠ w → y ≠ w →
      (∃ s t, IsTwoCycle V (x, s) (y, t)) → (∃ s t, IsTwoCycle V (y, s) (w, t)) →
      (∃ s t, IsTwoCycle V (w, s) (x, t)) → False := by
    intro x y w hxy hxw hyw ⟨sx, ty, h1⟩ ⟨sy, tw, h2⟩ ⟨sw, tx, h3⟩
    have hstep : ∀ {a b c : Fin n} {sa tb sc ta} {A : Finset (Fin n)}, b ∈ A → c ∈ A → b ≠ c →
        IsTwoCycle V (a, sa) (b, tb) → IsTwoCycle V (a, ta) (c, sc) →
        ∃ d₁ d₂ s₁ s₂, d₁ ∈ A ∧ d₂ ∈ A ∧ d₁ ≠ d₂ ∧
          IsTwoCycle V (a, true) (d₁, s₁) ∧ IsTwoCycle V (a, false) (d₂, s₂) := by
      intro a b c sa tb sc ta A hb hc hbc hab hac; cases sa <;> cases ta
      · exact absurd (hinj_st (isTwoCycle_iff.mp hab).1 (isTwoCycle_iff.mp hac).1) hbc
      · exact ⟨c, b, sc, tb, hc, hb, hbc.symm, hac, hab⟩
      · exact ⟨b, c, tb, sc, hb, hc, hbc, hab, hac⟩
      · exact absurd (hinj_st (isTwoCycle_iff.mp hab).1 (isTwoCycle_iff.mp hac).1) hbc
    refine hNoCore {x, y, w} (isThreeCore_iff.mpr ⟨by
      rw [card_insert_of_notMem (by simp [hxy, hxw]), card_pair hyw], fun u hu ↦ by
      simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl
      exacts [hstep (by simp) (by simp) hyw h1 h3.symm,
        hstep (by simp) (by simp) hxw.symm h2 h1.symm,
        hstep (by simp) (by simp) hxy h3 h2.symm]⟩)
  have hC4 : 4 ≤ C.card := by
    obtain ⟨a₀, ha₀⟩ := hCne; obtain ⟨c₁, c₂, _, _, hc₁C, hc₂C, hc₁₂, h1c, h2c⟩ := hC a₀ ha₀
    have h3 : 3 ≤ C.card := (by rw [card_insert_of_notMem (by simp [h1c.fst_ne, h2c.fst_ne]),
      card_pair hc₁₂] : ({a₀, c₁, c₂} : Finset _).card = 3) ▸ card_le_card fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    by_contra hlt; exact hNoCore C (isThreeCore_iff.mpr ⟨by omega, hC⟩)
  have hnb : ∀ {a}, a ∈ C → ∀ s, ∃ c ∈ C, ∃ s', IsTwoCycle V (a, s) (c, s') := fun ha s ↦ by
    obtain ⟨c₁, c₂, s₁, s₂, hc₁, hc₂, _, h1, h2⟩ := hC _ ha
    cases s; exacts [⟨c₂, hc₂, s₂, h2⟩, ⟨c₁, hc₁, s₁, h1⟩]
  have huniq_lit : ∀ {a}, a ∈ C → ∀ {c : Fin n} {b₁ b₂ : Bool},
      litKind V (a, b₁) = .star c → litKind V (a, b₂) = .star c → b₁ = b₂ := by
    intro a ha c b₁ b₂ h1 h2; obtain ⟨_, _, _, _, _, _, hc₁₂, hc1, hc2⟩ := hC a ha
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd ((hinj_st h2 (isTwoCycle_iff.mp hc1).1).symm.trans
        (hinj_st h1 (isTwoCycle_iff.mp hc2).1)) hc₁₂
    · exact absurd ((hinj_st h1 (isTwoCycle_iff.mp hc1).1).symm.trans
        (hinj_st h2 (isTwoCycle_iff.mp hc2).1)) hc₁₂
    · rfl
  set S := univ \ C; have hScard : S.card + C.card = n := card_univ_sdiff
  set V_in := V.filter fun v ↦ vecSupp v ⊆ C
  set V_cross := V.filter fun v ↦ ¬ vecSupp v ⊆ C ∧ ¬ vecSupp v ⊆ S
  have hV_split : V.card ≤ V_in.card + V_cross.card + (V.filter fun v ↦ vecSupp v ⊆ S).card :=
    card_le_union3 fun v hv ↦ by
      by_cases h1 : vecSupp v ⊆ C
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv, h1⟩))
      · by_cases h2 : vecSupp v ⊆ S; · exact mem_union_right _ (mem_filter.mpr ⟨hv, h2⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv, h1, h2⟩))
  have hVin_le : V_in.card ≤ C.card := by
    let F : Fin n → Finset (Fin n → ℤ) := fun a ↦ V_in.filter fun v ↦ a ∈ vecSupp v ∧
      ∀ b ∈ (vecSupp v).erase a, ∃ s t, v b = litSign s ∧ IsTwoCycle V (b, s) (a, t)
    have hF1 : ∀ a ∈ C, (F a).card ≤ 1 := fun a ha ↦ by
      obtain ⟨c₁, c₂, s₁, s₂, hc₁C, hc₂C, hc₁₂, hc1, hc2⟩ := hC a ha
      have hdet : ∀ v ∈ F a, vecSupp v = {a, c₁, c₂} ∧ v c₁ = litSign s₁ ∧ v c₂ = litSign s₂ := by
        intro v hv; obtain ⟨hvin, hav, hboth⟩ := mem_filter.mp hv
        obtain ⟨b, d, hbd, her⟩ := card_eq_two.mp
          (by rw [card_erase_of_mem hav, card_vecSupp_eq_three hV (mem_filter.mp hvin).1])
        obtain ⟨sb, tb, hvb, htb⟩ := hboth b (her ▸ by simp)
        obtain ⟨sd, td, hvd, htd⟩ := hboth d (her ▸ by simp)
        have hsupp : vecSupp v = {a, b, d} := by rw [← insert_erase hav, her]
        have hmt : ∀ {x : Fin n} {sx tx}, IsTwoCycle V (x, sx) (a, tx) →
            (tx = true → x = c₁ ∧ sx = s₁) ∧ (tx = false → x = c₂ ∧ sx = s₂) := fun htc ↦
          ⟨by rintro rfl; obtain rfl := hinj_st (isTwoCycle_iff.mp htc).2 (isTwoCycle_iff.mp hc1).1
              exact ⟨rfl, huniq_lit hc₁C (isTwoCycle_iff.mp htc).1 (isTwoCycle_iff.mp hc1).2⟩,
           by rintro rfl; obtain rfl := hinj_st (isTwoCycle_iff.mp htc).2 (isTwoCycle_iff.mp hc2).1
              exact ⟨rfl, huniq_lit hc₂C (isTwoCycle_iff.mp htc).1 (isTwoCycle_iff.mp hc2).2⟩⟩
        have hne_t : tb ≠ td := fun h ↦ hbd (hinj_st (h ▸ (isTwoCycle_iff.mp htb).2)
          (isTwoCycle_iff.mp htd).2)
        cases tb <;> cases td
        · exact absurd rfl hne_t
        · obtain ⟨rfl, rfl⟩ := (hmt htb).2 rfl; obtain ⟨rfl, rfl⟩ := (hmt htd).1 rfl
          exact ⟨by rw [hsupp, pair_comm], hvd, hvb⟩
        · obtain ⟨rfl, rfl⟩ := (hmt htb).1 rfl; obtain ⟨rfl, rfl⟩ := (hmt htd).2 rfl
          exact ⟨hsupp, hvb, hvd⟩
        · exact absurd rfl hne_t
      refine card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
      obtain ⟨hs₁, h1a, h1b⟩ := hdet v₁ hv₁; obtain ⟨hs₂, h2a, h2b⟩ := hdet v₂ hv₂
      exact eq_of_vecSupp_eq_of_eq_on_two hV (mem_filter.mp (mem_filter.mp hv₁).1).1
        (mem_filter.mp (mem_filter.mp hv₂).1).1 (hs₁.trans hs₂.symm) hc₁₂
        (by rw [hs₁]; simp) (by rw [hs₁]; simp) (h1a.trans h2a.symm) (h1b.trans h2b.symm)
    have hcov : V_in ⊆ C.biUnion F := fun v hv ↦ by
      obtain ⟨hvV, hvC⟩ := mem_filter.mp hv; have h3 := card_vecSupp_eq_three hV hvV
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (vecSupp v).card)
      obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hx, h3]; omega :
        0 < ((vecSupp v).erase x).card)
      obtain ⟨hyx, hyv⟩ := mem_erase.mp hy
      obtain ⟨w, hwx, hwy, hwv, hsupp⟩ := exists_third_of_three h3 hyx.symm hx hyv
      have hmap : ∀ u ∈ vecSupp v, ∃ s t, ∃ c ∈ vecSupp v, c ≠ u ∧
          v u = litSign s ∧ IsTwoCycle V (u, s) (c, t) := fun u huv ↦ by
        obtain ⟨s, hs⟩ := val_eq_litSign hV hvV huv; obtain ⟨c, _, t, htc⟩ := hnb (hvC huv) s
        exact ⟨s, t, c, (litKind_star_mem_vecSupp (isTwoCycle_iff.mp htc).1).2 v
          (mem_litVecs.mpr ⟨hvV, hs⟩), htc.fst_ne.symm, hs, htc⟩
      have hmk : ∀ {a b d : Fin n} {sb tb sd td}, a ∈ vecSupp v → vecSupp v = {a, b, d} →
          v b = litSign sb → v d = litSign sd →
          IsTwoCycle V (b, sb) (a, tb) → IsTwoCycle V (d, sd) (a, td) → v ∈ C.biUnion F :=
        fun ha hs hvb hvd htb htd ↦ mem_biUnion.mpr ⟨_, hvC ha, mem_filter.mpr ⟨hv, ha,
          fun u hu ↦ by
          obtain ⟨hua, huv⟩ :=
            mem_erase.mp hu; rw [hs] at huv; simp only [mem_insert, mem_singleton]
            at huv
          rcases huv with rfl | rfl | rfl
          exacts [absurd rfl hua, ⟨_, _, hvb, htb⟩, ⟨_, _, hvd, htd⟩]⟩⟩
      obtain ⟨sx, tx, cx, hcxv, hcxx, hvx, htcx⟩ := hmap x hx
      obtain ⟨sy, ty, cy, hcyv, hcyy, hvy, htcy⟩ := hmap y hyv
      obtain ⟨sw, tw, cw, hcwv, hcww, hvw, htcw⟩ := hmap w hwv
      rw [hsupp] at hcxv hcyv hcwv; simp only [mem_insert, mem_singleton] at hcxv hcyv hcwv
      rcases hcxv with rfl | rfl | rfl; · exact absurd rfl hcxx
      · rcases hcyv with rfl | rfl | rfl
        · rcases hcwv with rfl | rfl | rfl
          exacts [hmk hx hsupp hvy hvw htcy htcw,
            hmk hyv (by rw [hsupp]; ext u; simp; tauto) hvx hvw htcx htcw, absurd rfl hcww]
        · exact absurd rfl hcyy
        · rcases hcwv with rfl | rfl | rfl
          exacts [False.elim (hno_tri hyx.symm hwx.symm hwy.symm ⟨_, _, htcx⟩ ⟨_, _, htcy⟩
            ⟨_, _, htcw⟩), hmk hyv (by rw [hsupp]; ext u; simp; tauto) hvx hvw htcx htcw,
            absurd rfl hcww]
      · rcases hcyv with rfl | rfl | rfl
        · rcases hcwv with rfl | rfl | rfl
          exacts [hmk hx hsupp hvy hvw htcy htcw,
            False.elim (hno_tri hyx hwy.symm hwx.symm ⟨_, _, htcy⟩ ⟨_, _, htcx⟩ ⟨_, _, htcw⟩),
            absurd rfl hcww]
        · exact absurd rfl hcyy
        · exact hmk hwv (by rw [hsupp]; ext u; simp; tauto) hvx hvy htcx htcy
    exact (card_le_card hcov).trans (card_biUnion_le.trans ((sum_le_sum hF1).trans (by simp)))
  have hcross_struct : ∀ v ∈ V_cross, ∃ z ∈ S, vecSupp v ∩ S = {z} ∧
      ∃ a c : Fin n, a ∈ C ∧ c ∈ C ∧ a ≠ c ∧ vecSupp v = {a, c, z} ∧
        ∃ sa sc, v a = litSign sa ∧ v c = litSign sc ∧ IsTwoCycle V (a, sa) (c, sc) := by
    intro v hv; obtain ⟨hvV, hnotC, hnotS⟩ := mem_filter.mp hv
    rw [subset_iff] at hnotC hnotS; push Not at hnotC hnotS
    obtain ⟨z, hzv, hzC⟩ := hnotC; obtain ⟨a, hav, haS⟩ := hnotS
    have haC : a ∈ C := by simpa [S] using haS
    have hzS : z ∈ S := mem_sdiff.mpr ⟨mem_univ z, hzC⟩
    obtain ⟨sa, hsa⟩ := val_eq_litSign hV hvV hav; obtain ⟨c, hcC, sc, htc⟩ := hnb haC sa
    have hcv := (litKind_star_mem_vecSupp (isTwoCycle_iff.mp htc).1).2 v (mem_litVecs.mpr ⟨hvV,
      hsa⟩)
    have hsupp : vecSupp v = {a, c, z} := triple_eq_of_card_three (card_vecSupp_eq_three hV hvV)
      htc.fst_ne (fun h ↦ hzC (h ▸ haC)) (fun h ↦ hzC (h ▸ hcC)) hav hcv hzv
    have hvc : v c = litSign sc := by
      obtain ⟨b, hb⟩ := val_eq_litSign hV hvV hcv
      by_cases hbc : b = sc; · exact hbc ▸ hb
      · obtain ⟨d, hdC, _, htcd⟩ := hnb hcC b
        have hdv := (litKind_star_mem_vecSupp (isTwoCycle_iff.mp htcd).1).2 v
          (mem_litVecs.mpr ⟨hvV, hb⟩)
        rw [hsupp] at hdv; simp only [mem_insert, mem_singleton] at hdv
        rcases hdv with rfl | rfl | rfl
        exacts [absurd (huniq_lit hcC (isTwoCycle_iff.mp htcd).1 (isTwoCycle_iff.mp htc).2) hbc,
          absurd rfl htcd.fst_ne.symm, absurd hdC hzC]
    exact ⟨z, hzS, inter_eq_singleton_of_triple (a := z) (b := a) (c := c)
      (by rw [hsupp]; ext y; simp; tauto) hzS (by simp [S, haC]) (by simp [S, hcC]),
      a, c, haC, hcC, htc.fst_ne, hsupp, sa, sc, hsa, hvc, htc⟩
  have hL2 : ∀ z ∈ S, ∀ σ : Bool, (V_cross.filter fun v ↦ v z = litSign σ).card ≤ 2 := by
    intro z hzS σ; set L := V_cross.filter fun v ↦ v z = litSign σ
    set E := L.image fun v ↦ (vecSupp v).erase z
    have hE_2c : ∀ v ∈ L, ∃ a c, a ∈ C ∧ c ∈ C ∧ a ≠ c ∧ (vecSupp v).erase z = {a, c} ∧
        vecSupp v = {a, c, z} ∧ ∃ sa sc, v a = litSign sa ∧ v c = litSign sc ∧
          IsTwoCycle V (a, sa) (c, sc) := fun v hv ↦ by
      obtain ⟨hvC, hvz⟩ := mem_filter.mp hv
      obtain ⟨z₁, _, hz₁i, a, c, haC, hcC, hac, hs, sa, sc, hva, hvc, htc⟩ := hcross_struct v hvC
      obtain rfl : z = z₁ := mem_singleton.mp (hz₁i ▸ mem_inter.mpr
        ⟨mem_vecSupp.mpr (hvz ▸ litSign_ne_zero σ), hzS⟩)
      refine ⟨a, c, haC, hcC, hac, ?_, hs, sa, sc, hva, hvc, htc⟩
      rw [hs]; ext y; simp only [mem_erase, mem_insert, mem_singleton]
      exact ⟨fun ⟨hyz, h⟩ ↦ h.elim Or.inl (fun h ↦ h.elim Or.inr (fun h ↦ absurd h hyz)),
        fun h ↦ h.elim (fun h ↦ ⟨fun h' ↦ (mem_sdiff.mp hzS).2 (h' ▸ h ▸ haC), Or.inl h⟩)
          (fun h ↦ ⟨fun h' ↦ (mem_sdiff.mp hzS).2 (h' ▸ h ▸ hcC), Or.inr (Or.inl h)⟩)⟩
    have hinj : Set.InjOn (fun v : Fin n → ℤ ↦ (vecSupp v).erase z) L := fun v₁ hv₁ v₂ hv₂ heq ↦ by
      dsimp only at heq
      obtain ⟨a₁, c₁, ha₁, hc₁, hac₁, he₁, hs₁, sa₁, sc₁, hva₁, hvc₁, htc₁⟩ := hE_2c v₁ hv₁
      obtain ⟨a₂, c₂, _, _, _, he₂, _, sa₂, sc₂, hva₂, hvc₂, htc₂⟩ := hE_2c v₂ hv₂
      have hpair : ({a₁, c₁} : Finset _) = {a₂, c₂} := he₁.symm.trans (heq.trans he₂)
      have ha₁m : a₁ ∈ ({a₂, c₂} : Finset _) := hpair ▸ by simp
      have hc₁m : c₁ ∈ ({a₂, c₂} : Finset _) := hpair ▸ by simp
      simp only [mem_insert, mem_singleton] at ha₁m hc₁m
      have heq_ac : v₁ a₁ = v₂ a₁ ∧ v₁ c₁ = v₂ c₁ := by
        rcases ha₁m with rfl | rfl <;> rcases hc₁m with rfl | rfl
        · exact absurd rfl hac₁
        · rw [hva₁, hva₂, hvc₁, hvc₂,
            huniq_lit ha₁ (isTwoCycle_iff.mp htc₁).1 (isTwoCycle_iff.mp htc₂).1,
            huniq_lit hc₁ (isTwoCycle_iff.mp htc₁).2 (isTwoCycle_iff.mp htc₂).2]; exact ⟨rfl, rfl⟩
        · rw [hva₁, hvc₂, hvc₁, hva₂,
            huniq_lit ha₁ (isTwoCycle_iff.mp htc₁).1 (isTwoCycle_iff.mp htc₂).2,
            huniq_lit hc₁ (isTwoCycle_iff.mp htc₁).2 (isTwoCycle_iff.mp htc₂).1]; exact ⟨rfl, rfl⟩
        · exact absurd rfl hac₁
      have hz₁ : z ∈ vecSupp v₁ := mem_vecSupp.mpr ((mem_filter.mp hv₁).2 ▸ litSign_ne_zero σ)
      have hz₂ : z ∈ vecSupp v₂ := mem_vecSupp.mpr ((mem_filter.mp hv₂).2 ▸ litSign_ne_zero σ)
      exact eq_of_vecSupp_eq_of_eq_on_two hV (mem_filter.mp (mem_filter.mp hv₁).1).1
        (mem_filter.mp (mem_filter.mp hv₂).1).1
        (by rw [← insert_erase hz₁, ← insert_erase hz₂, heq])
        hac₁ (by rw [hs₁]; simp) (by rw [hs₁]; simp) heq_ac.1 heq_ac.2
    have hE_sub : E ⊆ litEdges V (z, σ) := fun e he ↦ by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp he
      exact mem_litEdges.mpr ⟨v, mem_litVecs.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,
        (mem_filter.mp hv).2⟩, rfl⟩
    rw [← card_image_of_injOn hinj]; change E.card ≤ 2
    rcases intersecting_two_sets_trichotomy E (fun e he ↦ (litEdges_card_eq_two hV (hE_sub he)).1)
        (fun e₁ he₁ e₂ he₂ ↦ litEdges_intersecting hV (hE_sub he₁) (hE_sub he₂)) with
        h0 | ⟨u, hu⟩ | ⟨T, hTc, hTeq, _⟩
    · rw [h0, card_empty]; omega
    · by_cases hE0 : E = ∅; · rw [hE0, card_empty]; omega
      obtain ⟨e₀, he₀⟩ := ne_empty_iff_nonempty.mp hE0; obtain ⟨v₀, hv₀, rfl⟩ := mem_image.mp he₀
      obtain ⟨a₀, c₀, ha₀, hc₀, _, he₀', _, _⟩ := hE_2c v₀ hv₀
      have huC : u ∈ C := by
        have hue := hu _ he₀; rw [he₀'] at hue; simp only [mem_insert, mem_singleton] at hue
        rcases hue with rfl | rfl <;> assumption
      obtain ⟨c₁, c₂, _, _, _, _, _, hc1, hc2⟩ := hC u huC
      refine (card_le_card (show E ⊆ {{u, c₁}, {u, c₂}} from fun e he ↦ by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp he
        obtain ⟨a, c, _, _, _, he', _, sa, sc, _, _, htc⟩ := hE_2c v hv
        have hue := hu _ he; rw [he'] at hue ⊢; simp only [mem_insert, mem_singleton] at hue ⊢
        rcases hue with rfl | rfl
        · cases sa
          · right; rw [show c = c₂ from hinj_st (isTwoCycle_iff.mp htc).1 (isTwoCycle_iff.mp hc2).1]
          · left; rw [show c = c₁ from hinj_st (isTwoCycle_iff.mp htc).1 (isTwoCycle_iff.mp hc1).1]
        · cases sc
          · right
            rw [pair_comm,
              show a = c₂ from hinj_st (isTwoCycle_iff.mp htc.symm).1 (isTwoCycle_iff.mp hc2).1]
          · left
            rw [pair_comm,
              show a = c₁ from hinj_st (isTwoCycle_iff.mp htc.symm).1 (isTwoCycle_iff.mp hc1).1]
        )).trans card_le_two
    · exfalso; obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < T.card)
      obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hx, hTc]; omega :
        0 < (T.erase x).card)
      obtain ⟨hyx, hyT⟩ := mem_erase.mp hy
      obtain ⟨w, hwx, hwy, hwT, _⟩ := exists_third_of_three hTc hyx.symm hx hyT
      have hedg : ∀ {p q : Fin n}, p ∈ T → q ∈ T → p ≠ q → ∃ s t, IsTwoCycle V (p, s) (q, t) :=
        fun {p q} hp hq hpq ↦ by
          obtain ⟨v, hv, hve⟩ := mem_image.mp (show ({p, q} : Finset _) ∈ E from hTeq ▸
            mem_powersetCard.mpr ⟨fun r hr ↦ by simp only [mem_insert, mem_singleton] at hr
                                                rcases hr with rfl | rfl <;> assumption,
              card_pair hpq⟩)
          obtain ⟨a, c, _, _, _, he', _, sa, sc, _, _, htc⟩ := hE_2c v hv
          have hpq' := hve.symm.trans he'
          have hp' : p ∈ ({a, c} : Finset _) := hpq' ▸ by simp
          have hq' : q ∈ ({a, c} : Finset _) := hpq' ▸ by simp
          simp only [mem_insert, mem_singleton] at hp' hq'
          rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
          exacts [absurd rfl hpq, ⟨sa, sc, htc⟩, ⟨sc, sa, htc.symm⟩, absurd rfl hpq]
      exact hno_tri hyx.symm hwx.symm hwy.symm (hedg hx hyT hyx.symm)
        (hedg hyT hwT hwy.symm) (hedg hwT hx hwx)
  have := peel_singleton_cross hV hNoCore hUnivLT (C := V_cross) (S := S) (by omega)
    (filter_subset _ _) (fun v hv ↦ by
      obtain ⟨z, hzS, hz1, _⟩ := hcross_struct v hv; exact ⟨z, hzS, hz1⟩)
    (k := 1) (fun z hzS _ ↦ by
      by_cases hex : ∃ b, litVecs V (z, b) = ∅
      · rcases hex with ⟨sb, hsb⟩
        have hm := (card_le_card (show (V_cross.filter fun v ↦ z ∈ vecSupp v) ⊆
            V_cross.filter fun v ↦ v z = litSign (!sb) from fun v hv ↦
          mem_filter.mpr ⟨(mem_filter.mp hv).1, val_eq_neg_litSign_of_empty hV
            (mem_filter.mp (mem_filter.mp hv).1).1 (mem_filter.mp hv).2 hsb⟩)).trans
            (hL2 z hzS (!sb))
        have hhex : ∃ b, litVecs V (z, b) = ∅ := ⟨sb, hsb⟩; simp only [hhex, ↓reduceIte]; omega
      · have hm := (card_le_card (show (V_cross.filter fun v ↦ z ∈ vecSupp v) ⊆
            (V_cross.filter fun v ↦ v z = litSign true) ∪
              (V_cross.filter fun v ↦ v z = litSign false) from fun v hv ↦ by
          obtain ⟨hvC, hzv⟩ := mem_filter.mp hv
          obtain ⟨b, hb⟩ := val_eq_litSign hV (mem_filter.mp hvC).1 hzv
          cases b; exacts [mem_union_right _ (mem_filter.mpr ⟨hvC, hb⟩),
            mem_union_left _ (mem_filter.mpr ⟨hvC, hb⟩)])).trans (card_union_le _ _)
        have := hL2 z hzS true; have := hL2 z hzS false; simp only [hex, ↓reduceIte]; omega)
    (fun z hzS σ hfix ↦ by
      have hm := (card_le_card (show (V_cross.filter fun v ↦ z ∈ vecSupp v) ⊆
          V_cross.filter fun v ↦ v z = litSign σ from fun v hv ↦
        mem_filter.mpr ⟨(mem_filter.mp hv).1,
          hfix v (mem_filter.mp hv).1 (mem_filter.mp hv).2⟩)).trans (hL2 z hzS σ)
      omega)
  have h12 : V.card + 12 ≤ 4 * n := by omega
  have := four_mul_sub_eight_le_ckrFormula n
  exact ⟨h12, by omega, fun hn8 ↦ by omega⟩

/-- Peeling all `3`-cores when a CKR family contains at least two distinct `3`-cores yields
`V.card + 28 ≤ 6 * n`, the full `ckrFormula` bound, and `V.card ≤ 28` for `n = 8`. -/
theorem peel_multi_three_core {n : ℕ} {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V) {A₁ A₂ : Finset (Fin n)} (hne : A₁ ≠ A₂)
    (hA₁ : IsThreeCore V A₁) (hA₂ : IsThreeCore V A₂)
    (hUnivLT : ∀ m < n, ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (∀ A, ¬ IsThreeCore W A) → W.card + 2 * emptyCoordCount W ≤ 4 * m) :
    V.card + 28 ≤ 6 * n ∧ ((V.card : ℤ) ≤ ckrFormula n ∧ (n = 8 → V.card ≤ 28)) := by
  classical
  set Cores := ((univ : Finset (Fin n)).powersetCard 3).filter (IsThreeCore V)
  have hk2 : 2 ≤ Cores.card := (card_pair hne).symm.trans_le (card_le_card fun A hA ↦ by
    simp only [mem_insert, mem_singleton] at hA; rcases hA with rfl | rfl
    exacts [mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA₁.card_eq⟩, hA₁⟩,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA₂.card_eq⟩, hA₂⟩])
  set C := Cores.biUnion id
  have hCcard : C.card = 3 * Cores.card := by
    rw [card_biUnion fun A hA B hB h ↦ (mem_filter.mp hA).2.disjoint_of_ne (mem_filter.mp hB).2 h,
      sum_congr rfl fun A hA ↦ (mem_filter.mp hA).2.card_eq, sum_const, smul_eq_mul, mul_comm]
  set R := univ \ C; have hRcard : R.card + 3 * Cores.card = n := by
    rw [← hCcard]; exact card_univ_sdiff
  set V_in := Cores.biUnion fun A ↦ V.filter fun v ↦ vecSupp v ⊆ A
  set V_rest := V.filter fun v ↦ vecSupp v ⊆ R
  set U := R.filter fun z ↦ ∀ w ∈ V_rest, z ∉ vecSupp w
  set S' := R \ U; have hUsub : U ⊆ R := filter_subset _ _
  have hS'card : S'.card + U.card = R.card := card_sdiff_add_card_eq_card hUsub
  obtain ⟨e, W_S', hW_S', hW_S'c, _, hW_S'e, hW_S'core⟩ :=
    restrict_sparse hV (rfl : S'.card = S'.card)
  rw [filter_subset_sdiff_unused] at hW_S'c hW_S'e
  have hIH := universal_of_every_threeCore_sparse hUnivLT S'.card (by omega) W_S' hW_S' fun B hB ↦
    (hW_S'core B hB).resolve_left fun hlift ↦ by
      obtain ⟨j, hjB⟩ := card_pos.mp (by rw [hB.card_eq]; omega : 0 < B.card)
      exact (mem_sdiff.mp (sdiff_subset (e j).property)).2 (mem_biUnion.mpr
        ⟨_, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hlift.card_eq⟩, hlift⟩,
          mem_image_of_mem _ hjB⟩)
  let c : Fin n → ℕ := fun z ↦ (V.filter fun v ↦ z ∈ vecSupp v ∧ (vecSupp v ∩ C).Nonempty).card
  let f : Fin n → Bool → ℕ := fun z σ ↦
    ((litVecs V (z, σ)).filter fun v ↦ (vecSupp v ∩ C).Nonempty).card
  let eR : Fin n → ℕ := fun z ↦ if ∃ s, litVecs V_rest (z, s) = ∅ then 1 else 0
  have hVin_le : V_in.card ≤ 4 * Cores.card := card_biUnion_le.trans
    ((sum_le_sum fun A hA ↦ (mem_filter.mp hA).2.card_inside_le_four hV).trans (by simp [mul_comm]))
  have hV_split : V.card ≤ V_in.card + (∑ z ∈ R, c z) + V_rest.card := by
    have hle := card_le_union3 (show V ⊆ V_in ∪ (R.biUnion fun z ↦
        V.filter fun v ↦ z ∈ vecSupp v ∧ (vecSupp v ∩ C).Nonempty) ∪ V_rest from fun v hv ↦ by
      by_cases hR : vecSupp v ⊆ R; · exact mem_union_right _ (mem_filter.mpr ⟨hv, hR⟩)
      · rw [subset_iff] at hR; push Not at hR; obtain ⟨a, hav, haR⟩ := hR
        obtain ⟨A, hAC, haA⟩ := mem_biUnion.mp (by simpa [R] using haR : a ∈ C)
        have hA := (mem_filter.mp hAC).2
        by_cases hvA : vecSupp v ⊆ A
        · exact mem_union_left _ (mem_union_left _
            (mem_biUnion.mpr ⟨A, hAC, mem_filter.mpr ⟨hv, hvA⟩⟩))
        · rw [subset_iff] at hvA; push Not at hvA; obtain ⟨z, hzv, hzA⟩ := hvA
          have hzC : z ∉ C := fun hzC ↦ by
            obtain ⟨A', hA'C, hzA'⟩ := mem_biUnion.mp hzC; have hA' := (mem_filter.mp hA'C).2
            have hdisj : Disjoint (vecSupp v ∩ A) (vecSupp v ∩ A') :=
              (hA.disjoint_of_ne hA' (fun h ↦ hzA (h ▸ hzA'))).mono
                inter_subset_right inter_subset_right
            have := hA.inter_vecSupp_card_ge_two hV hv ⟨a, mem_inter.mpr ⟨hav, haA⟩⟩
            have := hA'.inter_vecSupp_card_ge_two hV hv ⟨z, mem_inter.mpr ⟨hzv, hzA'⟩⟩
            have hle := card_le_card (union_subset inter_subset_left inter_subset_left :
              (vecSupp v ∩ A) ∪ (vecSupp v ∩ A') ⊆ vecSupp v)
            rw [card_union_of_disjoint hdisj, card_vecSupp_eq_three hV hv] at hle; omega
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
            ⟨z, mem_sdiff.mpr ⟨mem_univ z, hzC⟩, mem_filter.mpr ⟨hv, hzv,
              ⟨a, mem_inter.mpr ⟨hav, mem_biUnion.mpr ⟨A, hAC, haA⟩⟩⟩⟩⟩)))
    have : (R.biUnion fun z ↦ V.filter fun v ↦ z ∈ vecSupp v ∧ (vecSupp v ∩ C).Nonempty).card ≤
      ∑ z ∈ R, c z := card_biUnion_le
    omega
  have hcz_lit : ∀ z ∈ R, ∀ σ, f z σ ≤ 3 ∧ (0 < f z σ → litVecs V_rest (z, σ) = ∅) := by
    intro z hzR σ; by_cases hpos : 0 < f z σ
    · obtain ⟨v₀, hv₀⟩ := card_pos.mp hpos; obtain ⟨hv₀l, ⟨a, ha⟩⟩ := mem_filter.mp hv₀
      obtain ⟨hav₀, haC⟩ := mem_inter.mp ha; obtain ⟨A, hAC, haA⟩ := mem_biUnion.mp haC
      have htouch := (mem_filter.mp hAC).2.litVecs_subset_touch_of_exists hV
        (fun hzA ↦ (mem_sdiff.mp hzR).2 (mem_biUnion.mpr ⟨A, hAC, hzA⟩)) σ
        ⟨v₀, hv₀l, ⟨a, mem_inter.mpr ⟨hav₀, haA⟩⟩⟩
      refine ⟨(card_filter_le _ _).trans htouch.2, fun _ ↦ ?_⟩
      rw [litVecs_def, filter_eq_empty_iff]; intro w hwR hval; dsimp only at hval
      have hge2 := htouch.1 w (mem_litVecs.mpr ⟨(mem_filter.mp hwR).1, hval⟩)
      have hdisj : vecSupp w ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
        (mem_sdiff.mp ((mem_filter.mp hwR).2 (mem_inter.mp hx).1)).2
          (mem_biUnion.mpr ⟨A, hAC, (mem_inter.mp hx).2⟩)
      rw [hdisj, card_empty] at hge2; omega
    · exact ⟨by omega, fun h ↦ absurd h hpos⟩
  have hc_le : ∀ z, c z ≤ f z true + f z false := fun z ↦ (card_le_card fun v hv ↦ by
    obtain ⟨hvV, hzv, hinter⟩ := mem_filter.mp hv; obtain ⟨σ, hσ⟩ := val_eq_litSign hV hvV hzv
    cases σ; exacts [mem_union_right _ (mem_filter.mpr ⟨mem_litVecs.mpr ⟨hvV, hσ⟩, hinter⟩),
      mem_union_left _ (mem_filter.mpr ⟨mem_litVecs.mpr ⟨hvV, hσ⟩,
        hinter⟩)]).trans (card_union_le _ _)
  have hsumU : ∑ z ∈ U, c z ≤ 6 * U.card := (sum_le_sum (g := fun _ ↦ 6) fun z hz ↦ by
    have := hc_le z; have := (hcz_lit z (hUsub hz) true).1
    have := (hcz_lit z (hUsub hz) false).1; omega).trans (by rw [sum_const, smul_eq_mul, mul_comm])
  have hsumS' : ∑ z ∈ S', c z ≤ 2 * (∑ z ∈ S', eR z) + S'.card :=
    (sum_le_sum (g := fun z ↦ 2 * eR z + 1) fun z hz ↦ by
      have hzR : z ∈ R := sdiff_subset hz; have hnu := (mem_sdiff.mp hz).2
      rw [mem_filter] at hnu; push Not at hnu; obtain ⟨w₀, hw₀R, hzw₀⟩ := hnu hzR
      obtain ⟨s₀, hs₀⟩ := val_eq_litSign hV (mem_filter.mp hw₀R).1 hzw₀
      have hc_s₀ : f z s₀ = 0 := by_contra fun h ↦
        ne_empty_iff_nonempty.mpr ⟨w₀, mem_litVecs.mpr ⟨hw₀R, hs₀⟩⟩
          ((hcz_lit z hzR s₀).2 (Nat.pos_of_ne_zero h))
      have hsplit_c : c z ≤ f z (!s₀) := by
        have := hc_le z; cases s₀ <;> simp only [Bool.not_true, Bool.not_false] <;>
          rw [hc_s₀] at this <;> omega
      by_cases h0 : f z (!s₀) = 0; · omega
      · have hemp := (hcz_lit z hzR (!s₀)).2 (Nat.pos_of_ne_zero h0)
        have := (hcz_lit z hzR (!s₀)).1
        have : eR z = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨!s₀, hemp⟩ h; omega).trans
      (by rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one])
  have heR_eq : emptyCoordCount W_S' = ∑ z ∈ S', eR z := by
    rw [hW_S'e, card_eq_sum_ones, ← sum_filter]
  have hsumR : ∑ z ∈ R, c z = (∑ z ∈ U, c z) + ∑ z ∈ S', c z := sum_sdiff_split hUsub c
  have hW_S'c' : W_S'.card = V_rest.card := hW_S'c
  have h28 : V.card + 28 ≤ 6 * n := by omega
  have := six_mul_sub_twentyeight_le_ckrFormula n
  exact ⟨h28, by omega, fun hn8 ↦ by omega⟩

end

end Combinatorics.CKR
