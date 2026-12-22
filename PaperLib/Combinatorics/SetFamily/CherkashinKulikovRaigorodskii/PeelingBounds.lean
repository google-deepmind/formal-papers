module

public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.SixDimPath

/-!
# Structural Peeling Reductions for the Cherkashin–Kulikov–Raigorodskii Theorem

This module establishes the foundational structural peeling reductions used in the inductive proof
of the Cherkashin–Kulikov–Raigorodskii upper bound on norm-`3` ternary families avoiding dot
product `1`: empty-literal coordinate bounds, sparse `3`-core coordinate restriction,
singleton-cross and fixed-pair peeling, all-empty-literal and small-dimension bounds, and
paired-coordinate peeling.

All results are proved under standard Lean axioms.
-/

namespace Combinatorics.CKR

open Finset

public section

variable {n : ℕ}

/-! ## Empty-Literal Coordinate Count -/

/-- The number of coordinates having at least one empty signed literal in `V`. -/
def emptyCoordCount (V : Finset (Fin n → ℤ)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ ∃ b : Bool, litVecs V (i, b) = ∅).card

/-- Definitional unfolding of `emptyCoordCount`. -/
theorem emptyCoordCount_def (V : Finset (Fin n → ℤ)) :
    emptyCoordCount V =
      (Finset.univ.filter fun i : Fin n ↦ ∃ b : Bool, litVecs V (i, b) = ∅).card := by rfl

/-- The number of nonempty literals plus the number of coordinates with an empty literal is at
most `2 * n`. -/
theorem card_nonempty_lits_add_emptyCoordCount (V : Finset (Fin n → ℤ)) :
    (Finset.univ.filter fun l : Lit n ↦ (litVecs V l).Nonempty).card +
      emptyCoordCount V ≤ 2 * n := by
  classical
  have hle : emptyCoordCount V ≤ (Finset.univ.filter fun l : Lit n ↦ litVecs V l = ∅).card := by
    rw [emptyCoordCount_def]
    let f : Fin n → Lit n := fun i ↦
      if h : ∃ b : Bool, litVecs V (i, b) = ∅ then (i, h.choose) else (i, true)
    refine (card_image_of_injOn (f := f) fun _ _ _ _ h ↦ by
      have h1 := congrArg Prod.fst h; simp only [f] at h1; split_ifs at h1 <;> exact h1
    ).symm.trans_le (card_le_card fun l hl ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hl; have hex := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩; simp only [f, hex,
        ↓reduceDIte]; exact hex.choose_spec)
  have htot := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Lit n)))
    (fun l ↦ (litVecs V l).Nonempty)
  simp only [not_nonempty_iff_eq_empty, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at htot
  omega

/-! ## Compact Combinatorial Helpers -/

private theorem eq_empty_of_le_two {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V) (hn : n ≤ 2) :
    V = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
  have := card_vecSupp_eq_three hV hv; have : (vecSupp v).card ≤ n :=
    (card_le_univ _).trans (by simp)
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

private theorem sign_neg_of_unique_inter {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {v w : Fin n → ℤ} (hv : v ∈ V) (hw : w ∈ V) {a : Fin n} (hav : a ∈ vecSupp v)
    (haw : a ∈ vecSupp w) (hu : ∀ x ∈ vecSupp v, x ∈ vecSupp w → x = a) : v a = -w a :=
  sign_neg_of_inter_vecSupp_eq_singleton hV hv hw <| by
    ext x; simp only [mem_inter, mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ hu x h1 h2, by rintro rfl; exact ⟨hav, haw⟩⟩

private theorem mem_lit_supp {v : Fin n → ℤ} {i : Fin n} {s : Bool} (h : v i = litSign s) :
    i ∈ vecSupp v := mem_vecSupp.mpr (h ▸ litSign_ne_zero s)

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

private theorem emp_ind_le_of_subset {V W : Finset (Fin n → ℤ)}
    [DecidablePred fun x : Fin n ↦ ∃ b, litVecs V (x, b) = ∅]
    [DecidablePred fun x : Fin n ↦ ∃ b, litVecs W (x, b) = ∅]
    (hsub : W ⊆ V) (x : Fin n) :
    (if ∃ b, litVecs V (x, b) = ∅ then 1 else 0) ≤
      (if ∃ b, litVecs W (x, b) = ∅ then 1 else 0) := by
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨b, hb⟩ := h1; exact absurd ⟨b, litVecs_empty_of_subset hsub hb⟩ h2
  · omega
  · exact le_rfl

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

private theorem two_empty_lits_contra {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {v : Fin n → ℤ} (hv : v ∈ V) {i : Fin n} (hi : i ∈ vecSupp v) {b₁ b₂ : Bool}
    (h1 : litVecs V (i, b₁) = ∅) (h2 : litVecs V (i, b₂) = ∅) (hne : b₁ ≠ b₂) : False := by
  have e1 := val_eq_neg_litSign_of_empty hV hv hi h1
  have e2 := val_eq_neg_litSign_of_empty hV hv hi h2
  cases b₁ <;> cases b₂ <;> simp at hne e1 e2 <;> omega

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

private theorem vecSupp_eq_triple_of_inter_pair {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {B : Finset (Fin n)} {a b z : Fin n} (hab : a ≠ b) (hz : z ∉ B)
    {w : Fin n → ℤ} (hw : w ∈ V) (hzw : z ∈ vecSupp w) (hinter : vecSupp w ∩ B = {a, b}) :
    vecSupp w = {z, a, b} := by
  have heq := eq_of_subset_of_card_le (show vecSupp w ∩ B ⊆ (vecSupp w).erase z from
    fun x hx ↦ mem_erase.mpr ⟨fun h ↦ hz (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩)
    (by rw [card_erase_of_mem hzw, card_vecSupp_eq_three hV hw, hinter, card_pair hab])
  rw [← insert_erase hzw, ← heq, hinter]

/-! ## Sparse-Three-Core Restriction and Universal Peeling Helpers -/

private theorem threeCore_star_pair {V : Finset (Fin n → ℤ)} {B : Finset (Fin n)}
    (hB : IsThreeCore V B) {p : Fin n} (hpB : p ∈ B) (b : Bool) :
    ∃ q r : Fin n, q ∈ B ∧ r ∈ B ∧ q ≠ r ∧ p ≠ q ∧ p ≠ r ∧
      litKind V (p, b) = .star q ∧ litKind V (p, !b) = .star r := by
  obtain ⟨c₁, c₂, _, _, hc₁B, hc₂B, hc₁₂, h1c, h2c⟩ := (isThreeCore_iff.mp hB).2 p hpB
  cases b
  · exact ⟨c₂, c₁, hc₂B, hc₁B, hc₁₂.symm, h2c.fst_ne, h1c.fst_ne,
      (isTwoCycle_iff.mp h2c).1, (isTwoCycle_iff.mp h1c).1⟩
  · exact ⟨c₁, c₂, hc₁B, hc₂B, hc₁₂, h1c.fst_ne, h2c.fst_ne,
      (isTwoCycle_iff.mp h1c).1, (isTwoCycle_iff.mp h2c).1⟩

private theorem threeCore_pair_sign {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {B : Finset (Fin n)} {p q r z : Fin n} {b : Bool} (hrB : r ∈ B) (hzB : z ∉ B)
    (hpr : p ≠ r) (hqr : q ≠ r) (hst_nb : litKind V (p, !b) = .star r)
    {w : Fin n → ℤ} (hw : w ∈ V) (hsupp : vecSupp w = {z, p, q}) : w p = litSign b := by
  obtain ⟨s, hs⟩ := val_eq_litSign hV hw (show p ∈ vecSupp w by rw [hsupp]; simp)
  by_cases hsb : s = b; · exact hsb ▸ hs
  · have hrw := (litKind_star_mem_vecSupp hst_nb).2 w
      (mem_litVecs.mpr ⟨hw, bool_eq_not_of_ne hsb ▸ hs⟩)
    rw [hsupp] at hrw; simp only [mem_insert, mem_singleton] at hrw
    rcases hrw with rfl | rfl | rfl
    exacts [absurd hrB hzB, absurd rfl hpr, absurd rfl hqr]

private theorem card_cross_le_two_of_avoid_pair {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {B : Finset (Fin n)} (hB : IsThreeCore V B) {p q z : Fin n}
    (hpB : p ∈ B) (hqB : q ∈ B) (hpq : p ≠ q) (hz : z ∉ B)
    (havoid : ∀ w ∈ V, z ∈ vecSupp w → vecSupp w ∩ B ≠ {p, q}) :
    (V.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B).Nonempty).card ≤ 2 := by
  classical
  set S := V.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B).Nonempty
  set P := (B.powersetCard 2).erase {p, q}
  have hmap : ∀ w ∈ S, vecSupp w ∩ B ∈ P := fun w hw ↦ by
    rw [mem_filter] at hw; have hge := hB.inter_vecSupp_card_ge_two hV hw.1 hw.2.2
    have hle := card_le_card (show vecSupp w ∩ B ⊆ (vecSupp w).erase z from fun x hx ↦
      mem_erase.mpr ⟨fun h ↦ hz (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩)
    rw [card_erase_of_mem hw.2.1, card_vecSupp_eq_three hV hw.1] at hle
    exact mem_erase.mpr ⟨havoid w hw.1 hw.2.1, mem_powersetCard.mpr ⟨inter_subset_right, by omega⟩⟩
  have hfib : ∀ E ∈ P, (S.filter fun w ↦ vecSupp w ∩ B = E).card ≤ 1 := fun E hE ↦ by
    obtain ⟨hEB, hEc⟩ := mem_powersetCard.mp (mem_erase.mp hE).2
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hEc
    refine card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_; rw [mem_filter, mem_filter] at hw₁ hw₂
    have hs₁ := vecSupp_eq_triple_of_inter_pair hV hab hz hw₁.1.1 hw₁.1.2.1 hw₁.2
    have hs₂ := vecSupp_eq_triple_of_inter_pair hV hab hz hw₂.1.1 hw₂.1.2.1 hw₂.2
    have hforce : ∀ {x y : Fin n}, x ∈ B → x ≠ y → ∀ {v₁ v₂}, v₁ ∈ V → v₂ ∈ V →
        vecSupp v₁ = {z, x, y} → vecSupp v₂ = {z, x, y} → v₁ x = v₂ x :=
      fun {x y} hxB _ {v₁ v₂} hv₁ hv₂ s₁ s₂ ↦ by
      obtain ⟨c₁, c₂, _, _, hc₁B, hc₂B, hc₁₂, h1, h2⟩ := (isThreeCore_iff.mp hB).2 x hxB
      by_cases h1y : c₁ = y
      · exact (threeCore_pair_sign (b := true) hV hc₂B hz h2.fst_ne (h1y ▸ hc₁₂)
          (isTwoCycle_iff.mp h2).1 hv₁ s₁).trans (threeCore_pair_sign (b := true) hV hc₂B hz
          h2.fst_ne (h1y ▸ hc₁₂) (isTwoCycle_iff.mp h2).1 hv₂ s₂).symm
      · exact (threeCore_pair_sign (b := false) hV hc₁B hz h1.fst_ne (Ne.symm h1y)
          (isTwoCycle_iff.mp h1).1 hv₁ s₁).trans (threeCore_pair_sign (b := false) hV hc₁B hz
          h1.fst_ne (Ne.symm h1y) (isTwoCycle_iff.mp h1).1 hv₂ s₂).symm
    exact eq_of_vecSupp_eq_of_eq_on_two hV hw₁.1.1 hw₂.1.1 (hs₁.trans hs₂.symm) hab
      (by rw [hs₁]; simp) (by rw [hs₁]; simp) (hforce (hEB (by simp)) hab hw₁.1.1 hw₂.1.1 hs₁ hs₂)
      (hforce (hEB (by simp)) hab.symm hw₁.1.1 hw₂.1.1
        (by rw [hs₁]; ext x; simp; tauto) (by rw [hs₂]; ext x; simp; tauto))
  have hPcard : P.card = 2 := by
    rw [card_erase_of_mem (mem_powersetCard.mpr ⟨fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption,
      card_pair hpq⟩), card_powersetCard, hB.card_eq]; rfl
  rw [card_eq_sum_card_fiberwise hmap]; exact (sum_le_sum hfib).trans (by simp [hPcard])

private theorem threeCore_sparse_of_one_edge {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {B : Finset (Fin n)} (hB : IsThreeCore V B) {p : Fin n} (hpB : p ∈ B) (b : Bool)
    (h1 : (litEdges V (p, b)).card = 1) :
    ∃ Y : Finset (Fin n), Y.card ≤ 1 ∧
      ∀ z ∉ B ∪ Y, (V.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B).Nonempty).card ≤ 2 := by
  classical
  obtain ⟨q, r, hqB, hrB, hqr, hpq, hpr, hst_b, hst_nb⟩ := threeCore_star_pair hB hpB b
  obtain ⟨E₀, hE₀⟩ := card_eq_one.mp h1; have hE₀m : E₀ ∈ litEdges V (p, b) := hE₀ ▸ by simp
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp
    (by rw [card_erase_of_mem ((litKind_star_spec hst_b).2.2.1 E₀ hE₀m),
      (litEdges_card_eq_two hV hE₀m).1])
  obtain ⟨hxq, hxE₀⟩ := mem_erase.mp (hx_eq ▸ mem_singleton_self x)
  have hE₀_eq : E₀ = {q, x} := (eq_of_subset_of_card_le (fun y hy ↦ by
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl; exacts [(litKind_star_spec hst_b).2.2.1 E₀ hE₀m, hxE₀])
    (by rw [(litEdges_card_eq_two hV hE₀m).1, card_pair hxq.symm])).symm
  refine ⟨{x}, by simp, fun z hz ↦ ?_⟩; have hzB : z ∉ B := fun h ↦ hz (mem_union_left _ h)
  refine card_cross_le_two_of_avoid_pair hV hB hpB hqB hpq hzB fun w hw hzw hinter ↦ ?_
  have hsupp := vecSupp_eq_triple_of_inter_pair hV hpq hzB hw hzw hinter
  have hedg : (vecSupp w).erase p ∈ litEdges V (p, b) := mem_litEdges.mpr
    ⟨w, mem_litVecs.mpr ⟨hw, threeCore_pair_sign hV hrB hzB hpr hqr hst_nb hw hsupp⟩, rfl⟩
  rw [hE₀, mem_singleton, hE₀_eq] at hedg
  have hzin : z ∈ ({q, x} : Finset _) :=
    hedg ▸ mem_erase.mpr ⟨fun h ↦ hzB (h ▸ hpB), by rw [hsupp]; simp⟩
  simp only [mem_insert, mem_singleton] at hzin
  rcases hzin with rfl | rfl; exacts [hzB hqB, hz (mem_union_right _ (mem_singleton_self _))]

/-- Restricting a CKR family `V ⊆ ℤⁿ` to a coordinate subset `S` of size `m` yields a CKR family
`W ⊆ ℤᵐ` with the same cardinality and empty-literal coordinate count, and every `3`-core of `W`
either lifts to a `3`-core of `V` or admits at most one exceptional outside coordinate with more
than `2` crossing vectors. -/
theorem restrict_sparse {n m : ℕ} {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {S : Finset (Fin n)} (hS : S.card = m) :
    ∃ (e : Fin m ≃ S) (W : Finset (Fin m → ℤ)),
      IsCKRFamily W ∧ W.card = (V.filter fun v ↦ vecSupp v ⊆ S).card ∧
      W = (V.filter fun v ↦ vecSupp v ⊆ S).image (fun v j ↦ v (e j).val) ∧
      emptyCoordCount W =
        (S.filter fun i ↦ ∃ b, litVecs (V.filter fun v ↦ vecSupp v ⊆ S) (i, b) = ∅).card ∧
      (∀ B, IsThreeCore W B → IsThreeCore V (B.image fun j ↦ (e j).val) ∨
        ∃ Y : Finset (Fin m), Y.card ≤ 1 ∧ ∀ z ∉ B ∪ Y,
          (W.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B).Nonempty).card ≤ 2) := by
  classical
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  set F := V.filter fun v ↦ vecSupp v ⊆ S
  let res : (Fin n → ℤ) → (Fin m → ℤ) := fun v j ↦ v (e j).val
  set W := F.image res
  have he_inj : Function.Injective (fun j : Fin m ↦ (e j).val) :=
    fun _ _ h ↦ e.injective (Subtype.ext h)
  have hzero : ∀ {v}, v ∈ F → ∀ i ∉ S, v i = 0 := fun hv i hi ↦
    by_contra fun h ↦ hi ((mem_filter.mp hv).2 (mem_vecSupp.mpr h))
  have hinj : Set.InjOn res F := fun v₁ hv₁ v₂ hv₂ heq ↦ funext fun i ↦ by
    by_cases hi : i ∈ S; · simpa [res] using congrFun heq (e.symm ⟨i, hi⟩)
    · rw [hzero hv₁ i hi, hzero hv₂ i hi]
  have hdot : ∀ {v₁ v₂}, v₁ ∈ F → v₂ ∈ F → res v₁ ⬝ᵥ res v₂ = v₁ ⬝ᵥ v₂ := fun {v₁ v₂} hv₁ hv₂ ↦ by
    simp only [dotProduct, res]
    rw [Fintype.sum_equiv e _ (fun x : S ↦ v₁ x.val * v₂ x.val) (fun _ ↦ rfl),
      Finset.sum_coe_sort S (fun i ↦ v₁ i * v₂ i)]
    exact sum_subset (subset_univ S) fun i _ hi ↦ by simp [hzero hv₁ i hi]
  have hW : IsCKRFamily W := isCKRFamily_iff.mpr ⟨fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    exact ⟨isTernarySeq_iff.mpr fun j ↦
      isTernarySeq_iff.mp (hV.isTernarySeq (mem_filter.mp hv).1) _,
      by rw [hdot hv hv, hV.dotProduct_self (mem_filter.mp hv).1]⟩,
    fun w₁ hw₁ w₂ hw₂ hne ↦ by
      obtain ⟨v₁, hv₁, rfl⟩ := mem_image.mp hw₁; obtain ⟨v₂, hv₂, rfl⟩ := mem_image.mp hw₂
      rw [hdot hv₁ hv₂]; exact hV.dotProduct_ne_one (mem_filter.mp hv₁).1 (mem_filter.mp hv₂).1
        (fun h ↦ hne (h ▸ rfl))⟩
  have hsupp_eq : ∀ v ∈ F, (vecSupp (res v)).image (fun k ↦ (e k).val) = vecSupp v :=
    fun v hvF ↦ by
      ext x; simp only [mem_image, mem_vecSupp, res]
      exact ⟨fun ⟨_, hk, h⟩ ↦ h ▸ hk, fun hx ↦
        ⟨e.symm ⟨x, (mem_filter.mp hvF).2 (mem_vecSupp.mpr hx)⟩, by simpa using hx, by simp⟩⟩
  have hemp : ∀ j b, litVecs W (j, b) = ∅ ↔ litVecs F ((e j).val, b) = ∅ := fun j b ↦ by
    rw [litVecs_def, litVecs_def, filter_eq_empty_iff, filter_eq_empty_iff]
    exact ⟨fun h v hv ↦ h (mem_image_of_mem _ hv),
      fun h w hw ↦ by obtain ⟨v, hv, rfl⟩ := mem_image.mp hw; exact h hv⟩
  have hec : emptyCoordCount W = (S.filter fun i ↦ ∃ b, litVecs F (i, b) = ∅).card := by
    rw [emptyCoordCount_def]
    refine card_bij (fun j _ ↦ (e j).val) (fun j hj ↦ by
      rw [mem_filter] at hj ⊢; exact ⟨(e j).property, hj.2.imp fun b ↦ (hemp j b).mp⟩)
      (fun _ _ _ _ h ↦ he_inj h) (fun i hi ↦ by
        rw [mem_filter] at hi; exact ⟨e.symm ⟨i, hi.1⟩, mem_filter.mpr ⟨mem_univ _,
          hi.2.imp fun b hb ↦ (hemp _ b).mpr (by simpa using hb)⟩, by simp⟩)
  refine ⟨e, W, hW, card_image_of_injOn hinj, rfl, hec, fun B hB ↦ ?_⟩
  by_cases h1 : ∃ p ∈ B, ∃ b : Bool, (litEdges W (p, b)).card = 1
  · obtain ⟨p, hpB, b, hcard1⟩ := h1; exact Or.inr (threeCore_sparse_of_one_edge hW hB hpB b hcard1)
  push Not at h1
  have hge2 : ∀ p ∈ B, ∀ b : Bool, 2 ≤ (litEdges W (p, b)).card := fun p hpB b ↦ by
    obtain ⟨_, _, _, _, _, _, _, hst_b, _⟩ := threeCore_star_pair hB hpB b
    obtain ⟨w, hw⟩ := (litKind_star_spec hst_b).1
    have : 0 < (litEdges W (p, b)).card := card_pos.mpr ⟨_, mem_litEdges.mpr ⟨w, hw, rfl⟩⟩
    have := h1 p hpB b; omega
  by_cases hall : ∀ p ∈ B, ∀ (b : Bool) (q : Fin m), litKind W (p, b) = .star q →
      ∀ v ∈ litVecs V ((e p).val, b), (e q).val ∈ vecSupp v
  · left; rw [isThreeCore_iff]
    refine ⟨by rw [card_image_of_injective _ he_inj, hB.card_eq], fun u hu ↦ ?_⟩
    obtain ⟨j, hjB, rfl⟩ := mem_image.mp hu
    obtain ⟨c₁, c₂, s₁, s₂, hc₁B, hc₂B, hc₁₂, h1c, h2c⟩ := (isThreeCore_iff.mp hB).2 j hjB
    have hlift : ∀ (p q : Fin m) (b : Bool), p ∈ B → litKind W (p, b) = .star q →
        litKind V ((e p).val, b) = .star (e q).val := fun p q b hpB hst ↦ by
      obtain ⟨_, hqp, _, _⟩ := litKind_star_spec hst
      have h2V : 2 ≤ (litEdges V ((e p).val, b)).card := by
        have hinjE : Function.Injective (fun E : Finset (Fin m) ↦ E.image fun k ↦ (e k).val) :=
          by
            intro _ _ hE; ext k
            simpa [mem_image, he_inj.eq_iff] using congrArg (fun X ↦ (e k).val ∈ X) hE
        refine (hge2 p hpB b).trans ?_
        rw [← card_image_of_injective _ hinjE]
        exact card_le_card fun E hE ↦ by
          obtain ⟨E', hE', rfl⟩ := mem_image.mp hE; obtain ⟨w, hw, rfl⟩ := mem_litEdges.mp hE'
          obtain ⟨hwW, hwb⟩ := mem_litVecs.mp hw; obtain ⟨v, hvF, rfl⟩ := mem_image.mp hwW
          exact mem_litEdges.mpr ⟨v, mem_litVecs.mpr ⟨(mem_filter.mp hvF).1, hwb⟩,
            by rw [image_erase he_inj, hsupp_eq v hvF]⟩
      have hEdg : ∀ E ∈ litEdges V ((e p).val, b), (e q).val ∈ E := fun E hE ↦ by
        obtain ⟨v, hv, rfl⟩ := mem_litEdges.mp hE
        exact mem_erase.mpr ⟨fun h ↦ hqp (he_inj h), hall p hpB b q hst v hv⟩
      cases hk : litKind V ((e p).val, b) with
      | empty =>
        have : litEdges V ((e p).val, b) = ∅ := by
          simp [litEdges_def, (litKind_empty_iff hV).mp hk]
        rw [this, card_empty] at h2V; omega
      | triangle T => exact absurd ⟨(e q).val, hEdg⟩ (litKind_triangle_spec hV hk).2.2.2.1
      | star c' => rw [star_center_unique_of_two_le_card
          (fun _ h ↦ (litEdges_card_eq_two hV h).1) h2V (litKind_star_spec hk).2.2.1 hEdg]
    exact ⟨(e c₁).val, (e c₂).val, s₁, s₂, mem_image_of_mem _ hc₁B, mem_image_of_mem _ hc₂B,
      fun h ↦ hc₁₂ (he_inj h),
      isTwoCycle_iff.mpr ⟨hlift j c₁ true hjB (isTwoCycle_iff.mp h1c).1,
        hlift c₁ j s₁ hc₁B (isTwoCycle_iff.mp h1c).2⟩,
      isTwoCycle_iff.mpr ⟨hlift j c₂ false hjB (isTwoCycle_iff.mp h2c).1,
        hlift c₂ j s₂ hc₂B (isTwoCycle_iff.mp h2c).2⟩⟩
  · right; push Not at hall
    obtain ⟨p, hpB, b, q, hst, v, hv, hqv⟩ := hall; obtain ⟨hvV, hvb⟩ := mem_litVecs.mp hv
    obtain ⟨q', r, hqB, hrB, hqr, hpq, hpr, hst_b, hst_nb⟩ := threeCore_star_pair hB hpB b
    obtain rfl : q = q' := LitKind.star.inj (hst.symm.trans hst_b)
    have hnotF : ¬ vecSupp v ⊆ S := fun hsub ↦ hqv (hsupp_eq v (mem_filter.mpr ⟨hvV, hsub⟩) ▸
      mem_image_of_mem _ ((litKind_star_mem_vecSupp hst).2 (res v)
        (mem_litVecs.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hvV, hsub⟩), hvb⟩)))
    rw [subset_iff] at hnotF; push Not at hnotF; obtain ⟨i₀, hi₀v, hi₀S⟩ := hnotF
    obtain ⟨y, hyp, _, hyv, hvsupp⟩ := exists_third_of_three (card_vecSupp_eq_three hV hvV)
      (fun h : (e p).val = i₀ ↦ hi₀S (h ▸ (e p).property)) (mem_lit_supp hvb) hi₀v
    set Y := (univ : Finset (Fin m)).filter fun j ↦ (e j).val = y
    refine ⟨Y, card_le_one.mpr fun _ h₁ _ h₂ ↦
      he_inj ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm), fun z hz ↦ ?_⟩
    have hzB : z ∉ B := fun h ↦ hz (mem_union_left _ h)
    have hzY : (e z).val ≠ y := fun h ↦ hz (mem_union_right _ (mem_filter.mpr ⟨mem_univ z, h⟩))
    refine card_cross_le_two_of_avoid_pair hW hB hpB hqB hpq hzB fun w hw hzw hinter ↦ ?_
    have hwsupp := vecSupp_eq_triple_of_inter_pair hW hpq hzB hw hzw hinter
    have hwb := threeCore_pair_sign hW hrB hzB hpr hqr hst_nb hw hwsupp
    obtain ⟨w₀, hw₀F, rfl⟩ := mem_image.mp hw
    have hw₀supp : vecSupp w₀ = {(e z).val, (e p).val, (e q).val} := by
      rw [← hsupp_eq w₀ hw₀F, hwsupp]; simp [image_insert]
    have hneg := sign_neg_of_unique_inter hV hvV (mem_filter.mp hw₀F).1
      (mem_lit_supp hvb) (by rw [hw₀supp]; simp) fun u huv huw ↦ by
        rw [hvsupp] at huv; rw [hw₀supp] at huw; simp only [mem_insert, mem_singleton] at huv huw
        rcases huv with rfl | rfl | rfl
        · rfl
        · rcases huw with h | h | h <;> exact absurd (h ▸ (e _).property) hi₀S
        · rcases huw with h | h | h
          exacts [absurd h.symm hzY, absurd h hyp, absurd (h ▸ hyv) hqv]
    dsimp only [res] at hwb; dsimp only at hvb; rw [hvb, hwb] at hneg
    have := litSign_ne_zero b; omega

/-- If the universal linear bound holds for all zero-`3`-core CKR families of dimension `< N`,
then it also holds for any CKR family of dimension `m < N` in which every `3`-core has at most
one outside coordinate with more than `2` crossing vectors. -/
theorem universal_of_every_threeCore_sparse {N : ℕ}
    (hUnivLT : ∀ m < N, ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (∀ A, ¬ IsThreeCore W A) → W.card + 2 * emptyCoordCount W ≤ 4 * m) :
    ∀ m < N, ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (∀ B, IsThreeCore W B → ∃ Y : Finset (Fin m), Y.card ≤ 1 ∧ ∀ z ∉ B ∪ Y,
        (W.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B).Nonempty).card ≤ 2) →
      W.card + 2 * emptyCoordCount W ≤ 4 * m := by
  classical
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmN W hW hsp
    by_cases hcore : ∃ B, IsThreeCore W B
    · obtain ⟨B, hB⟩ := hcore; obtain ⟨Y, hYcard, hYz⟩ := hsp B hB
      set W' := W.filter fun w ↦ vecSupp w ⊆ univ \ B
      set U := (univ \ B).filter fun z ↦ ∀ w ∈ W', z ∉ vecSupp w
      set S' := (univ \ B) \ U; have hUsub : U ⊆ univ \ B := filter_subset _ _
      have hS'card : S'.card + U.card + 3 = m := by
        have h1 : S'.card + U.card = (univ \ B).card := card_sdiff_add_card_eq_card hUsub
        have h2 : (univ \ B).card + B.card = m := card_univ_sdiff
        have h3 := hB.card_eq; omega
      obtain ⟨e', W_S', hW_S', hW_S'c, hW_S'im, hW_S'e, hW_S'core⟩ :=
        restrict_sparse hW (rfl : S'.card = S'.card)
      rw [filter_subset_sdiff_unused] at hW_S'c hW_S'im hW_S'e
      have hIH_S' := ih S'.card (by omega) (by omega) W_S' hW_S' fun B' hB' ↦ by
        rcases hW_S'core B' hB' with hlift | hspB'
        · obtain ⟨Y_W, hYWc, hYWz⟩ := hsp _ hlift
          set Y' := (univ : Finset (Fin S'.card)).filter fun j ↦ (e' j).val ∈ Y_W
          have he'_inj : Function.Injective (fun j : Fin S'.card ↦ (e' j).val) :=
            fun _ _ h ↦ e'.injective (Subtype.ext h)
          refine ⟨Y', by rw [← card_image_of_injective Y' he'_inj]; exact (card_le_card fun x hx ↦
            by obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hj).2).trans hYWc,
            fun z hz ↦ ?_⟩
          have hzB' : (e' z).val ∉ B'.image (fun j ↦ (e' j).val) ∪ Y_W := by
            rw [mem_union]; rintro (h | h)
            · obtain ⟨j, hj, hjz⟩ := mem_image.mp h; exact hz (mem_union_left _ (he'_inj hjz ▸ hj))
            · exact hz (mem_union_right _ (mem_filter.mpr ⟨mem_univ z, h⟩))
          let F_W := W.filter fun w ↦ (e' z).val ∈ vecSupp w ∧
            (vecSupp w ∩ B'.image (fun j ↦ (e' j).val)).Nonempty
          refine ((card_le_card (show (W_S'.filter fun w ↦ z ∈ vecSupp w ∧
              (vecSupp w ∩ B').Nonempty) ⊆ F_W.image (fun v j ↦ v (e' j).val) from
              fun w hw ↦ by
                rw [mem_filter] at hw; obtain ⟨v, hvW', rfl⟩ := mem_image.mp (hW_S'im ▸ hw.1)
                obtain ⟨j, hj⟩ := hw.2.2; rw [mem_inter] at hj
                exact mem_image.mpr ⟨v, mem_filter.mpr ⟨(mem_filter.mp hvW').1,
                  mem_vecSupp.mpr (by simpa [mem_vecSupp] using hw.2.1), ⟨(e' j).val,
                  mem_inter.mpr ⟨mem_vecSupp.mpr (by simpa [mem_vecSupp] using hj.1),
                  mem_image_of_mem _ hj.2⟩⟩⟩, rfl⟩)).trans card_image_le).trans
            (hYWz (e' z).val hzB')
        · exact hspB'
      let c : Fin m → ℕ := fun z ↦ (W.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B).Nonempty).card
      let eW : Fin m → ℕ := fun z ↦ if ∃ b, litVecs W (z, b) = ∅ then 1 else 0
      let eW' : Fin m → ℕ := fun z ↦ if ∃ b, litVecs W' (z, b) = ∅ then 1 else 0
      have hWcard : W.card ≤ 4 + (∑ z ∈ univ \ B, c z) + W'.card := by
        have hle := card_le_union3 (show W ⊆ (W.filter fun w ↦ vecSupp w ⊆ B) ∪
            ((univ \ B).biUnion fun z ↦
              W.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B).Nonempty) ∪ W' from fun w hw ↦ by
          by_cases h1 : vecSupp w ⊆ B
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, h1⟩))
          · by_cases h2 : (vecSupp w ∩ B).Nonempty
            · rw [subset_iff] at h1; push Not at h1; obtain ⟨z, hzw, hzB⟩ := h1
              exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
                ⟨z, mem_sdiff.mpr ⟨mem_univ z, hzB⟩, mem_filter.mpr ⟨hw, hzw, h2⟩⟩))
            · rw [not_nonempty_iff_eq_empty] at h2
              exact mem_union_right _ (mem_filter.mpr ⟨hw, fun x hx ↦ mem_sdiff.mpr
                ⟨mem_univ x, fun hxB ↦ notMem_empty x (h2 ▸ mem_inter.mpr ⟨hx, hxB⟩)⟩⟩))
        have := hB.card_inside_le_four hW
        have : ((univ \ B).biUnion fun z ↦
            W.filter fun w ↦ z ∈ vecSupp w ∧ (vecSupp w ∩ B).Nonempty).card ≤
          ∑ z ∈ univ \ B, c z := card_biUnion_le
        omega
      have heW_eq : emptyCoordCount W = ∑ z ∈ univ \ B, eW z := by
        rw [emptyCoord_eq_sdiff (Q := B) fun z hz ↦ by
          obtain ⟨_, _, _, _, _, _, _, h1c, h2c⟩ := (isThreeCore_iff.mp hB).2 z hz
          exact not_empty_of_both_nonempty (litKind_star_spec (isTwoCycle_iff.mp h1c).1).1
            (litKind_star_spec (isTwoCycle_iff.mp h2c).1).1, card_eq_sum_ones, ← sum_filter]
      have heW'_eq : emptyCoordCount W_S' = ∑ z ∈ S', eW' z := by
        rw [hW_S'e, card_eq_sum_ones, ← sum_filter]
      have hcz_le : ∀ z ∈ univ \ B, c z ≤ 2 + if z ∈ Y then 1 else 0 := fun z hz ↦ by
        by_cases hzY : z ∈ Y
        · simp only [hzY, ↓reduceIte]; exact hB.card_cross_vertex_le_three hW (mem_sdiff.mp hz).2
        · simp only [hzY, ↓reduceIte, add_zero]
          exact hYz z (by rw [mem_union]; exact not_or.mpr ⟨(mem_sdiff.mp hz).2, hzY⟩)
      have hsumU : ∑ z ∈ U, (c z + 2 * eW z) ≤ 4 * U.card + ∑ z ∈ U, if z ∈ Y then 1 else 0 :=
        (sum_le_sum (g := fun z ↦ 4 + if z ∈ Y then 1 else 0) fun z hz ↦ by
          have := hcz_le z (hUsub hz); have : eW z ≤ 1 := by simp only [eW]; split_ifs <;> omega
          omega).trans (by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm])
      have hsumS' : ∑ z ∈ S', (c z + 2 * eW z) ≤
          2 * emptyCoordCount W_S' + ∑ z ∈ S', if z ∈ Y then 1 else 0 :=
        (sum_le_sum (g := fun z ↦ 2 * eW' z + if z ∈ Y then 1 else 0) fun z hz ↦ by
          have hzB := (mem_sdiff.mp (sdiff_subset hz)).2; have hc := hcz_le z (sdiff_subset hz)
          by_cases hcz0 : c z = 0
          · have : eW z ≤ eW' z := emp_ind_le_of_subset (filter_subset _ _) z; omega
          · obtain ⟨w₀, hw₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hcz0); rw [mem_filter] at hw₀
            obtain ⟨s₀, hs₀⟩ := val_eq_litSign hW hw₀.1 hw₀.2.1
            have htouch := (hB.litVecs_subset_touch_of_exists hW hzB s₀
              ⟨w₀, mem_litVecs.mpr ⟨hw₀.1, hs₀⟩, hw₀.2.2⟩).1
            have hemp_s₀ : litVecs W' (z, s₀) = ∅ := by
              rw [litVecs_def, filter_eq_empty_iff]; intro w hw hval
              have hge2 := htouch w (mem_litVecs.mpr ⟨(mem_filter.mp hw).1, hval⟩)
              have hdisj : vecSupp w ∩ B = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
                (mem_sdiff.mp ((mem_filter.mp hw).2 (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
              rw [hdisj, card_empty] at hge2; omega
            have : eW' z = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨s₀, hemp_s₀⟩ h
            have : eW z = 0 := ite_eq_right_iff.mpr fun ⟨b, hbe⟩ ↦ False.elim <| by
              have hnu := (mem_sdiff.mp hz).2; rw [mem_filter] at hnu; push Not at hnu
              obtain ⟨w₁, hw₁W', hzw₁⟩ := hnu (sdiff_subset hz)
              exact two_empty_lits_contra (hW.subset (filter_subset _ _)) hw₁W' hzw₁
                (litVecs_empty_of_subset (filter_subset _ _) hbe) hemp_s₀
                (fun h ↦ by subst h; exact notMem_empty w₀ (hbe ▸ mem_litVecs.mpr ⟨hw₀.1, hs₀⟩))
            omega).trans (by rw [sum_add_distrib, ← mul_sum, heW'_eq])
      have hsumY : (∑ z ∈ U, if z ∈ Y then 1 else 0) + (∑ z ∈ S', if z ∈ Y then 1 else 0) ≤ 1 := by
        rw [← sum_sdiff_split hUsub (fun z ↦ if z ∈ Y then 1 else 0), sum_boole, Nat.cast_id]
        exact (card_le_card fun z hz ↦ (mem_filter.mp hz).2).trans hYcard
      have hsum_all : (∑ z ∈ univ \ B, c z) + 2 * emptyCoordCount W =
          (∑ z ∈ U, (c z + 2 * eW z)) + ∑ z ∈ S', (c z + 2 * eW z) := by
        rw [heW_eq, mul_sum, ← sum_add_distrib, sum_sdiff_split hUsub]
      have hW_S'c' : W_S'.card = W'.card := hW_S'c
      omega
    · push Not at hcore; exact hUnivLT m hmN W hW hcore

/-- Restricting a zero-`3`-core CKR family `V ⊆ ℤⁿ` to a proper coordinate subset `S` satisfies
the universal linear bound on `S` given the inductive hypothesis for dimensions `< n`. -/
theorem universal_restrict_of_no_threeCore {n : ℕ} {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    (hNoCore : ∀ A, ¬ IsThreeCore V A)
    (hUnivLT : ∀ m < n, ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (∀ A, ¬ IsThreeCore W A) → W.card + 2 * emptyCoordCount W ≤ 4 * m)
    {S : Finset (Fin n)}
    (hSlt : S.card < n) :
    (V.filter fun v ↦ vecSupp v ⊆ S).card +
      2 * (S.filter fun i ↦ ∃ b, litVecs (V.filter fun v ↦ vecSupp v ⊆ S) (i, b) = ∅).card ≤
      4 * S.card := by
  obtain ⟨_, W, hW, hWc, _, hWe, hWcore⟩ := restrict_sparse hV (rfl : S.card = S.card)
  have := universal_of_every_threeCore_sparse hUnivLT S.card hSlt W hW
    fun B hB ↦ (hWcore B hB).resolve_left (hNoCore _)
  omega

/-- General peeling bound for a subfamily `C ⊆ V` whose supports each meet a proper coordinate
subset `S` in a single coordinate. -/
theorem peel_singleton_cross {n : ℕ} {V C : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    (hNoCore : ∀ A, ¬ IsThreeCore V A)
    (hUnivLT : ∀ m < n, ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (∀ A, ¬ IsThreeCore W A) → W.card + 2 * emptyCoordCount W ≤ 4 * m)
    {S : Finset (Fin n)} (hSlt : S.card < n) (hCV : C ⊆ V)
    (hC1 : ∀ v ∈ C, ∃ x ∈ S, vecSupp v ∩ S = {x}) {k : ℕ}
    (hU_bd : ∀ x ∈ S, (∀ w ∈ V.filter fun v ↦ vecSupp v ⊆ S, x ∉ vecSupp w) →
      k * (C.filter fun v ↦ x ∈ vecSupp v).card +
        2 * (if ∃ s, litVecs V (x, s) = ∅ then 1 else 0) ≤ 4)
    (hS'_bd : ∀ x ∈ S, ∀ s : Bool, (∀ v ∈ C, x ∈ vecSupp v → v x = litSign s) →
      k * (C.filter fun v ↦ x ∈ vecSupp v).card ≤ 2) :
    k * C.card + (V.filter fun v ↦ vecSupp v ⊆ S).card +
      2 * (S.filter fun x ↦ ∃ s, litVecs V (x, s) = ∅).card ≤ 4 * S.card := by
  classical
  set V_rest := V.filter fun v ↦ vecSupp v ⊆ S
  set U := S.filter fun x ↦ ∀ w ∈ V_rest, x ∉ vecSupp w
  set S' := S \ U; have hUsub : U ⊆ S := filter_subset _ _
  have hS'card : S'.card + U.card = S.card := card_sdiff_add_card_eq_card hUsub
  have hIH := universal_restrict_of_no_threeCore hV hNoCore hUnivLT (S := S') (by omega)
  rw [filter_subset_sdiff_unused] at hIH
  let m : Fin n → ℕ := fun x ↦ (C.filter fun v ↦ x ∈ vecSupp v).card
  let eV : Fin n → ℕ := fun x ↦ if ∃ s, litVecs V (x, s) = ∅ then 1 else 0
  let eR : Fin n → ℕ := fun x ↦ if ∃ s, litVecs V_rest (x, s) = ∅ then 1 else 0
  have hCsum : C.card = ∑ x ∈ S, m x := by
    have hbi : C = S.biUnion fun x ↦ C.filter fun v ↦ x ∈ vecSupp v := by
      ext v; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hv ↦ by obtain ⟨x, hxS, hxi⟩ := hC1 v hv; exact ⟨x, hxS, hv,
        (mem_inter.mp (hxi ▸ mem_singleton_self x)).1⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
    conv_lhs => rw [hbi]
    refine card_biUnion fun x hx y hy hxy ↦ disjoint_left.mpr fun v hvx hvy ↦ ?_
    obtain ⟨hvC, hxv⟩ := mem_filter.mp hvx; obtain ⟨z, _, hzi⟩ := hC1 v hvC
    exact hxy ((mem_singleton.mp (hzi ▸ mem_inter.mpr ⟨hxv, hx⟩)).trans
      (mem_singleton.mp (hzi ▸ mem_inter.mpr ⟨(mem_filter.mp hvy).2, hy⟩)).symm)
  have heV_eq : (S.filter fun x ↦ ∃ s, litVecs V (x, s) = ∅).card = ∑ x ∈ S, eV x := by
    rw [card_eq_sum_ones, ← sum_filter]
  have heR_eq : (S'.filter fun x ↦ ∃ s, litVecs V_rest (x, s) = ∅).card = ∑ x ∈ S', eR x := by
    rw [card_eq_sum_ones, ← sum_filter]
  have hsumU : ∑ x ∈ U, (k * m x + 2 * eV x) ≤ 4 * U.card :=
    (sum_le_sum (g := fun _ ↦ 4) fun x hx ↦ hU_bd x (hUsub hx) (mem_filter.mp hx).2).trans
      (by rw [sum_const, smul_eq_mul, mul_comm])
  have hsumS' : ∑ x ∈ S', (k * m x + 2 * eV x) ≤ 2 * ∑ x ∈ S', eR x :=
    (sum_le_sum (g := fun x ↦ 2 * eR x) fun x hx ↦ by
      have hxS : x ∈ S := sdiff_subset hx
      by_cases hpos : 0 < m x
      · have hnu := (mem_sdiff.mp hx).2; rw [mem_filter] at hnu; push Not at hnu
        obtain ⟨w₀, hw₀R, hxw₀⟩ := hnu hxS; obtain ⟨s, hs⟩ :=
          val_eq_litSign hV (mem_filter.mp hw₀R).1 hxw₀
        have hopp : ∀ v ∈ C, x ∈ vecSupp v → ∀ w ∈ V_rest, x ∈ vecSupp w → v x = -w x := by
          intro v hvC hxv w hwR hxw; obtain ⟨z, _, hzi⟩ := hC1 v hvC
          have hxz : x = z := mem_singleton.mp (hzi ▸ mem_inter.mpr ⟨hxv, hxS⟩)
          have hsing : vecSupp v ∩ vecSupp w = {x} := by
            ext y; simp only [mem_inter, mem_singleton]
            exact ⟨fun ⟨hyv, hyw⟩ ↦ hxz ▸ mem_singleton.mp (hzi ▸ mem_inter.mpr
              ⟨hyv, (mem_filter.mp hwR).2 hyw⟩), by rintro rfl; exact ⟨hxv, hxw⟩⟩
          exact sign_neg_of_inter_vecSupp_eq_singleton hV (hCV hvC) (mem_filter.mp hwR).1 hsing
        have hvx : ∀ v ∈ C, x ∈ vecSupp v → v x = litSign (!s) := fun v hvC hxv ↦ by
          rw [hopp v hvC hxv w₀ hw₀R hxw₀, hs, litSign_not]
        have hkm : k * m x ≤ 2 := hS'_bd x hxS (!s) hvx
        obtain ⟨v₀, hv₀⟩ := card_pos.mp hpos; obtain ⟨hv₀C, hxv₀⟩ := mem_filter.mp hv₀
        have hempR : litVecs V_rest (x, !s) = ∅ := by
          rw [litVecs_def, filter_eq_empty_iff]; intro w hwR hval; dsimp only at hval
          have hneg := hopp v₀ hv₀C hxv₀ w hwR (mem_vecSupp.mpr (hval ▸ litSign_ne_zero (!s)))
          rw [hvx v₀ hv₀C hxv₀, hval] at hneg; have := litSign_ne_zero (!s); omega
        have : eR x = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨!s, hempR⟩ h
        have : eV x = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim <|
          not_empty_of_both_nonempty ⟨w₀, mem_litVecs.mpr ⟨(mem_filter.mp hw₀R).1, hs⟩⟩
            ⟨v₀, mem_litVecs.mpr ⟨hCV hv₀C, hvx v₀ hv₀C hxv₀⟩⟩ h
        omega
      · have hm0 : m x = 0 := by omega
        have : eV x ≤ eR x := emp_ind_le_of_subset (filter_subset _ _) x
        rw [hm0, mul_zero, zero_add]; omega).trans (by rw [← mul_sum])
  have htot : k * C.card + 2 * ∑ x ∈ S, eV x =
      (∑ x ∈ U, (k * m x + 2 * eV x)) + ∑ x ∈ S', (k * m x + 2 * eV x) := by
    rw [hCsum, mul_sum, mul_sum, ← sum_add_distrib, sum_sdiff_split hUsub]
  have hIH' : V_rest.card + 2 * (S'.filter fun x ↦ ∃ s, litVecs V_rest (x, s) = ∅).card ≤
      4 * S'.card := hIH
  omega

/-- Peeling bound for a subfamily `C ⊆ V` whose vectors all have a fixed sign at `p ∉ S` and
support `{p, q, x}` for fixed `q ∉ S` and varying `x ∈ S`. -/
theorem peel_fixed_pair_cross {n : ℕ} {V C : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    (hNoCore : ∀ A, ¬ IsThreeCore V A)
    (hUnivLT : ∀ m < n, ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (∀ A, ¬ IsThreeCore W A) → W.card + 2 * emptyCoordCount W ≤ 4 * m)
    {S : Finset (Fin n)} (hSlt : S.card < n)
    (hCV : C ⊆ V) {p q : Fin n} (hpS : p ∉ S) (hqS : q ∉ S) (sp : ℤ)
    (hC : ∀ v ∈ C, v p = sp ∧ ∃ x ∈ S, vecSupp v = {p, q, x}) :
    2 * C.card + (V.filter fun v ↦ vecSupp v ⊆ S).card +
      2 * (S.filter fun x ↦ ∃ s, litVecs V (x, s) = ∅).card ≤ 4 * S.card := by
  classical
  have hC1 : ∀ v ∈ C, ∃ x ∈ S, vecSupp v ∩ S = {x} := fun v hv ↦ by
    obtain ⟨_, x, hxS, hs⟩ := hC v hv
    exact ⟨x, hxS, inter_eq_singleton_of_triple (by rw [hs]; ext y; simp; tauto) hxS hpS hqS⟩
  have hm_supp : ∀ x ∈ S, ∀ v ∈ C.filter (fun v ↦ x ∈ vecSupp v), vecSupp v = {p, q, x} := by
    intro x hxS v hv; obtain ⟨hvC, hxv⟩ := mem_filter.mp hv; obtain ⟨_, z, _, hs⟩ := hC v hvC
    rw [hs] at hxv; simp only [mem_insert, mem_singleton] at hxv
    rcases hxv with rfl | rfl | rfl <;> [exact absurd hxS hpS; exact absurd hxS hqS; exact hs]
  have hm2 : ∀ x ∈ S, (C.filter fun v ↦ x ∈ vecSupp v).card ≤ 2 := fun x hx ↦
    (card_le_card fun v hv ↦ mem_filter.mpr ⟨hCV (mem_filter.mp hv).1, hm_supp x hx v hv,
      (hC v (mem_filter.mp hv).1).1⟩).trans
      (card_filter_vecSupp_eq_and_coord_le_two hV {p, q, x} (by simp) sp)
  have hm1 : ∀ x ∈ S, ∀ sx : ℤ, (∀ v ∈ C, x ∈ vecSupp v → v x = sx) →
      (C.filter fun v ↦ x ∈ vecSupp v).card ≤ 1 := fun x hx sx hfix ↦
    (card_le_card fun v hv ↦ mem_filter.mpr ⟨hCV (mem_filter.mp hv).1, hm_supp x hx v hv,
      (hC v (mem_filter.mp hv).1).1, hfix v (mem_filter.mp hv).1 (mem_filter.mp hv).2⟩).trans
      (card_filter_vecSupp_eq_and_two_coords_le_one hV {p, q, x}
        (fun h : p = x ↦ hpS (h ▸ hx)) (by simp) (by simp) sp sx)
  exact peel_singleton_cross hV hNoCore hUnivLT hSlt hCV hC1 (k := 2)
    (fun x hx _ ↦ by
      by_cases hex : ∃ b, litVecs V (x, b) = ∅
      · rcases hex with ⟨sx, hsx⟩
        have := hm1 x hx (litSign (!sx)) fun v hv hxv ↦
          val_eq_neg_litSign_of_empty hV (hCV hv) hxv hsx
        have hhex : ∃ b, litVecs V (x, b) = ∅ := ⟨sx, hsx⟩; simp only [hhex, ↓reduceIte]; omega
      · have := hm2 x hx; simp only [hex, ↓reduceIte]; omega)
    (fun x hx σ hfix ↦ by have := hm1 x hx (litSign σ) hfix; omega)

/-! ## All-Empty-Literal and Small-Dimension Bounds -/

/-- If every coordinate has at least one empty literal in a CKR family `V ⊆ ℤⁿ`, then
`V.card ≤ n`. -/
theorem card_le_of_all_empty_lit {n : ℕ} {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    (hall : ∀ i : Fin n, ∃ b : Bool, litVecs V (i, b) = ∅) : V.card ≤ n := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn2 : n ≤ 2; · rw [eq_empty_of_le_two hV hn2, card_empty]; omega
    by_cases hn3 : n = 3
    · subst hn3
      exact (card_le_two_of_fin_three_empty_lit hV (hall 0).choose_spec).trans (by decide)
    have hfixed : ∀ i : Fin n, ∀ v ∈ V, i ∈ vecSupp v → v i = litSign (!(hall i).choose) :=
      fun i v hv hiv ↦ val_eq_neg_litSign_of_empty hV hv hiv (hall i).choose_spec
    have huniq_supp : ∀ S : Finset (Fin n), (V.filter fun v ↦ vecSupp v = S).card ≤ 1 := fun S ↦
      card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ by
        rw [mem_filter] at hv₁ hv₂; have hc : S.card = 3 := hv₁.2 ▸ card_vecSupp_eq_three hV hv₁.1
        obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
        obtain ⟨b, hb⟩ :=
          card_pos.mp (by rw [card_erase_of_mem ha, hc]; omega : 0 < (S.erase a).card)
        obtain ⟨hba, hbS⟩ := mem_erase.mp hb
        exact eq_of_vecSupp_eq_of_eq_on_two hV hv₁.1 hv₂.1 (hv₁.2.trans hv₂.2.symm) hba.symm
          (hv₁.2 ▸ ha) (hv₁.2 ▸ hbS)
          ((hfixed a v₁ hv₁.1 (hv₁.2 ▸ ha)).trans (hfixed a v₂ hv₂.1 (hv₂.2 ▸ ha)).symm)
          ((hfixed b v₁ hv₁.1 (hv₁.2 ▸ hbS)).trans (hfixed b v₂ hv₂.1 (hv₂.2 ▸ hbS)).symm)
    by_cases hn4 : n = 4
    · subst hn4
      rw [card_eq_sum_card_fiberwise (t := (univ : Finset (Fin 4)).powersetCard 3) (f := vecSupp)
        fun v hv ↦ mem_powersetCard.mpr ⟨subset_univ _, card_vecSupp_eq_three hV hv⟩]
      exact (sum_le_sum fun S _ ↦ huniq_supp S).trans (by simp [card_powersetCard])
    by_cases hdeg : ∀ i : Fin n, (V.filter fun v ↦ i ∈ vecSupp v).card ≤ 3
    · have hdc : 3 * V.card = ∑ i : Fin n, (V.filter fun v ↦ i ∈ vecSupp v).card := by
        have h1 : 3 * V.card = ∑ v ∈ V, (vecSupp v).card := by
          rw [sum_congr rfl fun v hv ↦ card_vecSupp_eq_three hV hv, sum_const, smul_eq_mul,
            mul_comm]
        rw [h1]; simp only [card_eq_sum_ones, sum_filter]; rw [sum_comm]
        exact sum_congr rfl fun v _ ↦ by rw [← sum_filter, filter_univ_mem]
      have := (sum_le_sum fun i _ ↦ hdeg i).trans (by simp [mul_comm] : ∑ _ : Fin n, 3 ≤ 3 * n)
      omega
    push Not at hdeg; obtain ⟨i, hi4⟩ := hdeg
    set si := !(hall i).choose; set L := litVecs V (i, si)
    have hlit_eq : L = V.filter fun v ↦ i ∈ vecSupp v := by
      ext v; simp only [L, mem_litVecs, mem_filter]
      exact ⟨fun ⟨hv, hvi⟩ ↦ ⟨hv, mem_vecSupp.mpr (hvi ▸ litSign_ne_zero si)⟩,
        fun ⟨hv, hiv⟩ ↦ ⟨hv, hfixed i v hv hiv⟩⟩
    have hcard_lit : 4 ≤ L.card := hlit_eq ▸ hi4
    have hcard_edges : (litEdges V (i, si)).card = L.card := by
      rw [litEdges_def, card_image_of_injOn]; intro v₁ hv₁ v₂ hv₂ heq
      have h1 := mem_litVecs.mp hv₁; have h2 := mem_litVecs.mp hv₂
      have h1i : i ∈ vecSupp v₁ := mem_vecSupp.mpr (h1.2 ▸ litSign_ne_zero si)
      have h2i : i ∈ vecSupp v₂ := mem_vecSupp.mpr (h2.2 ▸ litSign_ne_zero si)
      have hsupp : vecSupp v₁ = vecSupp v₂ := by
        rw [← insert_erase h1i, ← insert_erase h2i]
        exact congrArg (insert i) heq
      exact card_le_one.mp (huniq_supp (vecSupp v₁)) v₁ (mem_filter.mpr ⟨h1.1, rfl⟩) v₂
        (mem_filter.mpr ⟨h2.1, hsupp.symm⟩)
    obtain ⟨c, hst⟩ : ∃ c : Fin n, litKind V (i, si) = .star c := by
      cases hk : litKind V (i, si) with
      | empty => have h0 : L = ∅ :=
        (litKind_empty_iff hV).mp hk; rw [h0, card_empty] at hcard_lit; omega
      | triangle T =>
        have hspec := litKind_triangle_spec hV hk
        rw [hspec.2.2.1, card_powersetCard, hspec.1] at hcard_edges
        have : Nat.choose 3 2 = 3 := by decide
        omega
      | star c => exact ⟨c, rfl⟩
    obtain ⟨_, hci, _, hcmem⟩ := litKind_star_spec hst
    set X := (univ : Finset (Fin n)).filter fun x ↦ x ≠ i ∧ x ≠ c ∧ ∃ w ∈ L, vecSupp w = {i, c, x}
    have hL_le_X : L.card ≤ X.card :=
      (card_le_card (show L ⊆ X.biUnion fun x ↦ V.filter fun v ↦ vecSupp v = {i, c, x} from
        fun w hw ↦ by
          have hwm := mem_litVecs.mp hw
          obtain ⟨x, hxi, hxc, _, hs⟩ := exists_third_of_three (card_vecSupp_eq_three hV hwm.1)
            hci.symm (mem_vecSupp.mpr (hwm.2 ▸ litSign_ne_zero si)) (hcmem w hw)
          exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hxi, hxc, w, hw, hs⟩,
            mem_filter.mpr ⟨hwm.1, hs⟩⟩)).trans
      (card_biUnion_le.trans ((sum_le_sum fun x _ ↦ huniq_supp {i, c, x}).trans (by simp)))
    have hc_imp_i : ∀ v ∈ V, c ∈ vecSupp v → i ∈ vecSupp v := fun v hv hcv ↦ by_contra fun hiv ↦ by
      obtain ⟨x, hxX, hxv⟩ : ∃ x ∈ X, x ∉ vecSupp v := by_contra fun hsub ↦ by
        push Not at hsub; have := card_le_card (show X ⊆ vecSupp v from hsub)
        rw [card_vecSupp_eq_three hV hv] at this; omega
      obtain ⟨w, hwL, hws⟩ := (mem_filter.mp hxX).2.2.2
      have hsing : vecSupp v ∩ vecSupp w = {c} := by
        rw [inter_comm]
        exact inter_eq_singleton_of_triple (by rw [hws]; ext y; simp; tauto) hcv hiv hxv
      have hneg := sign_neg_of_inter_vecSupp_eq_singleton hV hv (mem_litVecs.mp hwL).1 hsing
      rw [hfixed c v hv hcv, hfixed c w (mem_litVecs.mp hwL).1 (by rw [hws]; simp)] at hneg
      have := litSign_ne_zero (!(hall c).choose); omega
    set K := insert i (insert c X); set R := univ \ K
    have hKcard : K.card = X.card + 2 := by
      rw [card_insert_of_notMem (by simp [X, hci.symm]), card_insert_of_notMem (by simp [X])]
    have hRcard : R.card + K.card = n := card_univ_sdiff
    have hno_cross : ∀ v ∈ V, v ∉ L → vecSupp v ⊆ R := fun v hv hvL x hxv ↦
      mem_sdiff.mpr ⟨mem_univ x, fun hxK ↦ by
        have hiv : i ∉ vecSupp v := fun hi' ↦ hvL (hlit_eq.symm ▸ mem_filter.mpr ⟨hv, hi'⟩)
        have hcv : c ∉ vecSupp v := fun hc' ↦ hiv (hc_imp_i v hv hc')
        simp only [K, mem_insert] at hxK; rcases hxK with rfl | rfl | hxX
        · exact hiv hxv
        · exact hcv hxv
        · obtain ⟨w, hwL, hws⟩ := (mem_filter.mp hxX).2.2.2
          have hsing : vecSupp v ∩ vecSupp w = {x} := by
            rw [inter_comm]
            exact inter_eq_singleton_of_triple (by rw [hws]; ext y; simp; tauto) hxv hiv hcv
          have hneg := sign_neg_of_inter_vecSupp_eq_singleton hV hv (mem_litVecs.mp hwL).1 hsing
          rw [hfixed x v hv hxv, hfixed x w (mem_litVecs.mp hwL).1 (by rw [hws]; simp)] at hneg
          have := litSign_ne_zero (!(hall x).choose); omega⟩
    obtain ⟨e, W, hW, hWc, hWim, _, _⟩ := restrict_sparse hV (rfl : R.card = R.card)
    have hWle : W.card ≤ R.card := ih R.card (by omega) hW fun j ↦ ⟨(hall (e j).val).choose, by
      rw [litVecs_def, filter_eq_empty_iff]; intro w hw hval
      obtain ⟨v, hvF, rfl⟩ := mem_image.mp (hWim ▸ hw)
      exact notMem_empty v ((hall (e j).val).choose_spec ▸ mem_litVecs.mpr ⟨(mem_filter.mp hvF).1,
        hval⟩)⟩
    have hVle : V.card ≤ L.card + (V.filter fun v ↦ vecSupp v ⊆ R).card :=
      (card_le_card fun v hv ↦ by
        by_cases hL : v ∈ L; exacts [mem_union_left _ hL,
          mem_union_right _ (mem_filter.mpr ⟨hv, hno_cross v hv hL⟩)]).trans (card_union_le _ _)
    omega

/-- For any CKR family in dimension `n ≤ 4`, `V.card + 2 * emptyCoordCount V ≤ 4 * n`. -/
theorem card_le_four_mul_sub_two_mul_of_le_four {n : ℕ} {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V) (hn : n ≤ 4) : V.card + 2 * emptyCoordCount V ≤ 4 * n := by
  have he : emptyCoordCount V ≤ n := (emptyCoordCount_def V ▸ card_filter_le _ _).trans (by simp)
  by_cases hn2 : n ≤ 2
  · have : V.card = 0 := by rw [eq_empty_of_le_two hV hn2, card_empty]
    omega
  by_cases hn3 : n = 3
  · subst hn3; by_cases he0 : emptyCoordCount V = 0
    · have : V.card ≤ 4 := (card_le_card fun v hv ↦ mem_filter.mpr ⟨hv, eq_of_subset_of_card_le
        (subset_univ _) (by simp [card_vecSupp_eq_three hV hv])⟩).trans
        (card_filter_vecSupp_eq_le_four hV univ); omega
    · obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero (emptyCoordCount_def V ▸ he0))
      have := card_le_two_of_fin_three_empty_lit hV (mem_filter.mp hi).2.choose_spec; omega
  have hn4 : n = 4 := by omega
  subst hn4; by_cases he0 : emptyCoordCount V = 0
  · have : V.card ≤ 16 := by
      simpa [subset_univ] using card_filter_vecSupp_subset_four_le_sixteen hV (Q := univ) (by simp)
    omega
  by_cases he4 : emptyCoordCount V = 4
  · have hsub : (univ : Finset (Fin 4)).filter (fun i ↦ ∃ b : Bool, litVecs V (i, b) = ∅) = univ :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [← emptyCoordCount_def, he4]; simp)
    have := card_le_of_all_empty_lit hV fun i ↦
      (mem_filter.mp (show i ∈ (univ : Finset (Fin 4)).filter
        (fun i ↦ ∃ b : Bool, litVecs V (i, b) = ∅) from hsub.symm ▸ mem_univ i)).2
    omega
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (univ.filter fun i : Fin 4 ↦
    ∃ b, litVecs V (i, b) = ∅).card by rw [← emptyCoordCount_def]; omega)
  have := card_le_ten_of_fin_four_empty_lit hV (mem_filter.mp hi).2.choose_spec; omega

/-! ## Paired-Coordinate Peeling -/

private theorem peel_paired_coord_universal_aux {n : ℕ} {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A) {a b : Fin n} (hab : a ≠ b)
    (ht : litKind V (a, true) = .star b) (hf : litKind V (a, false) = .star b)
    (hb : ∀ v ∈ V, b ∈ vecSupp v → a ∈ vecSupp v)
    (hUnivLT : ∀ m < n, ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (∀ A, ¬ IsThreeCore W A) → W.card + 2 * emptyCoordCount W ≤ 4 * m) :
    V.card + 2 * emptyCoordCount V + 8 ≤ 4 * n := by
  classical
  set S := (univ : Finset (Fin n)) \ {a, b}; set V_ab := V.filter fun v ↦ a ∈ vecSupp v
  have hScard : S.card + 2 = n := by rw [← card_pair hab]; exact card_univ_sdiff
  have hVab_b : ∀ v ∈ V_ab, b ∈ vecSupp v := fun v hv ↦ by
    obtain ⟨hvV, hav⟩ := mem_filter.mp hv
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hvV) hav with h | h
    · exact (litKind_star_mem_vecSupp ht).2 v (mem_litVecs.mpr ⟨hvV, by simpa using h⟩)
    · exact (litKind_star_mem_vecSupp hf).2 v (mem_litVecs.mpr ⟨hvV, by simpa using h⟩)
  have hVab_supp : ∀ v ∈ V_ab, ∃ x ∈ S, vecSupp v = {b, a, x} := fun v hv ↦ by
    obtain ⟨x, hxb, hxa, _, hs⟩ := exists_third_of_three
      (card_vecSupp_eq_three hV (mem_filter.mp hv).1) hab.symm (hVab_b v hv) (mem_filter.mp hv).2
    exact ⟨x, mem_sdiff.mpr ⟨mem_univ x, by simp [hxa, hxb]⟩, hs⟩
  have hV_split : V.card ≤ V_ab.card + (V.filter fun v ↦ vecSupp v ⊆ S).card :=
    (card_le_card fun v hv ↦ by
      by_cases ha : a ∈ vecSupp v; · exact mem_union_left _ (mem_filter.mpr ⟨hv, ha⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv, fun x hx ↦ mem_sdiff.mpr ⟨mem_univ x, by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h ↦ ha (h ▸ hx), fun h ↦ ha (hb v hv (h ▸ hx))⟩⟩⟩)).trans (card_union_le _ _)
  have hVab_ge2 : 2 ≤ V_ab.card := by
    obtain ⟨v₁, hv₁⟩ := (litKind_star_spec ht).1; obtain ⟨v₂, hv₂⟩ := (litKind_star_spec hf).1
    have h1 := (mem_litVecs.mp hv₁).2; have h2 := (mem_litVecs.mp hv₂).2
    have hne : v₁ ≠ v₂ := fun h ↦ by rw [h] at h1; simp at h1 h2; omega
    refine (card_pair hne).symm.trans_le (card_le_card fun v hv ↦ by
      simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl
      · exact mem_filter.mpr ⟨(mem_litVecs.mp hv₁).1, mem_vecSupp.mpr (h1 ▸ litSign_ne_zero _)⟩
      · exact mem_filter.mpr ⟨(mem_litVecs.mp hv₂).1, mem_vecSupp.mpr (h2 ▸ litSign_ne_zero _)⟩)
  have heV_eq : emptyCoordCount V = (if ∃ s, litVecs V (b, s) = ∅ then 1 else 0) +
      (S.filter fun x ↦ ∃ s, litVecs V (x, s) = ∅).card := by
    have huniv : (univ : Finset (Fin n)) = insert a (insert b S) := by
      ext x; simp only [S, mem_univ, mem_insert, mem_sdiff, mem_singleton, true_iff]; tauto
    rw [emptyCoordCount_def, card_eq_sum_ones, sum_filter, huniv, sum_insert (by simp [S, hab]),
      sum_insert (by simp [S]), ite_eq_right_iff.mpr fun h ↦ False.elim <|
        not_empty_of_both_nonempty (litKind_star_spec ht).1 (litKind_star_spec hf).1 h,
      zero_add, card_eq_sum_ones, sum_filter]
  by_cases heb : ∃ s, litVecs V (b, s) = ∅
  · obtain ⟨sb, hsb⟩ := heb
    have := peel_fixed_pair_cross hV hNoCore hUnivLT (C := V_ab) (S := S) (by omega)
      (filter_subset _ _) (by simp [S]) (by simp [S]) (litSign (!sb)) fun v hv ↦
        ⟨val_eq_neg_litSign_of_empty hV (mem_filter.mp hv).1 (hVab_b v hv) hsb, hVab_supp v hv⟩
    have : (if ∃ s, litVecs V (b, s) = ∅ then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨sb, hsb⟩ h
    omega
  · have hm_supp : ∀ x ∈ S, ∀ v ∈ V_ab.filter (fun v ↦ x ∈ vecSupp v), vecSupp v = {b, a, x} := by
      intro x hx v hv; obtain ⟨hvab, hxv⟩ := mem_filter.mp hv; obtain ⟨_, _, hs⟩ := hVab_supp v hvab
      rw [hs] at hxv; simp only [mem_insert, mem_singleton] at hxv
      rcases hxv with rfl | rfl | rfl <;> [simp [S] at hx; simp [S] at hx; exact hs]
    have := peel_singleton_cross hV hNoCore hUnivLT (C := V_ab) (S := S) (by omega)
      (filter_subset _ _) (fun v hv ↦ by
        obtain ⟨x, hxS, hs⟩ := hVab_supp v hv
        exact ⟨x, hxS, inter_eq_singleton_of_triple (a := x) (b := b) (c := a)
          (by rw [hs]; ext y; simp; tauto) hxS (by simp [S]) (by simp [S])⟩)
      (k := 1) (fun x hx _ ↦ by
        by_cases hex : ∃ s, litVecs V (x, s) = ∅
        · rcases hex with ⟨sx, hsx⟩
          have hm := (card_le_card (show (V_ab.filter fun v ↦ x ∈ vecSupp v) ⊆
              V.filter fun v ↦ vecSupp v = {b, a, x} ∧ v x = litSign (!sx) from fun v hv ↦
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,
              hm_supp x hx v hv, val_eq_neg_litSign_of_empty hV
                (mem_filter.mp (mem_filter.mp hv).1).1 (mem_filter.mp hv).2 hsx⟩)).trans
            (card_filter_vecSupp_eq_and_coord_le_two hV {b, a, x} (by simp) (litSign (!sx)))
          have hhex : ∃ s, litVecs V (x, s) = ∅ := ⟨sx, hsx⟩; simp only [hhex, ↓reduceIte]; omega
        · have hm := (card_le_card (show (V_ab.filter fun v ↦ x ∈ vecSupp v) ⊆
              V.filter fun v ↦ vecSupp v = {b, a, x} from fun v hv ↦
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,
              hm_supp x hx v hv⟩)).trans (card_filter_vecSupp_eq_le_four hV {b, a, x})
          simp only [hex, ↓reduceIte]; omega)
      (fun x hx s hfix ↦ by
        have hm := (card_le_card (show (V_ab.filter fun v ↦ x ∈ vecSupp v) ⊆
            V.filter fun v ↦ vecSupp v = {b, a, x} ∧ v x = litSign s from fun v hv ↦
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,
            hm_supp x hx v hv, hfix v (mem_filter.mp hv).1 (mem_filter.mp hv).2⟩)).trans
          (card_filter_vecSupp_eq_and_coord_le_two hV {b, a, x} (by simp) (litSign s))
        omega)
    have : (if ∃ s, litVecs V (b, s) = ∅ then 1 else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (heb h)
    omega

/-- If two distinct coordinates `a ≠ b` are paired (both literals of `a` are stars centered at `b`,
and every vector containing `b` also contains `a`), then in a zero-`3`-core family the universal
linear bound holds with slack `8`. -/
theorem peel_paired_coord_universal {n : ℕ} {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    (hNoCore : ∀ A, ¬ IsThreeCore V A) {a b : Fin n} (hab : a ≠ b)
    (ht : litKind V (a, true) = .star b) (hf : litKind V (a, false) = .star b)
    (hb : ∀ v ∈ V, b ∈ vecSupp v → a ∈ vecSupp v)
    (hUnivLT : ∀ m < n, ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (∀ A, ¬ IsThreeCore W A) → W.card + 2 * emptyCoordCount W ≤ 4 * m) :
    V.card + 2 * emptyCoordCount V + 8 ≤ 4 * n :=
  peel_paired_coord_universal_aux hV hNoCore hab ht hf hb hUnivLT

end

end Combinatorics.CKR
