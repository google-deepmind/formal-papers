module

public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.LinkStructure
public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.ArithmeticBounds

import Mathlib.Data.Fintype.EquivFin

/-!
# Six-Dimensional Path-of-Length-2 Bound and Inductive Reductions for CKR Families

This module proves the sharp `6`-dimensional upper bound `|V| ≤ 16` for CKR families containing
a signed path of length `2`, together with coordinate restriction, disconnected-support split
reductions, unused-coordinate induction steps, and small-dimension empty-literal bounds.

All results are proved under standard Lean axioms.
-/

namespace Combinatorics.CKR

open Finset

public section

/-! ## Auxiliary Support and Coordinate-Killing Lemmas -/

private theorem finset_eq_triple_aux {α : Type*} [DecidableEq α] {S : Finset α} {x y z : α}
    (hc : S.card = 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : S = {x, y, z} :=
  (eq_of_subset_of_card_le (fun w hw ↦ by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption)
    (by rw [hc, card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz])).symm

private theorem card_triple_and_compl {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ({a, b, c} : Finset (Fin 6)).card = 3 ∧ (univ \ ({a, b, c} : Finset (Fin 6))).card = 3 := by
  have hC : ({a, b, c} : Finset (Fin 6)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  exact ⟨hC, by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hC]⟩

private theorem card_le_mul_aux {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) {k : ℕ} (hmap : ∀ a ∈ s, f a ∈ t)
    (hf : ∀ b ∈ t, (s.filter (fun a ↦ f a = b)).card ≤ k) : s.card ≤ t.card * k := by
  rw [card_eq_sum_card_fiberwise hmap]
  exact (sum_le_sum hf).trans (by simp)

private theorem coord_eq_litSign_of_not_mem_star {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {b c : Fin 6} {sb sc : Bool} (h2 : IsTwoCycle V (b, !sb) (c, sc))
    {v : Fin 6 → ℤ} (hv : v ∈ V) (hb : b ∈ vecSupp v) (hc : c ∉ vecSupp v) : v b = litSign sb := by
  have hst := (litKind_star_mem_vecSupp (isTwoCycle_iff.mp h2).1).2
  rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) hb with h | h <;> cases sb
  · exact absurd (hst v (mem_litVecs.mpr ⟨hv, by simpa using h⟩)) hc
  · simpa using h
  · simpa using h
  · exact absurd (hst v (mem_litVecs.mpr ⟨hv, by simpa using h⟩)) hc

private theorem opp_of_two_on_triple {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a x y : Fin 6} (hax : a ≠ x) (hay : a ≠ y) {v₁ v₂ : Fin 6 → ℤ}
    (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V) (hne : v₁ ≠ v₂)
    (hs₁ : vecSupp v₁ = {a, x, y}) (hs₂ : vecSupp v₂ = {a, x, y}) (ha : v₁ a = v₂ a) :
    v₁ x ≠ v₂ x ∧ v₁ y ≠ v₂ y := by
  have hx := neg_of_vecSupp_eq_of_coord_eq_of_ne hV hv₁ hv₂ hne hs₁ hs₂
    (by simp) ha (by simp) hax.symm
  have hy := neg_of_vecSupp_eq_of_coord_eq_of_ne hV hv₁ hv₂ hne hs₁ hs₂
    (by simp) ha (by simp) hay.symm
  have hx0 : v₂ x ≠ 0 := mem_vecSupp.mp (by rw [hs₂]; simp)
  have hy0 : v₂ y ≠ 0 := mem_vecSupp.mp (by rw [hs₂]; simp)
  exact ⟨by omega, by omega⟩

private theorem coord_ne_of_two_opposite {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {p q x : Fin 6} {w v₁ v₂ : Fin 6 → ℤ}
    (hw : w ∈ V) (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V) (hsupp : vecSupp w = {p, q, x})
    (hp₁ : p ∉ vecSupp v₁) (hq₁ : q ∉ vecSupp v₁) (hx₁ : x ∈ vecSupp v₁)
    (hp₂ : p ∉ vecSupp v₂) (hq₂ : q ∉ vecSupp v₂) (hx₂ : x ∈ vecSupp v₂)
    (hopp : v₁ x ≠ v₂ x) : False := by
  have hinter : ∀ {v : Fin 6 → ℤ}, p ∉ vecSupp v → q ∉ vecSupp v → x ∈ vecSupp v →
      vecSupp w ∩ vecSupp v = {x} := fun {v} hp hq hx ↦ by
    ext y; simp only [mem_inter, hsupp, mem_insert, mem_singleton]
    refine ⟨fun ⟨hyw, hyv⟩ ↦ ?_, by rintro rfl; exact ⟨Or.inr (Or.inr rfl), hx⟩⟩
    rcases hyw with rfl | rfl | rfl
    · exact absurd hyv hp
    · exact absurd hyv hq
    · rfl
  have h1 := sign_neg_of_inter_vecSupp_eq_singleton hV hw hv₁ (hinter hp₁ hq₁ hx₁)
  have h2 := sign_neg_of_inter_vecSupp_eq_singleton hV hw hv₂ (hinter hp₂ hq₂ hx₂)
  omega

private theorem pair_filter_unique_ext {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {C : Finset (Fin 6)} (hC : C.card = 3) {p q : Fin 6} (hpq : p ≠ q)
    (hpC : p ∈ C) (hqC : q ∈ C) {v : Fin 6 → ℤ} (hv : v ∈ V)
    (hpv : p ∈ vecSupp v) (hqv : q ∈ vecSupp v) (hneC : vecSupp v ≠ C) :
    ∃ x ∈ univ \ C, vecSupp v = {p, q, x} := by
  have hcard := card_vecSupp_eq_three hV hv
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp
    (by rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hqv⟩), card_erase_of_mem hpv, hcard])
  obtain ⟨hxq, hxer⟩ := mem_erase.mp (hx_eq ▸ mem_singleton_self x)
  obtain ⟨hxp, hxv⟩ := mem_erase.mp hxer
  have hsupp := finset_eq_triple_aux hcard hpq hxp.symm hxq.symm hpv hqv hxv
  exact ⟨x, mem_sdiff.mpr ⟨mem_univ x, fun hxC ↦
    hneC (hsupp.trans (finset_eq_triple_aux hC hpq hxp.symm hxq.symm hpC hqC hxC).symm)⟩, hsupp⟩

private theorem card_pair_filter_le_of_killed {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {C K : Finset (Fin 6)} (hC : C.card = 3) (hK : K ⊆ univ \ C)
    {p q : Fin 6} (hpq : p ≠ q) (hpC : p ∈ C) (hqC : q ∈ C)
    {sp sq : ℤ} (hsp : sp ≠ 0) (hsq : sq ≠ 0)
    (hkill : ∀ x ∈ K, ∃ v₁ ∈ V, ∃ v₂ ∈ V,
      p ∉ vecSupp v₁ ∧ q ∉ vecSupp v₁ ∧ x ∈ vecSupp v₁ ∧
      p ∉ vecSupp v₂ ∧ q ∉ vecSupp v₂ ∧ x ∈ vecSupp v₂ ∧ v₁ x ≠ v₂ x) :
    (V.filter (fun v ↦ v p = sp ∧ v q = sq ∧ vecSupp v ≠ C)).card ≤ 3 - K.card := by
  set S := (univ \ C) \ K
  set F := V.filter (fun v ↦ v p = sp ∧ v q = sq ∧ vecSupp v ≠ C)
  have hScard : S.card = 3 - K.card := by
    rw [card_sdiff_of_subset hK, card_sdiff, inter_univ, card_univ, Fintype.card_fin, hC]
  have h := card_le_mul_aux (s := F)
    (t := S.image (fun x ↦ ({p, q, x} : Finset (Fin 6)))) vecSupp (k := 1)
    (fun v hv ↦ by
      obtain ⟨hvV, hvp, hvq, hneC⟩ := mem_filter.mp hv
      obtain ⟨x, hxR, hsupp⟩ := pair_filter_unique_ext hV hC hpq hpC hqC hvV
        (mem_vecSupp.mpr (hvp ▸ hsp)) (mem_vecSupp.mpr (hvq ▸ hsq)) hneC
      refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hxR, fun hxK ↦ ?_⟩, hsupp.symm⟩
      obtain ⟨v₁, hv₁, v₂, hv₂, hp₁, hq₁, hx₁, hp₂, hq₂, hx₂, hopp⟩ := hkill x hxK
      exact coord_ne_of_two_opposite hV hvV hv₁ hv₂ hsupp hp₁ hq₁ hx₁ hp₂ hq₂ hx₂ hopp)
    (fun T hT ↦ by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hT
      exact (card_le_card fun v hv ↦ by
        simp only [F, mem_filter] at hv ⊢; exact ⟨hv.1.1, hv.2, hv.1.2.1, hv.1.2.2.1⟩).trans
        (card_filter_vecSupp_eq_and_two_coords_le_one hV {p, q, x} hpq (by simp) (by simp) sp sq))
  have himg := card_image_le (s := S) (f := fun x ↦ ({p, q, x} : Finset (Fin 6)))
  omega

/-! ## One-Sided Path Coupling Lemmas -/

private theorem side_star_sub_bounds {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b c u : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {sa sb sc : Bool} (h2 : IsTwoCycle V (b, !sb) (c, sc))
    (hstar : litKind V (a, !sa) = .star u) (huR : u ∈ univ \ ({a, b, c} : Finset (Fin 6))) :
    ((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0)).card ≤ 5 ∧
    ((∀ v ∈ (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0), v b ≠ 0) →
      ((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0)).card ≤ 1) ∧
    ((∀ v ∈ (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0), v b = 0) →
      ((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0)).card ≤ 4) ∧
    ((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0)).card +
      (V.filter (fun v ↦ v b = litSign (!sb) ∧ v c = litSign sc ∧
        vecSupp v ≠ {a, b, c})).card ≤ 6 ∧
    (V.filter (fun v ↦ v a = litSign (!sa) ∧ v c = litSign (!sc) ∧
      vecSupp v ≠ {a, b, c})).card ≤ 1 := by
  set C : Finset (Fin 6) := {a, b, c}
  set R : Finset (Fin 6) := univ \ C
  set V_P2 := V.filter (fun v ↦ v b = litSign (!sb) ∧ v c = litSign sc ∧ vecSupp v ≠ C)
  set V_ac := V.filter (fun v ↦ v a = litSign (!sa) ∧ v c = litSign (!sc) ∧ vecSupp v ≠ C)
  set V_a' := (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ C ∧ v c = 0)
  obtain ⟨hCcard, hRcard⟩ := card_triple_and_compl hab hbc hac
  have hRcard' : R.card = 3 := hRcard
  have hnotC : ∀ {w : Fin 6}, w ∈ R → w ≠ a ∧ w ≠ b ∧ w ≠ c := fun {w} hw ↦
    ⟨fun h ↦ (mem_sdiff.mp hw).2 (by simp [C, h]), fun h ↦ (mem_sdiff.mp hw).2 (by simp [C, h]),
     fun h ↦ (mem_sdiff.mp hw).2 (by simp [C, h])⟩
  obtain ⟨hua, hub, huc⟩ := hnotC huR
  obtain ⟨y, z, hyz, hyz_eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem huR, hRcard'])
  have hyu_R := mem_erase.mp (hyz_eq ▸ by simp : y ∈ R.erase u)
  have hzu_R := mem_erase.mp (hyz_eq ▸ by simp : z ∈ R.erase u)
  have hReq : R = {u, y, z} :=
    finset_eq_triple_aux hRcard' hyu_R.1.symm hzu_R.1.symm hyz huR hyu_R.2 hzu_R.2
  have hVac : V_ac.card ≤ 1 :=
    (card_le_card fun v hv ↦ by
      obtain ⟨hvV, hva, hvc, _⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hvV, finset_eq_triple_aux (card_vecSupp_eq_three hV hvV)
        hac hua.symm huc.symm (mem_vecSupp.mpr (hva ▸ litSign_ne_zero _))
        (mem_vecSupp.mpr (hvc ▸ litSign_ne_zero _))
        ((litKind_star_mem_vecSupp hstar).2 v (mem_litVecs.mpr ⟨hvV, hva⟩)), hva, hvc⟩).trans
      (card_filter_vecSupp_eq_and_two_coords_le_one hV {a, c, u} hac
        (by simp) (by simp) (litSign (!sa)) (litSign (!sc)))
  set Fb := V_a'.filter (fun v ↦ vecSupp v = {a, u, b})
  set Fy := V_a'.filter (fun v ↦ vecSupp v = {a, u, y})
  set Fz := V_a'.filter (fun v ↦ vecSupp v = {a, u, z})
  have hVa_le : V_a'.card ≤ Fb.card + Fy.card + Fz.card :=
    (card_le_card fun v hv ↦ by
      obtain ⟨hlv, _, hvc0⟩ := mem_filter.mp hv; obtain ⟨hvV, hva⟩ := mem_litVecs.mp hlv
      have hav : a ∈ vecSupp v := mem_vecSupp.mpr (hva ▸ litSign_ne_zero _)
      have huv : u ∈ vecSupp v := (litKind_star_mem_vecSupp hstar).2 v hlv
      obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hua, huv⟩), card_erase_of_mem hav,
          card_vecSupp_eq_three hV hvV])
      obtain ⟨hwu, hwer⟩ := mem_erase.mp (hw_eq ▸ mem_singleton_self w)
      obtain ⟨hwa, hwv⟩ := mem_erase.mp hwer
      have hsupp := finset_eq_triple_aux (card_vecSupp_eq_three hV hvV)
        hua.symm hwa.symm hwu.symm hav huv hwv
      simp only [mem_union, Fb, Fy, Fz, mem_filter]
      by_cases hwC : w ∈ C
      · simp only [C, mem_insert, mem_singleton] at hwC
        rcases hwC with rfl | rfl | rfl
        · exact absurd rfl hwa
        · exact Or.inl (Or.inl ⟨hv, hsupp⟩)
        · exact absurd hvc0 (mem_vecSupp.mp hwv)
      · have hwR : w ∈ R := mem_sdiff.mpr ⟨mem_univ w, hwC⟩
        rw [hReq] at hwR; simp only [mem_insert, mem_singleton] at hwR
        rcases hwR with rfl | rfl | rfl
        · exact absurd rfl hwu
        · exact Or.inl (Or.inr ⟨hv, hsupp⟩)
        · exact Or.inr ⟨hv, hsupp⟩).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hFb : Fb.card ≤ 1 :=
    (card_le_card fun v hv ↦ by
      obtain ⟨hva', hsupp⟩ := mem_filter.mp hv
      obtain ⟨hlv, _, hvc0⟩ := mem_filter.mp hva'; obtain ⟨hvV, hva⟩ := mem_litVecs.mp hlv
      exact mem_filter.mpr ⟨hvV, hsupp, hva, coord_eq_litSign_of_not_mem_star hV h2 hvV
        (by rw [hsupp]; simp) (fun h ↦ (mem_vecSupp.mp h) hvc0)⟩).trans
      (card_filter_vecSupp_eq_and_two_coords_le_one hV {a, u, b} hab
        (by simp) (by simp) (litSign (!sa)) (litSign sb))
  have hF2 : ∀ t : Fin 6, (V_a'.filter (fun v ↦ vecSupp v = {a, u, t})).card ≤ 2 := fun t ↦
    (card_le_card fun v hv ↦ by
      obtain ⟨hva', hsupp⟩ := mem_filter.mp hv
      obtain ⟨hvV, hva⟩ := mem_litVecs.mp (mem_filter.mp hva').1
      exact mem_filter.mpr ⟨hvV, hsupp, hva⟩).trans
      (card_filter_vecSupp_eq_and_coord_le_two hV {a, u, t} (by simp) (litSign (!sa)))
  have hFy : Fy.card ≤ 2 := hF2 y
  have hFz : Fz.card ≤ 2 := hF2 z
  have hkill_edge : ∀ {t : Fin 6}, t ∈ R →
      2 ≤ (V_a'.filter (fun v ↦ vecSupp v = {a, u, t})).card →
      ∀ x ∈ ({u, t} : Finset (Fin 6)), ∃ v₁ ∈ V, ∃ v₂ ∈ V,
        b ∉ vecSupp v₁ ∧ c ∉ vecSupp v₁ ∧ x ∈ vecSupp v₁ ∧
        b ∉ vecSupp v₂ ∧ c ∉ vecSupp v₂ ∧ x ∈ vecSupp v₂ ∧ v₁ x ≠ v₂ x := fun {t} htR h2t x hx ↦ by
    have hlt : 1 < (V_a'.filter (fun v ↦ vecSupp v = {a, u, t})).card := by omega
    obtain ⟨v₁, hv₁, v₂, hv₂, hne12⟩ := one_lt_card.mp hlt
    obtain ⟨hv₁a, hs₁⟩ := mem_filter.mp hv₁; obtain ⟨hv₂a, hs₂⟩ := mem_filter.mp hv₂
    obtain ⟨hv₁V, hva₁⟩ := mem_litVecs.mp (mem_filter.mp hv₁a).1
    obtain ⟨hv₂V, hva₂⟩ := mem_litVecs.mp (mem_filter.mp hv₂a).1
    obtain ⟨hta, htb, htc⟩ := hnotC htR
    obtain ⟨hopp_u, hopp_t⟩ := opp_of_two_on_triple hV hua.symm hta.symm
      hv₁V hv₂V hne12 hs₁ hs₂ (hva₁.trans hva₂.symm)
    simp only [mem_insert, mem_singleton] at hx
    refine ⟨v₁, hv₁V, v₂, hv₂V, by rw [hs₁]; simp [hab.symm, hub.symm, htb.symm],
      by rw [hs₁]; simp [hac.symm, huc.symm, htc.symm], ?_,
      by rw [hs₂]; simp [hab.symm, hub.symm, htb.symm],
      by rw [hs₂]; simp [hac.symm, huc.symm, htc.symm], ?_, ?_⟩
    · rcases hx with rfl | rfl <;> rw [hs₁] <;> simp
    · rcases hx with rfl | rfl <;> rw [hs₂] <;> simp
    · rcases hx with rfl | rfl
      · exact hopp_u
      · exact hopp_t
  have hP2_le : ∀ {K : Finset (Fin 6)}, K ⊆ R →
      (∀ x ∈ K, ∃ v₁ ∈ V, ∃ v₂ ∈ V,
        b ∉ vecSupp v₁ ∧ c ∉ vecSupp v₁ ∧ x ∈ vecSupp v₁ ∧
        b ∉ vecSupp v₂ ∧ c ∉ vecSupp v₂ ∧ x ∈ vecSupp v₂ ∧ v₁ x ≠ v₂ x) →
      V_P2.card ≤ 3 - K.card := fun {K} hKR hk ↦
    card_pair_filter_le_of_killed hV hCcard hKR hbc (by simp) (by simp)
      (litSign_ne_zero _) (litSign_ne_zero _) hk
  have hsum : V_a'.card + V_P2.card ≤ 6 := by
    by_cases h2y : 2 ≤ Fy.card
    · by_cases h2z : 2 ≤ Fz.card
      · have hP2 := hP2_le (K := R) Subset.rfl fun x hx ↦ by
          rw [hReq] at hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hkill_edge hyu_R.2 h2y x (by simp)
          · exact hkill_edge hyu_R.2 h2y x (by simp)
          · exact hkill_edge hzu_R.2 h2z x (by simp)
        omega
      · have hP2 := hP2_le (K := {u, y}) (fun w hw ↦ by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact huR
          · exact hyu_R.2) (hkill_edge hyu_R.2 h2y)
        rw [card_pair hyu_R.1.symm] at hP2; omega
    · by_cases h2z : 2 ≤ Fz.card
      · have hP2 := hP2_le (K := {u, z}) (fun w hw ↦ by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact huR
          · exact hzu_R.2) (hkill_edge hzu_R.2 h2z)
        rw [card_pair hzu_R.1.symm] at hP2; omega
      · have hP2 := hP2_le (K := ∅) (empty_subset _) (fun _ h ↦ absurd h (notMem_empty _))
        simp only [card_empty] at hP2; omega
  refine ⟨by omega, fun hne0 ↦ ?_, fun heq0 ↦ ?_, hsum, hVac⟩
  · have h0 : ∀ {t : Fin 6}, t ∈ R → V_a'.filter (fun v ↦ vecSupp v = {a, u, t}) = ∅ :=
      fun {t} htR ↦ filter_eq_empty_iff.mpr fun v hv hsupp ↦ by
        have hbv : b ∈ vecSupp v := mem_vecSupp.mpr (hne0 v hv)
        rw [hsupp] at hbv; simp only [mem_insert, mem_singleton] at hbv
        rcases hbv with rfl | rfl | rfl
        · exact hab rfl
        · exact hub rfl
        · exact (hnotC htR).2.1 rfl
    have hFy0 : Fy = ∅ := h0 hyu_R.2; have hFz0 : Fz = ∅ := h0 hzu_R.2
    simp only [hFy0, hFz0, card_empty] at hVa_le; omega
  · have hFb0 : Fb = ∅ := filter_eq_empty_iff.mpr fun v hv hsupp ↦
      (mem_vecSupp.mp (by rw [hsupp]; simp : b ∈ vecSupp v)) (heq0 v hv)
    simp only [hFb0, card_empty] at hVa_le; omega

private theorem side_tri_sub_bounds {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {sa sb sc : Bool} (h2 : IsTwoCycle V (b, !sb) (c, sc))
    {T : Finset (Fin 6)} (htri : litKind V (a, !sa) = .triangle T)
    (hT4 : (litVecs V (a, !sa)).card ≤ 4) :
    ((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0)).card ≤ 4 ∧
    ((∀ v ∈ (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0), v b ≠ 0) →
      ((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0)).card ≤ 1) ∧
    ((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0)).card +
      (V.filter (fun v ↦ v a = litSign (!sa) ∧ v c = litSign (!sc) ∧
        vecSupp v ≠ {a, b, c})).card +
      (V.filter (fun v ↦ v b = litSign (!sb) ∧ v c = litSign sc ∧
        vecSupp v ≠ {a, b, c})).card ≤ 6 := by
  set C : Finset (Fin 6) := {a, b, c}
  set V_P2 := V.filter (fun v ↦ v b = litSign (!sb) ∧ v c = litSign sc ∧ vecSupp v ≠ C)
  set V_ac := V.filter (fun v ↦ v a = litSign (!sa) ∧ v c = litSign (!sc) ∧ vecSupp v ≠ C)
  set V_a' := (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ C ∧ v c = 0)
  obtain ⟨hCcard, _⟩ := card_triple_and_compl hab hbc hac
  obtain ⟨hTcard, haT, hTedg, _, _⟩ := litKind_triangle_spec hV htri
  have hVa_le4 : V_a'.card ≤ 4 := (card_le_card (filter_subset _ _)).trans hT4
  set F := V_a' ∪ V_ac
  have hFcard : F.card = V_a'.card + V_ac.card := card_union_of_disjoint
    (disjoint_left.mpr fun v hv₁ hv₂ ↦
      litSign_ne_zero (!sc) ((mem_filter.mp hv₂).2.2.1.symm.trans (mem_filter.mp hv₁).2.2))
  have hFsub : F ⊆ litVecs V (a, !sa) := union_subset (filter_subset _ _) fun v hv ↦
    mem_litVecs.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
  have hFle4 : F.card ≤ 4 := (card_le_card hFsub).trans hT4
  have hP2_le3 : V_P2.card ≤ 3 := by
    have h := card_pair_filter_le_of_killed hV hCcard (empty_subset _) hbc
      (by simp) (by simp) (litSign_ne_zero (!sb)) (litSign_ne_zero sc)
      (fun _ h ↦ absurd h (notMem_empty _))
    simpa [V_P2] using h
  have hF_vb : ∀ {v : Fin 6 → ℤ}, v ∈ F → b ∈ vecSupp v → v b = litSign sb := fun {v} hv hbv ↦ by
    have hvV : v ∈ V := (mem_litVecs.mp (hFsub hv)).1
    have hneC : vecSupp v ≠ C := by
      rcases mem_union.mp hv with h | h
      · exact (mem_filter.mp h).2.1
      · exact (mem_filter.mp h).2.2.2
    have hav : a ∈ vecSupp v := mem_vecSupp.mpr ((mem_litVecs.mp (hFsub hv)).2 ▸ litSign_ne_zero _)
    exact coord_eq_litSign_of_not_mem_star hV h2 hvV hbv fun hcv ↦
      hneC (finset_eq_triple_aux (card_vecSupp_eq_three hV hvV) hab hac hbc hav hbv hcv)
  have hnoR_le1 : (∀ v ∈ V_a', v b ≠ 0) → V_a'.card ≤ 1 := fun hne0 ↦ by
    have hbc_sub : ({b, c} : Finset (Fin 6)) ⊆ T := by
      have hTR : (T \ {b, c}).card ≤ 1 := by
        by_contra hge2
        have hlt : 1 < (T \ {b, c}).card := by omega
        obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hlt
        obtain ⟨v, hlv, her⟩ := mem_litEdges.mp (hTedg ▸ mem_powersetCard.mpr ⟨fun w hw ↦ by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact (mem_sdiff.mp hx).1
          · exact (mem_sdiff.mp hy).1, card_pair hxy⟩)
        have hsupp : vecSupp v = {a, x, y} := by
          rw [← insert_erase (mem_vecSupp.mpr ((mem_litVecs.mp hlv).2 ▸ litSign_ne_zero _)), her]
        have hvb0 : v b = 0 := by
          by_contra h; have hb : b ∈ vecSupp v := mem_vecSupp.mpr h
          rw [hsupp] at hb; simp only [mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl | rfl
          · exact hab rfl
          · exact (mem_sdiff.mp hx).2 (by simp)
          · exact (mem_sdiff.mp hy).2 (by simp)
        have hvc0 : v c = 0 := by
          by_contra h; have hc : c ∈ vecSupp v := mem_vecSupp.mpr h
          rw [hsupp] at hc; simp only [mem_insert, mem_singleton] at hc
          rcases hc with rfl | rfl | rfl
          · exact hac rfl
          · exact (mem_sdiff.mp hx).2 (by simp)
          · exact (mem_sdiff.mp hy).2 (by simp)
        exact hne0 v (mem_filter.mpr ⟨hlv, fun heq ↦
          (mem_vecSupp.mp (heq ▸ (by simp [C] : b ∈ C))) hvb0, hvc0⟩) hvb0
      have h1 : (T \ ({b, c} : Finset (Fin 6))).card + (T ∩ ({b, c} : Finset (Fin 6))).card =
          T.card := card_sdiff_add_card_inter T ({b, c} : Finset (Fin 6))
      have h2' : (T ∩ ({b, c} : Finset (Fin 6))).card ≤ ({b, c} : Finset (Fin 6)).card :=
        card_le_card inter_subset_right
      rw [card_pair hbc] at h2'
      exact (eq_of_subset_of_card_le (inter_subset_right (s₁ := T))
        (by rw [card_pair hbc]; omega)).symm ▸ inter_subset_left
    obtain ⟨x, hx_eq⟩ := card_eq_one.mp
      (by rw [card_erase_of_mem (mem_erase.mpr ⟨hbc.symm, hbc_sub (by simp)⟩),
        card_erase_of_mem (hbc_sub (by simp)), hTcard])
    obtain ⟨hxc, hxer⟩ := mem_erase.mp (hx_eq ▸ mem_singleton_self x)
    obtain ⟨hxb, hxT⟩ := mem_erase.mp hxer
    have hTeq := finset_eq_triple_aux hTcard hbc hxb.symm hxc.symm
      (hbc_sub (by simp)) (hbc_sub (by simp)) hxT
    refine (card_le_card fun v hv ↦ ?_).trans
      (card_filter_vecSupp_eq_and_two_coords_le_one hV {a, b, x} hab
        (by simp) (by simp) (litSign (!sa)) (litSign sb))
    obtain ⟨hlv, _, hvc0⟩ := mem_filter.mp hv; obtain ⟨hvV, hva⟩ := mem_litVecs.mp hlv
    obtain ⟨herT, herc⟩ := mem_powersetCard.mp (hTedg ▸ mem_litEdges.mpr ⟨v, hlv, rfl⟩)
    have her_eq : (vecSupp v).erase a = {b, x} :=
      eq_of_subset_of_card_le (fun w hw ↦ by
        have hwT := herT hw; rw [hTeq] at hwT; simp only [mem_insert, mem_singleton] at hwT ⊢
        rcases hwT with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hvc0 (mem_vecSupp.mp (erase_subset a (vecSupp v) hw))
        · exact Or.inr rfl) (by rw [card_pair hxb.symm, herc])
    have hsupp : vecSupp v = {a, b, x} := by
      rw [← insert_erase (mem_vecSupp.mpr (hva ▸ litSign_ne_zero _)), her_eq]
    exact mem_filter.mpr ⟨hvV, hsupp, hva, hF_vb (mem_union_left _ hv) (by rw [hsupp]; simp)⟩
  have hsum : V_a'.card + V_ac.card + V_P2.card ≤ 6 := by
    by_cases hex : ∃ e ∈ T.powersetCard 2, 2 ≤ (F.filter (fun v ↦ (vecSupp v).erase a = e)).card
    · obtain ⟨e, heT, h2e⟩ := hex
      have hlt : 1 < (F.filter (fun v ↦ (vecSupp v).erase a = e)).card := by omega
      obtain ⟨v₁, hv₁, v₂, hv₂, hne12⟩ := one_lt_card.mp hlt
      obtain ⟨hv₁F, her₁⟩ := mem_filter.mp hv₁; obtain ⟨hv₂F, her₂⟩ := mem_filter.mp hv₂
      obtain ⟨hv₁V, hva₁⟩ := mem_litVecs.mp (hFsub hv₁F)
      obtain ⟨hv₂V, hva₂⟩ := mem_litVecs.mp (hFsub hv₂F)
      have hs₁ : vecSupp v₁ = insert a e := by
        rw [← her₁, insert_erase (mem_vecSupp.mpr (hva₁ ▸ litSign_ne_zero _))]
      have hs₂ : vecSupp v₂ = insert a e := by
        rw [← her₂, insert_erase (mem_vecSupp.mpr (hva₂ ▸ litSign_ne_zero _))]
      have hbne : b ∉ e := fun hbe ↦ hne12 (eq_of_vecSupp_eq_of_eq_on_two hV hv₁V hv₂V
        (hs₁.trans hs₂.symm) hab (by rw [hs₁]; simp) (by rw [hs₁]; exact mem_insert_of_mem hbe)
        (hva₁.trans hva₂.symm)
        ((hF_vb hv₁F (by rw [hs₁]; exact mem_insert_of_mem hbe)).trans
          (hF_vb hv₂F (by rw [hs₂]; exact mem_insert_of_mem hbe)).symm))
      have hcne : c ∉ e := fun hce ↦ by
        have hvc : ∀ {v : Fin 6 → ℤ}, v ∈ F → c ∈ vecSupp v → v c = litSign (!sc) :=
          fun {v} hv hc ↦ by
          rcases mem_union.mp hv with h | h
          · exact absurd (mem_filter.mp h).2.2 (mem_vecSupp.mp hc)
          · exact (mem_filter.mp h).2.2.1
        exact hne12 (eq_of_vecSupp_eq_of_eq_on_two hV hv₁V hv₂V (hs₁.trans hs₂.symm) hac
          (by rw [hs₁]; simp) (by rw [hs₁]; exact mem_insert_of_mem hce) (hva₁.trans hva₂.symm)
          ((hvc hv₁F (by rw [hs₁]; exact mem_insert_of_mem hce)).trans
            (hvc hv₂F (by rw [hs₂]; exact mem_insert_of_mem hce)).symm))
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp heT).2
      have hnotC_e : ∀ {w : Fin 6}, w ∈ ({x, y} : Finset (Fin 6)) → w ∉ C := fun {w} hw hwC ↦ by
        simp only [C, mem_insert, mem_singleton] at hwC
        rcases hwC with rfl | rfl | rfl
        · exact haT ((mem_powersetCard.mp heT).1 hw)
        · exact hbne hw
        · exact hcne hw
      obtain ⟨hopp_x, hopp_y⟩ := opp_of_two_on_triple hV
        (fun h ↦ hnotC_e (w := x) (by simp) (by simp [C, h.symm]))
        (fun h ↦ hnotC_e (w := y) (by simp) (by simp [C, h.symm]))
        hv₁V hv₂V hne12 hs₁ hs₂ (hva₁.trans hva₂.symm)
      have hP2_le1 : V_P2.card ≤ 3 - ({x, y} : Finset (Fin 6)).card :=
        card_pair_filter_le_of_killed hV hCcard
          (fun w hw ↦ mem_sdiff.mpr ⟨mem_univ w, hnotC_e hw⟩) hbc (by simp) (by simp)
          (litSign_ne_zero _) (litSign_ne_zero _) fun w hw ↦ by
          simp only [mem_insert, mem_singleton] at hw
          refine ⟨v₁, hv₁V, v₂, hv₂V,
            by rw [hs₁]; simp [hab.symm, hbne], by rw [hs₁]; simp [hac.symm, hcne], ?_,
            by rw [hs₂]; simp [hab.symm, hbne], by rw [hs₂]; simp [hac.symm, hcne], ?_, ?_⟩
          · rcases hw with rfl | rfl <;> rw [hs₁] <;> simp
          · rcases hw with rfl | rfl <;> rw [hs₂] <;> simp
          · rcases hw with rfl | rfl
            · exact hopp_x
            · exact hopp_y
      rw [card_pair hxy] at hP2_le1; omega
    · push Not at hex
      have hFle3 := card_le_mul_aux (k := 1) (fun v ↦ (vecSupp v).erase a)
        (fun v hv ↦ hTedg ▸ mem_litEdges.mpr ⟨v, hFsub hv, rfl⟩)
        (fun e he ↦ by have := hex e he; omega)
      rw [card_powersetCard, hTcard] at hFle3
      have hch : Nat.choose 3 2 = 3 := by decide
      rw [hch] at hFle3; omega
  exact ⟨hVa_le4, hnoR_le1, hsum⟩

private theorem six_path_side_bounds {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {sa sb sc : Bool} (h2 : IsTwoCycle V (b, !sb) (c, sc))
    (hno1 : litKind V (a, !sa) ≠ .star b)
    (hT : ∀ l : Lit 6, (∃ T, litKind V l = .triangle T) → (litVecs V l).card ≤ 4) :
    ((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0)).card ≤ 5 ∧
    ((∀ v ∈ (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0), v b ≠ 0) →
      ((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0)).card ≤ 1) ∧
    ((∀ v ∈ (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0), v b = 0) →
      ((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0)).card ≤ 4) ∧
    ((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0)).card +
      (V.filter (fun v ↦ v b = litSign (!sb) ∧ v c = litSign sc ∧
        vecSupp v ≠ {a, b, c})).card ≤ 6 ∧
    (((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0)).card +
      (V.filter (fun v ↦ v a = litSign (!sa) ∧ v c = litSign (!sc) ∧
        vecSupp v ≠ {a, b, c})).card +
      (V.filter (fun v ↦ v b = litSign (!sb) ∧ v c = litSign sc ∧
        vecSupp v ≠ {a, b, c})).card ≤ 6 ∨
      (V.filter (fun v ↦ v a = litSign (!sa) ∧ v c = litSign (!sc) ∧
        vecSupp v ≠ {a, b, c})).card ≤ 1) := by
  obtain ⟨hCcard, _⟩ := card_triple_and_compl hab hbc hac
  have hP2_le3 : (V.filter (fun v ↦ v b = litSign (!sb) ∧ v c = litSign sc ∧
      vecSupp v ≠ {a, b, c})).card ≤ 3 := by
    simpa using card_pair_filter_le_of_killed hV hCcard (empty_subset _) hbc
      (by simp) (by simp) (litSign_ne_zero (!sb)) (litSign_ne_zero sc)
      (fun _ h ↦ absurd h (notMem_empty _))
  have hVac_le3 : (V.filter (fun v ↦ v a = litSign (!sa) ∧ v c = litSign (!sc) ∧
      vecSupp v ≠ {a, b, c})).card ≤ 3 := by
    simpa using card_pair_filter_le_of_killed hV hCcard (empty_subset _) hac
      (by simp) (by simp) (litSign_ne_zero (!sa)) (litSign_ne_zero (!sc))
      (fun _ h ↦ absurd h (notMem_empty _))
  cases hk : litKind V (a, !sa) with
  | empty =>
    have hem := (litKind_empty_iff hV).mp hk
    have hVa0 : (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0) = ∅ := by
      simp [hem]
    have hVac0 : V.filter (fun v ↦ v a = litSign (!sa) ∧ v c = litSign (!sc) ∧
        vecSupp v ≠ {a, b, c}) = ∅ := filter_eq_empty_iff.mpr fun v hv h ↦
      notMem_empty v (hem ▸ mem_litVecs.mpr ⟨hv, h.1⟩)
    rw [hVa0, hVac0]; simp only [card_empty]
    exact ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega, by omega, Or.inl (by omega)⟩
  | star u =>
    have hua : u ≠ a := (litKind_star_mem_vecSupp hk).1
    have hub : u ≠ b := fun h ↦ hno1 (h ▸ hk)
    by_cases huc : u = c
    · subst huc
      have hVa0 : (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, u} ∧ v u = 0) = ∅ :=
        filter_eq_empty_iff.mpr fun v hv h ↦
          (mem_vecSupp.mp ((litKind_star_mem_vecSupp hk).2 v hv)) h.2
      rw [hVa0]; simp only [card_empty]
      exact ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega, by omega, Or.inl (by omega)⟩
    · obtain ⟨h5, h1, h4, h6, hVac1⟩ := side_star_sub_bounds hV hab hbc hac h2 hk
        (mem_sdiff.mpr ⟨mem_univ u, by simp [hua, hub, huc]⟩)
      exact ⟨h5, h1, h4, h6, Or.inr hVac1⟩
  | triangle T =>
    obtain ⟨h4, h1, h6⟩ := side_tri_sub_bounds hV hab hbc hac h2 hk (hT _ ⟨T, hk⟩)
    exact ⟨by omega, h1, fun _ ↦ h4, by omega, Or.inl h6⟩

/-! ## Six-Dimensional Path-of-Length-2 Bound -/

private theorem six_path_cover {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {sa sc : Bool}
    (h1 : IsTwoCycle V (a, sa) (b, true)) (h2 : IsTwoCycle V (b, false) (c, sc)) :
    let C : Finset (Fin 6) := {a, b, c}
    V.card ≤ (V.filter (fun v ↦ vecSupp v = C)).card +
      (V.filter (fun v ↦ vecSupp v = univ \ C)).card +
      (V.filter (fun v ↦ v a = litSign sa ∧ v b = 1 ∧ vecSupp v ≠ C)).card +
      (V.filter (fun v ↦ v b = -1 ∧ v c = litSign sc ∧ vecSupp v ≠ C)).card +
      (V.filter (fun v ↦ v a = litSign (!sa) ∧ v c = litSign (!sc) ∧ vecSupp v ≠ C)).card +
      ((litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ C ∧ v c = 0)).card +
      ((litVecs V (c, !sc)).filter (fun v ↦ vecSupp v ≠ C ∧ v a = 0)).card := by
  intro C
  set S1 := V.filter (fun v ↦ vecSupp v = C); set S2 := V.filter (fun v ↦ vecSupp v = univ \ C)
  set S3 := V.filter (fun v ↦ v a = litSign sa ∧ v b = 1 ∧ vecSupp v ≠ C)
  set S4 := V.filter (fun v ↦ v b = -1 ∧ v c = litSign sc ∧ vecSupp v ≠ C)
  set S5 := V.filter (fun v ↦ v a = litSign (!sa) ∧ v c = litSign (!sc) ∧ vecSupp v ≠ C)
  set S6 := (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ C ∧ v c = 0)
  set S7 := (litVecs V (c, !sc)).filter (fun v ↦ vecSupp v ≠ C ∧ v a = 0)
  obtain ⟨_, hRcard⟩ := card_triple_and_compl hab hbc hac
  have hcover : V ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7 := fun v hv ↦ by
    simp only [mem_union, S1, S2, S3, S4, S5, S6, S7, mem_filter, mem_litVecs]
    by_cases hC : vecSupp v =
      C; · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hv, hC⟩)))))
    by_cases hR : vecSupp v = univ \ C
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hv, hR⟩)))))
    rcases isTernarySeq_iff.mp (hV.isTernarySeq hv) b with hvb | hvb | hvb
    · have hav := (litKind_star_mem_vecSupp (isTwoCycle_iff.mp h1).2).2 v
        (mem_litVecs.mpr ⟨hv, by simpa using hvb⟩)
      have hvc0 : v c = 0 := by
        by_contra h; exact hC (finset_eq_triple_aux (card_vecSupp_eq_three hV hv)
          hab hac hbc hav (mem_vecSupp.mpr (by omega)) (mem_vecSupp.mpr h))
      rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) hav with hva | hva <;>
        cases sa
      · exact Or.inl (Or.inr ⟨⟨hv, by simpa using hva⟩, hC, hvc0⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hv, by simpa using hva, hvb, hC⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hv, by simpa using hva, hvb, hC⟩))))
      · exact Or.inl (Or.inr ⟨⟨hv, by simpa using hva⟩, hC, hvc0⟩)
    · have hva_ne : v a ≠ litSign sa := fun h ↦ (mem_vecSupp.mp
        ((litKind_star_mem_vecSupp (isTwoCycle_iff.mp h1).1).2 v (mem_litVecs.mpr ⟨hv, h⟩))) hvb
      have hvc_ne : v c ≠ litSign sc := fun h ↦ (mem_vecSupp.mp
        ((litKind_star_mem_vecSupp (isTwoCycle_iff.mp h2).2).2 v (mem_litVecs.mpr ⟨hv, h⟩))) hvb
      by_cases hva0 : v a = 0
      · by_cases hvc0 : v c = 0
        · exfalso
          exact hR (eq_of_subset_of_card_le (fun x hx ↦ mem_sdiff.mpr ⟨mem_univ x, fun hxC ↦ by
            simp only [C, mem_insert, mem_singleton] at hxC
            rcases hxC with rfl | rfl | rfl
            · exact (mem_vecSupp.mp hx) hva0
            · exact (mem_vecSupp.mp hx) hvb
            · exact (mem_vecSupp.mp hx) hvc0⟩) (by rw [hRcard, card_vecSupp_eq_three hV hv]))
        · have hvc : v c = litSign (!sc) := by
            rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv)
              (mem_vecSupp.mpr hvc0) with h | h <;> cases sc <;> simp at hvc_ne ⊢ <;> omega
          exact Or.inr ⟨⟨hv, hvc⟩, hC, hva0⟩
      · have hva : v a = litSign (!sa) := by
          rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv)
            (mem_vecSupp.mpr hva0) with h | h <;> cases sa <;> simp at hva_ne ⊢ <;> omega
        by_cases hvc0 : v c = 0
        · exact Or.inl (Or.inr ⟨⟨hv, hva⟩, hC, hvc0⟩)
        · have hvc : v c = litSign (!sc) := by
            rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv)
              (mem_vecSupp.mpr hvc0) with h | h <;> cases sc <;> simp at hvc_ne ⊢ <;> omega
          exact Or.inl (Or.inl (Or.inr ⟨hv, hva, hvc, hC⟩))
    · have hcv := (litKind_star_mem_vecSupp (isTwoCycle_iff.mp h2).1).2 v
        (mem_litVecs.mpr ⟨hv, by simpa using hvb⟩)
      have hva0 : v a = 0 := by
        by_contra h; exact hC (finset_eq_triple_aux (card_vecSupp_eq_three hV hv)
          hab hac hbc (mem_vecSupp.mpr h) (mem_vecSupp.mpr (by omega)) hcv)
      rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) hcv with hvc | hvc <;>
        cases sc
      · exact Or.inr ⟨⟨hv, by simpa using hvc⟩, hC, hva0⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hv, hvb, by simpa using hvc, hC⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hv, hvb, by simpa using hvc, hC⟩)))
      · exact Or.inr ⟨⟨hv, by simpa using hvc⟩, hC, hva0⟩
  have h0 := card_le_card hcover
  have h1u := card_union_le (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6) S7
  have h2u := card_union_le (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6
  have h3u := card_union_le (S1 ∪ S2 ∪ S3 ∪ S4) S5
  have h4u := card_union_le (S1 ∪ S2 ∪ S3) S4
  have h5u := card_union_le (S1 ∪ S2) S3
  have h6u := card_union_le S1 S2
  omega

private theorem vc_coord_forced_of_ext {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b c : Fin 6} {sa : Bool}
    (hex : ∃ v ∈ (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0), v b = 0)
    {w : Fin 6 → ℤ} (hw : w ∈ V.filter (fun v ↦ vecSupp v = {a, b, c})) : w a = litSign sa := by
  obtain ⟨v, hv, hvb0⟩ := hex
  obtain ⟨hlv, _, hvc0⟩ := mem_filter.mp hv; obtain ⟨hvV, hva⟩ := mem_litVecs.mp hlv
  obtain ⟨hwV, hwC⟩ := mem_filter.mp hw
  have hinter : vecSupp w ∩ vecSupp v = {a} := by
    ext x; simp only [mem_inter, hwC, mem_insert, mem_singleton]
    refine ⟨fun ⟨hxC, hxv⟩ ↦ ?_, by rintro rfl; exact ⟨Or.inl rfl,
      mem_vecSupp.mpr (hva ▸ litSign_ne_zero _)⟩⟩
    rcases hxC with rfl | rfl | rfl
    · rfl
    · exact absurd hvb0 (mem_vecSupp.mp hxv)
    · exact absurd hvc0 (mem_vecSupp.mp hxv)
  have hneg := sign_neg_of_inter_vecSupp_eq_singleton hV hwV hvV hinter
  rw [hva, litSign_not] at hneg; omega

private theorem vr_kill_aux {V : Finset (Fin 6 → ℤ)} {C D : Finset (Fin 6)}
    (hDR : D ⊆ univ \ C)
    (hD : ∀ x ∈ D, ∃ v₁ ∈ V.filter (fun v ↦ vecSupp v = univ \ C),
      ∃ v₂ ∈ V.filter (fun v ↦ vecSupp v = univ \ C), v₁ x ≠ v₂ x)
    {p q : Fin 6} (hpC : p ∈ C) (hqC : q ∈ C) :
    ∀ x ∈ D, ∃ v₁ ∈ V, ∃ v₂ ∈ V,
      p ∉ vecSupp v₁ ∧ q ∉ vecSupp v₁ ∧ x ∈ vecSupp v₁ ∧
      p ∉ vecSupp v₂ ∧ q ∉ vecSupp v₂ ∧ x ∈ vecSupp v₂ ∧ v₁ x ≠ v₂ x := fun x hxD ↦ by
  obtain ⟨v₁, hv₁, v₂, hv₂, hopp⟩ := hD x hxD
  obtain ⟨hv₁V, hs₁⟩ := mem_filter.mp hv₁; obtain ⟨hv₂V, hs₂⟩ := mem_filter.mp hv₂
  exact ⟨v₁, hv₁V, v₂, hv₂V,
    by rw [hs₁]; exact fun h ↦ (mem_sdiff.mp h).2 hpC,
    by rw [hs₁]; exact fun h ↦ (mem_sdiff.mp h).2 hqC, hs₁ ▸ hDR hxD,
    by rw [hs₂]; exact fun h ↦ (mem_sdiff.mp h).2 hpC,
    by rw [hs₂]; exact fun h ↦ (mem_sdiff.mp h).2 hqC, hs₂ ▸ hDR hxD, hopp⟩

/-- A `6`-dimensional CKR family containing a signed path of length `2` whose opposite endpoint
literals are not stars at the middle vertex (and with triangle literals of size `≤ 4`) has at
most `16` vectors. -/
theorem card_le_sixteen_of_six_path_two {V : Finset (Fin 6 → ℤ)} (hV : IsCKRFamily V)
    {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {sa sc : Bool}
    (h1 : IsTwoCycle V (a, sa) (b, true))
    (h2 : IsTwoCycle V (b, false) (c, sc))
    (hno1 : litKind V (a, !sa) ≠ .star b)
    (hno2 : litKind V (c, !sc) ≠ .star b)
    (hT : ∀ l : Lit 6, (∃ T, litKind V l = .triangle T) → (litVecs V l).card ≤ 4) :
    V.card ≤ 16 := by
  set C : Finset (Fin 6) := {a, b, c}
  set R : Finset (Fin 6) := univ \ C
  obtain ⟨hCcard, hRcard⟩ := card_triple_and_compl hab hbc hac
  have hRcard' : R.card = 3 := hRcard
  set V_C := V.filter (fun v ↦ vecSupp v = C)
  set V_R := V.filter (fun v ↦ vecSupp v = R)
  set V_P1 := V.filter (fun v ↦ v a = litSign sa ∧ v b = 1 ∧ vecSupp v ≠ C)
  set V_P2 := V.filter (fun v ↦ v b = -1 ∧ v c = litSign sc ∧ vecSupp v ≠ C)
  set V_ac := V.filter (fun v ↦ v a = litSign (!sa) ∧ v c = litSign (!sc) ∧ vecSupp v ≠ C)
  set V_a' := (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ C ∧ v c = 0)
  set V_c' := (litVecs V (c, !sc)).filter (fun v ↦ vecSupp v ≠ C ∧ v a = 0)
  have hV_sum : V.card ≤ V_C.card + V_R.card + V_P1.card + V_P2.card +
      V_ac.card + V_a'.card + V_c'.card := six_path_cover hV hab hbc hac h1 h2
  have hVC4 : V_C.card ≤ 4 := card_filter_vecSupp_eq_le_four hV C
  have hVR4 : V_R.card ≤ 4 := card_filter_vecSupp_eq_le_four hV R
  have hP1_3 : V_P1.card ≤ 3 := by
    simpa [V_P1] using card_pair_filter_le_of_killed hV hCcard (empty_subset _) hab
      (by simp) (by simp) (litSign_ne_zero sa) (by decide : (1 : ℤ) ≠ 0)
      (fun _ h ↦ absurd h (notMem_empty _))
  have hP2_3 : V_P2.card ≤ 3 := by
    simpa [V_P2] using card_pair_filter_le_of_killed hV hCcard (empty_subset _) hbc
      (by simp) (by simp) (by decide : (-1 : ℤ) ≠ 0) (litSign_ne_zero sc)
      (fun _ h ↦ absurd h (notMem_empty _))
  have hVac_3 : V_ac.card ≤ 3 := by
    simpa [V_ac] using card_pair_filter_le_of_killed hV hCcard (empty_subset _) hac
      (by simp) (by simp) (litSign_ne_zero (!sa)) (litSign_ne_zero (!sc))
      (fun _ h ↦ absurd h (notMem_empty _))
  have hside_a := six_path_side_bounds hV hab hbc hac (sb := true) h2 hno1 hT
  have hP2eq_a : V.filter (fun v ↦ v b = litSign (!true) ∧ v c = litSign sc ∧
      vecSupp v ≠ {a, b, c}) = V_P2 :=
    filter_congr fun v _ ↦ by simp only [C, Bool.not_true, litSign_false]
  have hVaceq_a : V.filter (fun v ↦ v a = litSign (!sa) ∧ v c = litSign (!sc) ∧
      vecSupp v ≠ {a, b, c}) = V_ac := rfl
  have hVa'eq_a : (litVecs V (a, !sa)).filter (fun v ↦ vecSupp v ≠ {a, b, c} ∧ v c = 0) = V_a' :=
    rfl
  rw [hP2eq_a, hVaceq_a, hVa'eq_a] at hside_a
  obtain ⟨hVa5, hVa1, hVa4, hVaP2, hVa_ac⟩ := hside_a
  have hCswap : ({c, b, a} : Finset (Fin 6)) = C := by
    ext x; simp only [C, mem_insert, mem_singleton]; exact
      ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
       fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  have hside_c := six_path_side_bounds hV hbc.symm hab.symm hac.symm (sb := false) h1.symm hno2 hT
  have hP1eq : V.filter (fun v ↦ v b = litSign (!false) ∧ v a = litSign sa ∧
      vecSupp v ≠ ({c, b, a} : Finset (Fin 6))) = V_P1 :=
    filter_congr fun v _ ↦ by
      simp only [hCswap, Bool.not_false, litSign_true]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩
  have hVaceq : V.filter (fun v ↦ v c = litSign (!sc) ∧ v a = litSign (!sa) ∧
      vecSupp v ≠ ({c, b, a} : Finset (Fin 6))) = V_ac :=
    filter_congr fun v _ ↦ by
      simp only [hCswap]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩
  have hVc'eq : (litVecs V (c, !sc)).filter
      (fun v ↦ vecSupp v ≠ ({c, b, a} : Finset (Fin 6)) ∧ v a = 0) = V_c' := by
    simp only [V_c', hCswap]
  rw [hP1eq, hVaceq, hVc'eq] at hside_c
  obtain ⟨hVc5, hVc1, hVc4, hVcP1, hVc_ac⟩ := hside_c
  have hVC_c_eq : ∀ {w : Fin 6 → ℤ}, (∃ v ∈ V_c', v b = 0) → w ∈ V_C → w c = litSign sc :=
    fun {w} hc hw ↦ vc_coord_forced_of_ext hV (a := c) (b := b) (c := a)
      (by rwa [hCswap]) (by rwa [hCswap])
  have hVC2_a : (∃ v ∈ V_a', v b = 0) → V_C.card ≤ 2 := fun ha ↦
    (card_le_card fun w hw ↦ mem_filter.mpr
      ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2, vc_coord_forced_of_ext hV ha hw⟩).trans
      (card_filter_vecSupp_eq_and_coord_le_two hV C (by simp [C]) (litSign sa))
  have hVC2_c : (∃ v ∈ V_c', v b = 0) → V_C.card ≤ 2 := fun hc ↦
    (card_le_card fun w hw ↦ mem_filter.mpr
      ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2, hVC_c_eq hc hw⟩).trans
      (card_filter_vecSupp_eq_and_coord_le_two hV C (by simp [C]) (litSign sc))
  have hVC1 : (∃ v ∈ V_a', v b = 0) → (∃ v ∈ V_c', v b = 0) → V_C.card ≤ 1 := fun ha hc ↦
    (card_le_card fun w hw ↦ mem_filter.mpr ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2,
      vc_coord_forced_of_ext hV ha hw, hVC_c_eq hc hw⟩).trans
      (card_filter_vecSupp_eq_and_two_coords_le_one hV C hac
        (by simp [C]) (by simp [C]) (litSign sa) (litSign sc))
  by_cases hVR3 : 3 ≤ V_R.card
  · have hD : ∀ x ∈ R, ∃ v₁ ∈ V_R, ∃ v₂ ∈ V_R, v₁ x ≠ v₂ x := fun x hx ↦ by
      obtain ⟨v₁, hv₁, hs₁, hv₁x⟩ :=
        exists_mem_vecSupp_eq_and_coord_eq_of_three_le_card hV hVR3 hx (Or.inl rfl)
      obtain ⟨v₂, hv₂, hs₂, hv₂x⟩ :=
        exists_mem_vecSupp_eq_and_coord_eq_of_three_le_card hV hVR3 hx (Or.inr rfl)
      exact ⟨v₁, mem_filter.mpr ⟨hv₁, hs₁⟩, v₂, mem_filter.mpr ⟨hv₂, hs₂⟩, by omega⟩
    have hP10 : V_P1.card ≤ 3 - R.card := card_pair_filter_le_of_killed hV hCcard (K := R)
      Subset.rfl hab (by simp) (by simp) (litSign_ne_zero sa) (by decide : (1 : ℤ) ≠ 0)
      (vr_kill_aux Subset.rfl hD (by simp [C]) (by simp [C]))
    have hP20 : V_P2.card ≤ 3 - R.card := card_pair_filter_le_of_killed hV hCcard (K := R)
      Subset.rfl hbc (by simp) (by simp) (by decide : (-1 : ℤ) ≠ 0) (litSign_ne_zero sc)
      (vr_kill_aux Subset.rfl hD (by simp [C]) (by simp [C]))
    have hVac0 : V_ac.card ≤ 3 - R.card := card_pair_filter_le_of_killed hV hCcard (K := R)
      Subset.rfl hac (by simp) (by simp) (litSign_ne_zero (!sa)) (litSign_ne_zero (!sc))
      (vr_kill_aux Subset.rfl hD (by simp [C]) (by simp [C]))
    have hVa_b0 : ∀ w ∈ V_a', w b = 0 := fun w hw ↦ by
      by_contra hwb
      obtain ⟨hlw, hneC, _⟩ := mem_filter.mp hw; obtain ⟨hwV, hwa⟩ := mem_litVecs.mp hlw
      obtain ⟨x, hxR, hsupp⟩ := pair_filter_unique_ext hV hCcard hab (by simp) (by simp)
        hwV (mem_vecSupp.mpr (hwa ▸ litSign_ne_zero _)) (mem_vecSupp.mpr hwb) hneC
      obtain ⟨v₁, hv₁, v₂, hv₂, hp₁, hq₁, hx₁, hp₂, hq₂, hx₂, hopp⟩ :=
        vr_kill_aux (p := a) (q := b) Subset.rfl hD (by simp [C]) (by simp [C]) x hxR
      exact coord_ne_of_two_opposite hV hwV hv₁ hv₂ hsupp hp₁ hq₁ hx₁ hp₂ hq₂ hx₂ hopp
    have hVc_b0 : ∀ w ∈ V_c', w b = 0 := fun w hw ↦ by
      by_contra hwb
      obtain ⟨hlw, hneC, _⟩ := mem_filter.mp hw; obtain ⟨hwV, hwc⟩ := mem_litVecs.mp hlw
      obtain ⟨x, hxR, hsupp⟩ := pair_filter_unique_ext hV hCcard hbc (by simp) (by simp)
        hwV (mem_vecSupp.mpr hwb) (mem_vecSupp.mpr (hwc ▸ litSign_ne_zero _)) hneC
      obtain ⟨v₁, hv₁, v₂, hv₂, hp₁, hq₁, hx₁, hp₂, hq₂, hx₂, hopp⟩ :=
        vr_kill_aux (p := b) (q := c) Subset.rfl hD (by simp [C]) (by simp [C]) x hxR
      exact coord_ne_of_two_opposite hV hwV hv₁ hv₂ hsupp hp₁ hq₁ hx₁ hp₂ hq₂ hx₂ hopp
    have h4a := hVa4 hVa_b0; have h4c := hVc4 hVc_b0; omega
  · by_cases hVR2 : V_R.card = 2
    · have hlt : 1 < V_R.card := by omega
      obtain ⟨v₁, hv₁, v₂, hv₂, hne12⟩ := one_lt_card.mp hlt
      obtain ⟨hv₁V, hs₁⟩ := mem_filter.mp hv₁; obtain ⟨hv₂V, hs₂⟩ := mem_filter.mp hv₂
      set D := R.filter (fun x ↦ v₁ x ≠ v₂ x)
      have hD2 : 2 ≤ D.card := by
        have hRD : (R \ D).card ≤ 1 := by
          by_contra hgt
          have hlt' : 1 < (R \ D).card := by omega
          obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hlt'
          have hxR := (mem_sdiff.mp hx).1; have hyR := (mem_sdiff.mp hy).1
          have hvx : v₁ x = v₂ x := by
            have h := (mem_sdiff.mp hx).2; simp only [D, mem_filter, not_and, not_not] at h
            exact h hxR
          have hvy : v₁ y = v₂ y := by
            have h := (mem_sdiff.mp hy).2; simp only [D, mem_filter, not_and, not_not] at h
            exact h hyR
          exact hne12 (eq_of_vecSupp_eq_of_eq_on_two hV hv₁V hv₂V (hs₁.trans hs₂.symm) hxy
            (hs₁ ▸ hxR) (hs₁ ▸ hyR) hvx hvy)
        have hDs : (R \ D).card = R.card - D.card := card_sdiff_of_subset (filter_subset _ _)
        omega
      have hD_ex : ∀ x ∈ D, ∃ w₁ ∈ V_R, ∃ w₂ ∈ V_R, w₁ x ≠ w₂ x := fun x hx ↦
        ⟨v₁, hv₁, v₂, hv₂, (mem_filter.mp hx).2⟩
      have hP1_1 : V_P1.card ≤ 3 - D.card := card_pair_filter_le_of_killed hV hCcard
        (filter_subset _ _) hab (by simp) (by simp) (litSign_ne_zero sa) (by decide : (1 : ℤ) ≠ 0)
        (vr_kill_aux (filter_subset _ _) hD_ex (by simp [C]) (by simp [C]))
      have hP2_1 : V_P2.card ≤ 3 - D.card := card_pair_filter_le_of_killed hV hCcard
        (filter_subset _ _) hbc (by simp) (by simp) (by decide : (-1 : ℤ) ≠ 0) (litSign_ne_zero sc)
        (vr_kill_aux (filter_subset _ _) hD_ex (by simp [C]) (by simp [C]))
      have hVac_1 : V_ac.card ≤ 3 - D.card := card_pair_filter_le_of_killed hV hCcard
        (filter_subset _ _) hac (by simp) (by simp) (litSign_ne_zero (!sa)) (litSign_ne_zero (!sc))
        (vr_kill_aux (filter_subset _ _) hD_ex (by simp [C]) (by simp [C]))
      by_cases ha : ∃ v ∈ V_a', v b = 0
      · by_cases hc : ∃ v ∈ V_c', v b = 0
        · have := hVC1 ha hc; omega
        · push Not at hc; have := hVC2_a ha; have := hVc1 hc; omega
      · push Not at ha; have := hVa1 ha
        by_cases hc : ∃ v ∈ V_c', v b = 0
        · have := hVC2_c hc; omega
        · push Not at hc; have := hVc1 hc; omega
    · by_cases ha : ∃ v ∈ V_a', v b = 0
      · by_cases hc : ∃ v ∈ V_c', v b = 0
        · have := hVC1 ha hc; rcases hVa_ac with h | h <;> omega
        · push Not at hc; have := hVC2_a ha; have := hVc1 hc
          rcases hVa_ac with h | h <;> omega
      · push Not at ha; have := hVa1 ha
        by_cases hc : ∃ v ∈ V_c', v b = 0
        · have := hVC2_c hc; rcases hVc_ac with h | h <;> omega
        · push Not at hc; have := hVc1 hc; omega

/-! ## Restriction, Split, Unused-Coordinate, and Small-Dimension Lemmas -/

private theorem restrict_isCKRFamily_aux {n m : ℕ} {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {S : Finset (Fin n)} (hS : S.card = m) :
    ∃ (e : Fin m ≃ S) (W : Finset (Fin m → ℤ)),
      IsCKRFamily W ∧ W.card = (V.filter (fun v ↦ vecSupp v ⊆ S)).card ∧
      W = (V.filter (fun v ↦ vecSupp v ⊆ S)).image (fun v j ↦ v (e j).val) := by
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  set F := V.filter (fun v ↦ vecSupp v ⊆ S)
  let res : (Fin n → ℤ) → (Fin m → ℤ) := fun v j ↦ v (e j).val
  set W := F.image res
  have hzero : ∀ {v : Fin n → ℤ}, v ∈ F → ∀ i : Fin n, i ∉ S → v i = 0 := fun {v} hv i hi ↦ by
    by_contra h; exact hi ((mem_filter.mp hv).2 (mem_vecSupp.mpr h))
  have hinj : Set.InjOn res F := fun v₁ hv₁ v₂ hv₂ heq ↦ funext fun i ↦ by
    by_cases hi : i ∈ S
    · simpa [res] using congrFun heq (e.symm ⟨i, hi⟩)
    · rw [hzero hv₁ i hi, hzero hv₂ i hi]
  have hdot : ∀ {v₁ v₂ : Fin n → ℤ}, v₁ ∈ F → v₂ ∈ F → res v₁ ⬝ᵥ res v₂ = v₁ ⬝ᵥ v₂ :=
    fun {v₁ v₂} hv₁ hv₂ ↦ by
      simp only [dotProduct, res]
      rw [Fintype.sum_equiv e _ (fun x : S ↦ v₁ x.val * v₂ x.val) (fun _ ↦ rfl),
        Finset.sum_coe_sort S (fun i ↦ v₁ i * v₂ i)]
      exact sum_subset (subset_univ S) fun i _ hi ↦ by simp [hzero hv₁ i hi]
  have hW : IsCKRFamily W := by
    rw [isCKRFamily_iff]; refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      refine ⟨isTernarySeq_iff.mpr fun j ↦
        isTernarySeq_iff.mp (hV.isTernarySeq (mem_filter.mp hv).1) (e j).val, ?_⟩
      rw [hdot hv hv, hV.dotProduct_self (mem_filter.mp hv).1]
    · obtain ⟨v₁, hv₁, rfl⟩ := mem_image.mp hw₁; obtain ⟨v₂, hv₂, rfl⟩ := mem_image.mp hw₂
      rw [hdot hv₁ hv₂]
      exact hV.dotProduct_ne_one (mem_filter.mp hv₁).1 (mem_filter.mp hv₂).1 (fun h ↦ hne (h ▸ rfl))
  exact ⟨e, W, hW, card_image_of_injOn hinj, rfl⟩

/-- Restricting a CKR family to vectors supported in an `m`-element coordinate subset `S`
produces an `m`-dimensional CKR family of the same cardinality. -/
theorem restrict_isCKRFamily {n m : ℕ} {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {S : Finset (Fin n)} (hS : S.card = m) :
    ∃ W : Finset (Fin m → ℤ), IsCKRFamily W ∧ W.card = (V.filter (fun v ↦ vecSupp v ⊆ S)).card := by
  obtain ⟨_, W, hW, hcard, _⟩ := restrict_isCKRFamily_aux hV hS
  exact ⟨W, hW, hcard⟩

/-- Restricting a CKR family with an empty literal `l₀` to a subset `S` containing `l₀.1`
preserves the existence of an empty literal. -/
theorem restrict_isCKRFamily_of_empty_lit {n m : ℕ} {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    {S : Finset (Fin n)} (hS : S.card = m) {l₀ : Lit n} (hl₀ : l₀.1 ∈ S)
    (hemp : litVecs V l₀ = ∅) :
    ∃ (W : Finset (Fin m → ℤ)) (l₁ : Lit m),
      IsCKRFamily W ∧ W.card = (V.filter (fun v ↦ vecSupp v ⊆ S)).card ∧ litVecs W l₁ = ∅ := by
  obtain ⟨e, W, hW, hcard, hWeq⟩ := restrict_isCKRFamily_aux hV hS
  refine ⟨W, (e.symm ⟨l₀.1, hl₀⟩, l₀.2), hW, hcard, ?_⟩
  rw [litVecs_def, filter_eq_empty_iff]
  intro w hw hval
  rw [hWeq] at hw; obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
  simp only [Equiv.apply_symm_apply] at hval
  exact notMem_empty v (hemp ▸ mem_litVecs.mpr ⟨(mem_filter.mp hv).1, hval⟩)

/-- If a CKR family splits across a nontrivial bipartition of coordinates, then the inductive
hypothesis implies the CKR upper bound `ckrFormula n`. -/
theorem card_le_ckrFormula_of_split {n : ℕ} {V : Finset (Fin n → ℤ)} (hV : IsCKRFamily V)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (W.card : ℤ) ≤ ckrFormula m)
    {A : Finset (Fin n)} (hA : A.Nonempty) (hAc : (Finset.univ \ A).Nonempty)
    (hsplit : ∀ v ∈ V, vecSupp v ⊆ A ∨ vecSupp v ⊆ Finset.univ \ A) :
    (V.card : ℤ) ≤ ckrFormula n := by
  set B := univ \ A
  have hsum_ab : A.card + B.card = n := by
    have h := card_sdiff_add_card_inter (univ : Finset (Fin n)) A
    simp only [univ_inter, card_univ, Fintype.card_fin] at h
    change B.card + A.card = n at h; omega
  have ha1 : 1 ≤ A.card := card_pos.mpr hA
  have hb1 : 1 ≤ B.card := card_pos.mpr hAc
  obtain ⟨W₁, hW₁, hW₁c⟩ := restrict_isCKRFamily hV (rfl : A.card = A.card)
  obtain ⟨W₂, hW₂, hW₂c⟩ := restrict_isCKRFamily hV (rfl : B.card = B.card)
  have h1 := hIH A.card ha1 (by omega) W₁ hW₁
  have h2 := hIH B.card hb1 (by omega) W₂ hW₂
  have hVle : V.card ≤ (V.filter (fun v ↦ vecSupp v ⊆ A)).card +
      (V.filter (fun v ↦ vecSupp v ⊆ B)).card :=
    (card_le_card fun v hv ↦ by
      rw [mem_union, mem_filter, mem_filter]
      rcases hsplit v hv with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h⟩).trans (card_union_le _ _)
  have hadd := ckrFormula_add_le ha1 hb1
  rw [hsum_ab] at hadd; omega

/-- An `8`-dimensional CKR family with an empty literal that splits across a nontrivial
coordinate bipartition has at most `28` vectors. -/
theorem card_le_28_of_eight_empty_lit_split {V : Finset (Fin 8 → ℤ)} (hV : IsCKRFamily V)
    (hIH : ∀ m, 1 ≤ m → m < 8 → ∀ W : Finset (Fin m → ℤ), IsCKRFamily W →
      (W.card : ℤ) ≤ ckrFormula m)
    {l₀ : Lit 8} (hemp : litVecs V l₀ = ∅)
    {A : Finset (Fin 8)} (hA : A.Nonempty) (hAc : (Finset.univ \ A).Nonempty)
    (hsplit : ∀ v ∈ V, vecSupp v ⊆ A ∨ vecSupp v ⊆ Finset.univ \ A) :
    V.card ≤ 28 := by
  set B := univ \ A
  have hsum_ab : A.card + B.card = 8 := by
    have h := card_sdiff_add_card_inter (univ : Finset (Fin 8)) A
    simp only [univ_inter, card_univ, Fintype.card_fin] at h
    change B.card + A.card = 8 at h; omega
  have ha1 : 1 ≤ A.card := card_pos.mpr hA
  have hb1 : 1 ≤ B.card := card_pos.mpr hAc
  have hVle : V.card ≤ (V.filter (fun v ↦ vecSupp v ⊆ A)).card +
      (V.filter (fun v ↦ vecSupp v ⊆ B)).card :=
    (card_le_card fun v hv ↦ by
      rw [mem_union, mem_filter, mem_filter]
      rcases hsplit v hv with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h⟩).trans (card_union_le _ _)
  by_cases ha4 : A.card = 4
  · have hb4 : B.card = 4 := by omega
    have hno : ∀ v ∈ V, v l₀.1 ≠ litSign l₀.2 := fun v hv h ↦
      notMem_empty v (hemp ▸ mem_litVecs.mpr ⟨hv, h⟩)
    by_cases hlA : l₀.1 ∈ A
    · have h1 := card_filter_vecSupp_subset_four_le_ten_of_empty_lit hV ha4 hlA
        (litSign_eq_one_or_neg_one l₀.2) (fun v hv _ ↦ hno v hv)
      have h2 := card_filter_vecSupp_subset_four_le_sixteen hV hb4; omega
    · have hlB : l₀.1 ∈ B := mem_sdiff.mpr ⟨mem_univ l₀.1, hlA⟩
      have h1 := card_filter_vecSupp_subset_four_le_sixteen hV ha4
      have h2 := card_filter_vecSupp_subset_four_le_ten_of_empty_lit hV hb4 hlB
        (litSign_eq_one_or_neg_one l₀.2) (fun v hv _ ↦ hno v hv); omega
  · obtain ⟨W₁, hW₁, hW₁c⟩ := restrict_isCKRFamily hV (rfl : A.card = A.card)
    obtain ⟨W₂, hW₂, hW₂c⟩ := restrict_isCKRFamily hV (rfl : B.card = B.card)
    have h1 := hIH A.card ha1 (by omega) W₁ hW₁
    have h2 := hIH B.card hb1 (by omega) W₂ hW₂
    have hform : ckrFormula A.card + ckrFormula B.card ≤ 28 := by
      simp only [ckrFormula_def]; split_ifs <;> omega
    omega

/-- If some coordinate is identically `0` on a CKR family in dimension `n ≥ 2`, the `(n - 1)`-
dimensional upper bound implies `|V| ≤ ckrFormula n`. -/
theorem card_le_ckrFormula_of_unused_coord {n : ℕ} (hn : 2 ≤ n) {V : Finset (Fin n → ℤ)}
    (hV : IsCKRFamily V)
    (hIH : ∀ W : Finset (Fin (n - 1) → ℤ), IsCKRFamily W → (W.card : ℤ) ≤ ckrFormula (n - 1))
    {i : Fin n} (hi : ∀ v ∈ V, v i = 0) :
    (V.card : ℤ) ≤ ckrFormula n := by
  set S := (univ : Finset (Fin n)).erase i
  have hS : S.card = n - 1 := by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  obtain ⟨W, hW, hWc⟩ := restrict_isCKRFamily hV hS
  have hfilt : V.filter (fun v ↦ vecSupp v ⊆ S) = V :=
    filter_true_of_mem fun v hv x hx ↦
      mem_erase.mpr ⟨fun h ↦ (mem_vecSupp.mp hx) (h ▸ hi v hv), mem_univ x⟩
  rw [hfilt] at hWc
  exact (hWc ▸ hIH W hW).trans (ckrFormula_mono (by omega))

/-- A `3`-dimensional CKR family with an empty literal has at most `2` vectors. -/
theorem card_le_two_of_fin_three_empty_lit {V : Finset (Fin 3 → ℤ)} (hV : IsCKRFamily V)
    {l₀ : Lit 3} (hemp : litVecs V l₀ = ∅) : V.card ≤ 2 :=
  (card_le_card fun v hv ↦ by
    have hsupp : vecSupp v = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp [card_vecSupp_eq_three hV hv])
    have hne : v l₀.1 ≠ litSign l₀.2 := fun h ↦ notMem_empty v (hemp ▸ mem_litVecs.mpr ⟨hv, h⟩)
    have hval : v l₀.1 = -litSign l₀.2 := by
      rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv)
        (hsupp ▸ mem_univ l₀.1) with h | h <;> cases h2 : l₀.2 <;> simp [h2] at hne ⊢ <;> omega
    exact mem_filter.mpr ⟨hv, hsupp, hval⟩).trans
    (card_filter_vecSupp_eq_and_coord_le_two hV univ (mem_univ l₀.1) (-litSign l₀.2))

/-- A `4`-dimensional CKR family with an empty literal has at most `10` vectors. -/
theorem card_le_ten_of_fin_four_empty_lit {V : Finset (Fin 4 → ℤ)} (hV : IsCKRFamily V)
    {l₀ : Lit 4} (hemp : litVecs V l₀ = ∅) : V.card ≤ 10 := by
  have h := card_filter_vecSupp_subset_four_le_ten_of_empty_lit hV (Q := univ)
    (by simp) (mem_univ l₀.1) (litSign_eq_one_or_neg_one l₀.2)
    (fun v hv _ hval ↦ notMem_empty v (hemp ▸ mem_litVecs.mpr ⟨hv, hval⟩))
  simpa [subset_univ] using h

end

end Combinatorics.CKR
