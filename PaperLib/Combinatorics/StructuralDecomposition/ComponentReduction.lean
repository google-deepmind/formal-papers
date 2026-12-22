/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.BorderedBlockDet

/-!
# Connectedness and $S_8$ Reduction for Zero-Corner Obstructions

This module proves Step 3a of Gerards's (1989) proof of Tutte's excluded-minor theorem for regular
matrices: if `A` is a minimal non-regular binary matrix admitting a normalized `ZeroCornerConfig`,
then either rows `1` and `2` lie in the same bipartite connected component of the interior matrix
`A[1.., 1..]`, or `A` contains `fanoBlock` as a binary matrix minor (via the `4 × 4` block
`s8Block`).

## Main results

- `Matrix.connected_or_fanoBlock_minor`: Step 3a main theorem.
-/

open Matrix Function

@[expose] public section

namespace Matrix

section ConnectedOrFano

private def bipSetoid {r c : ℕ} (D : Matrix (Fin r) (Fin c) (ZMod 2)) :
    Setoid (Fin r ⊕ Fin c) :=
  ⟨BipReach D, bipReach_refl D, fun h ↦ bipReach_symm D h, fun h1 h2 ↦ bipReach_trans D h1 h2⟩

private noncomputable def bipRep {r c : ℕ} (D : Matrix (Fin r) (Fin c) (ZMod 2))
    (u : Fin r ⊕ Fin c) : Fin r ⊕ Fin c :=
  Quotient.out (Quotient.mk (bipSetoid D) u)

private lemma bipRep_reach {r c : ℕ} (D : Matrix (Fin r) (Fin c) (ZMod 2))
    (u : Fin r ⊕ Fin c) : BipReach D (bipRep D u) u :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (bipSetoid D) u))

private lemma bipRep_eq_iff {r c : ℕ} (D : Matrix (Fin r) (Fin c) (ZMod 2))
    (u v : Fin r ⊕ Fin c) : bipRep D u = bipRep D v ↔ BipReach D u v :=
  ⟨fun h ↦ bipReach_trans D (bipReach_symm D (bipRep_reach D u)) (h ▸ bipRep_reach D v),
    fun h ↦ congrArg Quotient.out (Quotient.sound (s := bipSetoid D) h)⟩

private lemma bipRep_eq_of_entry_one {r c : ℕ} (D : Matrix (Fin r) (Fin c) (ZMod 2))
    (i : Fin r) (j : Fin c) (hij : D i j = 1) :
    bipRep D (.inl i) = bipRep D (.inr j) :=
  (bipRep_eq_iff D (.inl i) (.inr j)).mpr ⟨[.inl i, .inr j], ⟨hij, trivial⟩, rfl, rfl⟩

private def ratioSet {m n : ℕ} {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (cfg : ZeroCornerConfig A) (t : Fin (m + 2) ⊕ Fin (n + 2)) : Set ℤ :=
  let D_A := A.submatrix Fin.succ Fin.succ
  let D_B := cfg.B.submatrix Fin.succ Fin.succ
  { val : ℤ | ∃ (k : ℕ) (f : Fin (k + 1) → Fin (m + 2)) (g : Fin (k + 1) → Fin (n + 2)),
    Injective f ∧ Injective g ∧
    (∀ a, bipRep D_A (.inl (f a)) = t) ∧ (∀ b, bipRep D_A (.inr (g b)) = t) ∧
    |(D_B.submatrix f g).det| = 1 ∧
    (cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ f))
      (Fin.cons 0 (Fin.succ ∘ g))).det * (D_B.submatrix f g).det = val }

private lemma row_has_col_interior {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) (i : Fin (m + 2)) :
    ∃ j : Fin (n + 2), (A.submatrix Fin.succ Fin.succ) i j = 1 := by
  have hcard := hmin.row_two_le_card i.succ
  by_contra h; push Not at h
  have hsub : (Finset.univ.filter fun j : Fin (n + 3) ↦ A i.succ j = 1) ⊆ {0} := by
    intro j hj
    have hAij : A i.succ j = 1 := (Finset.mem_filter.mp hj).2
    cases j using Fin.cases with
    | zero => simp
    | succ j' => exact (h j' hAij).elim
  have hle : (Finset.univ.filter fun j : Fin (n + 3) ↦ A i.succ j = 1).card ≤ 1 := by
    simpa using Finset.card_le_card hsub
  omega

private lemma col_has_row_interior {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) (j : Fin (n + 2)) :
    ∃ i : Fin (m + 2), (A.submatrix Fin.succ Fin.succ) i j = 1 := by
  have hcard := hmin.col_two_le_card j.succ
  by_contra h; push Not at h
  have hsub : (Finset.univ.filter fun i : Fin (m + 3) ↦ A i j.succ = 1) ⊆ {0} := by
    intro i hi
    have hAij : A i j.succ = 1 := (Finset.mem_filter.mp hi).2
    cases i using Fin.cases with
    | zero => simp
    | succ i' => exact (h i' hAij).elim
  have hle : (Finset.univ.filter fun i : Fin (m + 3) ↦ A i j.succ = 1).card ≤ 1 := by
    simpa using Finset.card_le_card hsub
  omega

private lemma bipRep_inr_zero_eq {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)} (cfg : ZeroCornerConfig A) :
    bipRep (A.submatrix Fin.succ Fin.succ) (.inr 0) =
      bipRep (A.submatrix Fin.succ Fin.succ) (.inl 0) :=
  (bipRep_eq_of_entry_one (A.submatrix Fin.succ Fin.succ) 0 0
    ((cfg.hSign.ne_zero_iff 1 1).mp (by rw [cfg.h11]; decide))).symm

private lemma bipRep_inr_one_eq {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)} (cfg : ZeroCornerConfig A) :
    bipRep (A.submatrix Fin.succ Fin.succ) (.inr 1) =
      bipRep (A.submatrix Fin.succ Fin.succ) (.inl 1) :=
  (bipRep_eq_of_entry_one (A.submatrix Fin.succ Fin.succ) 1 1
    ((cfg.hSign.ne_zero_iff 2 2).mp (by rw [cfg.h22]; decide))).symm

private lemma submatrix_eq_zero_of_bipRep_ne {m n : ℕ}
    {D : Matrix (Fin m) (Fin n) (ZMod 2)} {i : Fin m} {j : Fin n}
    (hne : bipRep D (.inl i) ≠ bipRep D (.inr j)) : D i j = 0 := by
  by_contra hnz
  exact hne (bipRep_eq_of_entry_one D i j ((by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hnz))

private lemma comp_card_lt {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (cfg : ZeroCornerConfig A)
    (hconn01 : ¬ BipReach (A.submatrix Fin.succ Fin.succ) (.inl 0) (.inl 1))
    (t : Fin (m + 2) ⊕ Fin (n + 2)) :
    let D_A := A.submatrix Fin.succ Fin.succ
    (Finset.univ.filter fun i : Fin (m + 2) ↦ bipRep D_A (.inl i) = t).card < m + 2 ∧
    (Finset.univ.filter fun j : Fin (n + 2) ↦ bipRep D_A (.inr j) = t).card < n + 2 := by
  let D_A := A.submatrix Fin.succ Fin.succ
  let t₁ := bipRep D_A (.inl 0)
  let t₂ := bipRep D_A (.inl 1)
  have ht1_col : bipRep D_A (.inr 0) = t₁ := bipRep_inr_zero_eq cfg
  have ht2_col : bipRep D_A (.inr 1) = t₂ := bipRep_inr_one_eq cfg
  have ht1_ne_t2 : t₁ ≠ t₂ := fun h ↦ hconn01 ((bipRep_eq_iff D_A (.inl 0) (.inl 1)).mp h)
  constructor
  · by_cases ht : t = t₁
    · have h1not : (1 : Fin (m + 2)) ∉
          Finset.univ.filter fun i : Fin (m + 2) ↦ bipRep D_A (.inl i) = t := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h ↦ ht1_ne_t2 (h.trans ht).symm
      have hss : (Finset.univ.filter fun i : Fin (m + 2) ↦ bipRep D_A (.inl i) = t) ⊂
          Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun h ↦ h1not (by rw [h]; exact Finset.mem_univ _)
      simpa using Finset.card_lt_card hss
    · have h0not : (0 : Fin (m + 2)) ∉
          Finset.univ.filter fun i : Fin (m + 2) ↦ bipRep D_A (.inl i) = t := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h ↦ ht h.symm
      have hss : (Finset.univ.filter fun i : Fin (m + 2) ↦ bipRep D_A (.inl i) = t) ⊂
          Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun h ↦ h0not (by rw [h]; exact Finset.mem_univ _)
      simpa using Finset.card_lt_card hss
  · by_cases ht : t = t₁
    · have h1not : (1 : Fin (n + 2)) ∉
          Finset.univ.filter fun j : Fin (n + 2) ↦ bipRep D_A (.inr j) = t := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ht2_col]; exact fun h ↦ ht1_ne_t2 (h.trans ht).symm
      have hss : (Finset.univ.filter fun j : Fin (n + 2) ↦ bipRep D_A (.inr j) = t) ⊂
          Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun h ↦ h1not (by rw [h]; exact Finset.mem_univ _)
      simpa using Finset.card_lt_card hss
    · have h0not : (0 : Fin (n + 2)) ∉
          Finset.univ.filter fun j : Fin (n + 2) ↦ bipRep D_A (.inr j) = t := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ht1_col]; exact fun h ↦ ht h.symm
      have hss : (Finset.univ.filter fun j : Fin (n + 2) ↦ bipRep D_A (.inr j) = t) ⊂
          Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun h ↦ h0not (by rw [h]; exact Finset.mem_univ _)
      simpa using Finset.card_lt_card hss

private lemma comp_bipReach {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (t : Fin (m + 2) ⊕ Fin (n + 2))
    (Rset : Finset (Fin (m + 2))) (Cset : Finset (Fin (n + 2)))
    (hRset : ∀ i, i ∈ Rset ↔ bipRep (A.submatrix Fin.succ Fin.succ) (.inl i) = t)
    (hCset : ∀ j, j ∈ Cset ↔ bipRep (A.submatrix Fin.succ Fin.succ) (.inr j) = t)
    (u v : Fin Rset.card ⊕ Fin Cset.card) :
    let rEmb : Fin Rset.card → Fin (m + 2) := fun i ↦ (Rset.equivFin.symm i).val
    let cEmb : Fin Cset.card → Fin (n + 2) := fun j ↦ (Cset.equivFin.symm j).val
    BipReach ((A.submatrix (Fin.cons 0 (Fin.succ ∘ rEmb))
      (Fin.cons 0 (Fin.succ ∘ cEmb))).submatrix Fin.succ Fin.succ) u v := by
  intro rEmb cEmb
  let D_A := A.submatrix Fin.succ Fin.succ
  have hr_inj : Injective rEmb := fun a b h ↦ Rset.equivFin.symm.injective (Subtype.ext h)
  have hc_inj : Injective cEmb := fun a b h ↦ Cset.equivFin.symm.injective (Subtype.ext h)
  have hclosed : ∀ x y : Fin (m + 2) ⊕ Fin (n + 2), BipAdj D_A x y →
      x ∈ Set.range (Sum.map rEmb cEmb) → y ∈ Set.range (Sum.map rEmb cEmb) := by
    intro x y hxy hx
    have hrx : bipRep D_A x = t := by
      obtain ⟨z, rfl⟩ := hx
      cases z with
      | inl i => exact (hRset _).mp (Rset.equivFin.symm i).property
      | inr j => exact (hCset _).mp (Cset.equivFin.symm j).property
    have hry : bipRep D_A y = t :=
      ((bipRep_eq_iff D_A x y).mpr ⟨[x, y], ⟨hxy, trivial⟩, rfl, rfl⟩).symm.trans hrx
    cases y with
    | inl i =>
      refine ⟨.inl (Rset.equivFin ⟨i, (hRset i).mpr hry⟩), ?_⟩
      simp [rEmb]
    | inr j =>
      refine ⟨.inr (Cset.equivFin ⟨j, (hCset j).mpr hry⟩), ?_⟩
      simp [cEmb]
  have hsub : (A.submatrix (Fin.cons 0 (Fin.succ ∘ rEmb))
      (Fin.cons 0 (Fin.succ ∘ cEmb))).submatrix Fin.succ Fin.succ = D_A.submatrix rEmb cEmb := rfl
  rw [hsub]
  refine lift_bipReach_of_closed hr_inj hc_inj hclosed ?_
  rw [← bipRep_eq_iff]
  have hru : bipRep D_A (Sum.map rEmb cEmb u) = t := by
    cases u with
    | inl i => exact (hRset _).mp (Rset.equivFin.symm i).property
    | inr j => exact (hCset _).mp (Cset.equivFin.symm j).property
  have hrv : bipRep D_A (Sum.map rEmb cEmb v) = t := by
    cases v with
    | inl i => exact (hRset _).mp (Rset.equivFin.symm i).property
    | inr j => exact (hCset _).mp (Cset.equivFin.symm j).property
  rw [hru, hrv]

private lemma compBlock_isTotallyUnimodular {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) (cfg : ZeroCornerConfig A)
    (hconn01 : ¬ BipReach (A.submatrix Fin.succ Fin.succ) (.inl 0) (.inl 1))
    (t : Fin (m + 2) ⊕ Fin (n + 2))
    (ht : ∃ u : Fin (m + 2) ⊕ Fin (n + 2), bipRep (A.submatrix Fin.succ Fin.succ) u = t)
    (Rset : Finset (Fin (m + 2))) (Cset : Finset (Fin (n + 2)))
    (hRset : ∀ i, i ∈ Rset ↔ bipRep (A.submatrix Fin.succ Fin.succ) (.inl i) = t)
    (hCset : ∀ j, j ∈ Cset ↔ bipRep (A.submatrix Fin.succ Fin.succ) (.inr j) = t) :
    let rEmb : Fin Rset.card → Fin (m + 2) := fun i ↦ (Rset.equivFin.symm i).val
    let cEmb : Fin Cset.card → Fin (n + 2) := fun j ↦ (Cset.equivFin.symm j).val
    (cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ rEmb))
      (Fin.cons 0 (Fin.succ ∘ cEmb))).IsTotallyUnimodular := by
  intro rEmb cEmb
  let D_A := A.submatrix Fin.succ Fin.succ
  have hR_pos : 0 < Rset.card := by
    obtain ⟨u, rfl⟩ := ht
    cases u with
    | inl i => exact Finset.card_pos.mpr ⟨i, (hRset i).mpr rfl⟩
    | inr j =>
      obtain ⟨i, hij⟩ := col_has_row_interior hmin j
      exact Finset.card_pos.mpr ⟨i, (hRset i).mpr (bipRep_eq_of_entry_one D_A i j hij)⟩
  have hR_eq : Rset = Finset.univ.filter fun i : Fin (m + 2) ↦ bipRep D_A (.inl i) = t := by
    ext i; simp [hRset, D_A]
  have hC_eq : Cset = Finset.univ.filter fun j : Fin (n + 2) ↦ bipRep D_A (.inr j) = t := by
    ext j; simp [hCset, D_A]
  have hlt_pair := comp_card_lt cfg hconn01 t
  have hr_inj : Injective rEmb := fun a b h ↦ Rset.equivFin.symm.injective (Subtype.ext h)
  have hc_inj : Injective cEmb := fun a b h ↦ Cset.equivFin.symm.injective (Subtype.ext h)
  let f_t : Fin (Rset.card + 1) → Fin (m + 3) := Fin.cons 0 (Fin.succ ∘ rEmb)
  let g_t : Fin (Cset.card + 1) → Fin (n + 3) := Fin.cons 0 (Fin.succ ∘ cEmb)
  have hf_inj : Injective f_t := fun a b hab ↦ by
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · exact (Fin.succ_ne_zero _ hab.symm).elim
    · exact (Fin.succ_ne_zero _ hab).elim
    · exact congrArg Fin.succ (hr_inj (Fin.succ_injective _ hab))
  have hg_inj : Injective g_t := fun a b hab ↦ by
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · exact (Fin.succ_ne_zero _ hab.symm).elim
    · exact (Fin.succ_ne_zero _ hab).elim
    · exact congrArg Fin.succ (hc_inj (Fin.succ_injective _ hab))
  have hlt_sz : Rset.card + 1 + (Cset.card + 1) < m + 3 + (n + 3) := by
    have h1 : Rset.card < m + 2 := by rw [hR_eq]; exact hlt_pair.1
    have h2 : Cset.card < n + 2 := by rw [hC_eq]; exact hlt_pair.2
    omega
  obtain ⟨B₂, hB₂TU, hB₂Sign⟩ := hmin.submatrix_regular f_t g_t hf_inj hg_inj hlt_sz
  have hconn := comp_bipReach t Rset Cset hRset hCset
  have hRow1 : ((cfg.B.submatrix f_t g_t).submatrix Fin.succ id).IsTotallyUnimodular :=
    cfg.hRowTU.submatrix rEmb g_t
  have hCol1 : ((cfg.B.submatrix f_t g_t).submatrix id Fin.succ).IsTotallyUnimodular :=
    cfg.hColTU.submatrix f_t cEmb
  obtain ⟨B₂', hTU', hS', heq'⟩ := exists_sign_scaling_eq_off_corner hR_pos
    (fun _ _ _ ↦ rfl) (cfg.hSign.submatrix f_t g_t) hB₂Sign hRow1 hCol1 hB₂TU hconn
  have hEq_all : cfg.B.submatrix f_t g_t = B₂' := by
    ext i j
    by_cases hij : i ≠ 0 ∨ j ≠ 0
    · exact (heq' i j hij).symm
    · push Not at hij
      rw [hij.1, hij.2]
      have hA0 : (A.submatrix f_t g_t) 0 0 = 0 := (cfg.hSign.eq_zero_iff 0 0).mp cfg.h00
      rw [(hS'.eq_zero_iff 0 0).mpr hA0]
      exact cfg.h00
  rw [hEq_all]; exact hTU'

private lemma ratioSet_not_both_signs {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) (cfg : ZeroCornerConfig A)
    (hconn01 : ¬ BipReach (A.submatrix Fin.succ Fin.succ) (.inl 0) (.inl 1))
    (t₀ : Fin (m + 2) ⊕ Fin (n + 2))
    (h1 : (1 : ℤ) ∈ ratioSet cfg t₀) (hm1 : (-1 : ℤ) ∈ ratioSet cfg t₀) : False := by
  let D_A := A.submatrix Fin.succ Fin.succ
  let D_B := cfg.B.submatrix Fin.succ Fin.succ
  let t₁ := bipRep D_A (.inl 0)
  let t₂ := bipRep D_A (.inl 1)
  have ht1_col : bipRep D_A (.inr 0) = t₁ := bipRep_inr_zero_eq cfg
  have ht2_col : bipRep D_A (.inr 1) = t₂ := bipRep_inr_one_eq cfg
  have ht1_ne_t2 : t₁ ≠ t₂ := fun h ↦ hconn01 ((bipRep_eq_iff D_A (.inl 0) (.inl 1)).mp h)
  have hDA_zero : ∀ i j, bipRep D_A (.inl i) ≠ bipRep D_A (.inr j) → D_A i j = 0 :=
    fun _ _ hne ↦ submatrix_eq_zero_of_bipRep_ne hne
  obtain ⟨k1, f1, g1, _, _, hrf1, hcg1, hM1, hN1⟩ := h1
  obtain ⟨k2, f2, g2, _, _, hrf2, hcg2, hM2, hN2⟩ := hm1
  let p_star : Fin (m + 3) := if t₀ = t₁ then 2 else 1
  let q_star : Fin (n + 3) := if t₀ = t₁ then 2 else 1
  have hApq_star : A p_star q_star = 1 := by
    dsimp only [p_star, q_star]; split_ifs
    · exact (cfg.hSign.ne_zero_iff 2 2).mp (by rw [cfg.h22]; decide)
    · exact (cfg.hSign.ne_zero_iff 1 1).mp (by rw [cfg.h11]; decide)
  have hA0q_star : A 0 q_star = 1 := by
    dsimp only [q_star]; split_ifs
    · exact (cfg.hSign.ne_zero_iff 0 2).mp (by rw [cfg.h02]; decide)
    · exact (cfg.hSign.ne_zero_iff 0 1).mp (by rw [cfg.h01]; decide)
  have hAp0_star : A p_star 0 = 1 := by
    dsimp only [p_star]; split_ifs
    · exact (cfg.hSign.ne_zero_iff 2 0).mp (by rw [cfg.h20]; decide)
    · exact (cfg.hSign.ne_zero_iff 1 0).mp (by rw [cfg.h10]; decide)
  have hcol_star_ne : ∀ i : Fin (m + 2), bipRep D_A (.inl i) = t₀ → A i.succ q_star = 0 := by
    intro i hi
    dsimp only [q_star]; split_ifs with h
    · exact hDA_zero i 1 (by rw [hi, h, ht2_col]; exact ht1_ne_t2)
    · exact hDA_zero i 0 (by rw [hi, ht1_col]; exact h)
  have hrow_star_ne : ∀ j : Fin (n + 2), bipRep D_A (.inr j) = t₀ → A p_star j.succ = 0 := by
    intro j hj
    dsimp only [p_star]; split_ifs with h
    · exact hDA_zero 1 j (by rw [hj, h]; exact ht1_ne_t2.symm)
    · exact hDA_zero 0 j (by rw [hj]; exact Ne.symm h)
  have hp_star_ne0 : p_star ≠ 0 := by
    dsimp only [p_star]; split_ifs
    · exact ne_of_apply_ne Fin.val (by simp [Nat.mod_eq_of_lt (by omega : 2 < m + 3)])
    · exact ne_of_apply_ne Fin.val (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 3)])
  have hq_star_ne0 : q_star ≠ 0 := by
    dsimp only [q_star]; split_ifs
    · exact ne_of_apply_ne Fin.val (by simp [Nat.mod_eq_of_lt (by omega : 2 < n + 3)])
    · exact ne_of_apply_ne Fin.val (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)])
  let Rset : Finset (Fin (m + 2)) := Finset.univ.filter fun i ↦ bipRep D_A (.inl i) = t₀
  let Cset : Finset (Fin (n + 2)) := Finset.univ.filter fun j ↦ bipRep D_A (.inr j) = t₀
  have hR_pos : 0 < Rset.card :=
    Finset.card_pos.mpr ⟨f1 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrf1 0⟩⟩
  let rEmb : Fin Rset.card → Fin (m + 2) := fun i ↦ (Rset.equivFin.symm i).val
  let cEmb : Fin Cset.card → Fin (n + 2) := fun j ↦ (Cset.equivFin.symm j).val
  have hr_inj : Injective rEmb := fun a b h ↦ Rset.equivFin.symm.injective (Subtype.ext h)
  have hc_inj : Injective cEmb := fun a b h ↦ Cset.equivFin.symm.injective (Subtype.ext h)
  let f_t : Fin (Rset.card + 1) → Fin (m + 3) := Fin.cons 0 (Fin.succ ∘ rEmb)
  let g_t : Fin (Cset.card + 1) → Fin (n + 3) := Fin.cons 0 (Fin.succ ∘ cEmb)
  have hf_inj : Injective f_t := fun a b hab ↦ by
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · exact (Fin.succ_ne_zero _ hab.symm).elim
    · exact (Fin.succ_ne_zero _ hab).elim
    · exact congrArg Fin.succ (hr_inj (Fin.succ_injective _ hab))
  have hg_inj : Injective g_t := fun a b hab ↦ by
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · exact (Fin.succ_ne_zero _ hab.symm).elim
    · exact (Fin.succ_ne_zero _ hab).elim
    · exact congrArg Fin.succ (hc_inj (Fin.succ_injective _ hab))
  have hminP : (A.binPivot p_star q_star).IsMinimalNonRegular :=
    hmin.of_equiv (.pivot A p_star q_star hApq_star)
  have hlt_pair := comp_card_lt cfg hconn01 t₀
  have hlt_sz : Rset.card + 1 + (Cset.card + 1) < m + 3 + (n + 3) := by
    have h1lt : Rset.card < m + 2 := hlt_pair.1
    have h2lt : Cset.card < n + 2 := hlt_pair.2
    omega
  obtain ⟨Bsharp, hBsharpTU, hBsharpSign⟩ :=
    hminP.submatrix_regular f_t g_t hf_inj hg_inj hlt_sz
  have hft_ne_p : ∀ i : Fin Rset.card, (rEmb i).succ ≠ p_star := fun i h ↦ by
    have hrc : bipRep D_A (.inl (rEmb i)) = t₀ :=
        (Finset.mem_filter.mp (Rset.equivFin.symm i).property).2
    have := hcol_star_ne (rEmb i) hrc
    rw [h, hApq_star] at this; exact one_ne_zero this
  have hgt_ne_q : ∀ j : Fin Cset.card, (cEmb j).succ ≠ q_star := fun j h ↦ by
    have hcc : bipRep D_A (.inr (cEmb j)) = t₀ :=
        (Finset.mem_filter.mp (Cset.equivFin.symm j).property).2
    have := hrow_star_ne (cEmb j) hcc
    rw [h, hApq_star] at this; exact one_ne_zero this
  have hA_off : ∀ i j, (i ≠ 0 ∨ j ≠ 0) →
      (A.submatrix f_t g_t) i j = ((A.binPivot p_star q_star).submatrix f_t g_t) i j := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij.elim (fun h ↦ h rfl) (fun h ↦ h rfl)).elim
      | succ j' =>
        have hcc : bipRep D_A (.inr (cEmb j')) = t₀ :=
          (Finset.mem_filter.mp (Cset.equivFin.symm j').property).2
        change A 0 (cEmb j').succ = A.binPivot p_star q_star 0 (cEmb j').succ
        rw [binPivot_apply_ne _ hp_star_ne0.symm (hgt_ne_q j'), hrow_star_ne _ hcc]
        simp
    | succ i' =>
      have hrc : bipRep D_A (.inl (rEmb i')) = t₀ :=
        (Finset.mem_filter.mp (Rset.equivFin.symm i').property).2
      cases j using Fin.cases with
      | zero =>
        change A (rEmb i').succ 0 = A.binPivot p_star q_star (rEmb i').succ 0
        rw [binPivot_apply_ne _ (hft_ne_p i') hq_star_ne0.symm, hcol_star_ne _ hrc]
        simp
      | succ j' =>
        change A (rEmb i').succ (cEmb j').succ =
          A.binPivot p_star q_star (rEmb i').succ (cEmb j').succ
        rw [binPivot_apply_ne _ (hft_ne_p i') (hgt_ne_q j'), hcol_star_ne _ hrc]
        simp
  have hAsharp00 : ((A.binPivot p_star q_star).submatrix f_t g_t) 0 0 = 1 := by
    change A.binPivot p_star q_star 0 0 = 1
    rw [binPivot_apply_ne _ hp_star_ne0.symm hq_star_ne0.symm,
      (cfg.hSign.eq_zero_iff 0 0).mp cfg.h00, hA0q_star, hAp0_star]
    decide
  have hconn0 := comp_bipReach (A := A) t₀ Rset Cset
    (fun i ↦ by simp [Rset, D_A]) (fun j ↦ by simp [Cset, D_A])
  obtain ⟨B2', hTU2', hS2', heq2'⟩ := exists_sign_scaling_eq_off_corner hR_pos
    hA_off (cfg.hSign.submatrix f_t g_t) hBsharpSign
    (cfg.hRowTU.submatrix rEmb g_t) (cfg.hColTU.submatrix f_t cEmb) hBsharpTU hconn0
  have hδ_nz : B2' 0 0 ≠ 0 := (hS2'.ne_zero_iff 0 0).mpr hAsharp00
  have hδ_pm : B2' 0 0 = 1 ∨ B2' 0 0 = -1 :=
    mul_self_eq_one_iff.mp (hS2'.1.sq_eq_one_of_ne_zero hδ_nz)
  have heval : ∀ {k : ℕ} (fk : Fin (k + 1) → Fin (m + 2)) (gk : Fin (k + 1) → Fin (n + 2))
      (hrfk : ∀ a, bipRep D_A (.inl (fk a)) = t₀) (hcgk : ∀ b, bipRep D_A (.inr (gk b)) = t₀),
      |(D_B.submatrix fk gk).det| = 1 →
      B2' 0 0 + (cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ fk))
        (Fin.cons 0 (Fin.succ ∘ gk))).det * (D_B.submatrix fk gk).det ∈
          Set.range (SignType.cast : SignType → ℤ) := by
    intro k fk gk hrfk hcgk hMk
    let pf : Fin (k + 1) → Fin Rset.card := fun a ↦
      Rset.equivFin ⟨fk a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrfk a⟩⟩
    let pg : Fin (k + 1) → Fin Cset.card := fun b ↦
      Cset.equivFin ⟨gk b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcgk b⟩⟩
    have hpf_eq : ∀ a, rEmb (pf a) = fk a := fun a ↦ by simp [rEmb, pf]
    have hpg_eq : ∀ b, cEmb (pg b) = gk b := fun b ↦ by simp [cEmb, pg]
    let Morig := cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ fk)) (Fin.cons 0 (Fin.succ ∘ gk))
    let Mnew := B2'.submatrix (Fin.cons 0 (Fin.succ ∘ pf)) (Fin.cons 0 (Fin.succ ∘ pg))
    have hdet_new : Mnew.det = B2' 0 0 * (D_B.submatrix fk gk).det + Morig.det := by
      have hsub : Morig.submatrix Fin.succ Fin.succ = D_B.submatrix fk gk := rfl
      rw [← hsub]
      refine det_update_zero_corner (by simp [Morig, cfg.h00]) (by simp [Mnew]) fun i j hij ↦ ?_
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij.elim (fun h ↦ h rfl) (fun h ↦ h rfl)).elim
        | succ j' =>
          simpa [Mnew, Morig, f_t, g_t, hpg_eq] using
            heq2' 0 (pg j').succ (Or.inr (Fin.succ_ne_zero _))
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simpa [Mnew, Morig, f_t, g_t, hpf_eq] using
            heq2' (pf i').succ 0 (Or.inl (Fin.succ_ne_zero _))
        | succ j' =>
          simpa [Mnew, Morig, f_t, g_t, hpf_eq, hpg_eq] using
            heq2' (pf i').succ (pg j').succ (Or.inl (Fin.succ_ne_zero _))
    have hMnew_mem : Mnew.det ∈ Set.range (SignType.cast : SignType → ℤ) :=
      (isTotallyUnimodular_iff _).mp hTU2' (k + 2) _ _
    have hMsq : (D_B.submatrix fk gk).det * (D_B.submatrix fk gk).det = 1 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hMk with h | h <;> simp [h]
    have hmul : Mnew.det * (D_B.submatrix fk gk).det =
        B2' 0 0 + Morig.det * (D_B.submatrix fk gk).det := by
      rw [hdet_new]
      calc
        (B2' 0 0 * (D_B.submatrix fk gk).det + Morig.det) * (D_B.submatrix fk gk).det =
            B2' 0 0 * ((D_B.submatrix fk gk).det * (D_B.submatrix fk gk).det) +
              Morig.det * (D_B.submatrix fk gk).det := by ring
        _ = B2' 0 0 + Morig.det * (D_B.submatrix fk gk).det := by rw [hMsq, mul_one]
    rw [← hmul, mem_signRange_iff_abs_le_one, abs_mul, hMk, mul_one]
    exact (mem_signRange_iff_abs_le_one _).mp hMnew_mem
  have hplus := heval f1 g1 hrf1 hcg1 hM1
  have hminus := heval f2 g2 hrf2 hcg2 hM2
  rw [hN1, mem_signRange_iff] at hplus
  rw [hN2, mem_signRange_iff] at hminus
  rcases hδ_pm with hδ | hδ <;> simp [hδ] at hplus hminus

private noncomputable def flipRow0Mat {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (cfg : ZeroCornerConfig A) : Matrix (Fin (m + 3)) (Fin (n + 3)) ℤ :=
  let D_A := A.submatrix Fin.succ Fin.succ
  let t₂ := bipRep D_A (.inl 1)
  let ε : Fin (m + 2) ⊕ Fin (n + 2) → SignType := fun t ↦ if t = t₂ then -1 else 1
  of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨j' + 1, hj⟩ => (ε (bipRep D_A (.inr ⟨j', Nat.lt_of_succ_lt_succ hj⟩)) : ℤ) *
        cfg.B 0 ⟨j' + 1, hj⟩
    | i, j => cfg.B i j

private lemma flipRow0Mat_00 {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)} (cfg : ZeroCornerConfig A) :
    flipRow0Mat cfg 0 0 = 0 := rfl

private lemma flipRow0Mat_0s {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)} (cfg : ZeroCornerConfig A)
    (j : Fin (n + 2)) :
    let D_A := A.submatrix Fin.succ Fin.succ
    flipRow0Mat cfg 0 j.succ =
      ((if bipRep D_A (.inr j) = bipRep D_A (.inl 1) then (-1 : SignType) else 1 : SignType) : ℤ) *
        cfg.B 0 j.succ := rfl

private lemma flipRow0Mat_s {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)} (cfg : ZeroCornerConfig A)
    (i : Fin (m + 2)) (j : Fin (n + 3)) :
    flipRow0Mat cfg i.succ j = cfg.B i.succ j := by
  cases j using Fin.cases <;> rfl

private lemma flip_balanced_det_mem_signRange {m n k' : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) (cfg : ZeroCornerConfig A)
    (hconn01 : ¬ BipReach (A.submatrix Fin.succ Fin.succ) (.inl 0) (.inl 1))
    (hnot_one_t1 : (1 : ℤ) ∉ ratioSet cfg (bipRep (A.submatrix Fin.succ Fin.succ) (.inl 0)))
    (hnot_one_t2 : (1 : ℤ) ∉ ratioSet cfg (bipRep (A.submatrix Fin.succ Fin.succ) (.inl 1)))
    (hCase3 : ∀ (t₃ : Fin (m + 2) ⊕ Fin (n + 2)) (val : ℤ),
      t₃ ≠ bipRep (A.submatrix Fin.succ Fin.succ) (.inl 0) →
      t₃ ≠ bipRep (A.submatrix Fin.succ Fin.succ) (.inl 1) →
      val ≠ 0 → val ∉ ratioSet cfg t₃)
    (fP : Fin k' → Fin (m + 2)) (gP : Fin k' → Fin (n + 2))
    (hfP_inj : Injective fP) (hgP_inj : Injective gP)
    (S : Matrix (Unit ⊕ Fin k') (Unit ⊕ Fin k') ℤ)
    (hS00 : S (.inl ()) (.inl ()) = 0)
    (hS0s : ∀ b, S (.inl ()) (.inr b) = flipRow0Mat cfg 0 (gP b).succ)
    (hSs0 : ∀ a, S (.inr a) (.inl ()) = cfg.B (fP a).succ 0)
    (hSss : ∀ a b, S (.inr a) (.inr b) = cfg.B (fP a).succ (gP b).succ)
    (hbal_card : ∀ t : Fin (m + 2) ⊕ Fin (n + 2),
      (Finset.univ.filter fun a ↦
        bipRep (A.submatrix Fin.succ Fin.succ) (.inl (fP a)) = t).card =
      (Finset.univ.filter fun b ↦
        bipRep (A.submatrix Fin.succ Fin.succ) (.inr (gP b)) = t).card) :
    S.det ∈ Set.range (SignType.cast : SignType → ℤ) := by
  let D_A := A.submatrix Fin.succ Fin.succ
  let D_B := cfg.B.submatrix Fin.succ Fin.succ
  let V := Fin (m + 2) ⊕ Fin (n + 2)
  let rowComp : Fin (m + 2) → V := fun i ↦ bipRep D_A (.inl i)
  let colComp : Fin (n + 2) → V := fun j ↦ bipRep D_A (.inr j)
  let t₁ : V := rowComp 0
  let t₂ : V := rowComp 1
  have ht1_ne_t2 : t₁ ≠ t₂ := fun h ↦ hconn01 ((bipRep_eq_iff D_A (.inl 0) (.inl 1)).mp h)
  let ε : V → SignType := fun t ↦ if t = t₂ then -1 else 1
  have hDB_zero_of_ne : ∀ i j, rowComp i ≠ colComp j → D_B i j = 0 := fun i j hne ↦ by
    by_contra hnz
    exact hne (bipRep_eq_of_entry_one D_A i j ((cfg.hSign.ne_zero_iff i.succ j.succ).mp hnz))
  have hS_blk : ∀ a b : Fin k', rowComp (fP a) ≠ colComp (gP b) → S (.inr a) (.inr b) = 0 :=
    fun a b hne ↦ by rw [hSss]; exact hDB_zero_of_ne (fP a) (gP b) hne
  have heq_sub : ∀ t : V,
      Fintype.card {a : Fin k' // rowComp (fP a) = t} =
      Fintype.card {b : Fin k' // colComp (gP b) = t} := fun t ↦ by
    simpa only [Fintype.card_subtype] using hbal_card t
  let e_t (t : V) : {a : Fin k' // rowComp (fP a) = t} ≃
      {b : Fin k' // colComp (gP b) = t} := Fintype.equivOfCardEq (heq_sub t)
  have he_symm_eq : ∀ (u₁ u₂ : V) (h : u₁ = u₂) (x : {b : Fin k' // colComp (gP b) = u₁}),
      ((e_t u₁).symm x).val = ((e_t u₂).symm ⟨x.val, h ▸ x.property⟩).val := by
    rintro u _ rfl _; rfl
  have he_fwd_eq : ∀ (u₁ u₂ : V) (h : u₁ = u₂) (x : {a : Fin k' // rowComp (fP a) = u₁}),
      (e_t u₁ x).val = (e_t u₂ ⟨x.val, h ▸ x.property⟩).val := by
    rintro u _ rfl _; rfl
  let τ : Equiv.Perm (Fin k') :=
    { toFun := fun a ↦ (e_t (rowComp (fP a)) ⟨a, rfl⟩).val
      invFun := fun b ↦ ((e_t (colComp (gP b))).symm ⟨b, rfl⟩).val
      left_inv := fun a ↦ by
        dsimp only
        have h1 : colComp (gP (e_t (rowComp (fP a)) ⟨a, rfl⟩).val) = rowComp (fP a) :=
          (e_t (rowComp (fP a)) ⟨a, rfl⟩).property
        rw [he_symm_eq _ _ h1 ⟨(e_t (rowComp (fP a)) ⟨a, rfl⟩).val, rfl⟩]
        exact congrArg Subtype.val ((e_t (rowComp (fP a))).symm_apply_apply ⟨a, rfl⟩)
      right_inv := fun b ↦ by
        dsimp only
        have h1 : rowComp (fP ((e_t (colComp (gP b))).symm ⟨b, rfl⟩).val) = colComp (gP b) :=
          ((e_t (colComp (gP b))).symm ⟨b, rfl⟩).property
        rw [he_fwd_eq _ _ h1 ⟨((e_t (colComp (gP b))).symm ⟨b, rfl⟩).val, rfl⟩]
        exact congrArg Subtype.val ((e_t (colComp (gP b))).apply_symm_apply ⟨b, rfl⟩) }
  have hτ_lbl : ∀ a : Fin k', colComp (gP (τ a)) = rowComp (fP a) := fun a ↦
    (e_t (rowComp (fP a)) ⟨a, rfl⟩).property
  let S' : Matrix (Unit ⊕ Fin k') (Unit ⊕ Fin k') ℤ :=
    S.submatrix id (Equiv.sumCongr (Equiv.refl Unit) τ)
  have hS'_abs : |S'.det| = |S.det| := by
    rw [det_permute', abs_mul]
    simp
  rw [mem_signRange_iff_abs_le_one, ← hS'_abs, ← mem_signRange_iff_abs_le_one]
  let T : Finset V := Finset.univ.image (fun a : Fin k' ↦ rowComp (fP a))
  have hbal := det_zero_corner_balanced T S' (fun a ↦ rowComp (fP a))
    (by simpa [S'] using hS00)
    (fun a b hab ↦ hS_blk a (τ b) (by rw [hτ_lbl]; exact hab))
    (fun a ↦ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  let Mdet (t : V) : ℤ :=
    (S'.submatrix (fun x : {a : Fin k' // rowComp (fP a) = t} ↦ Sum.inr x.val)
      (fun x : {a : Fin k' // rowComp (fP a) = t} ↦ Sum.inr x.val)).det
  let Ndet (t : V) : ℤ :=
    (S'.submatrix (Sum.map id (Subtype.val : {a : Fin k' // rowComp (fP a) = t} → _))
      (Sum.map id (Subtype.val : {a : Fin k' // rowComp (fP a) = t} → _))).det
  have hM_sign : ∀ t ∈ T, Mdet t ∈ Set.range (SignType.cast : SignType → ℤ) := by
    intro t _
    let σt := {a : Fin k' // rowComp (fP a) = t}
    let efin : Fin (Fintype.card σt) ≃ σt := (Fintype.equivFin σt).symm
    change (S'.submatrix (fun x : σt ↦ Sum.inr x.val) (fun x : σt ↦ Sum.inr x.val)).det ∈ _
    rw [← det_submatrix_equiv_self efin]
    have hsub : (S'.submatrix (fun x : σt ↦ Sum.inr x.val)
          (fun x : σt ↦ Sum.inr x.val)).submatrix efin efin =
        (cfg.B.submatrix Fin.succ id).submatrix
          (fun i ↦ fP (efin i).val) (fun j ↦ (gP (τ (efin j).val)).succ) := by
      ext i j; simp [S', hSss]
    rw [hsub]
    exact (isTotallyUnimodular_iff _).mp cfg.hRowTU _ _ _
  have hN_sign : ∀ t ∈ T, Ndet t ∈ Set.range (SignType.cast : SignType → ℤ) := by
    intro t ht
    obtain ⟨a_wit, _, rfl⟩ := Finset.mem_image.mp ht
    let t' := rowComp (fP a_wit)
    have ht'_ex : ∃ u : V, bipRep D_A u = t' := ⟨.inl (fP a_wit), rfl⟩
    let σt := {a : Fin k' // rowComp (fP a) = t'}
    let efin : Fin (Fintype.card σt) ≃ σt := (Fintype.equivFin σt).symm
    let eU' : Fin (Fintype.card σt + 1) ≃ Unit ⊕ σt :=
      { toFun := Fin.cases (.inl ()) (fun i ↦ .inr (efin i))
        invFun := Sum.elim (fun _ ↦ 0) (fun x ↦ (efin.symm x).succ)
        left_inv := fun i ↦ by cases i using Fin.cases <;> simp
        right_inv := fun x ↦ by cases x with | inl u => cases u; rfl | inr a => simp }
    change (S'.submatrix (Sum.map id (Subtype.val : σt → _))
      (Sum.map id (Subtype.val : σt → _))).det ∈ _
    rw [← det_submatrix_equiv_self eU']
    let Rset : Finset (Fin (m + 2)) := Finset.univ.filter fun i ↦ rowComp i = t'
    let Cset : Finset (Fin (n + 2)) := Finset.univ.filter fun j ↦ colComp j = t'
    let rEmb : Fin Rset.card → Fin (m + 2) := fun i ↦ (Rset.equivFin.symm i).val
    let cEmb : Fin Cset.card → Fin (n + 2) := fun j ↦ (Cset.equivFin.symm j).val
    have hTU_t := compBlock_isTotallyUnimodular hmin cfg hconn01 t' ht'_ex Rset Cset
      (fun i ↦ by simp [Rset, rowComp, D_A]) (fun j ↦ by simp [Cset, colComp, D_A])
    let rf : Fin (Fintype.card σt + 1) → Fin (Rset.card + 1) :=
      Fin.cases 0 (fun i ↦ (Rset.equivFin
        ⟨fP (efin i).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (efin i).property⟩⟩).succ)
    let cg : Fin (Fintype.card σt + 1) → Fin (Cset.card + 1) :=
      Fin.cases 0 (fun j ↦ (Cset.equivFin
        ⟨gP (τ (efin j).val), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hτ_lbl _).trans (efin j).property⟩⟩).succ)
    let M_orig := (cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ rEmb))
      (Fin.cons 0 (Fin.succ ∘ cEmb))).submatrix rf cg
    have hsub_eq : (S'.submatrix (Sum.map id (Subtype.val : σt → _))
          (Sum.map id (Subtype.val : σt → _))).submatrix eU' eU' =
        M_orig.updateRow 0 ((ε t' : ℤ) • M_orig 0) := by
      ext i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp [M_orig, rf, cg, S', eU', hS00, cfg.h00]
        | succ j' =>
          have hc_eq : colComp (gP (τ (efin j').val)) = t' := (hτ_lbl _).trans (efin j').property
          simp only [submatrix_apply, eU', Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ,
            Sum.map_inl, Sum.map_inr, id_eq, S', Equiv.sumCongr_apply,
            hS0s, flipRow0Mat_0s, updateRow_self, Pi.smul_apply, smul_eq_mul, M_orig,
            rf, cg, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, cEmb,
            Equiv.symm_apply_apply]
          change ((ε (colComp (gP (τ (efin j').val))) : ℤ) * _) = (ε t' : ℤ) * _
          rw [hc_eq]
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp [M_orig, rf, cg, rEmb, cEmb, S', eU', hSs0]
        | succ j' => simp [M_orig, rf, cg, rEmb, cEmb, S', eU', hSss]
    rw [hsub_eq, det_updateRow_smul, updateRow_eq_self]
    have hMorig_mem := (isTotallyUnimodular_iff _).mp hTU_t _ rf cg
    rw [mem_signRange_iff_abs_le_one, abs_mul]
    have hε_abs : |(ε t' : ℤ)| = 1 := by dsimp only [ε]; split_ifs <;> decide
    rw [hε_abs, one_mul]
    exact (mem_signRange_iff_abs_le_one _).mp hMorig_mem
  rw [hbal.2]
  by_cases hall : ∀ t ∈ T, |Mdet t| = 1
  · have hprod_abs : |∏ t ∈ T, Mdet t| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun t ht ↦ hall t ht
    have hprod_sq : ∀ t ∈ T, Mdet t * Mdet t = 1 := fun t ht ↦ by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp (hall t ht) with h | h <;> simp [h]
    have hmul_eq : (∑ t ∈ T, Ndet t * ∏ t' ∈ T.erase t, Mdet t') * (∏ t' ∈ T, Mdet t') =
        ∑ t ∈ T, Ndet t * Mdet t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hsplit : ∏ t' ∈ T, Mdet t' = Mdet t * ∏ t' ∈ T.erase t, Mdet t' :=
        (Finset.mul_prod_erase T Mdet ht).symm
      have hsq_er : (∏ t' ∈ T.erase t, Mdet t') * (∏ t' ∈ T.erase t, Mdet t') = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun t' ht' ↦ hprod_sq t' (Finset.mem_of_mem_erase ht')
      calc
        Ndet t * (∏ t' ∈ T.erase t, Mdet t') * (∏ t' ∈ T, Mdet t') =
            Ndet t * Mdet t * ((∏ t' ∈ T.erase t, Mdet t') * (∏ t' ∈ T.erase t, Mdet t')) := by
          rw [hsplit]; ring
        _ = Ndet t * Mdet t := by rw [hsq_er, mul_one]
    have hterm_ratio : ∀ t ∈ T, (ε t : ℤ) * (Ndet t * Mdet t) ∈ ratioSet cfg t := by
      intro t ht
      obtain ⟨a_wit, _, rfl⟩ := Finset.mem_image.mp ht
      let t' := rowComp (fP a_wit)
      let σt := {a : Fin k' // rowComp (fP a) = t'}
      have hcard_pos : 0 < Fintype.card σt := Fintype.card_pos_iff.mpr ⟨⟨a_wit, rfl⟩⟩
      obtain ⟨d, hd⟩ : ∃ d, Fintype.card σt = d + 1 := ⟨Fintype.card σt - 1, by omega⟩
      let efin : Fin (d + 1) ≃ σt := (finCongr hd.symm).trans (Fintype.equivFin σt).symm
      let ft : Fin (d + 1) → Fin (m + 2) := fun i ↦ fP (efin i).val
      let gt : Fin (d + 1) → Fin (n + 2) := fun j ↦ gP (τ (efin j).val)
      have hft_inj : Injective ft := fun a b h ↦ efin.injective (Subtype.ext (hfP_inj h))
      have hgt_inj : Injective gt := fun a b h ↦
        efin.injective (Subtype.ext (τ.injective (hgP_inj h)))
      have hM_eq : (D_B.submatrix ft gt).det = Mdet t' := by
        change (D_B.submatrix ft gt).det =
          (S'.submatrix (fun x : σt ↦ Sum.inr x.val) (fun x : σt ↦ Sum.inr x.val)).det
        rw [← det_submatrix_equiv_self efin]
        congr 1; ext i j; simp [D_B, ft, gt, S', hSss]
      let eU' : Fin (d + 2) ≃ Unit ⊕ σt :=
        { toFun := Fin.cases (.inl ()) (fun i ↦ .inr (efin i))
          invFun := Sum.elim (fun _ ↦ 0) (fun x ↦ (efin.symm x).succ)
          left_inv := fun i ↦ by cases i using Fin.cases <;> simp
          right_inv := fun x ↦ by cases x with | inl u => cases u; rfl | inr a => simp }
      have hN_eq : Ndet t' = (ε t' : ℤ) *
          (cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ ft)) (Fin.cons 0 (Fin.succ ∘ gt))).det := by
        change (S'.submatrix (Sum.map id (Subtype.val : σt → _))
          (Sum.map id (Subtype.val : σt → _))).det = _
        rw [← det_submatrix_equiv_self eU']
        let M0 := cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ ft)) (Fin.cons 0 (Fin.succ ∘ gt))
        have hsub : (S'.submatrix (Sum.map id (Subtype.val : σt → _))
              (Sum.map id (Subtype.val : σt → _))).submatrix eU' eU' =
            M0.updateRow 0 ((ε t' : ℤ) • M0 0) := by
          ext i j
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => simp [M0, S', eU', hS00, cfg.h00]
            | succ j' =>
              have hc_eq : colComp (gt j') = t' := (hτ_lbl _).trans (efin j').property
              simp only [submatrix_apply, eU', Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ,
                Sum.map_inl, Sum.map_inr, id_eq, S', Equiv.sumCongr_apply,
                hS0s, flipRow0Mat_0s, updateRow_self, Pi.smul_apply, smul_eq_mul, M0,
                Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
              change ((ε (colComp (gt j')) : ℤ) * _) = (ε t' : ℤ) * _
              rw [hc_eq]
          | succ i' =>
            cases j using Fin.cases with
            | zero => simp [M0, ft, S', eU', hSs0]
            | succ j' => simp [M0, ft, gt, S', eU', hSss]
        rw [hsub, det_updateRow_smul, updateRow_eq_self]
      refine ⟨d, ft, gt, hft_inj, hgt_inj, fun a ↦ (efin a).property,
        fun b ↦ (hτ_lbl _).trans (efin b).property, ?_, ?_⟩
      · rw [hM_eq]; exact hall t' ht
      · rw [hM_eq, hN_eq]
        have hε_sq : (ε t' : ℤ) * (ε t' : ℤ) = 1 := by dsimp only [ε]; split_ifs <;> decide
        calc
          (cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ ft)) (Fin.cons 0 (Fin.succ ∘ gt))).det *
              Mdet t' =
              ((ε t' : ℤ) * (ε t' : ℤ)) *
                ((cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ ft))
                  (Fin.cons 0 (Fin.succ ∘ gt))).det * Mdet t') := by rw [hε_sq, one_mul]
          _ = (ε t' : ℤ) * ((ε t' : ℤ) *
                (cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ ft))
                  (Fin.cons 0 (Fin.succ ∘ gt))).det * Mdet t') := by ring
    have hterm_other : ∀ t ∈ T, t ≠ t₁ → t ≠ t₂ → Ndet t * Mdet t = 0 := by
      intro t ht h1 h2
      have hr := hterm_ratio t ht
      have h0 : (ε t : ℤ) * (Ndet t * Mdet t) = 0 := by
        by_contra hne
        exact hCase3 t ((ε t : ℤ) * (Ndet t * Mdet t)) h1 h2 hne hr
      have hε_ne' : (ε t : ℤ) ≠ 0 := by dsimp only [ε]; split_ifs <;> decide
      exact (mul_eq_zero.mp h0).resolve_left hε_ne'
    have hterm_t1 : t₁ ∈ T → Ndet t₁ * Mdet t₁ = 0 ∨ Ndet t₁ * Mdet t₁ = -1 := by
      intro ht1
      have hr := hterm_ratio t₁ ht1
      have hε1 : (ε t₁ : ℤ) = 1 := by simp [ε, ht1_ne_t2]
      rw [hε1, one_mul] at hr
      have hnm_mem : Ndet t₁ * Mdet t₁ ∈ Set.range (SignType.cast : SignType → ℤ) := by
        rw [mem_signRange_iff_abs_le_one, abs_mul, hall t₁ ht1, mul_one]
        exact (mem_signRange_iff_abs_le_one _).mp (hN_sign t₁ ht1)
      rcases (mem_signRange_iff _).mp hnm_mem with h | h | h
      · exact Or.inl h
      · exact (hnot_one_t1 (h ▸ hr)).elim
      · exact Or.inr h
    have hterm_t2 : t₂ ∈ T → Ndet t₂ * Mdet t₂ = 0 ∨ Ndet t₂ * Mdet t₂ = 1 := by
      intro ht2
      have hr := hterm_ratio t₂ ht2
      have hε2 : (ε t₂ : ℤ) = -1 := by simp [ε]
      rw [hε2] at hr
      have hnm_mem : Ndet t₂ * Mdet t₂ ∈ Set.range (SignType.cast : SignType → ℤ) := by
        rw [mem_signRange_iff_abs_le_one, abs_mul, hall t₂ ht2, mul_one]
        exact (mem_signRange_iff_abs_le_one _).mp (hN_sign t₂ ht2)
      rcases (mem_signRange_iff _).mp hnm_mem with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hnot_one_t2 (by simpa [h] using hr)).elim
    have hsum_val : ∑ t ∈ T, Ndet t * Mdet t =
        (if t₁ ∈ T then Ndet t₁ * Mdet t₁ else 0) +
        (if t₂ ∈ T then Ndet t₂ * Mdet t₂ else 0) := by
      have hsub : ∑ t ∈ T, Ndet t * Mdet t =
          ∑ t ∈ T ∩ ({t₁, t₂} : Finset V), Ndet t * Mdet t := by
        rw [Finset.sum_subset Finset.inter_subset_left]
        intro t ht hnot
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          not_and, not_or] at hnot
        exact hterm_other t ht (hnot ht).1 (hnot ht).2
      rw [hsub]
      by_cases h1 : t₁ ∈ T <;> by_cases h2 : t₂ ∈ T
      · have hset : T ∩ ({t₁, t₂} : Finset V) = {t₁, t₂} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun e ↦ e ▸ h1) (fun e ↦ e ▸ h2), h⟩⟩
        rw [hset, Finset.sum_pair ht1_ne_t2]; simp [h1, h2]
      · have hset : T ∩ ({t₁, t₂} : Finset V) = {t₁} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · rfl
            · exact (h2 hx).elim
          · rintro rfl; exact ⟨h1, Or.inl rfl⟩
        rw [hset, Finset.sum_singleton]; simp [h1, h2]
      · have hset : T ∩ ({t₁, t₂} : Finset V) = {t₂} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · exact (h1 hx).elim
            · rfl
          · rintro rfl; exact ⟨h2, Or.inr rfl⟩
        rw [hset, Finset.sum_singleton]; simp [h1, h2]
      · have hset : T ∩ ({t₁, t₂} : Finset V) = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and, not_or]
          intro hx; exact ⟨fun h ↦ h1 (h ▸ hx), fun h ↦ h2 (h ▸ hx)⟩
        rw [hset, Finset.sum_empty]; simp [h1, h2]
    rw [mem_signRange_iff_abs_le_one]
    have h1 : |∑ t ∈ T, Ndet t * ∏ t' ∈ T.erase t, Mdet t'| = |∑ t ∈ T, Ndet t * Mdet t| := by
      calc
        |∑ t ∈ T, Ndet t * ∏ t' ∈ T.erase t, Mdet t'| =
            |(∑ t ∈ T, Ndet t * ∏ t' ∈ T.erase t, Mdet t') * (∏ t' ∈ T, Mdet t')| := by
          rw [abs_mul, hprod_abs, mul_one]
        _ = |∑ t ∈ T, Ndet t * Mdet t| := by rw [hmul_eq]
    rw [h1, hsum_val]
    by_cases h1m : t₁ ∈ T <;> by_cases h2m : t₂ ∈ T
    · simp only [h1m, h2m, ↓reduceIte]
      rcases hterm_t1 h1m with h1v | h1v <;> rcases hterm_t2 h2m with h2v | h2v <;> simp [h1v, h2v]
    · simp only [h1m, h2m, ↓reduceIte, add_zero]
      rcases hterm_t1 h1m with h1v | h1v <;> simp [h1v]
    · simp only [h1m, h2m, ↓reduceIte, zero_add]
      rcases hterm_t2 h2m with h2v | h2v <;> simp [h2v]
    · simp [h1m, h2m]
  · push Not at hall
    obtain ⟨t₀, ht₀, hM0_ne⟩ := hall
    have hM0 : Mdet t₀ = 0 := by
      rcases (mem_signRange_iff _).mp (hM_sign t₀ ht₀) with h | h | h
      · exact h
      · exact (hM0_ne (by simp [h])).elim
      · exact (hM0_ne (by simp [h])).elim
    have hsum_single : ∑ t ∈ T, Ndet t * ∏ t' ∈ T.erase t, Mdet t' =
        Ndet t₀ * ∏ t' ∈ T.erase t₀, Mdet t' := by
      rw [Finset.sum_eq_single t₀]
      · intro t ht hne
        have hprod0 : ∏ t' ∈ T.erase t, Mdet t' = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, ht₀⟩) hM0
        rw [hprod0, mul_zero]
      · intro h; exact (h ht₀).elim
    rw [hsum_single, mem_signRange_iff_abs_le_one, abs_mul, Finset.abs_prod]
    have hN0 := (mem_signRange_iff_abs_le_one _).mp (hN_sign t₀ ht₀)
    have hP0 : ∏ t' ∈ T.erase t₀, |Mdet t'| ≤ 1 :=
      Finset.prod_le_one₀ (fun t' _ ↦ abs_nonneg _)
        (fun t' ht' ↦ (mem_signRange_iff_abs_le_one _).mp
          (hM_sign t' (Finset.mem_of_mem_erase ht')))
    have hP0_nn : 0 ≤ ∏ t' ∈ T.erase t₀, |Mdet t'| :=
      Finset.prod_nonneg fun t' _ ↦ abs_nonneg _
    nlinarith [abs_nonneg (Ndet t₀)]

private lemma flip_row0_isRegular {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) (cfg : ZeroCornerConfig A)
    (hconn01 : ¬ BipReach (A.submatrix Fin.succ Fin.succ) (.inl 0) (.inl 1))
    (hnot_one_t1 : (1 : ℤ) ∉ ratioSet cfg (bipRep (A.submatrix Fin.succ Fin.succ) (.inl 0)))
    (hnot_one_t2 : (1 : ℤ) ∉ ratioSet cfg (bipRep (A.submatrix Fin.succ Fin.succ) (.inl 1)))
    (hCase3 : ∀ (t₃ : Fin (m + 2) ⊕ Fin (n + 2)) (val : ℤ),
      t₃ ≠ bipRep (A.submatrix Fin.succ Fin.succ) (.inl 0) →
      t₃ ≠ bipRep (A.submatrix Fin.succ Fin.succ) (.inl 1) →
      val ≠ 0 → val ∉ ratioSet cfg t₃) :
    IsRegularBinary A := by
  let D_A := A.submatrix Fin.succ Fin.succ
  let D_B := cfg.B.submatrix Fin.succ Fin.succ
  let V := Fin (m + 2) ⊕ Fin (n + 2)
  let rowComp : Fin (m + 2) → V := fun i ↦ bipRep D_A (.inl i)
  let colComp : Fin (n + 2) → V := fun j ↦ bipRep D_A (.inr j)
  let t₂ : V := rowComp 1
  let ε : V → SignType := fun t ↦ if t = t₂ then -1 else 1
  let Bε := flipRow0Mat cfg
  have hDB_zero_of_ne : ∀ i j, rowComp i ≠ colComp j → D_B i j = 0 := fun i j hne ↦ by
    by_contra hnz
    exact hne (bipRep_eq_of_entry_one D_A i j ((cfg.hSign.ne_zero_iff i.succ j.succ).mp hnz))
  have hBε_sign : Bε.IsSigning A := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · dsimp only [Bε]
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rw [flipRow0Mat_00, mem_signRange_iff]; left; rfl
        | succ j' =>
          rw [flipRow0Mat_0s, mem_signRange_iff]
          rcases (mem_signRange_iff _).mp (cfg.hSign.1 0 j'.succ) with h | h | h <;>
            split_ifs <;> simp [h]
      | succ i' => rw [flipRow0Mat_s]; exact cfg.hSign.1 i'.succ j
    · dsimp only [Bε]
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rw [flipRow0Mat_00, ← cfg.h00]; exact cfg.hSign.2 0 0
        | succ j' =>
          rw [flipRow0Mat_0s, Int.cast_mul, cfg.hSign.2 0 j'.succ]
          have hε2 : (((if bipRep D_A (.inr j') = bipRep D_A (.inl 1) then (-1 : SignType)
              else 1 : SignType) : ℤ) : ZMod 2) = 1 := by split_ifs <;> decide
          rw [hε2, one_mul]
      | succ i' => rw [flipRow0Mat_s]; exact cfg.hSign.2 i'.succ j
  have hBε_RowTU : (Bε.submatrix Fin.succ id).IsTotallyUnimodular := by
    have hsub : Bε.submatrix Fin.succ id = cfg.B.submatrix Fin.succ id := by
      ext i j; exact flipRow0Mat_s cfg i j
    rw [hsub]; exact cfg.hRowTU
  have hBε_ColTU : (Bε.submatrix id Fin.succ).IsTotallyUnimodular := by
    let rS : Fin (m + 3) → SignType := Fin.cases 1 (fun i' ↦ ε (rowComp i'))
    let cS : Fin (n + 2) → SignType := fun j ↦ ε (colComp j)
    have hsub : Bε.submatrix id Fin.succ =
        of fun i j ↦ (rS i : ℤ) * (cfg.B.submatrix id Fin.succ) i j * (cS j : ℤ) := by
      ext i j
      cases i using Fin.cases with
      | zero =>
        simp only [submatrix_apply, id_eq, of_apply, rS, cS, Fin.cases_zero, SignType.coe_one,
          one_mul, Bε, flipRow0Mat_0s, ε, colComp, rowComp, t₂]
        ring
      | succ i' =>
        simp only [submatrix_apply, id_eq, of_apply, rS, cS, Fin.cases_succ, Bε, flipRow0Mat_s]
        by_cases hrc : rowComp i' = colComp j
        · rw [hrc]
          have hsq : (ε (colComp j) : ℤ) * (ε (colComp j) : ℤ) = 1 := by
            dsimp only [ε]; split_ifs <;> decide
          calc
            cfg.B i'.succ j.succ =
                ((ε (colComp j) : ℤ) * (ε (colComp j) : ℤ)) * cfg.B i'.succ j.succ := by
              rw [hsq, one_mul]
            _ = (ε (colComp j) : ℤ) * cfg.B i'.succ j.succ * (ε (colComp j) : ℤ) := by ring
        · have hz : cfg.B i'.succ j.succ = 0 := hDB_zero_of_ne i' j hrc
          simp [hz]
    rw [hsub]
    exact cfg.hColTU.mul_row_col_sign rS cS
  refine ⟨Bε, ?_, hBε_sign⟩
  rw [isTotallyUnimodular_iff]
  intro k f g
  by_cases hf_inj : Injective f
  · by_cases hg_inj : Injective g
    · by_cases h0f : ∃ r₀, f r₀ = 0
      · by_cases h0g : ∃ c₀, g c₀ = 0
        · obtain ⟨r₀, hr₀⟩ := h0f
          obtain ⟨c₀, hc₀⟩ := h0g
          cases k with
          | zero => exact Fin.elim0 r₀
          | succ k' =>
            let σr : Equiv.Perm (Fin (k' + 1)) := Equiv.swap 0 r₀
            let σc : Equiv.Perm (Fin (k' + 1)) := Equiv.swap 0 c₀
            let f1 := f ∘ σr
            let g1 := g ∘ σc
            have hf1_0 : f1 0 = 0 := by simp [f1, σr, hr₀]
            have hg1_0 : g1 0 = 0 := by simp [g1, σc, hc₀]
            have hf1_inj : Injective f1 := hf_inj.comp σr.injective
            have hg1_inj : Injective g1 := hg_inj.comp σc.injective
            have habs_eq : |(Bε.submatrix f g).det| = |(Bε.submatrix f1 g1).det| := by
              have hsub : Bε.submatrix f1 g1 =
                  ((Bε.submatrix f g).submatrix σr id).submatrix id σc := rfl
              rw [hsub, det_permute', det_permute, abs_mul, abs_mul]
              have hsr : |(Equiv.Perm.sign σr : ℤ)| = 1 := by
                cases Int.units_eq_one_or (Equiv.Perm.sign σr) with
                | inl h => simp [h] | inr h => simp [h]
              have hsc : |(Equiv.Perm.sign σc : ℤ)| = 1 := by
                cases Int.units_eq_one_or (Equiv.Perm.sign σc) with
                | inl h => simp [h] | inr h => simp [h]
              simp [hsr, hsc]
            rw [mem_signRange_iff_abs_le_one, habs_eq, ← mem_signRange_iff_abs_le_one]
            let fP : Fin k' → Fin (m + 2) := fun a ↦
              (f1 a.succ).pred (fun h ↦ Fin.succ_ne_zero a (hf1_inj (h.trans hf1_0.symm)))
            let gP : Fin k' → Fin (n + 2) := fun b ↦
              (g1 b.succ).pred (fun h ↦ Fin.succ_ne_zero b (hg1_inj (h.trans hg1_0.symm)))
            have hfP_inj : Injective fP := fun a b h ↦
              Fin.succ_injective _ (hf1_inj (by
                have := congrArg Fin.succ h; simpa [fP, Fin.succ_pred] using this))
            have hgP_inj : Injective gP := fun a b h ↦
              Fin.succ_injective _ (hg1_inj (by
                have := congrArg Fin.succ h; simpa [gP, Fin.succ_pred] using this))
            have hf1_succ : ∀ a : Fin k', f1 a.succ = (fP a).succ := fun a ↦
              (Fin.succ_pred _ _).symm
            have hg1_succ : ∀ b : Fin k', g1 b.succ = (gP b).succ := fun b ↦
              (Fin.succ_pred _ _).symm
            let eU : Unit ⊕ Fin k' ≃ Fin (k' + 1) :=
              { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
                invFun := Fin.cases (.inl ()) Sum.inr
                left_inv := fun x ↦ by cases x with | inl u => cases u; rfl | inr a => rfl
                right_inv := fun i ↦ by cases i using Fin.cases <;> rfl }
            let S : Matrix (Unit ⊕ Fin k') (Unit ⊕ Fin k') ℤ :=
              (Bε.submatrix f1 g1).submatrix eU eU
            have hS_det : S.det = (Bε.submatrix f1 g1).det :=
              det_submatrix_equiv_self eU (Bε.submatrix f1 g1)
            rw [← hS_det]
            have hS00 : S (.inl ()) (.inl ()) = 0 := by
              simp [S, eU, hf1_0, hg1_0, Bε, flipRow0Mat_00]
            have hS_blk : ∀ a b : Fin k', rowComp (fP a) ≠ colComp (gP b) →
                S (.inr a) (.inr b) = 0 := fun a b hne ↦ by
              simp only [S, submatrix_apply, eU, Equiv.coe_fn_mk, Sum.elim_inr,
                hf1_succ, hg1_succ, Bε, flipRow0Mat_s]
              exact hDB_zero_of_ne (fP a) (gP b) hne
            by_cases himb : ∃ t : V, (Finset.univ.filter fun a ↦ rowComp (fP a) = t).card ≠
                (Finset.univ.filter fun b ↦ colComp (gP b) = t).card
            · have hSRow : (S.submatrix Sum.inr id).IsTotallyUnimodular := by
                have hsub : S.submatrix Sum.inr id =
                    (Bε.submatrix Fin.succ id).submatrix fP (g1 ∘ eU) := by
                  ext a y; simp [S, eU, hf1_succ]
                rw [hsub]; exact hBε_RowTU.submatrix _ _
              have hSCol : (S.submatrix id Sum.inr).IsTotallyUnimodular := by
                have hsub : S.submatrix id Sum.inr =
                    (Bε.submatrix id Fin.succ).submatrix (f1 ∘ eU) gP := by
                  ext x b; simp [S, eU, hg1_succ]
                rw [hsub]; exact hBε_ColTU.submatrix _ _
              exact det_zero_corner_imbalanced_mem_signRange S (rowComp ∘ fP) (colComp ∘ gP)
                hS00 hS_blk hSRow hSCol himb
            · push Not at himb
              exact flip_balanced_det_mem_signRange hmin cfg hconn01 hnot_one_t1 hnot_one_t2
                hCase3 fP gP hfP_inj hgP_inj S hS00
                (fun b ↦ by simp [S, eU, hf1_0, hg1_succ, Bε])
                (fun a ↦ by simp [S, eU, hf1_succ, hg1_0, Bε, flipRow0Mat_s])
                (fun a b ↦ by simp [S, eU, hf1_succ, hg1_succ, Bε, flipRow0Mat_s])
                himb
        · have hsub : Bε.submatrix f g =
              (Bε.submatrix id Fin.succ).submatrix f
                (fun j ↦ (g j).pred (fun h ↦ h0g ⟨j, h⟩)) := by
            ext i j; simp [Fin.succ_pred]
          rw [hsub]
          exact (isTotallyUnimodular_iff _).mp hBε_ColTU k _ _
      · have hsub : Bε.submatrix f g =
            (Bε.submatrix Fin.succ id).submatrix
              (fun i ↦ (f i).pred (fun h ↦ h0f ⟨i, h⟩)) g := by
          ext i j; simp [Fin.succ_pred]
        rw [hsub]
        exact (isTotallyUnimodular_iff _).mp hBε_RowTU k _ _
    · have hd : (Bε.submatrix f g).det = 0 := by
        unfold Injective at hg_inj; push Not at hg_inj
        obtain ⟨j₁, j₂, hj, hne⟩ := hg_inj
        exact det_zero_of_column_eq hne (fun i ↦ by simp [hj])
      rw [hd, mem_signRange_iff]; left; rfl
  · have hd : (Bε.submatrix f g).det = 0 := by
      unfold Injective at hf_inj; push Not at hf_inj
      obtain ⟨i₁, i₂, hi, hne⟩ := hf_inj
      exact det_zero_of_row_eq hne (funext fun j ↦ by simp [hi])
    rw [hd, mem_signRange_iff]; left; rfl

/-- **Step 3a of Gerards's Proof**: for any minimal non-regular binary matrix `A` with a normalized
`ZeroCornerConfig`, either rows `1` and `2` are connected in the bipartite graph of `A[1.., 1..]`,
or `fanoBlock` is a binary matrix minor of `A`. -/
theorem connected_or_fanoBlock_minor {m n : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) (cfg : ZeroCornerConfig A) :
    BipReach (A.submatrix Fin.succ Fin.succ) (.inl 0) (.inl 1) ∨
      IsBinaryMatrixMinor fanoBlock A := by
  let D_A : Matrix (Fin (m + 2)) (Fin (n + 2)) (ZMod 2) := A.submatrix Fin.succ Fin.succ
  let D_B : Matrix (Fin (m + 2)) (Fin (n + 2)) ℤ := cfg.B.submatrix Fin.succ Fin.succ
  by_cases hconn01 : BipReach D_A (.inl 0) (.inl 1)
  · exact Or.inl hconn01
  right
  let V := Fin (m + 2) ⊕ Fin (n + 2)
  let t₁ : V := bipRep D_A (.inl 0)
  let t₂ : V := bipRep D_A (.inl 1)
  have ht1_col : bipRep D_A (.inr 0) = t₁ := bipRep_inr_zero_eq cfg
  have ht2_col : bipRep D_A (.inr 1) = t₂ := bipRep_inr_one_eq cfg
  have hDA_zero : ∀ i j, bipRep D_A (.inl i) ≠ bipRep D_A (.inr j) → D_A i j = 0 :=
    fun _ _ hne ↦ submatrix_eq_zero_of_bipRep_ne hne
  have hRatio_neg1_t1 : (-1 : ℤ) ∈ ratioSet cfg t₁ := by
    refine ⟨0, fun _ ↦ 0, fun _ ↦ 0, fun a b _ ↦ Fin.ext (by omega),
      fun a b _ ↦ Fin.ext (by omega), fun _ ↦ rfl, fun _ ↦ ht1_col, ?_, ?_⟩
    · have : (D_B.submatrix (fun _ : Fin 1 ↦ (0 : Fin (m + 2)))
          (fun _ : Fin 1 ↦ (0 : Fin (n + 2)))).det = 1 := by
        rw [det_unique]; exact cfg.h11
      rw [this]; norm_num
    · have h1 : (D_B.submatrix (fun _ : Fin 1 ↦ (0 : Fin (m + 2)))
          (fun _ : Fin 1 ↦ (0 : Fin (n + 2)))).det = 1 := by
        rw [det_unique]; exact cfg.h11
      have h2 : (cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ fun _ : Fin 1 ↦ (0 : Fin (m + 2))))
          (Fin.cons 0 (Fin.succ ∘ fun _ : Fin 1 ↦ (0 : Fin (n + 2))))).det = -1 := by
        rw [det_fin_two]; simp [cfg.h00, cfg.h01, cfg.h10, cfg.h11]
      rw [h1, h2]; ring
  have hRatio_neg1_t2 : (-1 : ℤ) ∈ ratioSet cfg t₂ := by
    refine ⟨0, fun _ ↦ 1, fun _ ↦ 1, fun a b _ ↦ Fin.ext (by omega),
      fun a b _ ↦ Fin.ext (by omega), fun _ ↦ rfl, fun _ ↦ ht2_col, ?_, ?_⟩
    · have : (D_B.submatrix (fun _ : Fin 1 ↦ (1 : Fin (m + 2)))
          (fun _ : Fin 1 ↦ (1 : Fin (n + 2)))).det = 1 := by
        rw [det_unique]; exact cfg.h22
      rw [this]; norm_num
    · have h1 : (D_B.submatrix (fun _ : Fin 1 ↦ (1 : Fin (m + 2)))
          (fun _ : Fin 1 ↦ (1 : Fin (n + 2)))).det = 1 := by
        rw [det_unique]; exact cfg.h22
      have h2 : (cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ fun _ : Fin 1 ↦ (1 : Fin (m + 2))))
          (Fin.cons 0 (Fin.succ ∘ fun _ : Fin 1 ↦ (1 : Fin (n + 2))))).det = -1 := by
        rw [det_fin_two]; simp [cfg.h00, cfg.h02, cfg.h20, cfg.h22]
      rw [h1, h2]; ring
  by_cases hCase3 : ∃ (t₃ : V) (val : ℤ), t₃ ≠ t₁ ∧ t₃ ≠ t₂ ∧ val ≠ 0 ∧ val ∈ ratioSet cfg t₃
  · obtain ⟨t₃, val, ht3_1, ht3_2, hval_ne, k, f, g, hf, hg, hrf, hcg, hMdet, hNmul⟩ := hCase3
    have hNdet : (cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ f))
        (Fin.cons 0 (Fin.succ ∘ g))).det ≠ 0 := fun h0 ↦ hval_ne (by rw [← hNmul, h0, zero_mul])
    refine shrink_third_component_to_fano k (.refl A) cfg f g hf hg
      (fun a ↦ ⟨fun h ↦ ht3_1 (by rw [← hrf a, h]), fun h ↦ ht3_2 (by rw [← hrf a, h])⟩)
      (fun b ↦ ⟨fun h ↦ ht3_1 (by rw [← hcg b, h, ht1_col]),
        fun h ↦ ht3_2 (by rw [← hcg b, h, ht2_col])⟩)
      (fun a ↦ ⟨hDA_zero (f a) 0 (by rw [hrf a, ht1_col]; exact ht3_1),
        hDA_zero (f a) 1 (by rw [hrf a, ht2_col]; exact ht3_2)⟩)
      (fun b ↦ ⟨hDA_zero 0 (g b) (by rw [hcg b]; exact ht3_1.symm),
        hDA_zero 1 (g b) (by rw [hcg b]; exact ht3_2.symm)⟩)
      hMdet hNdet
  · push Not at hCase3
    have hnot_one_t1 : (1 : ℤ) ∉ ratioSet cfg t₁ := fun h1 ↦
      ratioSet_not_both_signs hmin cfg hconn01 t₁ h1 hRatio_neg1_t1
    have hnot_one_t2 : (1 : ℤ) ∉ ratioSet cfg t₂ := fun h1 ↦
      ratioSet_not_both_signs hmin cfg hconn01 t₂ h1 hRatio_neg1_t2
    exact (hmin.1 (flip_row0_isRegular hmin cfg hconn01 hnot_one_t1 hnot_one_t2 hCase3)).elim

end ConnectedOrFano

end Matrix
