/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.EdelmanGreene.TopRow
public import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Dominant and Vexillary Edelman--Greene Tableaux and Stanley's Reduced-Word Theorem

This module proves the uniqueness and exact shape of the Edelman--Greene tableau for every
`2143`-avoiding (vexillary) permutation and deduces Stanley's reduced-word enumeration theorem
(`[Stanley 1984, Cor. 4.2]`):

1. **Vexillary row peeling**: peeling off `rotheRightIndices σ` yields
   `peelPerm σ := σ * (wordProd (toFinWord n (rotheRightIndices σ)))⁻¹`, which preserves
   `2143`-avoidance and drops row `0` of `leftInversionDiagram σ` via Lascoux--Schützenberger
   Lemma 2.3.
2. **Uniqueness and exact shape**: for every `σ : Equiv.Perm (Fin n)` avoiding `2143`, there exists
   a unique `P : EGTableau n` with `P.wordProd = σ`
   (`EdelmanGreene.existsUnique_egTableau_wordProd_eq_of_avoids_perm2143`), and its shape equals
   `leftInversionDiagram σ` (`EdelmanGreene.shape_eq_leftInversionDiagram_of_avoids_perm2143`).
3. **Dominant entry formula**: when `σ` avoids `132` (dominant), the unique tableau satisfies
   `P.rows[i][j] = i + j` (`EdelmanGreene.getElem_eq_add_of_avoids_perm132`).
4. **Stanley's theorem and witnesses**: combining uniqueness with
   `EdelmanGreene.card_reducedWords_eq_sum_standardCount` yields
   `EdelmanGreene.card_reducedWords_eq_standardCount_of_avoids_perm2143`, its inversion-diagram,
   hook-length, `132`-avoiding, and `213`-avoiding corollaries, plus concrete `[Nontrivial]`
   witnesses on `Fin 4`.

## Main declarations

- `EdelmanGreene.existsUnique_egTableau_wordProd_eq_of_avoids_perm2143`,
  `EdelmanGreene.shape_eq_leftInversionDiagram_of_avoids_perm2143`: uniqueness and exact shape of
  the
  Edelman--Greene tableau for every `2143`-avoiding permutation.
- `EdelmanGreene.getElem_eq_add_of_avoids_perm132`: canonical `(i, j) ↦ i + j` tableau for dominant
  (`132`-avoiding) permutations.
- `EdelmanGreene.card_reducedWords_eq_standardCount_of_avoids_perm2143`,
  `EdelmanGreene.card_reducedWords_eq_standardCount_of_leftInversionDiagram_eq_transpose`,
  `EdelmanGreene.card_reducedWords_mul_prod_hookLength_of_avoids_perm2143`,
  `EdelmanGreene.card_reducedWords_eq_standardCount_of_avoids_perm132`,
  `EdelmanGreene.card_reducedWords_eq_standardCount_of_avoids_perm213`: Stanley's reduced-word
  enumeration theorem, hook-length identity, and pattern-avoiding specializations.
- `EdelmanGreene.perm1342_witness_four`, `EdelmanGreene.perm2413_witness_four`,
  `EdelmanGreene.perm2143_fails_transpose_and_has_two_tableaux`: concrete `Fin 4` witnesses.

## References

* R. P. Stanley, *On the number of reduced decompositions of elements of Coxeter groups*,
  European J. Combin. 5 (1984), 359--372.
* A. Lascoux and M.-P. Schützenberger, *Schubert polynomials and the Littlewood--Richardson rule*,
  Lett. Math. Phys. 10 (1985), 111--124.
* P. Edelman and C. Greene, *Balanced tableaux*, Adv. Math. 63 (1987), 42--99.
* Alex Bouquet, Andrés R. Vindas-Meléndez, *Combinatorial Results on Barcode Lattices*,
  arXiv:2312.08705 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace EdelmanGreene

open TauCeti

open Finset List

/-! ### Peeling the Top Row of a Vexillary Permutation and Uniqueness of `EGTableau` -/

section PeelingAndUniqueness

variable {n : ℕ}

private def runStart (r : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if k ∈ r then runStart r k else k + 1

private theorem runStart_le (r : List ℕ) (k : ℕ) : runStart r k ≤ k := by
  induction k with
  | zero => simp [runStart]
  | succ k ih => simp only [runStart]; split_ifs <;> omega

private theorem runStart_mem_of_le_lt {r : List ℕ} {k y : ℕ} (h1 : runStart r k ≤ y)
    (h2 : y < k) : y ∈ r := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [runStart] at h1
    split_ifs at h1 with hk
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h2) with rfl | hlt
      · exact hk
      · exact ih h1 hlt
    · omega

private theorem runStart_boundary (r : List ℕ) (k : ℕ) :
    runStart r k = 0 ∨ runStart r k - 1 ∉ r := by
  induction k with
  | zero => simp [runStart]
  | succ k ih =>
    simp only [runStart]
    split_ifs with hk
    · exact ih
    · right; simpa using hk

private def runEndAux (r : List ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if k ∈ r then runEndAux r fuel (k + 1) else k

private def runEnd (r : List ℕ) (n k : ℕ) : ℕ := runEndAux r (n - k) k

private theorem le_runEndAux (r : List ℕ) (fuel k : ℕ) : k ≤ runEndAux r fuel k := by
  induction fuel generalizing k with
  | zero => simp [runEndAux]
  | succ fuel ih =>
    simp only [runEndAux]
    split_ifs
    · exact (Nat.le_succ k).trans (ih (k + 1))
    · exact le_rfl

private theorem le_runEnd (r : List ℕ) (n k : ℕ) : k ≤ runEnd r n k := le_runEndAux r _ k

private theorem runEndAux_lt_and_notMem {r : List ℕ} (hb : ∀ z ∈ r, z < n - 1)
    {fuel k : ℕ} (hfuel : k + fuel = n) (hk : k < n) :
    runEndAux r fuel k < n ∧ runEndAux r fuel k ∉ r := by
  induction fuel generalizing k with
  | zero =>
    simp only [runEndAux]
    refine ⟨hk, fun hmem ↦ ?_⟩
    have := hb k hmem; omega
  | succ fuel ih =>
    simp only [runEndAux]
    split_ifs with hk_mem
    · have hk1 : k + 1 < n := by have := hb k hk_mem; omega
      exact ih (by omega) hk1
    · exact ⟨hk, hk_mem⟩

private theorem runEnd_lt_and_notMem {r : List ℕ} (hb : ∀ z ∈ r, z < n - 1)
    {k : ℕ} (hk : k < n) : runEnd r n k < n ∧ runEnd r n k ∉ r :=
  runEndAux_lt_and_notMem hb (by omega) hk

private theorem mem_of_le_lt_runEndAux {r : List ℕ} {fuel k y : ℕ}
    (h1 : k ≤ y) (h2 : y < runEndAux r fuel k) : y ∈ r := by
  induction fuel generalizing k with
  | zero => simp [runEndAux] at h2; omega
  | succ fuel ih =>
    simp only [runEndAux] at h2
    split_ifs at h2 with hk
    · rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact hk
      · exact ih hlt h2
    · omega

private theorem mem_of_le_lt_runEnd {r : List ℕ} {k y : ℕ}
    (h1 : k ≤ y) (h2 : y < runEnd r n k) : y ∈ r :=
  mem_of_le_lt_runEndAux h1 h2

private theorem runEndAux_eq_of_mem_range {r : List ℕ} {fuel k b : ℕ}
    (hkb : k ≤ b) (hb_fuel : b ≤ k + fuel)
    (hmem : ∀ y, k ≤ y → y < b → y ∈ r) (hb : b ∉ r) :
    runEndAux r fuel k = b := by
  induction fuel generalizing k with
  | zero => simp [runEndAux]; omega
  | succ fuel ih =>
    simp only [runEndAux]
    rcases eq_or_lt_of_le hkb with rfl | hlt
    · simp [hb]
    · have hk : k ∈ r := hmem k le_rfl hlt
      simp only [hk, ↓reduceIte]
      exact ih hlt (by omega) (fun y hy1 hy2 ↦ hmem y (by omega) hy2)

private theorem runEnd_eq_of_mem_range {r : List ℕ} {k b : ℕ} (hkb : k ≤ b) (hbn : b < n)
    (hmem : ∀ y, k ≤ y → y < b → y ∈ r) (hb : b ∉ r) :
    runEnd r n k = b :=
  runEndAux_eq_of_mem_range hkb (by omega) hmem hb

private theorem wordProd_toFinWord_symm_apply {r : List ℕ} (hr : r.Pairwise (· < ·))
    (hb : ∀ z ∈ r, z < n - 1) (i : Fin n) :
    ((permCoxeterSystem n).wordProd (toFinWord n r))⁻¹ i =
      if h : 0 < i.val ∧ i.val - 1 ∈ r then ⟨i.val - 1, by omega⟩
      else ⟨runEnd r n i.val, (runEnd_lt_and_notMem hb i.isLt).1⟩ := by
  let w := (permCoxeterSystem n).wordProd (toFinWord n r)
  change w.symm i = _
  rw [Equiv.symm_apply_eq]
  split_ifs with hi
  · obtain ⟨hx_eq, _⟩ := wordProd_toFinWord_mem_and_runEnd hr hb hi.2
    apply Fin.ext
    simpa [w, show i.val - 1 + 1 = i.val by omega] using hx_eq.symm
  · have hb_spec := runEnd_lt_and_notMem hb i.isLt
    let b := runEnd r n i.val
    have hmem_range : ∀ y, i.val ≤ y → y < b → y ∈ r := fun y hy1 hy2 ↦ mem_of_le_lt_runEnd hy1 hy2
    have hnot_prev : i.val = 0 ∨ i.val - 1 ∉ r := by
      by_cases h0 : 0 < i.val
      · right; exact fun hm ↦ hi ⟨h0, hm⟩
      · left; omega
    have hpreserve : ∀ {u : List ℕ}, (∀ z ∈ u, z < n - 1) →
        (∀ z ∈ u, z + 1 < i.val ∨ (i.val ≤ z ∧ z + 1 ≤ b) ∨ b < z) →
        ∀ k : Fin n, i.val ≤ k.val → k.val ≤ b →
          i.val ≤ ((permCoxeterSystem n).wordProd (toFinWord n u) k).val ∧
            ((permCoxeterSystem n).wordProd (toFinWord n u) k).val ≤ b := by
      intro u hu_b hu_sep k hk1 hk2
      induction u with
      | nil => simp [hk1, hk2]
      | cons z u ih =>
        have hz_b : z < n - 1 := hu_b z mem_cons_self
        have hrec := ih (fun y hy ↦ hu_b y (mem_cons_of_mem _ hy))
          (fun y hy ↦ hu_sep y (mem_cons_of_mem _ hy))
        rw [toFinWord_cons_of_lt hz_b, ← singleton_append, (permCoxeterSystem n).wordProd_append,
          Equiv.Perm.mul_apply, permCoxeterSystem_wordProd, List.map_singleton, List.prod_singleton,
          TauCeti.BraidGroup.val_transposition_apply]
        have hsep := hu_sep z mem_cons_self
        dsimp only
        split_ifs <;> omega
    have hsep : ∀ z ∈ r, z + 1 < i.val ∨ (i.val ≤ z ∧ z + 1 ≤ b) ∨ b < z := by
      intro z hz
      rcases lt_trichotomy z b with hzb | rfl | hbz
      · rcases le_or_gt i.val z with hiz | hzi
        · exact Or.inr (Or.inl ⟨hiz, hzb⟩)
        · left
          rcases hnot_prev with h0 | hnot
          · omega
          · by_contra hge
            have hzeq : z = i.val - 1 := by omega
            exact hnot (hzeq ▸ hz)
      · exact absurd hz hb_spec.2
      · exact Or.inr (Or.inr hbz)
    have hwb_range := hpreserve hb hsep ⟨b, hb_spec.1⟩ (le_runEnd r n i.val) le_rfl
    have hnot_gt : ∀ k, i.val < k → k ≤ b →
        ((permCoxeterSystem n).wordProd (toFinWord n r) ⟨b, hb_spec.1⟩).val ≠ k := by
      intro k hk1 hk2 heq
      have hkm1_mem : k - 1 ∈ r := hmem_range (k - 1) (by omega) (by omega)
      obtain ⟨hw_k1, _⟩ := wordProd_toFinWord_mem_and_runEnd hr hb hkm1_mem
      have heq_fin : (permCoxeterSystem n).wordProd (toFinWord n r) ⟨b, hb_spec.1⟩ =
          (permCoxeterSystem n).wordProd (toFinWord n r) ⟨k - 1, by omega⟩ :=
        Fin.ext (by rw [hw_k1]; omega)
      have hinj := ((permCoxeterSystem n).wordProd (toFinWord n r)).injective heq_fin
      have hb_eq : b = k - 1 := congrArg Fin.val hinj
      omega
    apply Fin.ext
    have h1 := hwb_range.1
    have h2 := hwb_range.2
    by_contra hne
    exact hnot_gt _ (lt_of_le_of_ne h1 hne) h2 rfl

/-- Peeling the top row `rotheRightIndices σ` off a permutation `σ`. -/
private noncomputable def peelPerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  σ * ((permCoxeterSystem n).wordProd (toFinWord n (rotheRightIndices σ)))⁻¹

private theorem lt_of_avoids_perm2143_block {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) {b : Fin n}
    (hb : b.val ∉ rotheRightIndices σ) {i : Fin n} (hib : i < b)
    (hmem : ∀ y, i.val ≤ y → y < b.val → y ∈ rotheRightIndices σ) :
    σ b < σ i := by
  have hb_zero : Equiv.Perm.lehmerCode σ b = 0 := by
    by_contra hpos
    exact hb (mem_rotheRightIndices_iff.mpr ⟨b.isLt, Nat.pos_of_ne_zero hpos⟩)
  have hb_le : ∀ k : Fin n, b ≤ k → σ b ≤ σ k := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · by_contra hlt_v
      have hmem_k : k ∈ Finset.univ.filter fun j : Fin n ↦ b < j ∧ σ j < σ b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, not_le.mp hlt_v⟩
      have hpos : 0 < Equiv.Perm.lehmerCode σ b := by
        rw [Equiv.Perm.lehmerCode_def]; exact Finset.card_pos.mpr ⟨k, hmem_k⟩
      omega
  have hb_isLt := b.isLt
  have hi_isLt := i.isLt
  have hb1_lt_b : b.val - 1 < n := by omega
  have hb1_mem : b.val - 1 ∈ rotheRightIndices σ :=
    hmem (b.val - 1) (by rw [Fin.lt_def] at hib; omega) (by rw [Fin.lt_def] at hib; omega)
  obtain ⟨_, hpos_b1⟩ := mem_rotheRightIndices_iff.mp hb1_mem
  have hb1_inv : σ b < σ ⟨b.val - 1, hb1_lt_b⟩ := by
    rw [Equiv.Perm.lehmerCode_def] at hpos_b1
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos_b1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj_lt := j.isLt
    have hbj : b ≤ j := by
      rw [Fin.le_def]; rw [Fin.lt_def] at hj; dsimp only at hj; omega
    exact (hb_le j hbj).trans_lt hj.2
  rcases eq_or_lt_of_le (show i.val ≤ b.val - 1 by rw [Fin.lt_def] at hib; omega) with heq | hi_lt
  · have : i = ⟨b.val - 1, hb1_lt_b⟩ := Fin.ext heq
    rwa [this]
  · by_contra hle
    have hi_mem : i.val ∈ rotheRightIndices σ :=
        hmem i.val le_rfl (by rw [Fin.lt_def] at hib; omega)
    obtain ⟨_, hpos_i⟩ := mem_rotheRightIndices_iff.mp hi_mem
    rw [Equiv.Perm.lehmerCode_def] at hpos_i
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos_i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hi_lt_b : σ i < σ b := by
      have hne : σ i ≠ σ b := fun h ↦ (ne_of_lt hib) (σ.injective h)
      exact lt_of_le_of_ne (not_lt.mp hle) hne
    have hj_lt_b : j < b := by
      by_contra hge
      have hbj := hb_le j (not_lt.mp hge)
      exact lt_asymm (hi_lt_b.trans_le hbj) hj.2
    have hj_ne_b1 : j ≠ ⟨b.val - 1, hb1_lt_b⟩ := by
      intro hjeq; rw [hjeq] at hj; exact lt_asymm (hi_lt_b.trans hb1_inv) hj.2
    have hj_lt_b1 : j < ⟨b.val - 1, hb1_lt_b⟩ := by
      rw [Fin.lt_def] at hj_lt_b ⊢
      have hne : j.val ≠ b.val - 1 := fun h ↦ hj_ne_b1 (Fin.ext h)
      dsimp only; omega
    have hb1_lt_b' : (⟨b.val - 1, hb1_lt_b⟩ : Fin n) < b := by rw [Fin.lt_def]; dsimp only; omega
    exact (Equiv.Perm.avoidsPattern_perm2143_iff σ).mp hav i j ⟨b.val - 1, hb1_lt_b⟩ b
      hj.1 hj_lt_b1 hb1_lt_b' ⟨hj.2, hi_lt_b, hb1_inv⟩

private theorem peelPerm_lt_of_not_pos {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) {u v : Fin n}
    (hu : ¬ (0 < u.val ∧ u.val - 1 ∈ rotheRightIndices σ)) (huv : u < v) :
    peelPerm σ u < peelPerm σ v := by
  let r₀ := rotheRightIndices σ
  have hr₀ : r₀.Pairwise (· < ·) := pairwise_lt_rotheRightIndices σ
  have hb₀ : ∀ z ∈ r₀, z < n - 1 := fun z hz ↦ lt_sub_one_of_mem_rotheRightIndices hz
  let w := (permCoxeterSystem n).wordProd (toFinWord n r₀)
  have hπ : ∀ i : Fin n, w⁻¹ i =
      if h : 0 < i.val ∧ i.val - 1 ∈ r₀ then ⟨i.val - 1, by omega⟩
      else ⟨runEnd r₀ n i.val, (runEnd_lt_and_notMem hb₀ i.isLt).1⟩ :=
    wordProd_toFinWord_symm_apply hr₀ hb₀
  change σ (w⁻¹ u) < σ (w⁻¹ v)
  rw [hπ u, dite_eq_right_of_eq_false (eq_false hu)]
  let bu := runEnd r₀ n u.val
  have hbu := runEnd_lt_and_notMem hb₀ u.isLt
  have hv_lt := v.isLt
  have hu_lt := u.isLt
  by_cases hvb : v.val ≤ bu
  · have hvb_lt : u.val < v.val := huv
    have hbu_lt : bu < n := hbu.1
    have hv_mem : v.val - 1 ∈ r₀ := by
      dsimp only [bu] at hvb ⊢
      exact mem_of_le_lt_runEnd (n := n) (k := u.val) (y := v.val - 1) (by omega) (by omega)
    have hv_pos : 0 < v.val ∧ v.val - 1 ∈ r₀ := ⟨by omega, hv_mem⟩
    rw [hπ v, dite_eq_left_of_eq_true (eq_true hv_pos)]
    have hlt_b : (⟨v.val - 1, by omega⟩ : Fin n) < ⟨bu, hbu.1⟩ := by
      rw [Fin.lt_def]; dsimp only [bu]; omega
    exact lt_of_avoids_perm2143_block hav hbu.2 hlt_b fun y hy1 hy2 ↦
      mem_of_le_lt_runEnd (by dsimp only at hy1; omega) hy2
  · have hbu_le : ∀ k : Fin n, ⟨bu, hbu.1⟩ ≤ k → σ ⟨bu, hbu.1⟩ ≤ σ k := by
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact le_rfl
      · by_contra hlt_v
        have hpos : 0 < Equiv.Perm.lehmerCode σ ⟨bu, hbu.1⟩ := by
          rw [Equiv.Perm.lehmerCode_def]
          exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hlt, not_le.mp hlt_v⟩⟩
        exact hbu.2 (mem_rotheRightIndices_iff.mpr ⟨hbu.1, hpos⟩)
    have hbu_lt_v : bu < (w⁻¹ v).val := by
      rw [hπ v]
      split_ifs with hv
      · have hne_bu : v.val - 1 ≠ bu :=
          fun heq ↦ hbu.2 (by dsimp only [bu] at heq; exact heq ▸ hv.2)
        dsimp only [bu] at hvb hne_bu ⊢; omega
      · have := le_runEnd r₀ n v.val; dsimp only [bu] at hvb ⊢; omega
    have hne : σ ⟨bu, hbu.1⟩ ≠ σ (w⁻¹ v) := fun h ↦ by
      have := congrArg Fin.val (σ.injective h)
      dsimp only at this; omega
    exact lt_of_le_of_ne (hbu_le (w⁻¹ v) (Fin.le_def.mpr hbu_lt_v.le)) hne

private theorem avoidsPattern_perm2143_peelPerm {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) :
    (peelPerm σ).AvoidsPattern PatternPerm.perm2143 := by
  let r₀ := rotheRightIndices σ
  have hr₀ : r₀.Pairwise (· < ·) := pairwise_lt_rotheRightIndices σ
  have hb₀ : ∀ z ∈ r₀, z < n - 1 := fun z hz ↦ lt_sub_one_of_mem_rotheRightIndices hz
  let w := (permCoxeterSystem n).wordProd (toFinWord n r₀)
  have hπ : ∀ i : Fin n, w⁻¹ i =
      if h : 0 < i.val ∧ i.val - 1 ∈ r₀ then ⟨i.val - 1, by omega⟩
      else ⟨runEnd r₀ n i.val, (runEnd_lt_and_notMem hb₀ i.isLt).1⟩ :=
    wordProd_toFinWord_symm_apply hr₀ hb₀
  have hπ_lt_of_pos : ∀ {u v : Fin n}, (0 < u.val ∧ u.val - 1 ∈ r₀) → u < v → w⁻¹ u < w⁻¹ v := by
    intro u v hu huv
    rw [hπ u, dite_eq_left_of_eq_true (eq_true hu), hπ v]
    split_ifs with hv
    · rw [Fin.lt_def]; dsimp only; rw [Fin.lt_def] at huv; omega
    · have := le_runEnd r₀ n v.val
      rw [Fin.lt_def]; dsimp only; rw [Fin.lt_def] at huv; omega
  rw [Equiv.Perm.avoidsPattern_perm2143_iff]
  intro p₁ p₂ p₃ p₄ h12 h23 h34 ⟨h21, h14, h43⟩
  have hp1 : 0 < p₁.val ∧ p₁.val - 1 ∈ r₀ := by
    by_contra hnot
    exact lt_asymm (peelPerm_lt_of_not_pos hav hnot h12) h21
  have hp3 : 0 < p₃.val ∧ p₃.val - 1 ∈ r₀ := by
    by_contra hnot
    exact lt_asymm (peelPerm_lt_of_not_pos hav hnot h34) h43
  have hw12 : w⁻¹ p₁ < w⁻¹ p₂ := hπ_lt_of_pos hp1 h12
  have hw34 : w⁻¹ p₃ < w⁻¹ p₄ := hπ_lt_of_pos hp3 h34
  by_cases hp2 : 0 < p₂.val ∧ p₂.val - 1 ∈ r₀
  · have hw23 : w⁻¹ p₂ < w⁻¹ p₃ := hπ_lt_of_pos hp2 h23
    exact (Equiv.Perm.avoidsPattern_perm2143_iff σ).mp hav (w⁻¹ p₁) (w⁻¹ p₂) (w⁻¹ p₃) (w⁻¹ p₄)
      hw12 hw23 hw34 ⟨h21, h14, h43⟩
  · have hw2_eq : (w⁻¹ p₂).val = runEnd r₀ n p₂.val := by
      rw [hπ p₂, dite_eq_right_of_eq_false (eq_false hp2)]
    have hw3_eq : (w⁻¹ p₃).val = p₃.val - 1 := by
      rw [hπ p₃, dite_eq_left_of_eq_true (eq_true hp3)]
    by_cases hlt_b : (w⁻¹ p₂).val < (w⁻¹ p₃).val
    · exact (Equiv.Perm.avoidsPattern_perm2143_iff σ).mp hav (w⁻¹ p₁) (w⁻¹ p₂) (w⁻¹ p₃) (w⁻¹ p₄)
        hw12 (Fin.lt_def.mpr hlt_b) hw34 ⟨h21, h14, h43⟩
    · have hp2_pos : 0 < p₂.val := lt_of_le_of_lt (Nat.zero_le _) h12
      have ha1_not : p₂.val - 1 ∉ r₀ := fun hm ↦ hp2 ⟨hp2_pos, hm⟩
      let a1 : Fin n := ⟨p₂.val - 1, by have := p₂.isLt; omega⟩
      have ha1_zero : Equiv.Perm.lehmerCode σ a1 = 0 := by
        by_contra hpos
        exact ha1_not (mem_rotheRightIndices_iff.mpr ⟨a1.isLt, Nat.pos_of_ne_zero hpos⟩)
      have hw1_lt_a1 : w⁻¹ p₁ < a1 := by
        rw [hπ p₁, dite_eq_left_of_eq_true (eq_true hp1), Fin.lt_def]
        dsimp only [a1]
        rw [Fin.lt_def] at h12
        omega
      have ha1_lt_w2 : a1 < w⁻¹ p₂ := by
        rw [Fin.lt_def, hw2_eq]
        have := le_runEnd r₀ n p₂.val
        dsimp only [a1]; omega
      have ha1_lt_w3 : a1 < w⁻¹ p₃ := by
        rw [Fin.lt_def, hw3_eq]
        dsimp only [a1]; rw [Fin.lt_def] at h23; omega
      have hσ_a1_w2 : σ a1 < σ (w⁻¹ p₂) := by
        by_contra hle
        have hne : σ a1 ≠ σ (w⁻¹ p₂) := fun h ↦ (ne_of_lt ha1_lt_w2) (σ.injective h)
        have hlt_opp : σ (w⁻¹ p₂) < σ a1 := lt_of_le_of_ne (not_lt.mp hle) hne.symm
        have hpos : 0 < Equiv.Perm.lehmerCode σ a1 := by
          rw [Equiv.Perm.lehmerCode_def]
          exact Finset.card_pos.mpr ⟨w⁻¹ p₂, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ha1_lt_w2, hlt_opp⟩⟩
        omega
      exact (Equiv.Perm.avoidsPattern_perm2143_iff σ).mp hav (w⁻¹ p₁) a1 (w⁻¹ p₃) (w⁻¹ p₄)
        hw1_lt_a1 ha1_lt_w3 hw34 ⟨hσ_a1_w2.trans h21, h14, h43⟩

private theorem rightInvCode_peelPerm {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) (i : Fin n) :
    Equiv.Perm.lehmerCode (peelPerm σ) i =
      if h : 0 < i.val ∧ i.val - 1 ∈ rotheRightIndices σ then
        Equiv.Perm.lehmerCode σ ⟨i.val - 1, by omega⟩ - 1
      else 0 := by
  let r₀ := rotheRightIndices σ
  have hr₀ : r₀.Pairwise (· < ·) := pairwise_lt_rotheRightIndices σ
  have hb₀ : ∀ z ∈ r₀, z < n - 1 := fun z hz ↦ lt_sub_one_of_mem_rotheRightIndices hz
  let w := (permCoxeterSystem n).wordProd (toFinWord n r₀)
  have hπ : ∀ j : Fin n, w⁻¹ j =
      if h : 0 < j.val ∧ j.val - 1 ∈ r₀ then ⟨j.val - 1, by omega⟩
      else ⟨runEnd r₀ n j.val, (runEnd_lt_and_notMem hb₀ j.isLt).1⟩ :=
    wordProd_toFinWord_symm_apply hr₀ hb₀
  split_ifs with hi
  · let i1 : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    let b : Fin n := ⟨runEnd r₀ n i.val, (runEnd_lt_and_notMem hb₀ i.isLt).1⟩
    have hb_spec := runEnd_lt_and_notMem hb₀ i.isLt
    have hi_le_b : i1 < b := by
      rw [Fin.lt_def]; have := le_runEnd r₀ n i.val; dsimp only [i1, b]; omega
    have hmem_ib : ∀ y, i1.val ≤ y → y < b.val → y ∈ r₀ := fun y hy1 hy2 ↦ by
      rcases eq_or_lt_of_le hy1 with rfl | hlt
      · exact hi.2
      · exact mem_of_le_lt_runEnd (by dsimp only [i1] at hlt; omega) hy2
    have hσ_bi1 : σ b < σ i1 := lt_of_avoids_perm2143_block hav hb_spec.2 hi_le_b hmem_ib
    have hb_mem_filt : b ∈ Finset.univ.filter fun k : Fin n ↦ i1 < k ∧ σ k < σ i1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_le_b, hσ_bi1⟩
    have hcard_erase :
        ((Finset.univ.filter fun k : Fin n ↦ i1 < k ∧ σ k < σ i1).erase b).card =
          Equiv.Perm.lehmerCode σ i1 - 1 := by
      rw [Finset.card_erase_of_mem hb_mem_filt, Equiv.Perm.lehmerCode_def]
    rw [← hcard_erase, Equiv.Perm.lehmerCode_def]
    refine Finset.card_bij (fun j _ ↦ w⁻¹ j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_erase, Finset.mem_filter]
      have hj_lt : i1 < w⁻¹ j := by
        rw [hπ j]
        split_ifs with hj_pos
        · rw [Fin.lt_def]; dsimp only [i1]; rw [Fin.lt_def] at hj; omega
        · have := le_runEnd r₀ n j.val; rw [Fin.lt_def]; dsimp only [i1]; rw [Fin.lt_def] at hj;
            omega
      refine ⟨?_, Finset.mem_univ _, hj_lt, ?_⟩
      · intro heq
        let a : Fin n := ⟨runStart r₀ i.val, (runStart_le r₀ i.val).trans_lt i.isLt⟩
        have ha_not : ¬ (0 < a.val ∧ a.val - 1 ∈ r₀) := by
          intro ⟨h0, hm⟩
          rcases runStart_boundary r₀ i.val with hz | hnot
          · dsimp only [a] at h0; omega
          · exact hnot hm
        have ha_end : runEnd r₀ n a.val = b.val := by
          refine runEnd_eq_of_mem_range ((runStart_le r₀ i.val).trans
              (le_runEnd r₀ n i.val)) hb_spec.1
            (fun y hy1 hy2 ↦ ?_) hb_spec.2
          by_cases hyi : y < i.val
          · exact runStart_mem_of_le_lt hy1 hyi
          · exact mem_of_le_lt_runEnd (by omega) hy2
        have hwa : w⁻¹ a = b := by
          rw [hπ a, dite_eq_right_of_eq_false (eq_false ha_not)]
          exact Fin.ext ha_end
        have ha_lt_i : a < i := by
          rw [Fin.lt_def]
          have h1 := runStart_le r₀ i.val
          have hmem_rs : runStart r₀ i.val ≤ i.val - 1 := by
            have : runStart r₀ i.val ≠ i.val := by
              intro h_eq
              rcases runStart_boundary r₀ i.val with h0 | hnot
              · omega
              · exact hnot (by rw [h_eq]; exact hi.2)
            omega
          dsimp only [a]; omega
        have haj : a = j := w⁻¹.injective (hwa.trans heq.symm)
        exact absurd (haj ▸ ha_lt_i) (lt_asymm hj.1)
      · have hpi : peelPerm σ i = σ i1 := by
          change σ (w⁻¹ i) = σ i1
          rw [hπ i, dite_eq_left_of_eq_true (eq_true hi)]
        rw [← hpi]
        exact hj.2
    · intro x _ y _ hxy
      exact w⁻¹.injective hxy
    · intro k hk
      rw [Finset.mem_erase, Finset.mem_filter] at hk
      obtain ⟨hkb, _, hik, hσk⟩ := hk
      refine ⟨w k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · by_contra hle
        have hwk_le : (w k).val ≤ i.val := Fin.le_def.mp (not_lt.mp hle)
        have hk_inv : w⁻¹ (w k) = k := by simp
        rw [hπ (w k)] at hk_inv
        have hi_lt := i.isLt
        have hk_lt := k.isLt
        have hwk_lt := (w k).isLt
        split_ifs at hk_inv with hwk_pos
        · have hk_val : k.val = (w k).val - 1 := congrArg Fin.val hk_inv.symm
          rw [Fin.lt_def] at hik; dsimp only [i1] at hik; omega
        · have hk_val : k.val = runEnd r₀ n (w k).val := congrArg Fin.val hk_inv.symm
          have hkb_le : k.val ≤ b.val := by
            by_contra hlt_b
            have hb_in : b.val ∈ r₀ := by
              have hle_b : (w k).val ≤ b.val := hwk_le.trans (le_runEnd r₀ n i.val)
              have hlt_run : b.val < runEnd r₀ n (w k).val := by
                dsimp only [b] at hlt_b ⊢; rw [← hk_val]; omega
              exact mem_of_le_lt_runEnd (y := b.val) hle_b hlt_run
            exact hb_spec.2 hb_in
          have hkb_lt : k.val < b.val := lt_of_le_of_ne hkb_le (fun h ↦ hkb (Fin.ext h))
          have hkr0 : k.val ∈ r₀ := by
            rw [Fin.lt_def] at hik
            exact hmem_ib k.val hik.le hkb_lt
          have hknot : k.val ∉ r₀ := by
            rw [hk_val]; exact (runEnd_lt_and_notMem hb₀ (w k).isLt).2
          exact hknot hkr0
      · have hpi : peelPerm σ i = σ i1 := by
          change σ (w⁻¹ i) = σ i1
          rw [hπ i, dite_eq_left_of_eq_true (eq_true hi)]
        change σ (w⁻¹ (w k)) < peelPerm σ i
        simpa [hpi] using hσk
  · rw [Equiv.Perm.lehmerCode_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨hij, hlt⟩
    exact lt_asymm (peelPerm_lt_of_not_pos hav hi hij) hlt

private theorem colLen_rightInversionDiagram_peelPerm {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) (k : ℕ) :
    (rightInversionDiagram (peelPerm σ)).colLen k =
      (rightInversionDiagram σ).colLen (k + 1) := by
  rw [colLen_rightInversionDiagram, colLen_rightInversionDiagram]
  refine Finset.card_bij (fun i _ ↦ ⟨i.val - 1, by have := i.isLt; omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rightInvCode_peelPerm hav] at hi ⊢
    split_ifs at hi with hpos
    · omega
    · omega
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rightInvCode_peelPerm hav] at ha hb
    split_ifs at ha with ha_pos <;> split_ifs at hb with hb_pos
    · have := congrArg Fin.val hab; dsimp only at this; exact Fin.ext (by omega)
    · omega
    · omega
    · omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx_pos : 0 < Equiv.Perm.lehmerCode σ x := Nat.zero_lt_of_lt hx
    have hx_mem : x.val ∈ rotheRightIndices σ :=
      mem_rotheRightIndices_iff.mpr ⟨x.isLt, hx_pos⟩
    have hx_sub := lt_sub_one_of_mem_rotheRightIndices hx_mem
    have hx_isLt := x.isLt
    have hx1_lt : x.val + 1 < n := by omega
    refine ⟨⟨x.val + 1, hx1_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp)⟩
    rw [rightInvCode_peelPerm hav]
    have hpos : 0 < (⟨x.val + 1, hx1_lt⟩ : Fin n).val ∧
        (⟨x.val + 1, hx1_lt⟩ : Fin n).val - 1 ∈ rotheRightIndices σ :=
      ⟨Nat.succ_pos _, by simpa only [Fin.val_mk, Nat.add_sub_cancel] using hx_mem⟩
    rw [dite_eq_left_of_eq_true (eq_true hpos)]
    have hxeq : (⟨(⟨x.val +
        1, hx1_lt⟩ : Fin n).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx1_lt⟩ :
        Fin n) = x := Fin.ext (by simp)
    rw [hxeq]
    exact Nat.lt_sub_of_add_lt (by simpa [Nat.add_comm] using hx)

private theorem rowLen_leftInversionDiagram_peelPerm {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) :
    (leftInversionDiagram σ).rowLen 0 = (rotheRightIndices σ).length ∧
      ∀ k : ℕ, (leftInversionDiagram σ).rowLen (k + 1) =
        (leftInversionDiagram (peelPerm σ)).rowLen k := by
  have h1 := (leftInversionDiagram_eq_transpose_rightInversionDiagram_iff σ).mpr hav
  have h2 := (leftInversionDiagram_eq_transpose_rightInversionDiagram_iff (peelPerm σ)).mpr
    (avoidsPattern_perm2143_peelPerm hav)
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [h1, YoungDiagram.rowLen_transpose, length_rotheRightIndices]
  · rw [h1, h2, YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose,
      colLen_rightInversionDiagram_peelPerm hav]

private theorem egTableau_eq_nil_of_wordProd_eq_one {P : EGTableau n} (hP : P.wordProd = 1) :
    P.rows = [] := by
  have hlen : P.rows.flatten.length = 0 := by
    rw [← length_egFinRowWord P.lt_sub_one]
    have hred : (egFinRowWord n P.rows).length = 0 := by
      rw [← P.isReduced.eq, ← EGTableau.finRowWord_def, ← P.wordProd_def, hP,
        (permCoxeterSystem n).length_one]
    exact hred
  cases hr : P.rows with
  | nil => rfl
  | cons r rs =>
    have hne_r := (isEGTableauRows_cons.mp (hr ▸ P.isEGTableauRows)).1
    have hpos := List.length_pos_iff_ne_nil.mpr hne_r
    rw [hr] at hlen
    simp only [flatten_cons, length_append] at hlen
    omega

private theorem peel_tail_egTableau {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) (hne : σ ≠ 1)
    {P : EGTableau n} (hP : P.wordProd = σ) :
    ∃ (rs : List (List ℕ)) (Q : EGTableau n),
      P.rows = rotheRightIndices σ :: rs ∧ Q.rows = rs ∧
      Q.wordProd = peelPerm σ ∧
      (permCoxeterSystem n).length (peelPerm σ) < (permCoxeterSystem n).length σ := by
  have hhead := headD_egTableau_eq_rotheRightIndices_of_avoids_perm2143 hav hne hP
  have hr₀_ne := length_rotheRightIndices_pos_of_ne_one hne
  cases hrows : P.rows with
  | nil => simp [hrows, hr₀_ne] at hhead
  | cons r rs =>
    simp only [hrows, headD_cons] at hhead
    have hrs_tab : rs.IsEGTableauRows := by
      have := P.isEGTableauRows; rw [hrows] at this; exact this.tail
    have hrs_b : ∀ a ∈ rs.flatten, a < n - 1 := fun a ha ↦
      P.lt_sub_one a (by rw [hrows, flatten_cons]; exact mem_append_right _ ha)
    have hred_rs : (permCoxeterSystem n).IsReduced (egFinRowWord n rs) := by
      have hpr := P.isReduced
      rw [hrows, egFinRowWord_cons] at hpr
      simpa [take_left] using hpr.take (egFinRowWord n rs).length
    let Q : EGTableau n := ⟨rs, hrs_tab, hrs_b, hred_rs⟩
    have hQ_prod : Q.wordProd = peelPerm σ := by
      have hP_eq : P.wordProd =
          Q.wordProd * (permCoxeterSystem n).wordProd (toFinWord n (rotheRightIndices σ)) := by
        rw [EGTableau.wordProd_def, EGTableau.finRowWord_def, hrows, egFinRowWord_cons,
          (permCoxeterSystem n).wordProd_append, ← hhead, Q.wordProd_def,
          EGTableau.finRowWord_def]
      rw [peelPerm]
      nth_rw 1 [← hP]
      rw [hP_eq, mul_assoc, mul_inv_cancel, mul_one]
    have hlen_lt : (permCoxeterSystem n).length (peelPerm σ) < (permCoxeterSystem n).length σ := by
      have hr_b : ∀ i ∈ r, i < n - 1 := fun i hi ↦
        P.lt_sub_one i (by rw [hrows]; exact mem_flatten_of_mem mem_cons_self hi)
      have hP_len : (permCoxeterSystem n).length σ = (egFinRowWord n rs).length + r.length := by
        rw [← hP, P.wordProd_def, EGTableau.finRowWord_def, P.isReduced.eq, hrows,
          egFinRowWord_cons, length_append, length_toFinWord hr_b]
      have hQ_len : (permCoxeterSystem n).length (peelPerm σ) = (egFinRowWord n rs).length := by
        rw [← hQ_prod, Q.wordProd_def, EGTableau.finRowWord_def, Q.isReduced.eq]
      have hr_pos : 0 < r.length := List.length_pos_iff_ne_nil.mpr (hhead ▸ hr₀_ne)
      omega
    exact ⟨rs, Q, by rw [hhead], rfl, hQ_prod, hlen_lt⟩

/-- **Vexillary uniqueness**: for every `2143`-avoiding permutation `σ : Equiv.Perm (Fin n)`,
there exists a unique Edelman--Greene tableau `P : EGTableau n` with `P.wordProd = σ`. -/
theorem existsUnique_egTableau_wordProd_eq_of_avoids_perm2143 {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) :
    ∃! P : EGTableau n, P.wordProd = σ := by
  suffices H : ∀ L : ℕ, ∀ σ : Equiv.Perm (Fin n),
      (permCoxeterSystem n).length σ = L →
      σ.AvoidsPattern PatternPerm.perm2143 →
      ∃! P : EGTableau n, P.wordProd = σ from
    H ((permCoxeterSystem n).length σ) σ rfl hav
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro σ hL hav
    by_cases h1 : σ = 1
    · subst h1
      exact ⟨⟨[], isEGTableauRows_nil, by simp, by simp [CoxeterSystem.IsReduced]⟩,
        by simp [EGTableau.wordProd_def, EGTableau.finRowWord_def],
        fun P hP ↦ EGTableau.ext (egTableau_eq_nil_of_wordProd_eq_one hP)⟩
    · obtain ⟨ω, hω_red, hω_prod⟩ := (permCoxeterSystem n).exists_isReduced σ
      let P₀ : EGTableau n := egInsertTableau ω hω_red
      have hP₀ : P₀.wordProd = σ := by rw [wordProd_egInsertTableau, hω_prod]
      refine ⟨P₀, hP₀, fun P hP ↦ ?_⟩
      obtain ⟨rs, Q, hrows, hQ_rows, hQ_prod, hlen⟩ := peel_tail_egTableau hav h1 hP
      obtain ⟨rs₀, Q₀, hrows₀, hQ₀_rows, hQ₀_prod, _⟩ := peel_tail_egTableau hav h1 hP₀
      obtain ⟨U, _, hU_uniq⟩ := ih _ (hL ▸ hlen) (peelPerm σ) rfl
        (avoidsPattern_perm2143_peelPerm hav)
      have hQQ₀ : Q = Q₀ := (hU_uniq Q hQ_prod).trans (hU_uniq Q₀ hQ₀_prod).symm
      have hrs_eq : rs = rs₀ := by rw [← hQ_rows, ← hQ₀_rows, hQQ₀]
      exact EGTableau.ext (by rw [hrows, hrows₀, hrs_eq])

/-- For any `2143`-avoiding permutation `σ : Equiv.Perm (Fin n)` and any `P : EGTableau n` with
`P.wordProd = σ`, the shape of `P` equals `leftInversionDiagram σ`. -/
theorem shape_eq_leftInversionDiagram_of_avoids_perm2143 {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) {P : EGTableau n} (hP : P.wordProd = σ) :
    P.shape = leftInversionDiagram σ := by
  suffices H : ∀ L : ℕ, ∀ σ : Equiv.Perm (Fin n),
      (permCoxeterSystem n).length σ = L →
      σ.AvoidsPattern PatternPerm.perm2143 →
      ∀ P : EGTableau n, P.wordProd = σ → P.shape = leftInversionDiagram σ from
    H ((permCoxeterSystem n).length σ) σ rfl hav P hP
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro σ hL hav P hP
    by_cases h1 : σ = 1
    · subst h1
      have hrows_nil := egTableau_eq_nil_of_wordProd_eq_one hP
      refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_)
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_iff_lt_rowLen, P.rowLen_shape, hrows_nil]
      have hleft_zero : (leftInversionDiagram (1 : Equiv.Perm (Fin n))).rowLen i = 0 := by
        rw [leftInversionDiagram_def]
        by_cases hi : i < n
        · rw [rowLen_sortedDiagram (leftInvCode (1 : Equiv.Perm (Fin n))) ⟨i, hi⟩]
          have hall0 : (List.ofFn (leftInvCode (1 : Equiv.Perm (Fin n)))).mergeSort
              (fun a b ↦ decide (b ≤ a)) = List.replicate n 0 := by
            refine List.eq_replicate_iff.mpr ⟨(List.mergeSort_perm _ _).length_eq.trans
              List.length_ofFn, fun x hx ↦ ?_⟩
            have hx' := (List.mergeSort_perm _ _).mem_iff.mp hx
            rw [List.mem_ofFn] at hx'
            obtain ⟨k, rfl⟩ := hx'
            exact leftInvCode_one k
          simp [hall0]
        · exact rowLen_sortedDiagram_eq_zero_of_le _ (Nat.le_of_not_gt hi)
      simp [hleft_zero]
    · obtain ⟨rs, Q, hrows, hQ_rows, hQ_prod, hlen⟩ := peel_tail_egTableau hav h1 hP
      have hQ_shape := ih _ (hL ▸ hlen) (peelPerm σ) rfl
        (avoidsPattern_perm2143_peelPerm hav) Q hQ_prod
      have hrow := rowLen_leftInversionDiagram_peelPerm hav
      refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_)
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_iff_lt_rowLen, P.rowLen_shape]
      cases i with
      | zero => rw [hrows, getD_cons_zero, hrow.1]
      | succ k => rw [hrows, getD_cons_succ, hrow.2, ← hQ_shape, Q.rowLen_shape, hQ_rows]

private theorem sublist_of_pairwise_lt_subset :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x ∈ l₁, x ∈ l₂) → l₁.Sublist l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _ _; exact List.nil_sublist _
  | cons a as ih =>
    intro l₂ hpw₁ hpw₂ hsub
    induction l₂ with
    | nil => exact absurd (hsub a mem_cons_self) not_mem_nil
    | cons b bs ih₂ =>
      rcases mem_cons.mp (hsub a mem_cons_self) with ha_eq | hab
      · subst ha_eq
        refine List.Sublist.cons_cons a (ih hpw₁.tail hpw₂.tail fun x hx ↦ ?_)
        rcases mem_cons.mp (hsub x (mem_cons_of_mem _ hx)) with hxb | hxb
        · subst hxb; exact absurd ((pairwise_cons.mp hpw₁).1 x hx) (lt_irrefl x)
        · exact hxb
      · refine List.Sublist.cons b (ih₂ hpw₂.tail fun x hx ↦ ?_)
        rcases mem_cons.mp (hsub x hx) with hxb_eq | hxb
        · rcases mem_cons.mp hx with hxa | hx_tail
          · exact absurd ((pairwise_cons.mp hpw₂).1 a hab)
              (by rw [← hxb_eq, hxa]; exact lt_irrefl _)
          · have h1 := (pairwise_cons.mp hpw₂).1 a hab
            have h2 := (pairwise_cons.mp hpw₁).1 b (hxb_eq ▸ hx_tail)
            omega
        · exact hxb

private theorem getElem_egTableau_eq_add_of_peel_shift {σ : Equiv.Perm (Fin n)}
    (hdom : Antitone (Equiv.Perm.lehmerCode σ)) {P : EGTableau n} (hP : P.wordProd = σ) :
    ∀ {i j : ℕ} (hi : i < P.rows.length) (hj : j < P.rows[i].length),
      P.rows[i][j] = i + j := by
  suffices H : ∀ k : ℕ, ∀ σ : Equiv.Perm (Fin n),
      (∀ i : Fin n, i.val < k → Equiv.Perm.lehmerCode σ i = 0) →
      (∀ i j : Fin n, k ≤ i.val → i ≤ j → Equiv.Perm.lehmerCode σ j ≤ Equiv.Perm.lehmerCode σ i) →
      σ.AvoidsPattern PatternPerm.perm2143 →
      ∀ P : EGTableau n, P.wordProd = σ →
      ∀ {i j : ℕ} (hi : i < P.rows.length) (hj : j < P.rows[i].length),
        P.rows[i][j] = k + i + j by
    intro i j hi hj
    have hav := avoidsPattern_perm2143_of_avoidsPattern_perm132
      ((antitone_lehmerCode_iff_avoidsPattern_perm132 σ).mp hdom)
    simpa using H 0 σ (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      (fun i j _ hij ↦ hdom hij) hav P hP hi hj
  intro k σ hk_zero hk_anti hav P hP i
  induction i generalizing k σ P with
  | zero =>
    intro j hi hj
    by_cases h1 : σ = 1
    · subst h1
      have hrows_nil := egTableau_eq_nil_of_wordProd_eq_one hP
      simp [hrows_nil] at hi
    · obtain ⟨rs, Q, hrows, _, _, _⟩ := peel_tail_egTableau hav h1 hP
      have hrothe_range : rotheRightIndices σ = List.range' k (rotheRightIndices σ).length := by
        have hsub : ∀ x ∈ rotheRightIndices σ, k ≤ x := fun x hx ↦ by
          obtain ⟨hx_lt, hpos⟩ := mem_rotheRightIndices_iff.mp hx
          by_contra hlt
          have := hk_zero ⟨x, hx_lt⟩ (not_le.mp hlt)
          omega
        have hprefix : ∀ x y : ℕ, k ≤ x → x ≤ y → y ∈ rotheRightIndices σ →
            x ∈ rotheRightIndices σ := fun x y hkx hxy hy ↦ by
          obtain ⟨hy_lt, hy_pos⟩ := mem_rotheRightIndices_iff.mp hy
          have hx_lt : x < n := hxy.trans_lt hy_lt
          refine mem_rotheRightIndices_iff.mpr ⟨hx_lt, ?_⟩
          have := hk_anti ⟨x, hx_lt⟩ ⟨y, hy_lt⟩ hkx (Fin.le_def.mpr hxy)
          omega
        have hpw_range : ∀ m, (List.range' k m).Pairwise (· < ·) := fun m ↦ by
          rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simpa using hab
        have hmem_r : ∀ x : ℕ, x ∈ rotheRightIndices σ ↔
            k ≤ x ∧ x < k + (rotheRightIndices σ).length := fun x ↦ by
          constructor
          · intro hx
            have hkx := hsub x hx
            have hsub_seg := sublist_of_pairwise_lt_subset (hpw_range (x - k + 1))
              (pairwise_lt_rotheRightIndices σ) fun z hz ↦ by
                rw [List.mem_range'] at hz
                obtain ⟨t, ht, rfl⟩ := hz
                exact hprefix (k + 1 * t) x (by omega) (by omega) hx
            have hlen_seg := hsub_seg.length_le
            rw [List.length_range'] at hlen_seg
            omega
          · intro ⟨hkx, hxl⟩
            by_contra hx_not
            have hsub_seg := sublist_of_pairwise_lt_subset (pairwise_lt_rotheRightIndices σ)
              (hpw_range (x - k)) fun y hy ↦ by
                rw [List.mem_range']
                have hky := hsub y hy
                have hy_lt : y < x := by
                  by_contra hxy
                  exact hx_not (hprefix x y hkx (not_lt.mp hxy) hy)
                exact ⟨y - k, by omega, by omega⟩
            have hlen_seg := hsub_seg.length_le
            rw [List.length_range'] at hlen_seg
            omega
        exact eq_of_pairwise_lt_subset_le_length (pairwise_lt_rotheRightIndices σ)
          (hpw_range (rotheRightIndices σ).length)
          (fun x hx ↦ List.mem_range'.mpr (by
            obtain ⟨h1', h2'⟩ := (hmem_r x).mp hx; exact ⟨x - k, by omega, by omega⟩))
          (by rw [List.length_range'])
      have hrow0_eq : P.rows[0] = rotheRightIndices σ := by simp [hrows]
      have hj' : j < (rotheRightIndices σ).length := hrow0_eq ▸ hj
      have hget_eq : P.rows[0][j] = (rotheRightIndices σ)[j] := by
        simp only [hrows, List.getElem_cons_zero]
      rw [hget_eq, List.getElem_of_eq hrothe_range hj', List.getElem_range']
      omega
  | succ i ih =>
    intro j hi hj
    by_cases h1 : σ = 1
    · subst h1
      have hrows_nil := egTableau_eq_nil_of_wordProd_eq_one hP
      simp [hrows_nil] at hi
    · obtain ⟨rs, Q, hrows, hQ_rows, hQ_prod, _⟩ := peel_tail_egTableau hav h1 hP
      have hk1_zero : ∀ p : Fin n, p.val < k + 1 → Equiv.Perm.lehmerCode (peelPerm σ) p = 0 := by
        intro p hp
        have hp_lt := p.isLt
        rw [rightInvCode_peelPerm hav p]
        split_ifs with hpos
        · have hlt_k : (⟨p.val - 1, by omega⟩ : Fin n).val < k := by dsimp only; omega
          have := hk_zero ⟨p.val - 1, by omega⟩ hlt_k
          omega
        · rfl
      have hk1_anti : ∀ p q : Fin n, k + 1 ≤ p.val → p ≤ q →
          Equiv.Perm.lehmerCode (peelPerm σ) q ≤ Equiv.Perm.lehmerCode (peelPerm σ) p := by
        intro p q hp hpq
        have hp_isLt := p.isLt
        have hq_isLt := q.isLt
        have hpq' : p.val ≤ q.val := Fin.le_def.mp hpq
        rw [rightInvCode_peelPerm hav p, rightInvCode_peelPerm hav q]
        by_cases hp_pos : 0 < p.val ∧ p.val - 1 ∈ rotheRightIndices σ <;>
          by_cases hq_pos : 0 < q.val ∧ q.val - 1 ∈ rotheRightIndices σ
        · rw [dite_eq_left_of_eq_true (eq_true hp_pos), dite_eq_left_of_eq_true (eq_true hq_pos)]
          exact Nat.sub_le_sub_right (hk_anti ⟨p.val - 1, by omega⟩ ⟨q.val - 1, by omega⟩
            (by dsimp only; omega) (Fin.le_def.mpr (by dsimp only; omega))) 1
        · rw [dite_eq_left_of_eq_true (eq_true hp_pos), dite_eq_right_of_eq_false (eq_false hq_pos)]
          exact Nat.zero_le _
        · rw [dite_eq_right_of_eq_false (eq_false hp_pos), dite_eq_left_of_eq_true (eq_true hq_pos)]
          exfalso
          obtain ⟨hq_lt, hq_inv⟩ := mem_rotheRightIndices_iff.mp hq_pos.2
          have hge := hk_anti ⟨p.val - 1, by omega⟩ ⟨q.val - 1, hq_lt⟩ (by dsimp only; omega)
            (Fin.le_def.mpr (by dsimp only; omega))
          have hpos_p : 0 < Equiv.Perm.lehmerCode σ ⟨p.val - 1, by omega⟩ := hq_inv.trans_le hge
          exact hp_pos ⟨by omega, mem_rotheRightIndices_iff.mpr ⟨by omega, hpos_p⟩⟩
        · rw [dite_eq_right_of_eq_false (eq_false hp_pos),
            dite_eq_right_of_eq_false (eq_false hq_pos)]
      have hi' : i < Q.rows.length := by
        have h1' := hi
        rw [hrows, length_cons] at h1'
        rw [hQ_rows]
        omega
      have hj' : j < Q.rows[i].length := by
        have hrow_eq : P.rows[i + 1] = Q.rows[i] := by simp [hrows, hQ_rows]
        exact hrow_eq ▸ hj
      have hih := ih (k + 1) (peelPerm σ) hk1_zero hk1_anti (avoidsPattern_perm2143_peelPerm hav)
        Q hQ_prod hi' hj'
      have hget_eq : P.rows[i + 1][j] = Q.rows[i][j] := by
        congr 1
        simp [hrows, hQ_rows]
      rw [hget_eq, hih]
      omega

/-- **Canonical dominant tableau entry formula**: for any `132`-avoiding (dominant) permutation
`σ : Equiv.Perm (Fin n)` and the unique Edelman--Greene tableau `P : EGTableau n` with
`P.wordProd = σ`, the `(i, j)`-th entry of `P` is `i + j`. -/
theorem getElem_eq_add_of_avoids_perm132 {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm132) {P : EGTableau n} (hP : P.wordProd = σ)
    {i j : ℕ} (hi : i < P.rows.length) (hj : j < P.rows[i].length) :
    P.rows[i][j] = i + j :=
  getElem_egTableau_eq_add_of_peel_shift
    ((antitone_lehmerCode_iff_avoidsPattern_perm132 σ).mpr hav) hP hi hj

end PeelingAndUniqueness

/-! ### Stanley's Theorem and Dominant / Pattern-Avoiding Specializations -/

section StanleyTheorem

variable {n : ℕ}

/-- **Stanley's reduced-word enumeration theorem** (`[Stanley 1984, Cor. 4.2]`): for any
`2143`-avoiding (vexillary) permutation `σ : Equiv.Perm (Fin n)`, the number of reduced words of
`σ` equals `TauCeti.standardCount (leftInversionDiagram σ)`. -/
theorem card_reducedWords_eq_standardCount_of_avoids_perm2143 {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) :
    Fintype.card {ω : List (Fin (n - 1)) //
        (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ} =
      standardCount (leftInversionDiagram σ) := by
  classical
  obtain ⟨P₀, hP₀, huniq⟩ := existsUnique_egTableau_wordProd_eq_of_avoids_perm2143 hav
  have hshape : P₀.shape = leftInversionDiagram σ :=
    shape_eq_leftInversionDiagram_of_avoids_perm2143 hav hP₀
  rw [card_reducedWords_eq_sum_standardCount]
  let u : Unique {P : EGTableau n // P.wordProd = σ} :=
    ⟨⟨⟨P₀, hP₀⟩⟩, fun ⟨P, hP⟩ ↦ Subtype.ext (huniq P hP)⟩
  rw [@Fintype.sum_unique _ _ _ _ u]
  change standardCount P₀.shape = standardCount (leftInversionDiagram σ)
  rw [hshape]

/-- **Stanley's reduced-word theorem via inversion diagrams**: if
`leftInversionDiagram σ = (rightInversionDiagram σ).transpose`, then the number of reduced words
of `σ` equals `TauCeti.standardCount (leftInversionDiagram σ)`. -/
theorem card_reducedWords_eq_standardCount_of_leftInversionDiagram_eq_transpose
    {σ : Equiv.Perm (Fin n)}
    (heq : leftInversionDiagram σ = (rightInversionDiagram σ).transpose) :
    Fintype.card {ω : List (Fin (n - 1)) //
        (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ} =
      standardCount (leftInversionDiagram σ) :=
  card_reducedWords_eq_standardCount_of_avoids_perm2143
    ((leftInversionDiagram_eq_transpose_rightInversionDiagram_iff σ).mp heq)

/-- **Hook-length product formula for vexillary reduced words**: for any `2143`-avoiding
permutation `σ : Equiv.Perm (Fin n)`, the number of reduced words of `σ` times the hook-length
product of `leftInversionDiagram σ` equals `Nat.factorial ((permCoxeterSystem n).length σ)`. -/
theorem card_reducedWords_mul_prod_hookLength_of_avoids_perm2143 {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) :
    Fintype.card {ω : List (Fin (n - 1)) //
        (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ} *
        ∏ c ∈ (leftInversionDiagram σ).cells, (leftInversionDiagram σ).hookLength c =
      Nat.factorial ((permCoxeterSystem n).length σ) := by
  rw [card_reducedWords_eq_standardCount_of_avoids_perm2143 hav,
    standardCount_mul_prod_hookLength, card_leftInversionDiagram]

/-- Specialization of Stanley's theorem to `132`-avoiding (dominant) permutations. -/
theorem card_reducedWords_eq_standardCount_of_avoids_perm132 {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm132) :
    Fintype.card {ω : List (Fin (n - 1)) //
        (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ} =
      standardCount (leftInversionDiagram σ) :=
  card_reducedWords_eq_standardCount_of_avoids_perm2143
    (avoidsPattern_perm2143_of_avoidsPattern_perm132 hav)

/-- Specialization of Stanley's theorem to `213`-avoiding permutations. -/
theorem card_reducedWords_eq_standardCount_of_avoids_perm213 {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm213) :
    Fintype.card {ω : List (Fin (n - 1)) //
        (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ} =
      standardCount (leftInversionDiagram σ) :=
  card_reducedWords_eq_standardCount_of_avoids_perm2143
    (avoidsPattern_perm2143_of_avoidsPattern_perm213 hav)

end StanleyTheorem

/-! ### Concrete `[Nontrivial]` Witnesses on `S₄` (`Fin 4`) -/

section Witnesses

/-- The permutation `1342` (`[0, 2, 3, 1]`) on `Fin 4`. -/
def perm1342Fin4 : Equiv.Perm (Fin 4) :=
  Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3

/-- The permutation `2413` (`[1, 3, 0, 2]`) on `Fin 4`. -/
def perm2413Fin4 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 * Equiv.swap 1 2

/-- `1342` avoids `213` and `2143`, satisfies `λ = μᵗ`, and has `1` reduced word. -/
theorem perm1342_witness_four :
    perm1342Fin4.AvoidsPattern PatternPerm.perm213 ∧
      perm1342Fin4.AvoidsPattern PatternPerm.perm2143 ∧
      leftInversionDiagram perm1342Fin4 = (rightInversionDiagram perm1342Fin4).transpose ∧
      Fintype.card {ω : List (Fin 3) // (permCoxeterSystem 4).IsReduced ω ∧
        (permCoxeterSystem 4).wordProd ω = perm1342Fin4} = 1 := by
  have hav213 : perm1342Fin4.AvoidsPattern PatternPerm.perm213 := by decide
  have hav2143 := avoidsPattern_perm2143_of_avoidsPattern_perm213 hav213
  have htr := (leftInversionDiagram_eq_transpose_rightInversionDiagram_iff perm1342Fin4).mpr hav2143
  have hcard : Fintype.card {ω : List (Fin 3) //
      (permCoxeterSystem 4).IsReduced ω ∧ (permCoxeterSystem 4).wordProd ω = perm1342Fin4} = 1 := by
    rw [card_reducedWords_eq_standardCount_of_avoids_perm2143 hav2143]
    have hcells : (leftInversionDiagram perm1342Fin4).cells = {(0, 0), (0, 1)} := by
      have hcol : ∀ k : ℕ, (leftInversionDiagram perm1342Fin4).colLen k =
          if k < 2 then 1 else 0 := by
        intro k
        rw [colLen_leftInversionDiagram]
        have hcode : ∀ i : Fin 4,
            leftInvCode perm1342Fin4 i = ([0, 0, 0, 2] : List ℕ)[i.val] := by
          intro i; fin_cases i <;> rw [leftInvCode_def] <;> decide
        have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ k < leftInvCode perm1342Fin4 i) =
            if k < 2 then {3} else ∅ := by
          ext i
          fin_cases i <;> simp only [hcode, Finset.mem_filter, Finset.mem_univ, true_and,
            List.getElem_cons_zero, List.getElem_cons_succ]
          all_goals (split_ifs <;> simp <;> omega)
        rw [hfilt]; split_ifs <;> simp
      ext ⟨r, c⟩
      simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, hcol,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      split_ifs <;> omega
    have h00 : (0, 0) ∈ leftInversionDiagram perm1342Fin4 := by
      rw [← YoungDiagram.mem_cells, hcells]; simp
    have h01 : (0, 1) ∈ leftInversionDiagram perm1342Fin4 := by
      rw [← YoungDiagram.mem_cells, hcells]; simp
    have hcard_mu : (leftInversionDiagram perm1342Fin4).card = 2 := by
      change (leftInversionDiagram perm1342Fin4).cells.card = 2
      rw [hcells]; decide
    let e0 : ↥(leftInversionDiagram perm1342Fin4).cells →
        Fin (leftInversionDiagram perm1342Fin4).card :=
      fun c ↦ if c.val = (0, 0) then ⟨0, by rw [hcard_mu]; decide⟩
        else ⟨1, by rw [hcard_mu]; decide⟩
    have he0_inj : Function.Injective e0 := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
      rw [hcells] at ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · simp [e0] at heq
      · simp [e0] at heq
      · rfl
    have he0_bij : Function.Bijective e0 :=
      (Fintype.bijective_iff_injective_and_card e0).mpr ⟨he0_inj, by
        rw [Fintype.card_coe, hcells, hcard_mu]; decide⟩
    let T₀ : StandardYoungTableau (leftInversionDiagram perm1342Fin4) :=
      ⟨Equiv.ofBijective e0 he0_bij,
       fun {i j₁ j₂} hj hcell ↦ by
         have hmem : (i, j₂) ∈ (leftInversionDiagram perm1342Fin4).cells := hcell
         rw [hcells] at hmem
         simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
         rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
         · omega
         · have hj0 : j₁ = 0 := by omega
           subst hj0
           simp [Equiv.ofBijective_apply, e0],
       fun {i₁ i₂ j} hi hcell ↦ by
         have hmem : (i₂, j) ∈ (leftInversionDiagram perm1342Fin4).cells := hcell
         rw [hcells] at hmem
         simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
         rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega⟩
    have hT00 : (T₀ ⟨(0, 0), h00⟩ : ℕ) = 0 := by
      change (e0 ⟨(0, 0), h00⟩ : ℕ) = 0; simp [e0]
    have hT01 : (T₀ ⟨(0, 1), h01⟩ : ℕ) = 1 := by
      change (e0 ⟨(0, 1), h01⟩ : ℕ) = 1; simp [e0]
    let u : Unique (StandardYoungTableau (leftInversionDiagram perm1342Fin4)) :=
      ⟨⟨T₀⟩, fun T ↦ by
        apply DFunLike.coe_injective
        funext ⟨c, hc⟩
        have hc' := hc
        rw [hcells] at hc'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
        have hlt : T ⟨(0, 0), h00⟩ < T ⟨(0, 1), h01⟩ := T.row_strict' (by decide) h01
        have hb0 : (T ⟨(0, 0), h00⟩ : ℕ) < 2 := hcard_mu ▸ (T ⟨(0, 0), h00⟩).isLt
        have hb1 : (T ⟨(0, 1), h01⟩ : ℕ) < 2 := hcard_mu ▸ (T ⟨(0, 1), h01⟩).isLt
        rcases hc' with rfl | rfl
        · refine Fin.ext ?_
          change (T ⟨(0, 0), h00⟩ : ℕ) = (T₀ ⟨(0, 0), h00⟩ : ℕ)
          rw [hT00]; rw [Fin.lt_def] at hlt; omega
        · refine Fin.ext ?_
          change (T ⟨(0, 1), h01⟩ : ℕ) = (T₀ ⟨(0, 1), h01⟩ : ℕ)
          rw [hT01]; rw [Fin.lt_def] at hlt; omega⟩
    rw [standardCount_def, @Fintype.card_unique _ u]
  exact ⟨hav213, hav2143, htr, hcard⟩

/-- `2413` avoids `2143` (while containing both `132` and `213`) and satisfies `λ = μᵗ`. -/
theorem perm2413_witness_four :
    perm2413Fin4.ContainsPattern PatternPerm.perm132 ∧
      perm2413Fin4.ContainsPattern PatternPerm.perm213 ∧
      perm2413Fin4.AvoidsPattern PatternPerm.perm2143 ∧
      leftInversionDiagram perm2413Fin4 = (rightInversionDiagram perm2413Fin4).transpose := by
  have hc132 : perm2413Fin4.ContainsPattern PatternPerm.perm132 := by decide
  have hc213 : perm2413Fin4.ContainsPattern PatternPerm.perm213 := by decide
  have hav2143 : perm2413Fin4.AvoidsPattern PatternPerm.perm2143 := by decide
  exact ⟨hc132, hc213, hav2143,
    (leftInversionDiagram_eq_transpose_rightInversionDiagram_iff perm2413Fin4).mpr hav2143⟩

/-- `2143` fails `λ = μᵗ` and admits two distinct Edelman--Greene tableaux (`[[0, 2]]` and
`[[0], [2]]`). -/
theorem perm2143_fails_transpose_and_has_two_tableaux :
    (PatternPerm.perm2143.perm : Equiv.Perm (Fin 4)).ContainsPattern PatternPerm.perm2143 ∧
      leftInversionDiagram (PatternPerm.perm2143.perm : Equiv.Perm (Fin 4)) ≠
        (rightInversionDiagram (PatternPerm.perm2143.perm : Equiv.Perm (Fin 4))).transpose ∧
      ∃ P₁ P₂ : EGTableau 4, P₁ ≠ P₂ ∧
        P₁.wordProd = PatternPerm.perm2143.perm ∧
        P₂.wordProd = PatternPerm.perm2143.perm := by
  have hc : (PatternPerm.perm2143.perm : Equiv.Perm (Fin 4)).ContainsPattern
      PatternPerm.perm2143 := by
    decide
  have hne : leftInversionDiagram (PatternPerm.perm2143.perm : Equiv.Perm (Fin 4)) ≠
      (rightInversionDiagram (PatternPerm.perm2143.perm : Equiv.Perm (Fin 4))).transpose := by
    intro heq
    exact (Equiv.Perm.avoidsPattern_iff _ _).mp
      ((leftInversionDiagram_eq_transpose_rightInversionDiagram_iff _).mp heq) hc
  have hmap : ∀ ω : List (Fin 3), (ω.map TauCeti.BraidGroup.transposition).prod =
      (ω.map fun i : Fin 3 ↦ Equiv.swap i.castSucc i.succ).prod := fun ω ↦ by
    congr 1
    exact List.map_congr_left fun i _ ↦
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ i
  have hred1 : (permCoxeterSystem 4).IsReduced ([0, 2] : List (Fin 3)) := by
    change (permCoxeterSystem 4).length ((permCoxeterSystem 4).wordProd ([0, 2] : List (Fin 3))) = 2
    rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_wordProd, hmap]
    decide
  have hred2 : (permCoxeterSystem 4).IsReduced ([2, 0] : List (Fin 3)) := by
    change (permCoxeterSystem 4).length ((permCoxeterSystem 4).wordProd ([2, 0] : List (Fin 3))) = 2
    rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_wordProd, hmap]
    decide
  have hw1 : (permCoxeterSystem 4).wordProd ([0, 2] : List (Fin 3)) =
      PatternPerm.perm2143.perm := by
    rw [permCoxeterSystem_wordProd, hmap]; ext x; fin_cases x <;> decide
  have hw2 : (permCoxeterSystem 4).wordProd ([2, 0] : List (Fin 3)) =
      PatternPerm.perm2143.perm := by
    rw [permCoxeterSystem_wordProd, hmap]; ext x; fin_cases x <;> decide
  refine ⟨hc, hne, egInsertTableau [0, 2] hred1, egInsertTableau [2, 0] hred2, ?_,
    by rw [wordProd_egInsertTableau, hw1], by rw [wordProd_egInsertTableau, hw2]⟩
  intro hpeq
  have hr := congrArg EGTableau.rows hpeq
  rw [rows_egInsertTableau, rows_egInsertTableau] at hr
  have hb02 : egRowBump 2 [0] = ([0, 2], none) := egRowBump_of_forall_le 2 [0] (by decide)
  have hb20 : egRowBump 0 [2] = ([0], some 2) :=
    (egRowBump_eq_some_iff 0 2 [2] [0]).mpr ⟨[], [], rfl, by simp, by decide, by simp⟩
  have hins1 : (egInsert (n := 4) [0, 2]).1 = [[0, 2]] := by
    change (egInsertList ([0, 2] : List ℕ)).1 = _
    rw [show ([0, 2] : List ℕ) = ([] ++ [0]) ++ [2] by rfl]
    simp only [egInsertList_append_singleton, egInsertList_nil, egRowInsert_nil,
      egRowInsert_cons_of_eq_none _ (congrArg Prod.snd hb02), congrArg Prod.fst hb02]
    rfl
  have hins2 : (egInsert (n := 4) [2, 0]).1 = [[0], [2]] := by
    change (egInsertList ([2, 0] : List ℕ)).1 = _
    rw [show ([2, 0] : List ℕ) = ([] ++ [2]) ++ [0] by rfl]
    simp only [egInsertList_append_singleton, egInsertList_nil, egRowInsert_nil,
      egRowInsert_cons_of_eq_some _ (congrArg Prod.snd hb20), congrArg Prod.fst hb20]
  rw [hins1, hins2] at hr
  simp at hr

end Witnesses

end EdelmanGreene
