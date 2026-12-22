/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Incidence.PointLine.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.Combinatorics.FiniteFieldIncidence.StevensDeZeeuw
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-Field Stevens–de Zeeuw Incidence Bound, Corollaries, and Sharpness

Proves the Stevens–de Zeeuw / Lund–Petridis prime-field planar point–line incidence bound under
standard Lean axioms, together with arbitrary-scale and arbitrary $2$-dimensional vector-space
extensions, $k$-rich line bounds, summation-by-parts $L^2$ moment truncation, the intermediate-dense
regime over finite division rings, and arithmetic sharpness counterexamples:

- **Uniform prime-field planar incidence theorem**:
  `AffineSubspace.stevens_de_zeeuw_lund_petridis`.
- **Arbitrary-scale, rich-line, and $L^2$ moment consequences**:
  `AffineSubspace.incidences_le_stevens_de_zeeuw_of_finrank_two`,
  `AffineSubspace.card_richLinesFinset_le_stevens_de_zeeuw`,
  `AffineSubspace.ncard_richLines_le_stevens_de_zeeuw`, and
  `AffineSubspace.sum_sq_card_exactRichLinesFinset_lt_stevens_de_zeeuw`.
- **Intermediate-dense regime and hypothesis-sharpness counterexamples**:
  `AffineSubspace.incidences_le_two_mul_stevens_de_zeeuw_of_dense`,
  `AffineSubspace.exists_prime_incidences_gt_stevens_de_zeeuw`,
  `AffineSubspace.exists_prime_galoisField_incidences_gt_stevens_de_zeeuw`, and
  `AffineSubspace.exists_prime_ncard_richLines_singleton_zero_one_gt`.

## Main declarations

- `AffineSubspace.stevens_de_zeeuw_lund_petridis`.
- `AffineSubspace.incidences_le_stevens_de_zeeuw_of_finrank_two`,
  `AffineSubspace.card_richLinesFinset_le_stevens_de_zeeuw`,
  `AffineSubspace.ncard_richLines_le_stevens_de_zeeuw`,
  `AffineSubspace.sum_sq_card_exactRichLinesFinset_lt_stevens_de_zeeuw`.
- `AffineSubspace.incidences_le_two_mul_stevens_de_zeeuw_of_dense`,
  `AffineSubspace.exists_prime_incidences_gt_stevens_de_zeeuw`,
  `AffineSubspace.exists_prime_galoisField_incidences_gt_stevens_de_zeeuw`,
  `AffineSubspace.exists_prime_ncard_richLines_singleton_zero_one_gt`.

## References

* Ben Lund, Thang Pham, Vu Thi Huong Thu, *Radial projection theorems in finite spaces*,
  arXiv:2205.07431 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Affine

namespace AffineSubspace

/-! ### 1. Uniform Stevens–de Zeeuw / Lund–Petridis Incidence Bound -/

section MainTheorem

private def pair2 {α : Type*} (a b : α) : Fin 2 → α := fun i ↦ if i = 0 then a else b

@[simp] private theorem pair2_zero {α : Type*} (a b : α) : pair2 a b 0 = a := rfl

@[simp] private theorem pair2_one {α : Type*} (a b : α) : pair2 a b 1 = b := rfl

private theorem fin2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

private def fin2EquivProd (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun v := (v 0, v 1)
  invFun xy := pair2 xy.1 xy.2
  left_inv _ := fin2_ext rfl rfl
  right_inv _ := rfl

private def affineSubspaceOfAffineLine {F : Type*} [Field F] :
    FiniteFieldIncidence.AffineLine F → AffineSubspace F (Fin 2 → F)
  | .vertical c => line[F, pair2 c 0, pair2 c 1]
  | .nonVertical a b => line[F, pair2 0 b, pair2 1 (a + b)]

private theorem isLine_affineSubspaceOfAffineLine {F : Type*} [Field F]
    (ℓ : FiniteFieldIncidence.AffineLine F) : (affineSubspaceOfAffineLine ℓ).IsLine := by
  cases ℓ <;>
    exact isLine_affineSpan_pair fun h ↦ zero_ne_one (α := F) (by
      first | simpa using congrFun h 1 | simpa using congrFun h 0)

private theorem mem_affineSubspaceOfAffineLine_iff {F : Type*} [Field F]
    {z : Fin 2 → F} {ℓ : FiniteFieldIncidence.AffineLine F} :
    z ∈ affineSubspaceOfAffineLine ℓ ↔ FiniteFieldIncidence.AffineLine.mem (z 0, z 1) ℓ := by
  cases ℓ with
  | vertical c =>
    dsimp only [affineSubspaceOfAffineLine]
    rw [FiniteFieldIncidence.AffineLine.mem_vertical,
      ← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair F _ _) z,
      direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hz0 ↦ ?_⟩
    · have h0 := congrFun ht 0
      simp only [vsub_eq_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, pair2_zero, sub_self,
        mul_zero] at h0
      exact sub_eq_zero.mp h0.symm
    · dsimp only at hz0
      exact ⟨-z 1, fin2_ext (by simp [vsub_eq_sub, hz0]) (by simp [vsub_eq_sub])⟩
  | nonVertical a b =>
    dsimp only [affineSubspaceOfAffineLine]
    rw [FiniteFieldIncidence.AffineLine.mem_nonVertical,
      ← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair F _ _) z,
      direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hz1 ↦ ?_⟩
    · have h0 := congrFun ht 0; have h1 := congrFun ht 1
      simp only [vsub_eq_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, pair2_zero,
        pair2_one] at h0 h1
      have ht_eq : t = -z 0 := by simpa using congrArg Neg.neg h0
      calc z 1 = t * (b - (a + b)) + b := by simpa [sub_add_cancel] using congrArg (· + b) h1.symm
        _ = a * z 0 + b := by rw [ht_eq]; ring
    · dsimp only at hz1
      refine ⟨-z 0, fin2_ext (by simp [vsub_eq_sub]) ?_⟩
      simp only [vsub_eq_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, pair2_one]
      rw [hz1]; ring

private theorem affineSubspaceOfAffineLine_injective {F : Type*} [Field F] :
    Function.Injective (affineSubspaceOfAffineLine (F := F)) := by
  intro ℓ₁ ℓ₂ h
  have hmem (x y : F) : FiniteFieldIncidence.AffineLine.mem (x, y) ℓ₁ ↔
      FiniteFieldIncidence.AffineLine.mem (x, y) ℓ₂ := by
    simpa [mem_affineSubspaceOfAffineLine_iff] using
      show pair2 x y ∈ affineSubspaceOfAffineLine ℓ₁ ↔ pair2 x y ∈ affineSubspaceOfAffineLine ℓ₂
        by rw [h]
  cases ℓ₁ with
  | vertical c =>
    have h0 : FiniteFieldIncidence.AffineLine.mem (c, 0) (.vertical c) := by
      simp [FiniteFieldIncidence.AffineLine.mem_vertical]
    have h1 : FiniteFieldIncidence.AffineLine.mem (c, 1) (.vertical c) := by
      simp [FiniteFieldIncidence.AffineLine.mem_vertical]
    exact FiniteFieldIncidence.eq_of_mem_of_mem_of_ne
      (fun heq ↦ zero_ne_one (congrArg Prod.snd heq)) h0 h1 ((hmem c 0).mp h0) ((hmem c 1).mp h1)
  | nonVertical a b =>
    have h0 : FiniteFieldIncidence.AffineLine.mem (0, b) (.nonVertical a b) := by
      simp [FiniteFieldIncidence.AffineLine.mem_nonVertical]
    have h1 : FiniteFieldIncidence.AffineLine.mem (1, a + b) (.nonVertical a b) := by
      simp [FiniteFieldIncidence.AffineLine.mem_nonVertical]
    exact FiniteFieldIncidence.eq_of_mem_of_mem_of_ne
      (fun heq ↦ zero_ne_one (congrArg Prod.fst heq)) h0 h1
      ((hmem 0 b).mp h0) ((hmem 1 (a + b)).mp h1)

private theorem exists_affineSubspaceOfAffineLine_eq {F : Type*} [Field F]
    {ℓ : AffineSubspace F (Fin 2 → F)} (hℓ : ℓ.IsLine) :
    ∃ ℓ' : FiniteFieldIncidence.AffineLine F, affineSubspaceOfAffineLine ℓ' = ℓ := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := isLine_iff_exists_ne_eq_affineSpan.mp hℓ
  let ℓ' := FiniteFieldIncidence.lineThrough (x 0, x 1) (y 0, y 1)
  exact ⟨ℓ', ((isLine_affineSubspaceOfAffineLine ℓ').eq_affineSpan_pair
    (mem_affineSubspaceOfAffineLine_iff.mpr (FiniteFieldIncidence.left_mem_lineThrough _ _))
    (mem_affineSubspaceOfAffineLine_iff.mpr (FiniteFieldIncidence.right_mem_lineThrough _ _))
    hxy).symm⟩

private theorem pointCount_affineSubspaceOfAffineLine {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (P : Finset (Fin 2 → F)) (ℓ' : FiniteFieldIncidence.AffineLine F) :
    (affineSubspaceOfAffineLine ℓ').pointCount P =
      (P.map (fin2EquivProd F).toEmbedding ∩ FiniteFieldIncidence.lineFinset ℓ').card := by
  classical
  rw [pointCount_def]
  refine Finset.card_bij (fun z _ ↦ fin2EquivProd F z) ?_
    (fun _ _ _ _ h ↦ (fin2EquivProd F).injective h) ?_
  · intro z hz; rcases Finset.mem_filter.mp hz with ⟨hzP, hzℓ⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨z, hzP, rfl⟩,
      FiniteFieldIncidence.mem_lineFinset_iff.mpr (mem_affineSubspaceOfAffineLine_iff.mp hzℓ)⟩
  · intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwP, hwℓ⟩
    rcases Finset.mem_map.mp hwP with ⟨z, hzP, rfl⟩
    exact ⟨z, Finset.mem_filter.mpr ⟨hzP, mem_affineSubspaceOfAffineLine_iff.mpr
      (FiniteFieldIncidence.mem_lineFinset_iff.mp hwℓ)⟩, rfl⟩

private theorem card_richLinesFinset_le_raw {C₀ : ℝ}
    (hsdz_rich : ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (L : Finset (FiniteFieldIncidence.AffineLine (ZMod p))) (k : ℕ),
      2 ≤ k → (∀ ℓ ∈ L, k ≤ (P ∩ FiniteFieldIncidence.lineFinset ℓ).card) →
        (L.card : ℝ) ≤
          C₀ * ((P.card : ℝ) ^ (11 / 4 : ℝ) * (k : ℝ) ^ (-15 / 4 : ℝ) +
            (P.card : ℝ) * (k : ℝ) ^ (-1 : ℝ) +
            (P.card : ℝ) ^ (13 / 2 : ℝ) * (p : ℝ) ^ (-15 / 2 : ℝ)))
    (p : ℕ) [Fact p.Prime] (P : Finset (Fin 2 → ZMod p)) {k : ℕ} (hk : 2 ≤ k) :
    ((richLinesFinset (ZMod p) P k).card : ℝ) ≤
      C₀ * ((P.card : ℝ) ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((15 : ℝ) / 4)) +
        (P.card : ℝ) * (k : ℝ) ^ (-1 : ℝ) +
        (P.card : ℝ) ^ ((13 : ℝ) / 2) * (p : ℝ) ^ (-((15 : ℝ) / 2))) := by
  classical
  let emb : FiniteFieldIncidence.AffineLine (ZMod p) ↪
      AffineSubspace (ZMod p) (Fin 2 → ZMod p) :=
    ⟨affineSubspaceOfAffineLine, affineSubspaceOfAffineLine_injective⟩
  let L_ff := Finset.univ.filter fun ℓ' ↦ emb ℓ' ∈ richLinesFinset (ZMod p) P k
  have hmap : L_ff.map emb = richLinesFinset (ZMod p) P k := by
    ext ℓ; simp only [L_ff, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hmem, h⟩ ↦ h ▸ hmem, fun hmem ↦ ?_⟩
    obtain ⟨ℓ', rfl⟩ := exists_affineSubspaceOfAffineLine_eq
      ((mem_richLinesFinset_iff (ZMod p) P k ℓ).mp hmem).1
    exact ⟨ℓ', hmem, rfl⟩
  let P_prod := P.map (fin2EquivProd (ZMod p)).toEmbedding
  have hrich : ∀ ℓ' ∈ L_ff, k ≤ (P_prod ∩ FiniteFieldIncidence.lineFinset ℓ').card := fun ℓ' hℓ' ↦
    (pointCount_affineSubspaceOfAffineLine P ℓ').symm ▸
      ((mem_richLinesFinset_iff (ZMod p) P k (emb ℓ')).mp (Finset.mem_filter.mp hℓ').2).2.2
  have h := hsdz_rich p P_prod L_ff k hk hrich
  rw [show L_ff.card = (richLinesFinset (ZMod p) P k).card by rw [← hmap, Finset.card_map],
    Finset.card_map] at h
  simpa [neg_div] using h

private theorem rpow_neg_fifteen_fourths_le_telescope {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ (-((15 : ℝ) / 4)) ≤
      (4 : ℝ) / 11 * (((k : ℝ) - 1) ^ (-((11 : ℝ) / 4)) - (k : ℝ) ^ (-((11 : ℝ) / 4))) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let s : ℝ := ((k : ℝ) - 1)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hk1pos
  have hk_inv_le_s : (k : ℝ)⁻¹ ≤ s := inv_anti₀ hk1pos (by linarith)
  have hpoly : (1 + (11 : ℝ) / 4 * s) ^ 4 ≤ (1 + s) ^ 11 := by
    have hdiff : (1 + s) ^ 11 - (1 + (11 : ℝ) / 4 * s) ^ 4 =
        (77 : ℝ) / 8 * s ^ 2 + 1309 / 16 * s ^ 3 + 69839 / 256 * s ^ 4 + 462 * s ^ 5 +
          462 * s ^ 6 + 330 * s ^ 7 + 165 * s ^ 8 + 55 * s ^ 9 + 11 * s ^ 10 + s ^ 11 := by ring
    linarith [show 0 ≤ (1 + s) ^ 11 - (1 + (11 : ℝ) / 4 * s) ^ 4 by rw [hdiff]; positivity]
  have hpow4 := Real.rpow_le_rpow (by positivity) hpoly (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hlhs : ((1 + (11 : ℝ) / 4 * s) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 1 + (11 : ℝ) / 4 * s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hrhs : ((1 + s) ^ (11 : ℕ)) ^ ((1 : ℝ) / 4) = (1 + s) ^ ((11 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h1s : 1 + s = (k : ℝ) / ((k : ℝ) - 1) := by dsimp [s]; field_simp [hk1pos.ne']; ring
  rw [hlhs, hrhs, h1s, Real.div_rpow hkpos.le hk1pos.le] at hpow4
  have hstep : (11 : ℝ) / 4 * (k : ℝ)⁻¹ ≤
      (k : ℝ) ^ ((11 : ℝ) / 4) / ((k : ℝ) - 1) ^ ((11 : ℝ) / 4) - 1 := by linarith [hk_inv_le_s]
  have hmul := mul_le_mul_of_nonneg_right hstep (Real.rpow_pos_of_pos hkpos (-((11 : ℝ) / 4))).le
  have hleft : ((11 : ℝ) / 4 * (k : ℝ)⁻¹) * (k : ℝ) ^ (-((11 : ℝ) / 4)) =
      (11 : ℝ) / 4 * (k : ℝ) ^ (-((15 : ℝ) / 4)) := by
    rw [mul_assoc, ← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hkpos]; norm_num
  have hright : ((k : ℝ) ^ ((11 : ℝ) / 4) / ((k : ℝ) - 1) ^ ((11 : ℝ) / 4) - 1) *
      (k : ℝ) ^ (-((11 : ℝ) / 4)) =
      ((k : ℝ) - 1) ^ (-((11 : ℝ) / 4)) - (k : ℝ) ^ (-((11 : ℝ) / 4)) := by
    have hcanc : (k : ℝ) ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((11 : ℝ) / 4)) = 1 := by
      rw [← Real.rpow_add hkpos]; simp
    rw [sub_mul, one_mul, div_mul_eq_mul_div, hcanc, one_div, Real.rpow_neg hk1pos.le]
  rw [hleft, hright] at hmul; linarith

private theorem sum_rpow_neg_fifteen_fourths_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Icc (A + 1) B, (k : ℝ) ^ (-((15 : ℝ) / 4)) ≤
      (4 : ℝ) / 11 * (A : ℝ) ^ (-((11 : ℝ) / 4)) := by
  have hpt : ∑ k ∈ Finset.Icc (A + 1) B, (k : ℝ) ^ (-((15 : ℝ) / 4)) ≤
      (4 : ℝ) / 11 * ∑ k ∈ Finset.Icc (A + 1) B,
        (((k : ℝ) - 1) ^ (-((11 : ℝ) / 4)) - (k : ℝ) ^ (-((11 : ℝ) / 4))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦
      rpow_neg_fifteen_fourths_le_telescope (by have := (Finset.mem_Icc.mp hk).1; omega)
  have htel : ∀ m : ℕ, A ≤ m → ∑ k ∈ Finset.Icc (A + 1) m,
      (((k : ℝ) - 1) ^ (-((11 : ℝ) / 4)) - (k : ℝ) ^ (-((11 : ℝ) / 4))) =
        (A : ℝ) ^ (-((11 : ℝ) / 4)) - (m : ℝ) ^ (-((11 : ℝ) / 4)) :=
    Nat.le_induction (by rw [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self A), Finset.sum_empty,
      sub_self]) fun m ham ih ↦ by
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ ham), ih, Nat.cast_succ,
        show (m : ℝ) + 1 - 1 = (m : ℝ) by ring]; ring
  rw [htel B hAB] at hpt; linarith [show 0 ≤ (B : ℝ) ^ (-((11 : ℝ) / 4)) by positivity]

private theorem sum_mul_card_exactRichLinesFinset_le (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (P : Finset V) {A B : ℕ} (hAB : A ≤ B) :
    ∑ k ∈ Finset.Icc A B, (k : ℝ) * ((exactRichLinesFinset K P k).card : ℝ) ≤
      (A : ℝ) * ((richLinesFinset K P A).card : ℝ) +
        ∑ k ∈ Finset.Icc (A + 1) B, ((richLinesFinset K P k).card : ℝ) := by
  have hexact : ∀ b : ℕ, A ≤ b →
      ∑ k ∈ Finset.Icc A b, (k : ℝ) * ((exactRichLinesFinset K P k).card : ℝ) =
        (A : ℝ) * ((richLinesFinset K P A).card : ℝ) -
          (b : ℝ) * ((richLinesFinset K P (b + 1)).card : ℝ) +
          ∑ k ∈ Finset.Icc (A + 1) b, ((richLinesFinset K P k).card : ℝ) := by
    refine Nat.le_induction ?_ ?_
    · rw [Finset.Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self A),
        Finset.sum_empty, add_zero, card_exactRichLinesFinset_eq_sub,
        Nat.cast_sub (Finset.card_le_card (richLinesFinset_subset_of_le K P (Nat.le_succ A)))]
      ring
    · intro b hab ih
      rw [Finset.sum_Icc_succ_top (by omega : A ≤ b + 1), ih,
        Finset.sum_Icc_succ_top (Nat.succ_le_succ hab),
        card_exactRichLinesFinset_eq_sub K P (b + 1),
        Nat.cast_sub (Finset.card_le_card (richLinesFinset_subset_of_le K P (Nat.le_succ _)))]
      push_cast; ring
  linarith [hexact B hAB, show 0 ≤ (B : ℝ) * ((richLinesFinset K P (B + 1)).card : ℝ) by positivity]

private theorem incidences_le_three_mul_of_dense_diag (p : ℕ) [Fact p.Prime]
    (P : Finset (Fin 2 → ZMod p))
    {L : Finset (AffineSubspace (ZMod p) (Fin 2 → ZMod p))} (hL : ∀ ℓ ∈ L, ℓ.IsLine)
    (hP2 : 2 ≤ P.card) (hNM : P.card ≤ L.card)
    (hP_hi : (P.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5))
    (hP_lo : (p : ℝ) ^ ((11 : ℝ) / 9) ≤ (P.card : ℝ)) :
    (incidences P L : ℝ) ≤
      3 * ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15)) := by
  have hp_prime : p.Prime := Fact.out
  set N : ℝ := (P.card : ℝ); set M : ℝ := (L.card : ℝ); set pr : ℝ := (p : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hP2
  have hNM_r : N ≤ M := Nat.cast_le.mpr hNM
  have hNpos : 0 < N := by linarith
  have hMpos : 0 < M := by linarith
  have hp1 : (1 : ℝ) ≤ pr := by dsimp only [pr]; exact_mod_cast hp_prime.one_le
  have hppos : 0 < pr := by linarith
  have hvh : (incidences P L : ℝ) ≤ N * M / pr + Real.sqrt (pr * N * M) := by
    simpa [ZMod.card, N, M, pr] using incidences_le_div_add_sqrt_of_finrank_two
      (F := ZMod p) (V := Fin 2 → ZMod p) (by simp) P hL
  have hp_le_NM715 : pr ≤ (N * M) ^ ((7 : ℝ) / 15) := by
    have h1 := Real.rpow_le_rpow (by positivity) hP_lo (show (0 : ℝ) ≤ 9 / 11 by norm_num)
    rw [← Real.rpow_mul hppos.le, show ((11 : ℝ) / 9) * (9 / 11) = 1 by norm_num,
      Real.rpow_one] at h1
    have hN911 : N ^ ((9 : ℝ) / 11) = (N * N) ^ ((9 : ℝ) / 22) := by
      rw [Real.mul_rpow hNpos.le hNpos.le, ← Real.rpow_add hNpos]; norm_num
    have hNN_NM := Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hNM_r hNpos.le)
      (show (0 : ℝ) ≤ 9 / 22 by norm_num)
    have hexp : (N * M) ^ ((9 : ℝ) / 22) ≤ (N * M) ^ ((7 : ℝ) / 15) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
    exact h1.trans (hN911.le.trans (hNN_NM.trans hexp))
  have hsqrt : Real.sqrt (pr * N * M) ≤ N ^ ((11 : ℝ) / 15) * M ^ ((11 : ℝ) / 15) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hp_le_NM715 (by positivity : 0 ≤ N * M)
    have hrhs : (N * M) ^ ((7 : ℝ) / 15) * (N * M) =
        (N ^ ((11 : ℝ) / 15) * M ^ ((11 : ℝ) / 15)) ^ 2 := by
      nth_rw 2 [← Real.rpow_one (N * M)]
      rw [← Real.rpow_add (by positivity : 0 < N * M), Real.mul_rpow hNpos.le hMpos.le, sq,
        mul_mul_mul_comm, ← Real.rpow_add hNpos, ← Real.rpow_add hMpos]; norm_num
    simpa [mul_assoc, hrhs] using hmul
  have hM_le : M ≤ 2 * pr ^ (2 : ℝ) := by
    have hsub : L ⊆ lines (ZMod p) (Fin 2 → ZMod p) :=
      fun ℓ hℓ ↦ mem_lines_iff.mpr (hL ℓ hℓ)
    have hcard := (Finset.card_le_card hsub).trans (card_lines_zmod_fin_two p).le
    have hL_le : L.card ≤ 2 * p ^ 2 := hcard.trans (by nlinarith [hp_prime.two_le])
    rw [Real.rpow_two]; dsimp only [M, pr]; exact_mod_cast hL_le
  have hNM_le_p : (N * M) ^ ((4 : ℝ) / 15) ≤ 2 * pr := by
    have hNM_18 : N * M ≤ 2 * pr ^ ((18 : ℝ) / 5) := by
      calc N * M ≤ pr ^ ((8 : ℝ) / 5) * (2 * pr ^ (2 : ℝ)) :=
            mul_le_mul hP_hi hM_le hMpos.le (by positivity)
        _ = 2 * pr ^ ((18 : ℝ) / 5) := by rw [mul_left_comm, ← Real.rpow_add hppos]; norm_num
    have hNM_15 : N * M ≤ 2 * pr ^ ((15 : ℝ) / 4) :=
      hNM_18.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)) (by norm_num))
    have hrpow := Real.rpow_le_rpow (by positivity) hNM_15 (show (0 : ℝ) ≤ 4 / 15 by norm_num)
    rw [Real.mul_rpow (x := 2) (by norm_num) (by positivity), ← Real.rpow_mul hppos.le,
      show ((15 : ℝ) / 4) * (4 / 15) = 1 by norm_num, Real.rpow_one] at hrpow
    have h2 : (2 : ℝ) ^ ((4 : ℝ) / 15) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (4 : ℝ) / 15 ≤ 1)
    exact hrpow.trans (mul_le_mul_of_nonneg_right h2 hppos.le)
  have hdiv : N * M / pr ≤ 2 * (N ^ ((11 : ℝ) / 15) * M ^ ((11 : ℝ) / 15)) := by
    rw [div_le_iff₀ hppos]
    calc N * M = (N * M) ^ ((11 : ℝ) / 15) * (N * M) ^ ((4 : ℝ) / 15) := by
          rw [← Real.rpow_add (by positivity : 0 < N * M)]; norm_num
      _ ≤ (N * M) ^ ((11 : ℝ) / 15) * (2 * pr) :=
          mul_le_mul_of_nonneg_left hNM_le_p (by positivity)
      _ = 2 * (N ^ ((11 : ℝ) / 15) * M ^ ((11 : ℝ) / 15)) * pr := by
          rw [Real.mul_rpow hNpos.le hMpos.le]; ring
  linarith

private theorem incidences_le_stevens_de_zeeuw_of_card_le {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hsdz_rich : ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (L : Finset (FiniteFieldIncidence.AffineLine (ZMod p))) (k : ℕ),
      2 ≤ k → (∀ ℓ ∈ L, k ≤ (P ∩ FiniteFieldIncidence.lineFinset ℓ).card) →
        (L.card : ℝ) ≤
          C₀ * ((P.card : ℝ) ^ (11 / 4 : ℝ) * (k : ℝ) ^ (-15 / 4 : ℝ) +
            (P.card : ℝ) * (k : ℝ) ^ (-1 : ℝ) +
            (P.card : ℝ) ^ (13 / 2 : ℝ) * (p : ℝ) ^ (-15 / 2 : ℝ)))
    (p : ℕ) [Fact p.Prime] (P : Finset (Fin 2 → ZMod p))
    {L : Finset (AffineSubspace (ZMod p) (Fin 2 → ZMod p))} (hL : ∀ ℓ ∈ L, ℓ.IsLine)
    (hNM : P.card ≤ L.card) (hP : (P.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5)) :
    (incidences P L : ℝ) ≤
      (5 * C₀ + 3) * ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) +
        (P.card : ℝ) + (L.card : ℝ)) := by
  set N : ℝ := (P.card : ℝ); set M : ℝ := (L.card : ℝ); set pr : ℝ := (p : ℝ)
  set E : ℝ := N ^ ((11 : ℝ) / 15) * M ^ ((11 : ℝ) / 15); set R : ℝ := E + N + M
  have hE0 : 0 ≤ E := by positivity
  have hN0 : 0 ≤ N := Nat.cast_nonneg _; have hM0 : 0 ≤ M := Nat.cast_nonneg _
  by_cases hP1 : P.card ≤ 1
  · have htriv : incidences P L ≤ L.card := by
      rw [incidences_def]
      exact (Finset.sum_le_sum fun ℓ _ ↦ (pointCount_le_card P ℓ).trans hP1).trans (by simp)
    have htriv_r : (incidences P L : ℝ) ≤ M := Nat.cast_le.mpr htriv
    have h1 : 1 * R ≤ (5 * C₀ + 3) * R :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    dsimp [R] at h1 ⊢; linarith
  · push Not at hP1
    by_cases hdense : pr ^ ((11 : ℝ) / 9) ≤ N
    · exact (incidences_le_three_mul_of_dense_diag p P hL hP1 hNM hP hdense).trans
        ((mul_le_mul_of_nonneg_left (by dsimp [R]; linarith) (by norm_num)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    · push Not at hdense; classical
      have hp_prime : p.Prime := Fact.out
      have hppos : 0 < pr := Nat.cast_pos.mpr hp_prime.pos
      have hN2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (show 2 ≤ P.card by omega)
      have hN1 : (1 : ℝ) ≤ N := by linarith
      have hNpos : 0 < N := by linarith
      have hNM_r : N ≤ M := Nat.cast_le.mpr hNM
      have hMpos : 0 < M := by linarith
      set B : ℕ := ⌊N ^ ((7 : ℝ) / 11)⌋₊
      set cA : ℝ := N ^ ((11 : ℝ) / 15) * M ^ (-((4 : ℝ) / 15)); set A : ℕ := max 2 ⌈cA⌉₊
      have hB_ge1 : 1 ≤ B := Nat.le_floor (by simpa using Real.one_le_rpow hN1 (by norm_num))
      have hB_le : (B : ℝ) ≤ N ^ ((7 : ℝ) / 11) := Nat.floor_le (by positivity)
      have hrich_mid : ∀ {k : ℕ}, 2 ≤ k → k ≤ B →
          ((richLinesFinset (ZMod p) P k).card : ℝ) ≤
            3 * C₀ * (N ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((15 : ℝ) / 4))) := by
        intro k hk2 hkB
        have hraw := card_richLinesFinset_le_raw hsdz_rich p P hk2
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk_le : (k : ℝ) ≤ N ^ ((7 : ℝ) / 11) := (Nat.cast_le.mpr hkB).trans hB_le
        let G : ℝ := N ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((15 : ℝ) / 4))
        have hterm2 : N * (k : ℝ) ^ (-1 : ℝ) ≤ G := by
          have hk11 : (k : ℝ) ^ ((11 : ℝ) / 4) ≤ N ^ ((7 : ℝ) / 4) := by
            have h1 := Real.rpow_le_rpow hkpos.le hk_le (show (0 : ℝ) ≤ 11 / 4 by norm_num)
            rwa [← Real.rpow_mul hNpos.le, show ((7 : ℝ) / 11) * (11 / 4) = 7 / 4 by norm_num] at h1
          have hmul := mul_le_mul_of_nonneg_left hk11
            (by positivity : 0 ≤ N * (k : ℝ) ^ (-((15 : ℝ) / 4)))
          have hlhs : N * (k : ℝ) ^ (-((15 : ℝ) / 4)) * (k : ℝ) ^ ((11 : ℝ) / 4) =
              N * (k : ℝ) ^ (-1 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hkpos]; norm_num
          have hrhs : N * (k : ℝ) ^ (-((15 : ℝ) / 4)) * N ^ ((7 : ℝ) / 4) = G := by
            dsimp [G]; nth_rw 1 [← Real.rpow_one N]
            rw [mul_right_comm, ← Real.rpow_add hNpos]; norm_num
          rwa [hlhs, hrhs] at hmul
        have hterm3 : N ^ ((13 : ℝ) / 2) * pr ^ (-((15 : ℝ) / 2)) ≤ G := by
          have hNk : N * (k : ℝ) ≤ pr ^ (2 : ℝ) := by
            have h1 : N * (k : ℝ) ≤ N ^ ((18 : ℝ) / 11) := by
              calc N * (k : ℝ) ≤ N * N ^ ((7 : ℝ) / 11) := mul_le_mul_of_nonneg_left hk_le hNpos.le
                _ = N ^ (1 : ℝ) * N ^ ((7 : ℝ) / 11) := by rw [Real.rpow_one]
                _ = N ^ ((18 : ℝ) / 11) := by rw [← Real.rpow_add hNpos]; norm_num
            have hr := Real.rpow_le_rpow hNpos.le hdense.le (show (0 : ℝ) ≤ 18 / 11 by norm_num)
            rw [← Real.rpow_mul hppos.le, show ((11 : ℝ) / 9) * (18 / 11) = 2 by norm_num] at hr
            exact h1.trans hr
          have hpow := Real.rpow_le_rpow (by positivity) hNk (show (0 : ℝ) ≤ 15 / 4 by norm_num)
          rw [Real.mul_rpow hNpos.le hkpos.le, ← Real.rpow_mul hppos.le,
            show (2 : ℝ) * (15 / 4) = 15 / 2 by norm_num] at hpow
          have hmul := mul_le_mul_of_nonneg_left hpow
            (by positivity : 0 ≤ G * pr ^ (-((15 : ℝ) / 2)))
          have hlhs : G * pr ^ (-((15 : ℝ) / 2)) *
              (N ^ ((15 : ℝ) / 4) * (k : ℝ) ^ ((15 : ℝ) / 4)) =
              N ^ ((13 : ℝ) / 2) * pr ^ (-((15 : ℝ) / 2)) := by
            dsimp [G]
            have hNc : N ^ ((11 : ℝ) / 4) * N ^ ((15 : ℝ) / 4) = N ^ ((13 : ℝ) / 2) := by
              rw [← Real.rpow_add hNpos]; norm_num
            have hkc : (k : ℝ) ^ (-((15 : ℝ) / 4)) * (k : ℝ) ^ ((15 : ℝ) / 4) = 1 := by
              rw [← Real.rpow_add hkpos]; simp
            calc N ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((15 : ℝ) / 4)) * pr ^ (-((15 : ℝ) / 2)) *
                    (N ^ ((15 : ℝ) / 4) * (k : ℝ) ^ ((15 : ℝ) / 4))
                = (N ^ ((11 : ℝ) / 4) * N ^ ((15 : ℝ) / 4)) *
                    ((k : ℝ) ^ (-((15 : ℝ) / 4)) * (k : ℝ) ^ ((15 : ℝ) / 4)) *
                    pr ^ (-((15 : ℝ) / 2)) := by ring
              _ = N ^ ((13 : ℝ) / 2) * pr ^ (-((15 : ℝ) / 2)) := by rw [hNc, hkc, mul_one]
          have hrhs : G * pr ^ (-((15 : ℝ) / 2)) * pr ^ ((15 : ℝ) / 2) = G := by
            rw [mul_assoc, ← Real.rpow_add hppos]; simp
          rwa [hlhs, hrhs] at hmul
        change ((richLinesFinset (ZMod p) P k).card : ℝ) ≤ 3 * C₀ * G; nlinarith
      let L_lo := L.filter fun ℓ ↦ ℓ.pointCount P < A
      let L_mid := L.filter fun ℓ ↦ A ≤ ℓ.pointCount P ∧ ℓ.pointCount P ≤ B
      let L_hi := L.filter fun ℓ ↦ B < ℓ.pointCount P
      have hsplit :
          incidences P L ≤ incidences P L_lo + incidences P L_mid + incidences P L_hi := by
        simp only [incidences_def, L_lo, L_mid, L_hi, Finset.sum_filter, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun ℓ _ ↦ by split_ifs <;> omega
      have hlo_bound : (incidences P L_lo : ℝ) ≤ 3 * M + E := by
        have hnat : incidences P L_lo ≤ A * L.card := by
          rw [incidences_def]
          calc ∑ ℓ ∈ L_lo, ℓ.pointCount P
              ≤ ∑ _ℓ ∈ L_lo, A := Finset.sum_le_sum fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.le
            _ = L_lo.card * A := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ A * L.card := by
                rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
        have hA_le : (A : ℝ) ≤ 3 + cA := by
          have hcast : (A : ℝ) ≤ 2 + (⌈cA⌉₊ : ℝ) := by
            exact_mod_cast (Nat.max_le.mpr ⟨by omega, by omega⟩ : A ≤ 2 + ⌈cA⌉₊)
          linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ cA)).le]
        have hcA_M : cA * M = E := by
          dsimp [cA, E]; rw [mul_assoc]; nth_rw 2 [← Real.rpow_one M]
          rw [← Real.rpow_add hMpos]; norm_num
        calc (incidences P L_lo : ℝ) ≤ (A : ℝ) * M := by dsimp only [M]; exact_mod_cast hnat
          _ ≤ (3 + cA) * M := mul_le_mul_of_nonneg_right hA_le hMpos.le
          _ = 3 * M + E := by rw [← hcA_M]; ring
      have hmid_bound : (incidences P L_mid : ℝ) ≤ 5 * C₀ * E := by
        by_cases hAB : A ≤ B
        · have hA2 : 2 ≤ A := le_max_left _ _
          have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
          have hfib_nat : incidences P L_mid ≤
              ∑ k ∈ Finset.Icc A B, k * (exactRichLinesFinset (ZMod p) P k).card := by
            rw [incidences_def, ← Finset.sum_fiberwise_of_maps_to
              (fun ℓ hℓ ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hℓ).2)]
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_ge2 : 2 ≤ k := hA2.trans (Finset.mem_Icc.mp hk).1
            have hsub : L_mid.filter (fun ℓ ↦ ℓ.pointCount P = k) ⊆
                exactRichLinesFinset (ZMod p) P k := fun ℓ hℓ ↦ by
              rcases Finset.mem_filter.mp hℓ with ⟨hℓ_mid, hcnt⟩
              exact (mem_exactRichLinesFinset_iff (ZMod p) P k ℓ).mpr
                ⟨hL ℓ (Finset.mem_filter.mp hℓ_mid).1, hcnt ▸ hk_ge2, hcnt⟩
            calc ∑ ℓ ∈ L_mid with ℓ.pointCount P = k, ℓ.pointCount P
                = ∑ ℓ ∈ L_mid with ℓ.pointCount P = k, k :=
                  Finset.sum_congr rfl fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
              _ = (L_mid.filter (fun ℓ ↦ ℓ.pointCount P = k)).card * k := by
                  rw [Finset.sum_const, smul_eq_mul]
              _ ≤ k * (exactRichLinesFinset (ZMod p) P k).card := by
                  rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
          have hfib : (incidences P L_mid : ℝ) ≤
              ∑ k ∈ Finset.Icc A B, (k : ℝ) * ((exactRichLinesFinset (ZMod p) P k).card : ℝ) := by
            exact_mod_cast hfib_nat
          have hAbel := sum_mul_card_exactRichLinesFinset_le (ZMod p) P hAB
          have hA_term : (A : ℝ) * ((richLinesFinset (ZMod p) P A).card : ℝ) ≤
              3 * C₀ * (N ^ ((11 : ℝ) / 4) * (A : ℝ) ^ (-((11 : ℝ) / 4))) := by
            have hAr : (A : ℝ) * (A : ℝ) ^ (-((15 : ℝ) / 4)) = (A : ℝ) ^ (-((11 : ℝ) / 4)) := by
              nth_rw 1 [← Real.rpow_one (A : ℝ)]; rw [← Real.rpow_add hApos]; norm_num
            exact (mul_le_mul_of_nonneg_left (hrich_mid hA2 hAB) hApos.le).trans_eq
              (by rw [← hAr]; ring)
          have hsum_term : ∑ k ∈ Finset.Icc (A + 1) B, ((richLinesFinset (ZMod p) P k).card : ℝ) ≤
              3 * C₀ * N ^ ((11 : ℝ) / 4) * ((4 : ℝ) / 11 * (A : ℝ) ^ (-((11 : ℝ) / 4))) := by
            have hpt : ∀ k ∈ Finset.Icc (A + 1) B, ((richLinesFinset (ZMod p) P k).card : ℝ) ≤
                3 * C₀ * N ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((15 : ℝ) / 4)) := fun k hk ↦ by
              rcases Finset.mem_Icc.mp hk with ⟨_, hk2⟩
              simpa [mul_assoc] using hrich_mid (by omega : 2 ≤ k) hk2
            exact (Finset.sum_le_sum hpt).trans ((Finset.mul_sum _ _ _).symm.trans_le
              (mul_le_mul_of_nonneg_left
                (sum_rpow_neg_fifteen_fourths_le (by omega) hAB) (by positivity)))
          have hNA : N ^ ((11 : ℝ) / 4) * (A : ℝ) ^ (-((11 : ℝ) / 4)) ≤ E := by
            have hcA_pos : 0 < cA := by positivity
            have hcA_le_A : cA ≤ (A : ℝ) :=
              (Nat.le_ceil cA).trans (by exact_mod_cast le_max_right 2 ⌈cA⌉₊)
            have hneg_le : (A : ℝ) ^ (-((11 : ℝ) / 4)) ≤ cA ^ (-((11 : ℝ) / 4)) := by
              rw [Real.rpow_neg hApos.le, Real.rpow_neg hcA_pos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hcA_pos _)
                (Real.rpow_le_rpow hcA_pos.le hcA_le_A (by norm_num))
            have hcA_eval : N ^ ((11 : ℝ) / 4) * cA ^ (-((11 : ℝ) / 4)) = E := by
              dsimp [cA, E]
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hNpos.le,
                ← Real.rpow_mul hMpos.le, ← mul_assoc, ← Real.rpow_add hNpos]; norm_num
            exact (mul_le_mul_of_nonneg_left hneg_le (by positivity)).trans_eq hcA_eval
          have hsum45 : (incidences P L_mid : ℝ) ≤
              (45 : ℝ) / 11 * C₀ * (N ^ ((11 : ℝ) / 4) * (A : ℝ) ^ (-((11 : ℝ) / 4))) := by
            linarith
          exact hsum45.trans ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
            (mul_le_mul_of_nonneg_left hNA (by positivity)))
        · have hempty : L_mid = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by omega
          rw [hempty, incidences_empty_right, Nat.cast_zero]; positivity
      have hhi_bound : (incidences P L_hi : ℝ) ≤ 2 * N + 2 * E := by
        have hL_hi_line : ∀ ℓ ∈ L_hi, ℓ.IsLine := fun ℓ hℓ ↦ hL ℓ (Finset.mem_filter.mp hℓ).1
        have hpt_hi : ∀ ℓ ∈ L_hi, N ^ ((14 : ℝ) / 11) ≤
            2 * ((ℓ.pointCount P * (ℓ.pointCount P - 1) : ℕ) : ℝ) := fun ℓ hℓ ↦ by
          have hB_lt : B < ℓ.pointCount P := (Finset.mem_filter.mp hℓ).2
          have hlt_e : N ^ ((7 : ℝ) / 11) ≤ (ℓ.pointCount P : ℝ) := by
            have h1 : (B : ℝ) + 1 ≤ (ℓ.pointCount P : ℝ) := by
              exact_mod_cast (show B + 1 ≤ ℓ.pointCount P by omega)
            dsimp only [B] at h1; linarith [Nat.lt_floor_add_one (N ^ ((7 : ℝ) / 11))]
          have hsq1 : N ^ ((14 : ℝ) / 11) ≤ (ℓ.pointCount P : ℝ) ^ 2 := by
            have h := pow_le_pow_left₀ (by positivity) hlt_e 2
            rwa [sq, ← Real.rpow_add hNpos, show (7 : ℝ) / 11 + 7 / 11 = 14 / 11 by norm_num] at h
          have hsq2_nat : ℓ.pointCount P ^ 2 ≤ 2 * (ℓ.pointCount P * (ℓ.pointCount P - 1)) := by
            have : ℓ.pointCount P ≤ 2 * (ℓ.pointCount P - 1) := by omega
            nlinarith
          exact hsq1.trans (by exact_mod_cast hsq2_nat)
        have hcard_mul : (L_hi.card : ℝ) * N ^ ((14 : ℝ) / 11) ≤ 2 * N ^ 2 := by
          have hsum1 : (L_hi.card : ℝ) * N ^ ((14 : ℝ) / 11) ≤
              2 * ((∑ ℓ ∈ L_hi, ℓ.pointCount P * (ℓ.pointCount P - 1) : ℕ) : ℝ) := by
            calc (L_hi.card : ℝ) * N ^ ((14 : ℝ) / 11)
                = ∑ _ℓ ∈ L_hi, N ^ ((14 : ℝ) / 11) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 2 * ((∑ ℓ ∈ L_hi, ℓ.pointCount P * (ℓ.pointCount P - 1) : ℕ) : ℝ) := by
                  rw [Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_le_sum hpt_hi
          have hpair_nat : ∑ ℓ ∈ L_hi, ℓ.pointCount P * (ℓ.pointCount P - 1) ≤ P.card ^ 2 :=
            (sum_pointCount_mul_sub_one_le P hL_hi_line).trans
              (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          have hpair_r :
              ((∑ ℓ ∈ L_hi, ℓ.pointCount P * (ℓ.pointCount P - 1) : ℕ) : ℝ) ≤ N ^ 2 := by
            dsimp only [N]; exact_mod_cast hpair_nat
          linarith
        have hcard_hi : (L_hi.card : ℝ) ≤ 2 * N ^ ((8 : ℝ) / 11) := by
          have hmul := mul_le_mul_of_nonneg_right hcard_mul
            (by positivity : 0 ≤ N ^ (-((14 : ℝ) / 11)))
          have hlhs : (L_hi.card : ℝ) * N ^ ((14 : ℝ) / 11) * N ^ (-((14 : ℝ) / 11)) =
              (L_hi.card : ℝ) := by rw [mul_assoc, ← Real.rpow_add hNpos]; simp
          have hrhs : 2 * N ^ 2 * N ^ (-((14 : ℝ) / 11)) = 2 * N ^ ((8 : ℝ) / 11) := by
            rw [mul_assoc, ← Real.rpow_natCast N 2, ← Real.rpow_add hNpos]; norm_num
          rwa [hlhs, hrhs] at hmul
        have hcs := incidences_le_card_lines_add_mul_sqrt P hL_hi_line
        have hhi_term1 : (L_hi.card : ℝ) ≤ 2 * N :=
          hcard_hi.trans (by
            simpa [Real.rpow_one] using mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (8 : ℝ) / 11 ≤ 1))
              (by norm_num : (0 : ℝ) ≤ 2))
        have hsqrt_hi : Real.sqrt (L_hi.card : ℝ) ≤ 2 * N ^ ((4 : ℝ) / 11) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hsq : (2 * N ^ ((4 : ℝ) / 11)) ^ 2 = 4 * N ^ ((8 : ℝ) / 11) := by
            rw [mul_pow, sq (N ^ ((4 : ℝ) / 11)), ← Real.rpow_add hNpos]; norm_num
          rw [hsq]; linarith [show 0 ≤ N ^ ((8 : ℝ) / 11) by positivity]
        have hhi_term2 : N * Real.sqrt (L_hi.card : ℝ) ≤ 2 * E := by
          have hN15 : N * (2 * N ^ ((4 : ℝ) / 11)) = 2 * N ^ ((15 : ℝ) / 11) := by
            nth_rw 1 [← Real.rpow_one N]; rw [mul_left_comm, ← Real.rpow_add hNpos]; norm_num
          have h15_22 := Real.rpow_le_rpow_of_exponent_le hN1
            (show (15 : ℝ) / 11 ≤ 22 / 15 by norm_num)
          have hN22 : N ^ ((22 : ℝ) / 15) ≤ E := by
            dsimp [E]
            have hsp : N ^ ((22 : ℝ) / 15) = N ^ ((11 : ℝ) / 15) * N ^ ((11 : ℝ) / 15) := by
              rw [← Real.rpow_add hNpos]; norm_num
            rw [hsp]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hNpos.le hNM_r (by norm_num)) (by positivity)
          linarith [mul_le_mul_of_nonneg_left hsqrt_hi hNpos.le]
        dsimp only [N] at hhi_term2; linarith
      have hinc_le : (incidences P L : ℝ) ≤
          (incidences P L_lo : ℝ) + (incidences P L_mid : ℝ) + (incidences P L_hi : ℝ) := by
        exact_mod_cast hsplit
      dsimp [R]; nlinarith

/-- **Stevens–de Zeeuw / Lund–Petridis prime-field planar incidence theorem**
(Stevens–de Zeeuw 2017, Bull. London Math. Soc. 49(5), 842–858; Lund–Petridis 2020,
Discrete Comput. Geom. 64(3), 995–1012): there exists an absolute constant `C > 0`
such that for every prime `p`, every point set `P ⊆ Fin 2 → ZMod p` satisfying
`|P| ≤ p ^ (8/5)`, and every finite set `L` of affine lines in `Fin 2 → ZMod p`,
`incidences P L ≤ C * (|P| ^ (11/15) * |L| ^ (11/15) + |P| + |L|)`. -/
theorem stevens_de_zeeuw_lund_petridis :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (P : Finset (Fin 2 → ZMod p))
        (L : Finset (AffineSubspace (ZMod p) (Fin 2 → ZMod p))),
        (∀ ℓ ∈ L, ℓ.IsLine) →
        (P.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) →
        (incidences P L : ℝ) ≤
          C * ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) +
            (P.card : ℝ) + (L.card : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hsdz_rich⟩ :=
    FiniteFieldIncidence.exists_const_card_richLines_le_stevensDeZeeuw
  refine ⟨5 * C₀ + 4, by positivity, fun p _ P L hL hP ↦ ?_⟩
  set R : ℝ := (P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) +
    (P.card : ℝ) + (L.card : ℝ)
  have hR_nonneg : 0 ≤ R := by positivity
  by_cases hNM : P.card ≤ L.card
  · exact (incidences_le_stevens_de_zeeuw_of_card_le hC₀_pos hsdz_rich p P hL hNM hP).trans
      (mul_le_mul_of_nonneg_right (by linarith) hR_nonneg)
  · push Not at hNM; classical
    let emb : FiniteFieldIncidence.AffineLine (ZMod p) ↪
        AffineSubspace (ZMod p) (Fin 2 → ZMod p) :=
      ⟨affineSubspaceOfAffineLine, affineSubspaceOfAffineLine_injective⟩
    let L_ff := Finset.univ.filter fun ℓ' ↦ emb ℓ' ∈ L
    have hL_eq : L_ff.map emb = L := by
      ext ℓ; simp only [L_ff, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hmem, h⟩ ↦ h ▸ hmem, fun hmem ↦ ?_⟩
      obtain ⟨ℓ', rfl⟩ := exists_affineSubspaceOfAffineLine_eq (hL ℓ hmem)
      exact ⟨ℓ', hmem, rfl⟩
    let embV : ZMod p ↪ FiniteFieldIncidence.AffineLine (ZMod p) :=
      ⟨.vertical, fun _ _ h ↦ by injection h⟩
    let embNV : (Fin 2 → ZMod p) ↪ FiniteFieldIncidence.AffineLine (ZMod p) :=
      ⟨fun w ↦ .nonVertical (w 0) (w 1), fun _ _ h ↦ by
        injection h with h0 h1; exact fin2_ext h0 h1⟩
    let C_vert := Finset.univ.filter fun c ↦ embV c ∈ L_ff
    let P_dual := Finset.univ.filter fun w ↦ embNV w ∈ L_ff
    have hdisj : Disjoint (C_vert.map embV) (P_dual.map embNV) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨c, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨w, _, heq⟩; cases heq
    have hunion : C_vert.map embV ∪ P_dual.map embNV = L_ff := by
      ext ℓ'
      simp only [Finset.mem_union, Finset.mem_map, C_vert, P_dual, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases ℓ' with
      | vertical c =>
        refine ⟨?_, fun hc ↦ Or.inl ⟨c, hc, rfl⟩⟩
        rintro (⟨_, ha, h⟩ | ⟨_, _, h⟩); · exact h ▸ ha
        cases h
      | nonVertical a b =>
        refine ⟨?_, fun hmem ↦ Or.inr ⟨pair2 a b, hmem, rfl⟩⟩
        rintro (⟨_, _, h⟩ | ⟨_, hw, h⟩); · cases h
        exact h ▸ hw
    have hcard_L : L.card = C_vert.card + P_dual.card := by
      rw [← hL_eq, Finset.card_map, ← hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_map, Finset.card_map]
    have hP_dual_le_L : P_dual.card ≤ L.card := by omega
    have hinc_split : incidences P L =
        (∑ c ∈ C_vert, (emb (.vertical c)).pointCount P) +
          ∑ w ∈ P_dual, (emb (.nonVertical (w 0) (w 1))).pointCount P := by
      rw [incidences_def, ← hL_eq, Finset.sum_map, ← hunion, Finset.sum_union hdisj,
        Finset.sum_map, Finset.sum_map]; rfl
    have hvert_le : ∑ c ∈ C_vert, (emb (.vertical c)).pointCount P ≤ P.card := by
      have hcnt : ∀ c : ZMod p, (emb (.vertical c)).pointCount P =
          (P.filter fun x ↦ x 0 = c).card := fun c ↦ by
        rw [pointCount_def]; congr 1; ext x
        simp only [Finset.mem_filter, emb, Function.Embedding.coeFn_mk,
          mem_affineSubspaceOfAffineLine_iff, FiniteFieldIncidence.AffineLine.mem_vertical]
      calc ∑ c ∈ C_vert, (emb (.vertical c)).pointCount P
          = ∑ c ∈ C_vert, (P.filter fun x ↦ x 0 = c).card :=
            Finset.sum_congr rfl fun c _ ↦ hcnt c
        _ ≤ ∑ c ∈ (Finset.univ : Finset (ZMod p)), (P.filter fun x ↦ x 0 = c).card :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = P.card := (Finset.card_eq_sum_card_fiberwise
            (f := fun x : Fin 2 → ZMod p ↦ x 0) (fun _ _ ↦ Finset.mem_univ _)).symm
    let dualLineEmb : (Fin 2 → ZMod p) ↪ AffineSubspace (ZMod p) (Fin 2 → ZMod p) :=
      ⟨fun x ↦ emb (.nonVertical (-x 0) (x 1)), fun x y h ↦ by
        injection emb.injective h with h0 h1; exact fin2_ext (neg_inj.mp h0) h1⟩
    let L_dual := P.map dualLineEmb
    have hL_dual_line : ∀ ℓ ∈ L_dual, ℓ.IsLine := fun ℓ hℓ ↦ by
      rcases Finset.mem_map.mp hℓ with ⟨x, _, rfl⟩
      exact isLine_affineSubspaceOfAffineLine (.nonVertical (-x 0) (x 1))
    have hL_dual_card : L_dual.card = P.card := Finset.card_map _
    have hP_dual_hi : (P_dual.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) :=
      (Nat.cast_le.mpr (hP_dual_le_L.trans hNM.le)).trans hP
    have hnv_eq_dual :
        ∑ w ∈ P_dual, (emb (.nonVertical (w 0) (w 1))).pointCount P = incidences P_dual L_dual := by
      rw [incidences_def, Finset.sum_map]; simp_rw [pointCount_def, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      have hiff : x ∈ emb (.nonVertical (w 0) (w 1)) ↔ w ∈ dualLineEmb x := by
        simp only [emb, dualLineEmb, Function.Embedding.coeFn_mk,
          mem_affineSubspaceOfAffineLine_iff, FiniteFieldIncidence.AffineLine.mem_nonVertical]
        exact ⟨fun h ↦ (eq_sub_of_add_eq' h.symm).trans (by ring),
          fun h ↦ (eq_sub_of_add_eq' h.symm).trans (by ring)⟩
      simp [hiff]
    have hdual_inc := incidences_le_stevens_de_zeeuw_of_card_le hC₀_pos hsdz_rich p P_dual
      hL_dual_line (by omega) hP_dual_hi
    have hdual_R_le :
        (P_dual.card : ℝ) ^ ((11 : ℝ) / 15) * (L_dual.card : ℝ) ^ ((11 : ℝ) / 15) +
          (P_dual.card : ℝ) + (L_dual.card : ℝ) ≤ R := by
      rw [hL_dual_card]
      have hmul := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hP_dual_le_L)
          (show (0 : ℝ) ≤ 11 / 15 by norm_num))
        (by positivity : 0 ≤ (P.card : ℝ) ^ ((11 : ℝ) / 15))
      have hP_dual_r : (P_dual.card : ℝ) ≤ (L.card : ℝ) := Nat.cast_le.mpr hP_dual_le_L
      dsimp [R]; linarith
    have hdual_bound : (incidences P_dual L_dual : ℝ) ≤ (5 * C₀ + 3) * R :=
      hdual_inc.trans (mul_le_mul_of_nonneg_left hdual_R_le (by positivity))
    have hvert_r : ((∑ c ∈ C_vert, (emb (.vertical c)).pointCount P : ℕ) : ℝ) ≤ R :=
      (Nat.cast_le.mpr hvert_le).trans (by
        dsimp [R]
        linarith [show 0 ≤ (P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) by
          positivity, show (0 : ℝ) ≤ (L.card : ℝ) from Nat.cast_nonneg _])
    have hinc_r : (incidences P L : ℝ) =
        ((∑ c ∈ C_vert, (emb (.vertical c)).pointCount P : ℕ) : ℝ) +
          (incidences P_dual L_dual : ℝ) := by rw [hinc_split, hnv_eq_dual, Nat.cast_add]
    linarith

end MainTheorem

/-! ### 2. Arbitrary-Scale Extension, Rich-Line Bound, and $L^2$ Moment Truncation -/

section Corollaries

private theorem three_lt_prime_rpow_eight_fifths (p : ℕ) [Fact p.Prime] :
    (3 : ℝ) < (p : ℝ) ^ ((8 : ℝ) / 5) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  have h5 : (3 : ℝ) ^ (5 : ℕ) < ((2 : ℝ) ^ ((8 : ℝ) / 5)) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((8 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]; norm_num
  have hlt : (3 : ℝ) < (2 : ℝ) ^ ((8 : ℝ) / 5) := by
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ (by positivity) hle 5]
  exact hlt.trans_le (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num))

private theorem incidences_le_mul_of_card_le (p : ℕ) [Fact p.Prime] {C : ℝ} (hC : 0 < C)
    (hsdz : ∀ (P : Finset (Fin 2 → ZMod p))
      (L : Finset (AffineSubspace (ZMod p) (Fin 2 → ZMod p))),
      (∀ ℓ ∈ L, ℓ.IsLine) → (P.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) →
      (incidences P L : ℝ) ≤
        C * ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) +
          (P.card : ℝ) + (L.card : ℝ)))
    (L : Finset (AffineSubspace (ZMod p) (Fin 2 → ZMod p))) (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    ∀ (m : ℕ) (P : Finset (Fin 2 → ZMod p)),
      P.card ≤ m * ⌊(p : ℝ) ^ ((8 : ℝ) / 5)⌋₊ →
      (incidences P L : ℝ) ≤
        (m : ℝ) * C * ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) +
          (P.card : ℝ) + (L.card : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro P hP; rw [Nat.zero_mul, Nat.le_zero, Finset.card_eq_zero] at hP; simp [hP]
  | succ m ih =>
    intro P hP
    set B : ℕ := ⌊(p : ℝ) ^ ((8 : ℝ) / 5)⌋₊
    let rhs (S : Finset (Fin 2 → ZMod p)) : ℝ :=
      (S.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) + (S.card : ℝ) + (L.card : ℝ)
    have hB_real : (B : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) := Nat.floor_le (by positivity)
    have hrhs_mono : ∀ {S : Finset (Fin 2 → ZMod p)}, S ⊆ P → rhs S ≤ rhs P := fun {S} hSP ↦ by
      have hcard : (S.card : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hSP)
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (show (0 : ℝ) ≤ 11 / 15 by norm_num)
      dsimp [rhs]; nlinarith [mul_le_mul_of_nonneg_right hrpow
        (by positivity : 0 ≤ (L.card : ℝ) ^ ((11 : ℝ) / 15))]
    by_cases hsmall : P.card ≤ B
    · have h1 : (incidences P L : ℝ) ≤ C * rhs P :=
        hsdz P L hL ((Nat.cast_le.mpr hsmall).trans hB_real)
      have hm1 : 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have hnonneg : 0 ≤ rhs P := by dsimp [rhs]; positivity
      change (incidences P L : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * C * rhs P
      nlinarith [mul_le_mul_of_nonneg_right hm1 hC.le]
    · push Not at hsmall
      obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hsmall.le
      classical
      have hinc_eq : incidences P L = incidences Q L + incidences (P \ Q) L := by
        nth_rw 1 [← Finset.union_sdiff_of_subset hQP]
        exact incidences_union_left_of_disjoint disjoint_sdiff_self_right L
      have hsdiff_card : (P \ Q).card ≤ m * B := by
        rw [Finset.card_sdiff_of_subset hQP, hQcard]
        exact Nat.sub_le_of_le_add (by linarith [show (m + 1) * B = m * B + B by ring])
      have hQ_bound : (incidences Q L : ℝ) ≤ C * rhs P :=
        (hsdz Q L hL ((Nat.cast_le.mpr hQcard.le).trans hB_real)).trans
          (mul_le_mul_of_nonneg_left (hrhs_mono hQP) hC.le)
      have hR_bound : (incidences (P \ Q) L : ℝ) ≤ (m : ℝ) * C * rhs P :=
        (ih (P \ Q) hsdiff_card).trans
          (mul_le_mul_of_nonneg_left (hrhs_mono Finset.sdiff_subset) (by positivity))
      change (incidences P L : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * C * rhs P
      rw [hinc_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith

/-- **Arbitrary-scale and arbitrary-plane extension of Stevens–de Zeeuw**: for every constant
`C₀ > 0`, there exists `C > 0` depending only on `C₀` such that in any `2`-dimensional vector
space `V` over a prime field `ZMod p`, any point set `P` with `|P| ≤ C₀ * p ^ (8/5)` and any
family `L` of affine lines satisfy
`incidences P L ≤ C * (|P| ^ (11/15) * |L| ^ (11/15) + |P| + |L|)`. -/
theorem incidences_le_stevens_de_zeeuw_of_finrank_two {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V],
        Module.finrank (ZMod p) V = 2 → ∀ (P : Finset V)
          (L : Finset (AffineSubspace (ZMod p) V)),
        (∀ ℓ ∈ L, ℓ.IsLine) →
        (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ ((8 : ℝ) / 5) →
        (incidences P L : ℝ) ≤
          C * ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) +
            (P.card : ℝ) + (L.card : ℝ)) := by
  obtain ⟨Csdz, hCsdz_pos, hsdz⟩ := stevens_de_zeeuw_lund_petridis
  let m : ℕ := Nat.ceil ((4 : ℝ) / 3 * C₀) + 1
  have hm_pos : 0 < m := by omega
  refine ⟨(m : ℝ) * Csdz, by positivity, ?_⟩
  intro p _ V _ _ hdim P L hL hP_size
  have : Module.Finite (ZMod p) V := Module.finite_of_finrank_pos (by omega)
  let e : V ≃ᵃ[ZMod p] (Fin 2 → ZMod p) :=
    (LinearEquiv.ofFinrankEq V (Fin 2 → ZMod p) (hdim.trans (by simp))).toAffineEquiv
  let P' := P.map e.toEquiv.toEmbedding
  let L' := L.map ⟨fun ℓ ↦ ℓ.map e.toAffineMap, AffineSubspace.map_injective e.injective⟩
  have hL' : ∀ ℓ' ∈ L', ℓ'.IsLine := by
    intro ℓ' hℓ'; rcases Finset.mem_map.mp hℓ' with ⟨ℓ, hℓ, rfl⟩
    exact (isLine_map_affineEquiv e ℓ).mpr (hL ℓ hℓ)
  set B : ℕ := ⌊(p : ℝ) ^ ((8 : ℝ) / 5)⌋₊
  have hB3 : (3 : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast Nat.le_floor (three_lt_prime_rpow_eight_fifths p).le
  have hp_le_mul : (p : ℝ) ^ ((8 : ℝ) / 5) ≤ (4 : ℝ) / 3 * (B : ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by linarith)
  have hceil : (4 : ℝ) / 3 * C₀ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((4 : ℝ) / 3 * C₀) ≤ m))
  have hP'nat : P'.card ≤ m * B := by
    rw [Finset.card_map]; refine Nat.cast_le (α := ℝ).mp ?_; push_cast
    calc (P.card : ℝ) ≤ C₀ * ((4 : ℝ) / 3 * (B : ℝ)) :=
          hP_size.trans (mul_le_mul_of_nonneg_left hp_le_mul hC₀.le)
      _ = ((4 : ℝ) / 3 * C₀) * (B : ℝ) := by ring
      _ ≤ (m : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg _)
  have hbound := incidences_le_mul_of_card_le p hCsdz_pos (hsdz p) L' hL' m P' hP'nat
  rwa [incidences_map_affineEquiv e P L, Finset.card_map, Finset.card_map] at hbound

/-- **Stevens–de Zeeuw $k$-rich line bound (`k ≥ 2`)**: for every `C₀ > 0`, there exists
`C' > 0` depending only on `C₀` such that in any `2`-dimensional vector space over `ZMod p`, any
point set `P` with `|P| ≤ C₀ * p ^ (8/5)` and every `k ≥ 2` satisfy
`|(richLinesFinset (ZMod p) P k)| ≤ C' * (|P| ^ (11/4) * k ^ (-15/4) + |P| * k⁻¹)`. -/
theorem card_richLinesFinset_le_stevens_de_zeeuw {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V],
        Module.finrank (ZMod p) V = 2 → ∀ (P : Finset V) {k : ℕ}, 2 ≤ k →
        (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ ((8 : ℝ) / 5) →
        ((richLinesFinset (ZMod p) P k).card : ℝ) ≤
          C' * ((P.card : ℝ) ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((15 : ℝ) / 4)) +
            (P.card : ℝ) * (k : ℝ)⁻¹) := by
  obtain ⟨C1, hC1_pos, hinc_all⟩ := incidences_le_stevens_de_zeeuw_of_finrank_two hC₀
  let C : ℝ := max C1 1; have hC1 : 1 ≤ C := le_max_right _ _; have hCpos : 0 < C := by linarith
  let C' : ℝ := (4 * C) ^ ((15 : ℝ) / 4) + 4 * C; have hC'pos : 0 < C' := by positivity
  refine ⟨C', hC'pos, fun p _ V _ _ hdim P k hk hP_size ↦ ?_⟩
  let L := richLinesFinset (ZMod p) P k
  set n : ℝ := (P.card : ℝ); set m : ℝ := (L.card : ℝ); set kr : ℝ := (k : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _; have hm : 0 ≤ m := Nat.cast_nonneg _
  have hkr2 : (2 : ℝ) ≤ kr := by change (2 : ℝ) ≤ (k : ℝ); exact_mod_cast hk
  have hkpos : 0 < kr := by linarith
  have hterm1 : 0 ≤ n ^ ((11 : ℝ) / 4) * kr ^ (-((15 : ℝ) / 4)) := by positivity
  have hterm2 : 0 ≤ n * kr⁻¹ := by positivity
  have hC'1 : (4 * C) ^ ((15 : ℝ) / 4) ≤ C' := by dsimp [C']; linarith
  rcases Nat.eq_zero_or_pos P.card with hP0 | hPpos
  · have hm0 : L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ℓ hℓ ↦ by
      have hcnt := ((mem_richLinesFinset_iff (ZMod p) P k ℓ).mp hℓ).2.1
      simp [Finset.card_eq_zero.mp hP0] at hcnt
    simp only [L, m, hm0, Finset.card_empty, Nat.cast_zero]; positivity
  · have hn1 : 1 ≤ n := by change (1 : ℝ) ≤ (P.card : ℝ); exact_mod_cast hPpos
    by_cases hk_small : kr ≤ 2 * C
    · have hL_sub : L ⊆ determinedLines (ZMod p) P := fun ℓ hℓ ↦
        (mem_determinedLines_iff _ _ _).mpr
          ⟨((mem_richLinesFinset_iff _ _ _ _).mp hℓ).1,
            ((mem_richLinesFinset_iff _ _ _ _).mp hℓ).2.1⟩
      have hL_le : L.card ≤ P.card * P.card :=
        (Finset.card_le_card hL_sub).trans
          ((card_determinedLines_le (ZMod p) P).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      have hm_n11 : m ≤ n ^ ((11 : ℝ) / 4) := by
        have hm_n2 : m ≤ n ^ (2 : ℕ) := by
          change (L.card : ℝ) ≤ (P.card : ℝ) ^ (2 : ℕ); rw [sq]; exact_mod_cast hL_le
        exact hm_n2.trans (by
          simpa [Real.rpow_natCast] using
            Real.rpow_le_rpow_of_exponent_le hn1 (show (2 : ℝ) ≤ 11 / 4 by norm_num))
      have hk_ratio : 1 ≤ (4 * C) * kr⁻¹ := by
        have := mul_le_mul_of_nonneg_right (show kr ≤ 4 * C by linarith) (inv_nonneg.mpr hkpos.le)
        rwa [mul_inv_cancel₀ hkpos.ne'] at this
      have hrpow_ge1 : 1 ≤ (4 * C) ^ ((15 : ℝ) / 4) * kr ^ (-((15 : ℝ) / 4)) := by
        have h1 := Real.one_le_rpow hk_ratio (show (0 : ℝ) ≤ 15 / 4 by norm_num)
        rwa [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hkpos.le,
          ← Real.rpow_neg hkpos.le] at h1
      have hm1 : m ≤ (4 * C) ^ ((15 : ℝ) / 4) * (n ^ ((11 : ℝ) / 4) * kr ^ (-((15 : ℝ) / 4))) := by
        nlinarith [mul_le_mul_of_nonneg_left hrpow_ge1 (by positivity : 0 ≤ n ^ ((11 : ℝ) / 4))]
      nlinarith [mul_le_mul_of_nonneg_right hC'1 hterm1, mul_nonneg hC'pos.le hterm2]
    · push Not at hk_small
      have hL_isLine : ∀ ℓ ∈ L, ℓ.IsLine :=
        fun ℓ hℓ ↦ ((mem_richLinesFinset_iff (ZMod p) P k ℓ).mp hℓ).1
      have hinc_ge : kr * m ≤ (incidences P L : ℝ) := by
        have hnat : k * L.card ≤ incidences P L := by
          rw [incidences_def, Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun ℓ hℓ ↦ ((mem_richLinesFinset_iff (ZMod p) P k ℓ).mp hℓ).2.2
        change (k : ℝ) * (L.card : ℝ) ≤ (incidences P L : ℝ); exact_mod_cast hnat
      have hincC : (incidences P L : ℝ) ≤ C * (n ^ ((11 : ℝ) / 15) * m ^ ((11 : ℝ) / 15) + n + m) :=
        (hinc_all p hdim P L hL_isLine hP_size).trans
          (mul_le_mul_of_nonneg_right (le_max_left C1 1) (by positivity))
      have hkm_half : (kr / 2) * m ≤ C * n ^ ((11 : ℝ) / 15) * m ^ ((11 : ℝ) / 15) + C * n := by
        nlinarith [mul_le_mul_of_nonneg_right (show kr / 2 ≤ kr - C by linarith) hm]
      by_cases hdom : C * n ^ ((11 : ℝ) / 15) * m ^ ((11 : ℝ) / 15) ≤ C * n
      · have hm_le : m ≤ 4 * C * (n * kr⁻¹) := by
          have h1 := mul_le_mul_of_nonneg_right (show kr * m ≤ 4 * C * n by linarith)
            (inv_nonneg.mpr hkpos.le)
          calc m = (kr * m) * kr⁻¹ := by field_simp [hkpos.ne']
            _ ≤ 4 * C * (n * kr⁻¹) := by linarith
        have h4C : 4 * C ≤ C' := by
          dsimp [C']; linarith [show 0 ≤ (4 * C) ^ ((15 : ℝ) / 4) by positivity]
        nlinarith [mul_le_mul_of_nonneg_right h4C hterm2, mul_nonneg hC'pos.le hterm1]
      · push Not at hdom
        rcases eq_or_lt_of_le hm with hm0 | hmpos
        · rw [← hm0]; positivity
        · have hkm_le : kr * m ≤ 4 * C * n ^ ((11 : ℝ) / 15) * m ^ ((11 : ℝ) / 15) := by linarith
          have hm415 : kr * m ^ ((4 : ℝ) / 15) ≤ 4 * C * n ^ ((11 : ℝ) / 15) := by
            refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hmpos ((11 : ℝ) / 15))
            have hm_sp : m ^ ((4 : ℝ) / 15) * m ^ ((11 : ℝ) / 15) = m := by
              rw [← Real.rpow_add hmpos]; norm_num
            rwa [mul_assoc, hm_sp]
          have hm_div : m ^ ((4 : ℝ) / 15) ≤ 4 * C * n ^ ((11 : ℝ) / 15) * kr⁻¹ := by
            calc m ^ ((4 : ℝ) / 15) = (kr * m ^ ((4 : ℝ) / 15)) * kr⁻¹ := by field_simp [hkpos.ne']
              _ ≤ 4 * C * n ^ ((11 : ℝ) / 15) * kr⁻¹ :=
                  mul_le_mul_of_nonneg_right hm415 (inv_nonneg.mpr hkpos.le)
          have hrpow15 :=
            Real.rpow_le_rpow (by positivity) hm_div (show (0 : ℝ) ≤ 15 / 4 by norm_num)
          have hlhs : (m ^ ((4 : ℝ) / 15)) ^ ((15 : ℝ) / 4) = m := by
            rw [← Real.rpow_mul hm]; norm_num
          have hrhs : (4 * C * n ^ ((11 : ℝ) / 15) * kr⁻¹) ^ ((15 : ℝ) / 4) =
              (4 * C) ^ ((15 : ℝ) / 4) * (n ^ ((11 : ℝ) / 4) * kr ^ (-((15 : ℝ) / 4))) := by
            rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hkpos.le),
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn,
              Real.inv_rpow hkpos.le, ← Real.rpow_neg hkpos.le]; norm_num; ring
          rw [hlhs, hrhs] at hrpow15
          nlinarith [mul_le_mul_of_nonneg_right hC'1 hterm1, mul_nonneg hC'pos.le hterm2]

/-- Set-cardinality form of the Stevens–de Zeeuw `k`-rich line bound (`k ≥ 2`). -/
theorem ncard_richLines_le_stevens_de_zeeuw {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V],
        Module.finrank (ZMod p) V = 2 → ∀ (P : Finset V) {k : ℕ}, 2 ≤ k →
        (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ ((8 : ℝ) / 5) →
        ((richLines (ZMod p) P k).ncard : ℝ) ≤
          C' * ((P.card : ℝ) ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((15 : ℝ) / 4)) +
            (P.card : ℝ) * (k : ℝ)⁻¹) := by
  obtain ⟨C', hC'pos, hfin⟩ := card_richLinesFinset_le_stevens_de_zeeuw hC₀
  refine ⟨C', hC'pos, fun p _ V _ _ hdim P k hk hP ↦ ?_⟩
  rw [ncard_richLines_eq_card_richLinesFinset (ZMod p) P hk]; exact hfin p hdim P hk hP

private theorem rpow_neg_eleven_fourths_le_telescope {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ (-((11 : ℝ) / 4)) ≤
      (4 : ℝ) / 7 * (((k : ℝ) - 1) ^ (-((7 : ℝ) / 4)) - (k : ℝ) ^ (-((7 : ℝ) / 4))) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let s : ℝ := ((k : ℝ) - 1)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hk1pos
  have hk_inv_le_s : (k : ℝ)⁻¹ ≤ s := inv_anti₀ hk1pos (by linarith)
  have hpoly : (1 + (7 : ℝ) / 4 * s) ^ 4 ≤ (1 + s) ^ 7 := by
    have hdiff : (1 + s) ^ 7 - (1 + (7 : ℝ) / 4 * s) ^ 4 =
        (21 : ℝ) / 8 * s ^ 2 + 217 / 16 * s ^ 3 + 6559 / 256 * s ^ 4 +
          21 * s ^ 5 + 7 * s ^ 6 + s ^ 7 := by ring
    linarith [show 0 ≤ (1 + s) ^ 7 - (1 + (7 : ℝ) / 4 * s) ^ 4 by rw [hdiff]; positivity]
  have hpow4 := Real.rpow_le_rpow (by positivity) hpoly (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hlhs : ((1 + (7 : ℝ) / 4 * s) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 1 + (7 : ℝ) / 4 * s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hrhs : ((1 + s) ^ (7 : ℕ)) ^ ((1 : ℝ) / 4) = (1 + s) ^ ((7 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h1s : 1 + s = (k : ℝ) / ((k : ℝ) - 1) := by dsimp [s]; field_simp [hk1pos.ne']; ring
  rw [hlhs, hrhs, h1s, Real.div_rpow hkpos.le hk1pos.le] at hpow4
  have hstep : (7 : ℝ) / 4 * (k : ℝ)⁻¹ ≤
      (k : ℝ) ^ ((7 : ℝ) / 4) / ((k : ℝ) - 1) ^ ((7 : ℝ) / 4) - 1 := by linarith [hk_inv_le_s]
  have hmul := mul_le_mul_of_nonneg_right hstep (Real.rpow_pos_of_pos hkpos (-((7 : ℝ) / 4))).le
  have hleft : ((7 : ℝ) / 4 * (k : ℝ)⁻¹) * (k : ℝ) ^ (-((7 : ℝ) / 4)) =
      (7 : ℝ) / 4 * (k : ℝ) ^ (-((11 : ℝ) / 4)) := by
    rw [mul_assoc, ← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hkpos]; norm_num
  have hright : ((k : ℝ) ^ ((7 : ℝ) / 4) / ((k : ℝ) - 1) ^ ((7 : ℝ) / 4) - 1) *
      (k : ℝ) ^ (-((7 : ℝ) / 4)) =
      ((k : ℝ) - 1) ^ (-((7 : ℝ) / 4)) - (k : ℝ) ^ (-((7 : ℝ) / 4)) := by
    have hcanc : (k : ℝ) ^ ((7 : ℝ) / 4) * (k : ℝ) ^ (-((7 : ℝ) / 4)) = 1 := by
      rw [← Real.rpow_add hkpos]; simp
    rw [sub_mul, one_mul, div_mul_eq_mul_div, hcanc, one_div, Real.rpow_neg hk1pos.le]
  rw [hleft, hright] at hmul; linarith

private theorem sum_rpow_neg_eleven_fourths_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Icc (A + 1) B, (k : ℝ) ^ (-((11 : ℝ) / 4)) ≤
      (4 : ℝ) / 7 * (A : ℝ) ^ (-((7 : ℝ) / 4)) := by
  have hpt : ∑ k ∈ Finset.Icc (A + 1) B, (k : ℝ) ^ (-((11 : ℝ) / 4)) ≤
      (4 : ℝ) / 7 * ∑ k ∈ Finset.Icc (A + 1) B,
        (((k : ℝ) - 1) ^ (-((7 : ℝ) / 4)) - (k : ℝ) ^ (-((7 : ℝ) / 4))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦
      rpow_neg_eleven_fourths_le_telescope (by have := (Finset.mem_Icc.mp hk).1; omega)
  have htel : ∀ m : ℕ, A ≤ m → ∑ k ∈ Finset.Icc (A + 1) m,
      (((k : ℝ) - 1) ^ (-((7 : ℝ) / 4)) - (k : ℝ) ^ (-((7 : ℝ) / 4))) =
        (A : ℝ) ^ (-((7 : ℝ) / 4)) - (m : ℝ) ^ (-((7 : ℝ) / 4)) :=
    Nat.le_induction (by rw [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self A), Finset.sum_empty,
      sub_self]) fun m ham ih ↦ by
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ ham), ih, Nat.cast_succ,
        show (m : ℝ) + 1 - 1 = (m : ℝ) by ring]; ring
  rw [htel B hAB] at hpt; linarith [show 0 ≤ (B : ℝ) ^ (-((7 : ℝ) / 4)) by positivity]

/-- **Stevens–de Zeeuw $L^2$ rich-line moment truncation**: for every `C₀ > 0` and `ε > 0`, there
exists `c ∈ (0, 1)` depending only on `(C₀, ε)` such that in any `2`-dimensional vector space over
`ZMod p`, every nonempty finite point set `E` with `|E| ≤ C₀ * p ^ (8/5)` satisfies
`∑ k ∈ Icc ⌈c ^ (-4/7) * |E| ^ (3/7)⌉₊ ⌊c * |E|⌋₊, k ^ 2 * |exactRichLinesFinset (ZMod p) E k|`
is strictly bounded by `ε * |E| ^ 2`. -/
theorem sum_sq_card_exactRichLinesFinset_lt_stevens_de_zeeuw {C₀ ε : ℝ} (hC₀ : 0 < C₀)
    (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V],
        Module.finrank (ZMod p) V = 2 → ∀ (E : Finset V), E.Nonempty →
        (E.card : ℝ) ≤ C₀ * (p : ℝ) ^ ((8 : ℝ) / 5) →
        ∑ k ∈ Finset.Icc ⌈c ^ (-((4 : ℝ) / 7)) * (E.card : ℝ) ^ ((3 : ℝ) / 7)⌉₊
            ⌊c * (E.card : ℝ)⌋₊,
            (k : ℝ) ^ 2 * ((exactRichLinesFinset (ZMod p) E k).card : ℝ) <
          ε * (E.card : ℝ) ^ 2 := by
  obtain ⟨C', hC'pos, hrich⟩ := card_richLinesFinset_le_stevens_de_zeeuw hC₀
  let c : ℝ := min (1 / 4 : ℝ) (ε / (6 * C'))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le_quarter : c ≤ 1 / 4 := min_le_left _ _
  refine ⟨c, hc_pos, hc_le_quarter.trans_lt (by norm_num), fun p _ V _ _ hdim E hE hE_size ↦ ?_⟩
  set N : ℝ := (E.card : ℝ); set c₁ : ℝ := c ^ (-((4 : ℝ) / 7)) * N ^ ((3 : ℝ) / 7)
  set A : ℕ := ⌈c₁⌉₊; set B : ℕ := ⌊c * N⌋₊
  have hN1 : 1 ≤ N := by change (1 : ℝ) ≤ (E.card : ℝ); exact_mod_cast hE.card_pos
  have hNpos : 0 < N := by linarith
  have hc_pow : 2 < c ^ (-((4 : ℝ) / 7)) := by
    have h4 : (c ^ (-((4 : ℝ) / 7))) ^ (7 : ℕ) = c ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]; norm_num
    have hc4 : (256 : ℝ) ≤ c ^ (-4 : ℝ) := by
      have hinv : 4 ≤ c⁻¹ := by have := inv_anti₀ hc_pos hc_le_quarter; norm_num at this; exact this
      have hcneg4 : c ^ (-4 : ℝ) = c⁻¹ ^ (4 : ℕ) := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc_pos.le,
          ← Real.inv_rpow hc_pos.le, Real.rpow_natCast]
      rw [hcneg4]
      linarith [pow_le_pow_left₀ (by norm_num) hinv 4, show (4 : ℝ) ^ (4 : ℕ) = 256 by norm_num]
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle 7
    linarith [show (2 : ℝ) ^ (7 : ℕ) = 128 by norm_num]
  have hc₁_gt2 : 2 < c₁ := by
    dsimp [c₁]; nlinarith [Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 3 / 7 by norm_num)]
  have hA2 : 2 ≤ A := by
    have hceil : 2 < (A : ℝ) := hc₁_gt2.trans_le (Nat.le_ceil c₁)
    by_contra hle; push Not at hle
    linarith [show (A : ℝ) ≤ 2 by exact_mod_cast (by omega : A ≤ 2)]
  by_cases hAB : A ≤ B
  · have hAbel := sum_sq_card_exactRichLinesFinset_le (ZMod p) E hAB
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hA_term : (A : ℝ) ^ 2 * ((richLinesFinset (ZMod p) E A).card : ℝ) ≤
        C' * (N ^ ((11 : ℝ) / 4) * (A : ℝ) ^ (-((7 : ℝ) / 4)) + (A : ℝ) * N) := by
      have hA_rich := hrich p hdim E hA2 hE_size
      have hA_rpow : (A : ℝ) ^ 2 * (A : ℝ) ^ (-((15 : ℝ) / 4)) = (A : ℝ) ^ (-((7 : ℝ) / 4)) := by
        rw [← Real.rpow_natCast (A : ℝ) 2, ← Real.rpow_add hApos]; norm_num
      calc (A : ℝ) ^ 2 * ((richLinesFinset (ZMod p) E A).card : ℝ)
          ≤ (A : ℝ) ^ 2 *
              (C' * (N ^ ((11 : ℝ) / 4) * (A : ℝ) ^ (-((15 : ℝ) / 4)) + N * (A : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hA_rich (sq_nonneg _)
        _ = C' * (N ^ ((11 : ℝ) / 4) * ((A : ℝ) ^ 2 * (A : ℝ) ^ (-((15 : ℝ) / 4))) +
              ((A : ℝ) ^ 2 * (A : ℝ)⁻¹) * N) := by ring
        _ = C' * (N ^ ((11 : ℝ) / 4) * (A : ℝ) ^ (-((7 : ℝ) / 4)) + (A : ℝ) * N) := by
            rw [hA_rpow, show (A : ℝ) ^ 2 * (A : ℝ)⁻¹ = (A : ℝ) by field_simp [hApos.ne']]
    have hsum_term :
        ∑ k ∈ Finset.Icc (A + 1) B, 2 * (k : ℝ) * ((richLinesFinset (ZMod p) E k).card : ℝ) ≤
          2 * C' * N ^ ((11 : ℝ) / 4) * ((4 : ℝ) / 7 * (A : ℝ) ^ (-((7 : ℝ) / 4))) +
            2 * C' * (B : ℝ) * N := by
      have hpoint : ∀ k ∈ Finset.Icc (A + 1) B,
          2 * (k : ℝ) * ((richLinesFinset (ZMod p) E k).card : ℝ) ≤
            2 * C' * N ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((11 : ℝ) / 4)) + 2 * C' * N := by
        intro k hkmem
        have hk_ge : A + 1 ≤ k := (Finset.mem_Icc.mp hkmem).1
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hkr := hrich p hdim E (by omega : 2 ≤ k) hE_size
        have hk_rpow : (k : ℝ) * (k : ℝ) ^ (-((15 : ℝ) / 4)) = (k : ℝ) ^ (-((11 : ℝ) / 4)) := by
          nth_rw 1 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_add hkpos]; norm_num
        calc 2 * (k : ℝ) * ((richLinesFinset (ZMod p) E k).card : ℝ)
            ≤ 2 * (k : ℝ) *
                (C' * (N ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((15 : ℝ) / 4)) + N * (k : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_left hkr (by positivity)
          _ = 2 * C' * N ^ ((11 : ℝ) / 4) * ((k : ℝ) * (k : ℝ) ^ (-((15 : ℝ) / 4))) +
                2 * C' * N * ((k : ℝ) * (k : ℝ)⁻¹) := by ring
          _ = 2 * C' * N ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((11 : ℝ) / 4)) + 2 * C' * N := by
              rw [hk_rpow, mul_inv_cancel₀ hkpos.ne', mul_one]
      have htel := sum_rpow_neg_eleven_fourths_le (by omega : 1 ≤ A) hAB
      have hconst : ∑ _k ∈ Finset.Icc (A + 1) B, 2 * C' * N ≤ 2 * C' * (B : ℝ) * N := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hsub : ((B + 1 - (A + 1) : ℕ) : ℝ) ≤ (B : ℝ) := by
          exact_mod_cast (show B + 1 - (A + 1) ≤ B by omega)
        nlinarith [mul_le_mul_of_nonneg_right hsub (by positivity : 0 ≤ 2 * C' * N)]
      calc ∑ k ∈ Finset.Icc (A + 1) B, 2 * (k : ℝ) * ((richLinesFinset (ZMod p) E k).card : ℝ)
          ≤ ∑ k ∈ Finset.Icc (A + 1) B,
              (2 * C' * N ^ ((11 : ℝ) / 4) * (k : ℝ) ^ (-((11 : ℝ) / 4)) + 2 * C' * N) :=
            Finset.sum_le_sum hpoint
        _ = 2 * C' * N ^ ((11 : ℝ) / 4) *
              ∑ k ∈ Finset.Icc (A + 1) B, (k : ℝ) ^ (-((11 : ℝ) / 4)) +
              ∑ _k ∈ Finset.Icc (A + 1) B, 2 * C' * N := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ 2 * C' * N ^ ((11 : ℝ) / 4) * ((4 : ℝ) / 7 * (A : ℝ) ^ (-((7 : ℝ) / 4))) +
              2 * C' * (B : ℝ) * N :=
            add_le_add (mul_le_mul_of_nonneg_left htel (by positivity)) hconst
    have hA_neg : N ^ ((11 : ℝ) / 4) * (A : ℝ) ^ (-((7 : ℝ) / 4)) ≤ c * N ^ 2 := by
      have hpos_le := Real.rpow_le_rpow (by positivity) (Nat.le_ceil c₁)
        (show (0 : ℝ) ≤ 7 / 4 by norm_num)
      have hneg_le : (A : ℝ) ^ (-((7 : ℝ) / 4)) ≤ c₁ ^ (-((7 : ℝ) / 4)) := by
        rw [Real.rpow_neg hApos.le, Real.rpow_neg (by positivity : 0 ≤ c₁)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpos_le
      have hc₁_rpow : N ^ ((11 : ℝ) / 4) * c₁ ^ (-((7 : ℝ) / 4)) = c * N ^ 2 := by
        dsimp [c₁]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc_pos.le,
          ← Real.rpow_mul hNpos.le, mul_left_comm, ← Real.rpow_add hNpos]; norm_num
      exact (mul_le_mul_of_nonneg_left hneg_le (by positivity)).trans_eq hc₁_rpow
    have hB_le : (B : ℝ) ≤ c * N := Nat.floor_le (by positivity)
    have hA_le_B : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
    have hAN : (A : ℝ) * N ≤ c * N ^ 2 := by nlinarith [hA_le_B.trans hB_le]
    have hBN : (B : ℝ) * N ≤ c * N ^ 2 := by nlinarith [hB_le]
    have htotal :
        ∑ k ∈ Finset.Icc A B, (k : ℝ) ^ 2 * ((exactRichLinesFinset (ZMod p) E k).card : ℝ) ≤
          ((36 : ℝ) / 7 * C' * c) * N ^ 2 := by
      have h12 := hAbel.trans (add_le_add hA_term hsum_term)
      have h87 :
          2 * C' * N ^ ((11 : ℝ) / 4) * ((4 : ℝ) / 7 * (A : ℝ) ^ (-((7 : ℝ) / 4))) =
            (8 : ℝ) / 7 * C' * (N ^ ((11 : ℝ) / 4) * (A : ℝ) ^ (-((7 : ℝ) / 4))) := by ring
      rw [h87] at h12
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hA_neg hAN) hC'pos.le,
        mul_le_mul_of_nonneg_left hA_neg (by positivity : 0 ≤ (8 : ℝ) / 7 * C'),
        mul_le_mul_of_nonneg_left hBN (by positivity : 0 ≤ 2 * C')]
    have h6 : 6 * C' * c ≤ ε := by
      calc 6 * C' * c ≤ 6 * C' * (ε / (6 * C')) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε := by field_simp [hC'pos.ne']
    have hcoeff : (36 : ℝ) / 7 * C' * c < ε := by linarith [show 0 < C' * c by positivity]
    exact htotal.trans_lt (mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos hNpos))
  · push Not at hAB
    rw [Finset.Icc_eq_empty_of_lt hAB, Finset.sum_empty]; positivity

end Corollaries

/-! ### 3. Unconditional Dense Base Case and Hypothesis-Sharpness Counterexamples -/

section Sharpness

/-- **Unconditional intermediate-dense regime over arbitrary finite division rings**: in a
`2`-dimensional vector space over a finite division ring `F` of cardinality `q`, whenever
`|P| ≤ 1`, `|L| ≤ 1`, or `|P| ^ (4/15) * |L| ^ (4/15) ≤ q ≤ |P| ^ (7/15) * |L| ^ (7/15)`,
Vinh–Haemers `L^2` discrepancy gives
`incidences P L ≤ 2 * (|P| ^ (11/15) * |L| ^ (11/15) + |P| + |L|)`. -/
theorem incidences_le_two_mul_stevens_de_zeeuw_of_dense {F V : Type*} [DivisionRing F]
    [Fintype F] [AddCommGroup V] [Module F V] [Finite V] (hdim : Module.finrank F V = 2)
    (P : Finset V) {L : Finset (AffineSubspace F V)} (hL : ∀ ℓ ∈ L, ℓ.IsLine)
    (hband : P.card ≤ 1 ∨ L.card ≤ 1 ∨
      ((P.card : ℝ) ^ ((4 : ℝ) / 15) * (L.card : ℝ) ^ ((4 : ℝ) / 15) ≤ (Fintype.card F : ℝ) ∧
        (Fintype.card F : ℝ) ≤
          (P.card : ℝ) ^ ((7 : ℝ) / 15) * (L.card : ℝ) ^ ((7 : ℝ) / 15))) :
    (incidences P L : ℝ) ≤
      2 * ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) +
        (P.card : ℝ) + (L.card : ℝ)) := by
  have hnonneg :
      0 ≤ (P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) := by positivity
  rcases hband with hP1 | hL1 | ⟨hlo, hhi⟩
  · have htriv : incidences P L ≤ L.card := by
      rw [incidences_def]
      exact (Finset.sum_le_sum fun ℓ _ ↦ (pointCount_le_card P ℓ).trans hP1).trans (by simp)
    linarith [show (incidences P L : ℝ) ≤ (L.card : ℝ) by exact_mod_cast htriv,
      show (0 : ℝ) ≤ (P.card : ℝ) from Nat.cast_nonneg _]
  · have htriv : incidences P L ≤ P.card := by
      rw [incidences_def]
      exact (Finset.sum_le_sum fun ℓ _ ↦ pointCount_le_card P ℓ).trans
        (by rw [Finset.sum_const, smul_eq_mul]; nlinarith)
    linarith [show (incidences P L : ℝ) ≤ (P.card : ℝ) by exact_mod_cast htriv,
      show (0 : ℝ) ≤ (L.card : ℝ) from Nat.cast_nonneg _]
  · have hvh := incidences_le_div_add_sqrt_of_finrank_two hdim P hL
    set q : ℝ := (Fintype.card F : ℝ); set n : ℝ := (P.card : ℝ); set m : ℝ := (L.card : ℝ)
    have hqpos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
    have hn0 : 0 ≤ n := Nat.cast_nonneg _; have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hterm1 : n * m / q ≤ n ^ ((11 : ℝ) / 15) * m ^ ((11 : ℝ) / 15) := by
      rw [div_le_iff₀ hqpos]
      have hmul := mul_le_mul_of_nonneg_left hlo hnonneg
      rcases eq_or_lt_of_le hn0 with hn0' | hnpos; · simp [← hn0']
      rcases eq_or_lt_of_le hm0 with hm0' | hmpos; · simp [← hm0']
      have hn1 : n = n ^ ((11 : ℝ) / 15) * n ^ ((4 : ℝ) / 15) := by
        rw [← Real.rpow_add hnpos]; norm_num
      have hm1 : m = m ^ ((11 : ℝ) / 15) * m ^ ((4 : ℝ) / 15) := by
        rw [← Real.rpow_add hmpos]; norm_num
      have hnm : n * m = n ^ ((11 : ℝ) / 15) * m ^ ((11 : ℝ) / 15) *
          (n ^ ((4 : ℝ) / 15) * m ^ ((4 : ℝ) / 15)) := by
        calc n * m = (n ^ ((11 : ℝ) / 15) * n ^ ((4 : ℝ) / 15)) *
              (m ^ ((11 : ℝ) / 15) * m ^ ((4 : ℝ) / 15)) := by rw [← hn1, ← hm1]
          _ = _ := by ring
      rwa [← hnm] at hmul
    have hterm2 : Real.sqrt (q * n * m) ≤ n ^ ((11 : ℝ) / 15) * m ^ ((11 : ℝ) / 15) := by
      refine Real.sqrt_le_iff.mpr ⟨hnonneg, ?_⟩
      rcases eq_or_lt_of_le hn0 with hn0' | hnpos; · simp [← hn0']
      rcases eq_or_lt_of_le hm0 with hm0' | hmpos; · simp [← hm0']
      have hmul : q * n * m ≤ (n ^ ((7 : ℝ) / 15) * m ^ ((7 : ℝ) / 15)) * n * m := by
        nlinarith [show 0 ≤ n * m by positivity]
      have hn22 : n ^ ((7 : ℝ) / 15) * n = (n ^ ((11 : ℝ) / 15)) ^ 2 := by
        nth_rw 2 [← Real.rpow_one n]; rw [← Real.rpow_add hnpos, sq, ← Real.rpow_add hnpos]
        norm_num
      have hm22 : m ^ ((7 : ℝ) / 15) * m = (m ^ ((11 : ℝ) / 15)) ^ 2 := by
        nth_rw 2 [← Real.rpow_one m]; rw [← Real.rpow_add hmpos, sq, ← Real.rpow_add hmpos]
        norm_num
      have hrhs : (n ^ ((7 : ℝ) / 15) * m ^ ((7 : ℝ) / 15)) * n * m =
          (n ^ ((11 : ℝ) / 15) * m ^ ((11 : ℝ) / 15)) ^ 2 := by
        calc (n ^ ((7 : ℝ) / 15) * m ^ ((7 : ℝ) / 15)) * n * m
            = (n ^ ((7 : ℝ) / 15) * n) * (m ^ ((7 : ℝ) / 15) * m) := by ring
          _ = (n ^ ((11 : ℝ) / 15) * m ^ ((11 : ℝ) / 15)) ^ 2 := by rw [hn22, hm22]; ring
      rwa [hrhs] at hmul
    linarith

private theorem stevens_de_zeeuw_sharpness_bound {C : ℝ} (hC : 0 < C) {p n m I : ℕ}
    (hp_prime : p.Prime) (hp_ge : Nat.ceil ((5 * C) ^ (15 : ℕ)) + 2 ≤ p)
    (hn : n = p ^ 2) (hm : m = p * (p + 1)) (hI : I = p ^ 3 + p ^ 2) :
    C * ((n : ℝ) ^ ((11 : ℝ) / 15) * (m : ℝ) ^ ((11 : ℝ) / 15) + (n : ℝ) + (m : ℝ)) < (I : ℝ) := by
  have hm_le : m ≤ 2 * p ^ 2 := by rw [hm]; nlinarith [hp_prime.two_le]
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
  have hPr : (n : ℝ) = (p : ℝ) ^ (2 : ℕ) := by exact_mod_cast hn
  have hLr_le : (m : ℝ) ≤ 2 * (p : ℝ) ^ (2 : ℕ) := by exact_mod_cast hm_le
  have hrpow_P : ((p : ℝ) ^ (2 : ℕ)) ^ ((11 : ℝ) / 15) = (p : ℝ) ^ ((22 : ℝ) / 15) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hppos.le]; norm_num
  have hrpow_L : (m : ℝ) ^ ((11 : ℝ) / 15) ≤ 2 * (p : ℝ) ^ ((22 : ℝ) / 15) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hLr_le (by norm_num : (0 : ℝ) ≤ 11 / 15)
    rw [Real.mul_rpow (by norm_num) (by positivity), hrpow_P] at h1
    have h2 : (2 : ℝ) ^ ((11 : ℝ) / 15) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (11 : ℝ) / 15 ≤ 1)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hrpow44 :
      (p : ℝ) ^ ((22 : ℝ) / 15) * (p : ℝ) ^ ((22 : ℝ) / 15) = (p : ℝ) ^ ((44 : ℝ) / 15) := by
    rw [← Real.rpow_add hppos]; norm_num
  have hp2_le_p44 : (p : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ ((44 : ℝ) / 15) := by
    rw [← Real.rpow_natCast (p : ℝ) 2]; exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have hprod : (n : ℝ) ^ ((11 : ℝ) / 15) * (m : ℝ) ^ ((11 : ℝ) / 15) ≤
      2 * (p : ℝ) ^ ((44 : ℝ) / 15) := by
    rw [hPr, hrpow_P]
    exact (mul_le_mul_of_nonneg_left hrpow_L (by positivity)).trans_eq (by rw [← hrpow44]; ring)
  have hrhs_le : (n : ℝ) ^ ((11 : ℝ) / 15) * (m : ℝ) ^ ((11 : ℝ) / 15) + (n : ℝ) + (m : ℝ) ≤
      5 * (p : ℝ) ^ ((44 : ℝ) / 15) := by linarith [hPr, hLr_le, hp2_le_p44]
  have hp_ceil : (5 * C) ^ (15 : ℕ) < (p : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil ((5 * C) ^ (15 : ℕ)) < p))
  have h15 : 5 * C < (p : ℝ) ^ ((1 : ℝ) / 15) := by
    have h := Real.rpow_lt_rpow (by positivity) hp_ceil (show (0 : ℝ) < 1 / 15 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((15 : ℕ) : ℝ) * (1 / 15) = 1 by norm_num, Real.rpow_one] at h
  have hmain : 5 * C * (p : ℝ) ^ ((44 : ℝ) / 15) < (p : ℝ) ^ (3 : ℕ) := by
    have hmul := mul_lt_mul_of_pos_right h15 (Real.rpow_pos_of_pos hppos ((44 : ℝ) / 15))
    rwa [← Real.rpow_add hppos, show (1 : ℝ) / 15 + 44 / 15 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hmul
  have hinc_gt : (p : ℝ) ^ (3 : ℕ) < (I : ℝ) := by
    rw [hI, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
    linarith [show 0 < (p : ℝ) ^ 2 by positivity]
  nlinarith [mul_le_mul_of_nonneg_left hrhs_le hC.le]

/-- **Hypothesis sharpness of `|P| ≤ p ^ (8/5)`**: for every `C > 0`, taking a prime `p`
sufficiently large with `P = Finset.univ ⊆ Fin 2 → ZMod p` and
`L = lines (ZMod p) (Fin 2 → ZMod p)` violates
`incidences P L ≤ C * (|P|^(11/15)|L|^(11/15) + |P| + |L|)`. -/
theorem exists_prime_incidences_gt_stevens_de_zeeuw {C : ℝ} (hC : 0 < C) :
    ∃ (p : ℕ) (hp : Fact p.Prime),
      let _ := hp
      ∃ (P : Finset (Fin 2 → ZMod p)) (L : Finset (AffineSubspace (ZMod p) (Fin 2 → ZMod p))),
        (∀ ℓ ∈ L, ℓ.IsLine) ∧
        C * ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) +
          (P.card : ℝ) + (L.card : ℝ)) < (incidences P L : ℝ) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (Nat.ceil ((5 * C) ^ (15 : ℕ)) + 2)
  have hfact : Fact p.Prime := ⟨hp_prime⟩
  let P : Finset (Fin 2 → ZMod p) := Finset.univ
  let L : Finset (AffineSubspace (ZMod p) (Fin 2 → ZMod p)) := lines (ZMod p) (Fin 2 → ZMod p)
  have hL : ∀ ℓ ∈ L, ℓ.IsLine := fun ℓ hℓ ↦ mem_lines_iff.mp hℓ
  have hPcard : P.card = p ^ 2 := by simp [P, ZMod.card]
  have hLcard : L.card = p * (p + 1) := card_lines_zmod_fin_two p
  have hinc : incidences P L = p ^ 3 + p ^ 2 := by
    rw [incidences_def]
    trans ∑ _ℓ ∈ L, p
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [show P = Finset.univ from rfl, pointCount_univ_of_isLine (hL ℓ hℓ), ZMod.card]
    · rw [Finset.sum_const, smul_eq_mul, hLcard]; ring
  exact ⟨p, hfact, P, L, hL,
    stevens_de_zeeuw_sharpness_bound hC hp_prime hp_ge hPcard hLcard hinc⟩

private lemma mem_affineSpan_pair_galoisField_map_iff (p : ℕ) [Fact p.Prime]
    {x y z : Fin 2 → ZMod p} (hxy : x ≠ y) :
    (fun i ↦ algebraMap (ZMod p) (GaloisField p 2) (z i)) ∈
        line[GaloisField p 2,
          (fun i ↦ algebraMap (ZMod p) (GaloisField p 2) (x i)),
          (fun i ↦ algebraMap (ZMod p) (GaloisField p 2) (y i))] ↔
      z ∈ line[ZMod p, x, y] := by
  let f := algebraMap (ZMod p) (GaloisField p 2)
  have hf_inj : Function.Injective f := RingHom.injective f
  let φ : (Fin 2 → ZMod p) → (Fin 2 → GaloisField p 2) := fun v i ↦ f (v i)
  change φ z ∈ line[GaloisField p 2, φ x, φ y] ↔ z ∈ line[ZMod p, x, y]
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair _ _ _) (φ z),
    ← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair _ _ _) z,
    direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, hs⟩
    have hdiff : ∃ i₀ : Fin 2, x i₀ - y i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hxy (funext fun i ↦ sub_eq_zero.mp (h i))
    obtain ⟨i₀, hi₀⟩ := hdiff
    let t : ZMod p := (z i₀ - x i₀) / (x i₀ - y i₀)
    have hsi : s = f t := by
      have hi := congrFun hs i₀
      simp only [vsub_eq_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, φ] at hi
      have hfne : f (x i₀ - y i₀) ≠ 0 := fun hz ↦ hi₀ (hf_inj (hz.trans f.map_zero.symm))
      rw [← f.map_sub, ← f.map_sub] at hi
      exact ((eq_div_iff hfne).mpr hi).trans (map_div₀ f _ _).symm
    refine ⟨t, funext fun i ↦ hf_inj ?_⟩
    have hi := congrFun hs i; rw [hsi] at hi
    simp only [vsub_eq_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, φ] at hi ⊢
    rw [map_mul, f.map_sub, f.map_sub]; exact hi
  · rintro ⟨t, ht⟩
    refine ⟨f t, funext fun i ↦ ?_⟩
    have hi := congrFun ht i
    simp only [vsub_eq_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, φ] at hi ⊢
    rw [← f.map_sub, ← f.map_sub, ← f.map_mul, hi]

/-- **Hypothesis sharpness of prime characteristic**: for every `C > 0`, there exists a prime `p`
such that in the plane over the quadratic extension `GaloisField p 2`, the subfield plane
`P = (ZMod p)^2` satisfies `|P| ≤ (q ^ (8/5))` (where `q = p^2`), yet with
`L = determinedLines (GaloisField p 2) P` we have
`C * (|P|^(11/15)|L|^(11/15) + |P| + |L|) < incidences P L`. -/
theorem exists_prime_galoisField_incidences_gt_stevens_de_zeeuw {C : ℝ} (hC : 0 < C) :
    ∃ (p : ℕ) (hp : Fact p.Prime),
      let _ := hp
      ∃ (P : Finset (Fin 2 → GaloisField p 2))
        (L : Finset (AffineSubspace (GaloisField p 2) (Fin 2 → GaloisField p 2))),
        (∀ ℓ ∈ L, ℓ.IsLine) ∧
        (P.card : ℝ) ≤ (Nat.card (GaloisField p 2) : ℝ) ^ ((8 : ℝ) / 5) ∧
        C * ((P.card : ℝ) ^ ((11 : ℝ) / 15) * (L.card : ℝ) ^ ((11 : ℝ) / 15) +
          (P.card : ℝ) + (L.card : ℝ)) < (incidences P L : ℝ) := by
  classical
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (Nat.ceil ((5 * C) ^ (15 : ℕ)) + 2)
  have hfact : Fact p.Prime := ⟨hp_prime⟩
  let f := algebraMap (ZMod p) (GaloisField p 2)
  have hf_inj : Function.Injective f := RingHom.injective f
  let φ : (Fin 2 → ZMod p) → (Fin 2 → GaloisField p 2) := fun v i ↦ f (v i)
  have hφ_inj : Function.Injective φ := fun u v h ↦ funext fun i ↦ hf_inj (congrFun h i)
  let P : Finset (Fin 2 → GaloisField p 2) := (Finset.univ : Finset (Fin 2 → ZMod p)).image φ
  let L := determinedLines (GaloisField p 2) P
  have hL : ∀ ℓ ∈ L, ℓ.IsLine :=
    fun ℓ hℓ ↦ ((mem_determinedLines_iff (GaloisField p 2) P ℓ).mp hℓ).1
  have hPcard : P.card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun, ZMod.card]
    simp
  have hP_le_q : (P.card : ℝ) ≤ (Nat.card (GaloisField p 2) : ℝ) ^ ((8 : ℝ) / 5) := by
    rw [hPcard, GaloisField.card p 2 (by decide)]
    have hq1 : (1 : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith [hp_prime.two_le] : 1 ≤ p ^ 2)
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (1 : ℝ) ≤ 8 / 5)
  have hpointCount_L : ∀ ℓ ∈ L, ℓ.pointCount P = p := by
    intro ℓ hℓ
    obtain ⟨hℓ_line, h2⟩ := (mem_determinedLines_iff (GaloisField p 2) P ℓ).mp hℓ
    obtain ⟨x, hxP, y, hyP, hxy, hxℓ, hyℓ⟩ := (two_le_pointCount_iff P ℓ).mp h2
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hxP
    obtain ⟨y₀, _, rfl⟩ := Finset.mem_image.mp hyP
    have hx₀y₀ : x₀ ≠ y₀ := fun heq ↦ hxy (congrArg φ heq)
    rw [(hℓ_line.eq_affineSpan_pair hxℓ hyℓ hxy).symm]
    trans (line[ZMod p, x₀, y₀]).pointCount (Finset.univ : Finset (Fin 2 → ZMod p))
    · symm; rw [pointCount_def, pointCount_def]
      refine Finset.card_bij (fun z _ ↦ φ z) ?_ (fun _ _ _ _ h ↦ hφ_inj h) ?_
      · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          (mem_affineSpan_pair_galoisField_map_iff p hx₀y₀).mpr hz⟩
      · intro w hw; simp only [Finset.mem_filter, P, Finset.mem_image, Finset.mem_univ,
          true_and] at hw
        rcases hw with ⟨⟨z, rfl⟩, hmem⟩
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_affineSpan_pair_galoisField_map_iff p hx₀y₀).mp hmem⟩, rfl⟩
    · rw [pointCount_univ_of_isLine (isLine_affineSpan_pair hx₀y₀), ZMod.card]
  have hpair_eq := sum_pointCount_mul_sub_one_determinedLines (GaloisField p 2) P
  have hpair_eval : ∑ ℓ ∈ L, ℓ.pointCount P * (ℓ.pointCount P - 1) = L.card * (p * (p - 1)) := by
    trans ∑ _ℓ ∈ L, p * (p - 1)
    · exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hpointCount_L ℓ hℓ]
    · rw [Finset.sum_const, smul_eq_mul]
  have hp_sub_pos : 0 < p * (p - 1) := Nat.mul_pos hp_prime.pos (Nat.sub_pos_of_lt hp_prime.two_le)
  have hLcard : L.card = p * (p + 1) := by
    refine Nat.mul_right_cancel hp_sub_pos ?_
    rw [← hpair_eval, hpair_eq, hPcard]; zify [hp_prime.one_le, show 1 ≤ p ^ 2 by nlinarith]; ring
  have hinc : incidences P L = p ^ 3 + p ^ 2 := by
    rw [incidences_def]
    trans ∑ _ℓ ∈ L, p
    · exact Finset.sum_congr rfl fun ℓ hℓ ↦ hpointCount_L ℓ hℓ
    · rw [Finset.sum_const, smul_eq_mul, hLcard]; ring
  exact ⟨p, hfact, P, L, hL, hP_le_q,
    stevens_de_zeeuw_sharpness_bound hC hp_prime hp_ge hPcard hLcard hinc⟩

/-- **Hypothesis sharpness of `k ≥ 2` in the prime-field rich-line bound**: for every real `C'`,
there exists a prime `p` such that `P = {0} ⊆ Fin 2 → ZMod p` satisfies `|P| ≤ p ^ (8/5)` and
`(richLines (ZMod p) P 1).ncard = p + 1 > 2 * C'`, refuting any `k = 1` rich-line estimate. -/
theorem exists_prime_ncard_richLines_singleton_zero_one_gt (C' : ℝ) :
    ∃ (p : ℕ) (hp : Fact p.Prime),
      let _ := hp
      let P : Finset (Fin 2 → ZMod p) := {0}
      (P.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) ∧
      C' * ((P.card : ℝ) ^ ((11 : ℝ) / 4) * (1 : ℝ) ^ (-((15 : ℝ) / 4)) +
          (P.card : ℝ) * (1 : ℝ)⁻¹) <
        ((richLines (ZMod p) P 1).ncard : ℝ) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (Nat.ceil (2 * C') + 1)
  have hfact : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨p, hfact, ?_⟩
  dsimp only; classical
  let P : Finset (Fin 2 → ZMod p) := {0}
  have hset : richLines (ZMod p) P 1 =
      (linesThrough (ZMod p) (0 : Fin 2 → ZMod p) :
        Set (AffineSubspace (ZMod p) (Fin 2 → ZMod p))) := by
    ext ℓ; simp only [mem_richLines_iff, Finset.mem_coe, mem_linesThrough_iff]
    refine ⟨fun ⟨hℓ, hcnt⟩ ↦ ?_, fun ⟨hℓ, h0⟩ ↦ ?_⟩
    · obtain ⟨x, hx⟩ := Finset.one_le_card.mp (pointCount_def P ℓ ▸ hcnt)
      simp only [P, Finset.mem_filter, Finset.mem_singleton] at hx; exact ⟨hℓ, hx.1 ▸ hx.2⟩
    · rw [pointCount_def]
      exact ⟨hℓ, Finset.one_le_card.mpr ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_singleton_self _, h0⟩⟩⟩
  have hncard : (richLines (ZMod p) P 1).ncard = p + 1 := by
    rw [hset, Set.ncard_coe_finset, card_linesThrough_eq_qBinom (F := ZMod p)
      (V := Fin 2 → ZMod p) 0, ZMod.card, show Module.finrank (ZMod p) (Fin 2 → ZMod p) = 2 by
      simp, qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      add_comm]
  have hP1 : (P.card : ℝ) = 1 := by simp [P]
  have hp_le_rpow : (P.card : ℝ) ≤ (p : ℝ) ^ ((8 : ℝ) / 5) := by
    rw [hP1]; exact Real.one_le_rpow (by exact_mod_cast hp_prime.one_le) (by norm_num)
  have h2C : 2 * C' < (p : ℝ) + 1 := by
    linarith [Nat.le_ceil (2 * C'), show (Nat.ceil (2 * C') : ℝ) < (p : ℝ) by
      exact_mod_cast (by omega : Nat.ceil (2 * C') < p)]
  refine ⟨hp_le_rpow, ?_⟩
  change C' * ((P.card : ℝ) ^ ((11 : ℝ) / 4) * (1 : ℝ) ^ (-((15 : ℝ) / 4)) +
      (P.card : ℝ) * (1 : ℝ)⁻¹) < ((richLines (ZMod p) P 1).ncard : ℝ)
  rw [hncard, Nat.cast_add, Nat.cast_one, hP1]; norm_num; linarith

end Sharpness

end AffineSubspace
