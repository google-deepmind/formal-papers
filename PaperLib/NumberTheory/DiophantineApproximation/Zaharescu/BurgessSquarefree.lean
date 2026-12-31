/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.Zaharescu.BurgessEstimates

/-!
# Burgess bound for squarefree moduli

Apply the complete moment and collision bounds to shifted Jacobi sums, then choose the
averaging parameters to obtain a power saving above the fourth-root threshold.
-/

public section

open scoped BigOperators
open Finset Real

namespace Zaharescu

/-- Shifted Jacobi character sum `∑_{m=1}^H (M + m / d)`. -/
@[expose] def shiftedCharSum (d : ℕ) (M : ℤ) (H : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 H, (jacobiSym (M + (m : ℤ)) d : ℝ)

private lemma abs_shiftedCharSum_sub_shift_le (d : ℕ) (M : ℤ) (H k : ℕ) :
    |shiftedCharSum d M H - shiftedCharSum d (M + (k : ℤ)) H| ≤ 2 * (k : ℝ) := by
  unfold shiftedCharSum
  let f : ℕ → ℝ := fun n ↦ (jacobiSym (M + (n : ℤ)) d : ℝ)
  have hshift : ∑ m ∈ Finset.Icc 1 H, (jacobiSym (M + (k : ℤ) + (m : ℤ)) d : ℝ) =
      ∑ n ∈ Finset.Icc (1 + k) (H + k), f n := by
    refine Finset.sum_bij (fun m _ ↦ m + k) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      omega
    · intro m1 _ m2 _ heq; omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      refine ⟨n - k, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro m _
      simp only [f]
      congr 2
      push_cast
      ring
  rw [hshift]
  let I1 := Finset.Icc 1 H
  let I2 := Finset.Icc (1 + k) (H + k)
  have hdiff : ∑ m ∈ I1, f m - ∑ n ∈ I2, f n =
      ∑ m ∈ I1 \ I2, f m - ∑ n ∈ I2 \ I1, f n := by
    have h1 := Finset.sum_sdiff (s₁ := I1 ∩ I2) (s₂ := I1) (f := f) Finset.inter_subset_left
    have h2 := Finset.sum_sdiff (s₁ := I1 ∩ I2) (s₂ := I2) (f := f) Finset.inter_subset_right
    have heq1 : I1 \ (I1 ∩ I2) = I1 \ I2 := by ext x; simp
    have heq2 : I2 \ (I1 ∩ I2) = I2 \ I1 := by ext x; simp
    rw [heq1] at h1
    rw [heq2] at h2
    linarith
  rw [hdiff]
  have hsub1 : I1 \ I2 ⊆ Finset.Icc 1 k := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hx
    rw [Finset.mem_Icc]
    omega
  have hsub2 : I2 \ I1 ⊆ Finset.Icc (H + 1) (H + k) := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hx
    rw [Finset.mem_Icc]
    omega
  have hb1 : |∑ m ∈ I1 \ I2, f m| ≤ (k : ℝ) := by
    calc
      |∑ m ∈ I1 \ I2, f m| ≤ ∑ m ∈ I1 \ I2, |f m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ I1 \ I2, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ abs_jacobiSym_le_one _ _
      _ = ((I1 \ I2).card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 k).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub1
      _ = (k : ℝ) := by rw [Nat.card_Icc]; simp
  have hb2 : |∑ n ∈ I2 \ I1, f n| ≤ (k : ℝ) := by
    calc
      |∑ n ∈ I2 \ I1, f n| ≤ ∑ n ∈ I2 \ I1, |f n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ I2 \ I1, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ abs_jacobiSym_le_one _ _
      _ = ((I2 \ I1).card : ℝ) := by simp
      _ ≤ ((Finset.Icc (H + 1) (H + k)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub2
      _ = (k : ℝ) := by rw [Nat.card_Icc]; simp
  calc
    |∑ m ∈ I1 \ I2, f m - ∑ n ∈ I2 \ I1, f n|
        ≤ |∑ m ∈ I1 \ I2, f m| + |∑ n ∈ I2 \ I1, f n| := abs_sub _ _
    _ ≤ 2 * (k : ℝ) := by linarith

/-- The Burgess bound with explicit averaging parameters for an odd squarefree modulus. -/
theorem burgess_squarefree_explicit (hWeil : QuadraticWeilHyp)
    {d : ℕ} (hd : Squarefree d) (hodd : Odd d) (M : ℤ)
    {r H A B : ℕ} (hr : 2 ≤ r) (hH : 1 ≤ H) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hA_le_H : A ≤ H) (h2AH : 2 * A * H < d)
    (hAset : 1 ≤ ((Finset.Icc 1 A).filter fun a ↦ Nat.Coprime a d).card) :
    let Aset := (Finset.Icc 1 A).filter fun a ↦ Nat.Coprime a d
    |shiftedCharSum d M H| ≤
      2 * (A : ℝ) * (B : ℝ) +
      ((Aset.card : ℝ) * (B : ℝ))⁻¹ *
        (((Aset.card : ℝ) * (H : ℝ)) ^ (1 - 1 / (r : ℝ)) *
         (2 * (A : ℝ) * (H : ℝ) * (Real.log A + 1) ^ 2) ^ (1 / (2 * (r : ℝ))) *
         ((2 : ℝ) ^ (2 * r) * ((4 * r * (2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) *
           ((d : ℝ) * (B : ℝ) ^ r + Real.sqrt d * (B : ℝ) ^ (2 * r))) ^ (1 / (2 * (r : ℝ)))) := by
  intro Aset
  have hd0 : d ≠ 0 := hd.ne_zero
  have : NeZero d := ⟨hd0⟩
  have hAset_pos : (0 : ℝ) < (Aset.card : ℝ) := by exact_mod_cast hAset
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hAB_pos : (0 : ℝ) < (Aset.card : ℝ) * (B : ℝ) := mul_pos hAset_pos hB_pos
  -- Step 1: Shift averaging over (a, b) ∈ Aset × Fin B
  let doubleSum : ℝ :=
    ∑ a ∈ Aset, ∑ m ∈ Finset.Icc 1 H, ∑ b : Fin B,
      (jacobiSym (M + (m : ℤ) + (a : ℤ) * (b.val : ℤ)) d : ℝ)
  have hshift_avg : |(Aset.card : ℝ) * (B : ℝ) * shiftedCharSum d M H - doubleSum| ≤
      (Aset.card : ℝ) * (B : ℝ) * (2 * (A : ℝ) * (B : ℝ)) := by
    have hrewrite : (Aset.card : ℝ) * (B : ℝ) * shiftedCharSum d M H - doubleSum =
        ∑ a ∈ Aset, ∑ b : Fin B, (shiftedCharSum d M H -
            shiftedCharSum d (M + ((a * b.val : ℕ) : ℤ)) H) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      congr 1
      · ring
      · unfold doubleSum shiftedCharSum
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 2
        push_cast
        ring
    rw [hrewrite]
    calc
      |∑ a ∈ Aset, ∑ b : Fin B, (shiftedCharSum d M H -
          shiftedCharSum d (M + ((a * b.val : ℕ) : ℤ)) H)|
          ≤ ∑ a ∈ Aset, |∑ b : Fin B, (shiftedCharSum d M H -
              shiftedCharSum d (M + ((a * b.val : ℕ) : ℤ)) H)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Aset, ∑ b : Fin B, |shiftedCharSum d M H -
          shiftedCharSum d (M + ((a * b.val : ℕ) : ℤ)) H| :=
            Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Aset, ∑ _b : Fin B, (2 * (A : ℝ) * (B : ℝ)) := by
            refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b _ ↦ ?_
            have h1 := abs_shiftedCharSum_sub_shift_le d M H (a * b.val)
            have ha_le : a ≤ A := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
            have hb_le : b.val ≤ B := Nat.le_of_lt b.isLt
            have hab : ((a * b.val : ℕ) : ℝ) ≤ (A : ℝ) * (B : ℝ) := by
              exact_mod_cast Nat.mul_le_mul ha_le hb_le
            linarith
      _ = (Aset.card : ℝ) * (B : ℝ) * (2 * (A : ℝ) * (B : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- Step 2: Group by x = a⁻¹ * (M + m) mod d
  let T : ZMod d → ℝ := fun x ↦ ∑ b : Fin B, (jacobiSym ((x.val : ℤ) + (b.val : ℤ)) d : ℝ)
  let v : ZMod d → ℕ := fun x =>
    ((Finset.Icc 1 H ×ˢ Aset).filter fun ma =>
      ((M + (ma.1 : ℤ) : ℤ) : ZMod d) = (ma.2 : ZMod d) * x).card
  have hdouble_le : |doubleSum| ≤ ∑ x : ZMod d, (v x : ℝ) * |T x| := by
    have hprod_eq : doubleSum = ∑ ma ∈ Finset.Icc 1 H ×ˢ Aset,
        ∑ b : Fin B, (jacobiSym (M + (ma.1 : ℤ) + (ma.2 : ℤ) * (b.val : ℤ)) d : ℝ) := by
      unfold doubleSum
      rw [Finset.sum_product_right]
    rw [hprod_eq]
    let f_x : ℕ × ℕ → ZMod d := fun ma =>
      if h : Nat.Coprime ma.2 d then
        (((ZMod.unitOfCoprime ma.2 h)⁻¹ : (ZMod d)ˣ) : ZMod d) * ((M + (ma.1 : ℤ) : ℤ) : ZMod d)
      else 0
    have hmaps : ∀ ma ∈ Finset.Icc 1 H ×ˢ Aset, f_x ma ∈ (Finset.univ : Finset (ZMod d)) :=
      fun _ _ ↦ Finset.mem_univ _
    have hgroup : ∑ ma ∈ Finset.Icc 1 H ×ˢ Aset,
        |∑ b : Fin B, (jacobiSym (M + (ma.1 : ℤ) + (ma.2 : ℤ) * (b.val : ℤ)) d : ℝ)| ≤
        ∑ x : ZMod d, (v x : ℝ) * |T x| := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hfib_eq : ((Finset.Icc 1 H ×ˢ Aset).filter fun ma ↦ f_x ma = x) =
          (Finset.Icc 1 H ×ˢ Aset).filter fun ma =>
            ((M + (ma.1 : ℤ) : ℤ) : ZMod d) = (ma.2 : ZMod d) * x := by
        ext ma
        simp only [Finset.mem_filter]
        refine and_congr_right fun hma ↦ ?_
        have hcop : Nat.Coprime ma.2 d := (Finset.mem_filter.mp (Finset.mem_product.mp hma).2).2
        let u := ZMod.unitOfCoprime ma.2 hcop
        have hu : (ma.2 : ZMod d) = (u : ZMod d) := ZMod.coe_unitOfCoprime ma.2 hcop
        have hfx : f_x ma = ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * ((M + (ma.1 : ℤ) : ℤ) : ZMod d) := by
          dsimp only [f_x, u]
          split_ifs
          rfl
        rw [hfx]
        constructor
        · intro hx
          rw [← hx, hu, ← mul_assoc, Units.mul_inv, one_mul]
        · intro hx
          rw [hx, hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [hfib_eq]
      calc
        ∑ ma ∈ (Finset.Icc 1 H ×ˢ Aset).filter (fun ma =>
            ((M + (ma.1 : ℤ) : ℤ) : ZMod d) = (ma.2 : ZMod d) * x),
            |∑ b : Fin B, (jacobiSym (M + (ma.1 : ℤ) + (ma.2 : ℤ) * (b.val : ℤ)) d : ℝ)|
            ≤ ∑ _ma ∈ (Finset.Icc 1 H ×ˢ Aset).filter (fun ma =>
                ((M + (ma.1 : ℤ) : ℤ) : ZMod d) = (ma.2 : ZMod d) * x), |T x| := by
              refine Finset.sum_le_sum fun ma hma ↦ ?_
              have hcong := (Finset.mem_filter.mp hma).2
              have hterm : ∑ b : Fin B, (jacobiSym (M + (ma.1 : ℤ) + (ma.2 : ℤ) *
                  (b.val : ℤ)) d : ℝ) =
                  (jacobiSym (ma.2 : ℤ) d : ℝ) * T x := by
                unfold T
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                have hmod : M + (ma.1 : ℤ) + (ma.2 : ℤ) * (b.val : ℤ) ≡
                    (ma.2 : ℤ) * ((x.val : ℤ) + (b.val : ℤ)) [ZMOD d] := by
                  rw [← ZMod.intCast_eq_intCast_iff]
                  push_cast at hcong ⊢
                  rw [hcong, ZMod.natCast_zmod_val]
                  ring
                rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left]
                push_cast
                rfl
              rw [hterm, abs_mul]
              calc
                |(jacobiSym (ma.2 : ℤ) d : ℝ)| * |T x| ≤ 1 * |T x| :=
                  mul_le_mul_of_nonneg_right (abs_jacobiSym_le_one _ _) (abs_nonneg _)
                _ = |T x| := one_mul _
        _ = (v x : ℝ) * |T x| := by
              simp [v, Finset.sum_const, nsmul_eq_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hgroup
  -- Step 3: 3-way Hölder with exponents (1 - 1/r, 1/(2r), 1/(2r))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have ha0 : 0 < 1 - 1 / (r : ℝ) := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr2
    linarith
  have hb0 : 0 < 1 / (2 * (r : ℝ)) := by positivity
  have habc : (1 - 1 / (r : ℝ)) + 1 / (2 * (r : ℝ)) + 1 / (2 * (r : ℝ)) = 1 := by
    field_simp
    ring
  have hholder : ∑ x : ZMod d, (v x : ℝ) * |T x| ≤
      (∑ x : ZMod d, (v x : ℝ)) ^ (1 - 1 / (r : ℝ)) *
      (∑ x : ZMod d, (v x : ℝ) ^ 2) ^ (1 / (2 * (r : ℝ))) *
      (∑ x : ZMod d, |T x| ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
    have hrew : ∑ x : ZMod d, (v x : ℝ) * |T x| =
        ∑ x : ZMod d, ((v x : ℝ)) ^ (1 - 1 / (r : ℝ)) *
          ((v x : ℝ) ^ 2) ^ (1 / (2 * (r : ℝ))) *
          (|T x| ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hv_nn : 0 ≤ (v x : ℝ) := Nat.cast_nonneg _
      have hT_nn : 0 ≤ |T x| := abs_nonneg _
      have h1 : ((v x : ℝ) ^ 2) ^ (1 / (2 * (r : ℝ))) = (v x : ℝ) ^ (1 / (r : ℝ)) := by
        rw [← Real.rpow_natCast (v x : ℝ) 2, ← Real.rpow_mul hv_nn]
        congr 1
        push_cast
        field_simp
      have h2 : (|T x| ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) = |T x| := by
        rw [← Real.rpow_natCast |T x| (2 * r), ← Real.rpow_mul hT_nn]
        have heq : ((2 * r : ℕ) : ℝ) * (1 / (2 * (r : ℝ))) = 1 := by
          push_cast
          field_simp
        rw [heq, Real.rpow_one]
      rw [h1, h2]
      by_cases hv0 : (v x : ℝ) = 0
      · rw [hv0, Real.zero_rpow (ne_of_gt ha0)]
        ring
      · have hv_pos : 0 < (v x : ℝ) := lt_of_le_of_ne hv_nn (Ne.symm hv0)
        rw [← Real.rpow_add hv_pos]
        have : (1 - 1 / (r : ℝ)) + 1 / (r : ℝ) = 1 := by ring
        rw [this, Real.rpow_one]
    rw [hrew]
    exact holder3_sum_le Finset.univ
      (fun x ↦ (v x : ℝ)) (fun x ↦ (v x : ℝ) ^ 2) (fun x ↦ |T x| ^ (2 * r))
      (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ sq_nonneg _)
          (fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
      ha0 hb0 hb0 habc
  -- Step 4: Bound ∑ |T x|^(2r) via Section 2
  have hmoment : ∑ x : ZMod d, |T x| ^ (2 * r) ≤
      (2 : ℝ) ^ (2 * r) * ((4 * r * (2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) *
        ((d : ℝ) * (B : ℝ) ^ r + Real.sqrt d * (B : ℝ) ^ (2 * r)) := by
    have hpow_eq : ∑ x : ZMod d, |T x| ^ (2 * r) =
        ∑ h : Fin (2 * r) → Fin B, completeTupleSum d r (fun i ↦ ((h i).val : ℤ)) := by
      have h1 : ∀ x : ZMod d, |T x| ^ (2 * r) = (T x) ^ (2 * r) := fun x ↦ by
        rw [pow_mul, sq_abs, ← pow_mul]
      simp_rw [h1]
      have h2 : ∀ x : ZMod d, (T x) ^ (2 * r) =
          ∑ h : Fin (2 * r) → Fin B,
            ∏ i : Fin (2 * r), (jacobiSym ((x.val : ℤ) + ((h i).val : ℤ)) d : ℝ) := fun x ↦ by
        unfold T
        rw [Fintype.sum_pow]
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      exact (completeTupleSum_eq_sum_zmod r (fun i ↦ ((h i).val : ℤ))).symm
    rw [hpow_eq]
    calc
      ∑ h : Fin (2 * r) → Fin B, completeTupleSum d r (fun i ↦ ((h i).val : ℤ))
          ≤ ∑ h : Fin (2 * r) → Fin B, |completeTupleSum d r (fun i ↦ ((h i).val : ℤ))| :=
            Finset.sum_le_sum fun h _ ↦ le_abs_self _
      _ ≤ (2 : ℝ) ^ (2 * r) * ((4 * r * (2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) *
            ((d : ℝ) * (B : ℝ) ^ r + Real.sqrt d * (B : ℝ) ^ (2 * r)) :=
            sum_abs_completeTupleSum_le hWeil hd hodd (by omega) hB
  -- Step 5: Combine collision bounds and divide by |Aset| * B
  obtain ⟨hv1, hv2⟩ := sum_sq_collision_shifted_le M hH hA hA_le_H h2AH
  have h1_nn : 0 ≤ ((Aset.card : ℝ) * (H : ℝ)) ^ (1 - 1 / (r : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  have h2_nn : 0 ≤ (2 * (A : ℝ) * (H : ℝ) * (Real.log A + 1) ^ 2) ^ (1 / (2 * (r : ℝ))) :=
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)) _
  have h3_nn : 0 ≤ (∑ x : ZMod d, |T x| ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _) _
  have h2_le : (∑ x : ZMod d, (v x : ℝ) ^ 2) ^ (1 / (2 * (r : ℝ))) ≤
      (2 * (A : ℝ) * (H : ℝ) * (Real.log A + 1) ^ 2) ^ (1 / (2 * (r : ℝ))) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hv2 (le_of_lt hb0)
  have h3_le : (∑ x : ZMod d, |T x| ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) ≤
      ((2 : ℝ) ^ (2 * r) * ((4 * r * (2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) *
        ((d : ℝ) * (B : ℝ) ^ r + Real.sqrt d * (B : ℝ) ^ (2 * r))) ^ (1 / (2 * (r : ℝ))) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _) hmoment
        (le_of_lt hb0)
  have hdouble_bound : |doubleSum| ≤
      ((Aset.card : ℝ) * (H : ℝ)) ^ (1 - 1 / (r : ℝ)) *
      (2 * (A : ℝ) * (H : ℝ) * (Real.log A + 1) ^ 2) ^ (1 / (2 * (r : ℝ))) *
      ((2 : ℝ) ^ (2 * r) * ((4 * r * (2 * r + 1) ^ (2 * r) : ℝ) ^ d.primeFactors.card) *
        ((d : ℝ) * (B : ℝ) ^ r + Real.sqrt d * (B : ℝ) ^ (2 * r))) ^ (1 / (2 * (r : ℝ))) := by
    refine hdouble_le.trans (hholder.trans ?_)
    rw [hv1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2_le h1_nn) h3_le h3_nn (mul_nonneg h1_nn h2_nn)
  have htri : (Aset.card : ℝ) * (B : ℝ) * |shiftedCharSum d M H| ≤
      (Aset.card : ℝ) * (B : ℝ) * (2 * (A : ℝ) * (B : ℝ)) + |doubleSum| := by
    have h1 : |(Aset.card : ℝ) * (B : ℝ) * shiftedCharSum d M H| ≤
        |(Aset.card : ℝ) * (B : ℝ) * shiftedCharSum d M H - doubleSum| + |doubleSum| := by
      simpa only [sub_add_cancel] using
        abs_add_le ((Aset.card : ℝ) * (B : ℝ) * shiftedCharSum d M H - doubleSum) doubleSum
    have h2 : (Aset.card : ℝ) * (B : ℝ) * |shiftedCharSum d M H| =
        |(Aset.card : ℝ) * (B : ℝ) * shiftedCharSum d M H| := by
      rw [abs_mul, abs_of_pos hAB_pos]
    linarith only [h1, h2, hshift_avg]
  have hinv : ((Aset.card : ℝ) * (B : ℝ))⁻¹ * ((Aset.card : ℝ) * (B : ℝ)) = 1 :=
    inv_mul_cancel₀ (ne_of_gt hAB_pos)
  have hdiv : |shiftedCharSum d M H| ≤
      2 * (A : ℝ) * (B : ℝ) + ((Aset.card : ℝ) * (B : ℝ))⁻¹ * |doubleSum| := by
    have h1 := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (le_of_lt hAB_pos))
    calc
      |shiftedCharSum d M H|
          = ((Aset.card : ℝ) * (B : ℝ))⁻¹ * ((Aset.card : ℝ) * (B : ℝ) *
              |shiftedCharSum d M H|) := by
            rw [← mul_assoc, hinv, one_mul]
      _ ≤ ((Aset.card : ℝ) * (B : ℝ))⁻¹ *
            ((Aset.card : ℝ) * (B : ℝ) * (2 * (A : ℝ) * (B : ℝ)) + |doubleSum|) := h1
      _ = 2 * (A : ℝ) * (B : ℝ) + ((Aset.card : ℝ) * (B : ℝ))⁻¹ * |doubleSum| := by
            rw [mul_add, ← mul_assoc, hinv, one_mul]
  exact hdiv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdouble_bound (inv_nonneg.mpr
      (le_of_lt hAB_pos))))


/-! ### Power-Saving Burgess Bound for Odd Squarefree Moduli -/

private lemma log_add_one_le_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.log x + 1 ≤ C * x ^ ε := by
  refine ⟨1 / ε + 1, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hxe_ge1 : 1 ≤ x ^ ε := Real.one_le_rpow hx (le_of_lt hε)
  have hlog_xe : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [Real.log_rpow hx_pos] at hlog_xe
  have hlog_x : Real.log x ≤ (1 / ε) * x ^ ε := by
    have h1 : ε * Real.log x ≤ x ^ ε := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (one_div_pos.mpr hε))
    rwa [← mul_assoc, one_div_mul_cancel (ne_of_gt hε), one_mul] at h2
  nlinarith

lemma eventually_le_rpow {C α : ℝ} (hα : 0 < α) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ d : ℕ, N0 ≤ d → C ≤ (d : ℝ) ^ α := by
  let B : ℝ := max 1 C
  let N0 : ℕ := Nat.ceil (B ^ (1 / α)) + 1
  refine ⟨N0, by omega, fun d hd ↦ ?_⟩
  have hB1 : 1 ≤ B := le_max_left 1 C
  have hCB : C ≤ B := le_max_right 1 C
  have hd_ge : B ^ (1 / α) ≤ (d : ℝ) := by
    have h1 : B ^ (1 / α) ≤ (Nat.ceil (B ^ (1 / α)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (B ^ (1 / α)) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (B ^ (1 / α)) ≤ d)
    exact h1.trans h2
  have hpow : B ≤ (d : ℝ) ^ α := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hd_ge (le_of_lt hα)
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel (ne_of_gt hα), Real.rpow_one] at h1
    exact h1
  exact hCB.trans hpow

private lemma burgess_main_term_le
    {d H A B Aset C2 Clog Cpf P : ℝ} {r : ℕ} {δ η ε0 : ℝ}
    (hr : 2 ≤ r) (_hδ : 0 < δ)
    (hd : 1 ≤ d) (hH : d ^ (1 / 4 + δ) ≤ H) (hA : 1 ≤ A) (hB : 1 ≤ B) (hAset : 1 ≤ Aset)
    (hC2 : 0 < C2) (hClog : 0 < Clog) (hCpf : 0 < Cpf) (hP_nn : 0 ≤ P)
    (hB_low : (1 / 2 : ℝ) * d ^ (1 / (2 * (r : ℝ))) ≤ B)
    (hB_up : B ≤ d ^ (1 / (2 * (r : ℝ))))
    (hA_low : (1 / 2 : ℝ) * H * d ^ (-η) / B ≤ A)
    (hAset_low : A / (2 * C2 * d ^ ε0) ≤ Aset)
    (hlog_up : Real.log A + 1 ≤ Clog * d ^ ε0)
    (hP_up : P ≤ Cpf * d ^ ε0) :
    (Aset * B)⁻¹ *
      ((Aset * H) ^ (1 - 1 / (r : ℝ)) *
       (2 * A * H * (Real.log A + 1) ^ 2) ^ (1 / (2 * (r : ℝ))) *
       ((2 : ℝ) ^ (2 * r) * P * (d * B ^ r + Real.sqrt d * B ^ (2 * r))) ^ (1 / (2 * (r : ℝ)))) ≤
    (4 * (2 * C2) ^ (1 / (r : ℝ)) * (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
      (2 : ℝ) ^ (1 / (2 * (r : ℝ)))) *
      H * d ^ (1 / (4 * (r : ℝ) ^ 2) - δ / (r : ℝ) + η / (2 * (r : ℝ)) +
          5 * ε0 / (2 * (r : ℝ))) := by
  have hd_pos : 0 < d := by linarith
  have hH_pos : 0 < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hH
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hAset_pos : 0 < Aset := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have hinv_2r : 0 < 1 / (2 * (r : ℝ)) := by positivity
  have hinv_r : 0 < 1 / (r : ℝ) := by positivity
  -- Bound d * B^r + √d * B^(2r) ≤ 2 * d^(3/2)
  have hBr_le : B ^ r ≤ d ^ (1 / 2 : ℝ) := by
    calc
      B ^ r ≤ (d ^ (1 / (2 * (r : ℝ)))) ^ r := pow_le_pow_left₀ (by linarith) hB_up r
      _ = d ^ ((1 / (2 * (r : ℝ))) * (r : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]
      _ = d ^ (1 / 2 : ℝ) := by congr 1; field_simp
  have hB2r_le : B ^ (2 * r) ≤ d := by
    calc
      B ^ (2 * r) ≤ (d ^ (1 / (2 * (r : ℝ)))) ^ (2 * r) :=
          pow_le_pow_left₀ (by linarith) hB_up (2 * r)
      _ = d ^ ((1 / (2 * (r : ℝ))) * ((2 * r : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]
      _ = d := by
            have : (1 / (2 * (r : ℝ))) * ((2 * r : ℕ) : ℝ) = 1 := by push_cast; field_simp
            rw [this, Real.rpow_one]
  have hsqd : Real.sqrt d = d ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow d
  have hmoment_le : d * B ^ r + Real.sqrt d * B ^ (2 * r) ≤ 2 * d ^ (3 / 2 : ℝ) := by
    have hd32 : d * d ^ (1 / 2 : ℝ) = d ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one d]
      rw [← Real.rpow_add hd_pos]
      norm_num
    have h1 : d * B ^ r ≤ d ^ (3 / 2 : ℝ) := by
      calc d * B ^ r ≤ d * d ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hBr_le (le_of_lt hd_pos)
        _ = d ^ (3 / 2 : ℝ) := hd32
    have h2 : Real.sqrt d * B ^ (2 * r) ≤ d ^ (3 / 2 : ℝ) := by
      rw [hsqd]
      calc d ^ (1 / 2 : ℝ) * B ^ (2 * r) ≤ d ^ (1 / 2 : ℝ) * d :=
            mul_le_mul_of_nonneg_left hB2r_le (Real.rpow_nonneg (le_of_lt hd_pos) _)
        _ = d * d ^ (1 / 2 : ℝ) := mul_comm _ _
        _ = d ^ (3 / 2 : ℝ) := hd32
    linarith
  -- Bound the two 1/(2r) factors
  have hfac2 : (2 * A * H * (Real.log A + 1) ^ 2) ^ (1 / (2 * (r : ℝ))) ≤
      (2 * Clog ^ 2) ^ (1 / (2 * (r : ℝ))) *
        (A ^ (1 / (2 * (r : ℝ))) * H ^ (1 / (2 * (r : ℝ))) * d ^ (ε0 / (r : ℝ))) := by
    have hlog_nn : 0 ≤ Real.log A + 1 := by linarith [Real.log_nonneg hA]
    have hsq : (Real.log A + 1) ^ 2 ≤ Clog ^ 2 * d ^ (2 * ε0) := by
      calc (Real.log A + 1) ^ 2 ≤ (Clog * d ^ ε0) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_up 2
        _ = Clog ^ 2 * (d ^ ε0) ^ 2 := mul_pow _ _ _
        _ = Clog ^ 2 * d ^ (2 * ε0) := by
            rw [← Real.rpow_natCast (d ^ ε0) 2, ← Real.rpow_mul (le_of_lt hd_pos)]
            congr 2; push_cast; ring
    have hle : 2 * A * H * (Real.log A + 1) ^ 2 ≤ (2 * Clog ^ 2) * (A * H * d ^ (2 * ε0)) := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * A * H)
      linarith
    calc
      (2 * A * H * (Real.log A + 1) ^ 2) ^ (1 / (2 * (r : ℝ)))
          ≤ ((2 * Clog ^ 2) * (A * H * d ^ (2 * ε0))) ^ (1 / (2 * (r : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hle (le_of_lt hinv_2r)
      _ = (2 * Clog ^ 2) ^ (1 / (2 * (r : ℝ))) *
            (A ^ (1 / (2 * (r : ℝ))) * H ^ (1 / (2 * (r : ℝ))) * (d ^ (2 *
                ε0)) ^ (1 / (2 * (r : ℝ)))) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            congr 1
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hd_pos) _),
                Real.mul_rpow (le_of_lt hA_pos) (le_of_lt hH_pos)]
      _ = (2 * Clog ^ 2) ^ (1 / (2 * (r : ℝ))) *
            (A ^ (1 / (2 * (r : ℝ))) * H ^ (1 / (2 * (r : ℝ))) * d ^ (ε0 / (r : ℝ))) := by
            rw [← Real.rpow_mul (le_of_lt hd_pos)]
            congr 3; field_simp
  have hfac3 : ((2 : ℝ) ^ (2 * r) * P * (d * B ^ r +
      Real.sqrt d * B ^ (2 * r))) ^ (1 / (2 * (r : ℝ))) ≤
      ((2 : ℝ) * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
        (d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ)))) := by
    have hle : (2 : ℝ) ^ (2 * r) * P * (d * B ^ r + Real.sqrt d * B ^ (2 * r)) ≤
        ((2 : ℝ) * (2 : ℝ) ^ (2 * r) * Cpf) * (d ^ ε0 * d ^ (3 / 2 : ℝ)) := by
      have h1 : (2 : ℝ) ^ (2 * r) * P ≤ (2 : ℝ) ^ (2 * r) * (Cpf * d ^ ε0) :=
        mul_le_mul_of_nonneg_left hP_up (by positivity)
      have h2 := mul_le_mul h1 hmoment_le (by positivity) (by positivity)
      linarith
    calc
      ((2 : ℝ) ^ (2 * r) * P * (d * B ^ r + Real.sqrt d * B ^ (2 * r))) ^ (1 / (2 * (r : ℝ)))
          ≤ (((2 : ℝ) * (2 : ℝ) ^ (2 * r) * Cpf) * (d ^ ε0 *
              d ^ (3 / 2 : ℝ))) ^ (1 / (2 * (r : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hle (le_of_lt hinv_2r)
      _ = ((2 : ℝ) * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
            ((d ^ ε0) ^ (1 / (2 * (r : ℝ))) * (d ^ (3 / 2 : ℝ)) ^ (1 / (2 * (r : ℝ)))) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (Real.rpow_nonneg (le_of_lt hd_pos) _)
                    (Real.rpow_nonneg (le_of_lt hd_pos) _)]
      _ = ((2 : ℝ) * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
            (d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ)))) := by
            rw [← Real.rpow_mul (le_of_lt hd_pos), ← Real.rpow_mul (le_of_lt hd_pos)]
            congr 2
            · congr 1; ring
            · congr 1; ring
  -- Bound Aset^(-1/r), B^(-1), A^(-1/(2r)), H^(-1/r)
  have hAset_inv : Aset ^ (-(1 / (r : ℝ))) ≤ (2 * C2) ^ (1 / (r : ℝ)) *
      d ^ (ε0 / (r : ℝ)) * A ^ (-(1 / (r : ℝ))) := by
    have h1 : Aset ^ (-(1 / (r : ℝ))) ≤ (A / (2 * C2 * d ^ ε0)) ^ (-(1 / (r : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hAset_low (by linarith)
    have h2 : (A / (2 * C2 * d ^ ε0)) ^ (-(1 / (r : ℝ))) =
        (2 * C2) ^ (1 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) * A ^ (-(1 / (r : ℝ))) := by
      have hpow_eps : (d ^ ε0) ^ (1 / (r : ℝ)) = d ^ (ε0 / (r : ℝ)) := by
        rw [← Real.rpow_mul (le_of_lt hd_pos)]; congr 1; ring
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
          Real.div_rpow (by positivity) (le_of_lt hA_pos),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hd_pos) _),
          hpow_eps, Real.rpow_neg (le_of_lt hA_pos), div_eq_mul_inv]
    rwa [h2] at h1
  have hB_inv : B⁻¹ ≤ 2 * d ^ (-(1 / (2 * (r : ℝ)))) := by
    have h1 : B⁻¹ ≤ ((1 / 2 : ℝ) * d ^ (1 / (2 * (r : ℝ))))⁻¹ :=
      inv_anti₀ (by positivity) hB_low
    rw [mul_inv, ← Real.rpow_neg (le_of_lt hd_pos)] at h1
    have hhalf : ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 := by norm_num
    rw [hhalf] at h1
    exact h1
  have hA_low2 : (1 / 2 : ℝ) * H * d ^ (-η - 1 / (2 * (r : ℝ))) ≤ A := by
    have h1 : (1 / 2 : ℝ) * H * d ^ (-η) / d ^ (1 / (2 * (r : ℝ))) ≤ (1 / 2 : ℝ) * H *
        d ^ (-η) / B :=
      div_le_div_of_nonneg_left (by positivity) hB_pos hB_up
    have h2 : (1 / 2 : ℝ) * H * d ^ (-η) / d ^ (1 / (2 * (r : ℝ))) =
        (1 / 2 : ℝ) * H * d ^ (-η - 1 / (2 * (r : ℝ))) := by
      rw [mul_div_assoc, ← Real.rpow_sub hd_pos]
    exact (h2 ▸ h1).trans hA_low
  have hA_inv : A ^ (-(1 / (2 * (r : ℝ)))) ≤
      (2 : ℝ) ^ (1 / (2 * (r : ℝ))) * H ^ (-(1 / (2 * (r : ℝ)))) *
        d ^ (η / (2 * (r : ℝ)) + 1 / (4 * (r : ℝ) ^ 2)) := by
    have h1 : A ^ (-(1 / (2 * (r : ℝ)))) ≤ ((1 / 2 : ℝ) * H * d ^ (-η - 1 / (2 *
        (r : ℝ)))) ^ (-(1 / (2 * (r : ℝ)))) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hA_low2 (by linarith)
    have h2 : ((1 / 2 : ℝ) * H * d ^ (-η - 1 / (2 * (r : ℝ)))) ^ (-(1 / (2 * (r : ℝ)))) =
        (2 : ℝ) ^ (1 / (2 * (r : ℝ))) * H ^ (-(1 / (2 * (r : ℝ)))) *
          d ^ (η / (2 * (r : ℝ)) + 1 / (4 * (r : ℝ) ^ 2)) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hd_pos) _),
          Real.mul_rpow (by norm_num) (le_of_lt hH_pos),
          ← Real.rpow_mul (le_of_lt hd_pos)]
      have hhalf : ((1 / 2 : ℝ) : ℝ) ^ (-(1 / (2 * (r : ℝ)))) = (2 : ℝ) ^ (1 / (2 * (r : ℝ))) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      have hexp : (-η - 1 / (2 * (r : ℝ))) * (-(1 / (2 * (r : ℝ)))) =
          η / (2 * (r : ℝ)) + 1 / (4 * (r : ℝ) ^ 2) := by
        field_simp
        ring
      rw [hhalf, hexp]
    rwa [h2] at h1
  have hH_inv : H ^ (-(1 / (r : ℝ))) ≤ d ^ (-(1 / (4 * (r : ℝ))) - δ / (r : ℝ)) := by
    have h1 : H ^ (-(1 / (r : ℝ))) ≤ (d ^ (1 / 4 + δ)) ^ (-(1 / (r : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd_pos _) hH (by linarith)
    rw [← Real.rpow_mul (le_of_lt hd_pos)] at h1
    convert h1 using 2
    field_simp
    ring
  -- Assemble the full product
  have hlhs_rew : (Aset * B)⁻¹ * (Aset * H) ^ (1 - 1 / (r : ℝ)) =
      B⁻¹ * Aset ^ (-(1 / (r : ℝ))) * H ^ (1 - 1 / (r : ℝ)) := by
    rw [mul_inv, Real.mul_rpow (le_of_lt hAset_pos) (le_of_lt hH_pos)]
    have hAset_comb : Aset⁻¹ * Aset ^ (1 - 1 / (r : ℝ)) = Aset ^ (-(1 / (r : ℝ))) := by
      rw [← Real.rpow_neg_one Aset, ← Real.rpow_add hAset_pos]
      congr 1; ring
    calc
      Aset⁻¹ * B⁻¹ * (Aset ^ (1 - 1 / (r : ℝ)) * H ^ (1 - 1 / (r : ℝ)))
          = B⁻¹ * (Aset⁻¹ * Aset ^ (1 - 1 / (r : ℝ))) * H ^ (1 - 1 / (r : ℝ)) := by ring
      _ = B⁻¹ * Aset ^ (-(1 / (r : ℝ))) * H ^ (1 - 1 / (r : ℝ)) := by rw [hAset_comb]
  have hconst_comb : (2 * Clog ^ 2) ^ (1 / (2 * (r : ℝ))) *
      ((2 : ℝ) * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) =
      (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  have hA_comb : A ^ (-(1 / (r : ℝ))) * A ^ (1 / (2 * (r : ℝ))) = A ^ (-(1 / (2 * (r : ℝ)))) := by
    rw [← Real.rpow_add hA_pos]; congr 1; field_simp; ring
  have hH_comb : H ^ (1 - 1 / (r : ℝ)) * H ^ (1 / (2 * (r : ℝ))) * H ^ (-(1 / (2 * (r : ℝ)))) =
      H * H ^ (-(1 / (r : ℝ))) := by
    rw [← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]
    conv_rhs => arg 1; rw [← Real.rpow_one H]
    rw [← Real.rpow_add hH_pos]
    congr 1; ring
  have hd_comb :
      d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) *
      d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ))) *
      d ^ (η / (2 * (r : ℝ)) + 1 / (4 * (r : ℝ) ^ 2)) *
      d ^ (-(1 / (4 * (r : ℝ))) - δ / (r : ℝ)) =
      d ^ (1 / (4 * (r : ℝ) ^ 2) - δ / (r : ℝ) + η / (2 * (r : ℝ)) + 5 * ε0 / (2 * (r : ℝ))) := by
    simp only [← Real.rpow_add hd_pos]
    congr 1
    field_simp
    ring
  have hstep1 : (Aset * B)⁻¹ *
      ((Aset * H) ^ (1 - 1 / (r : ℝ)) *
       (2 * A * H * (Real.log A + 1) ^ 2) ^ (1 / (2 * (r : ℝ))) *
       ((2 : ℝ) ^ (2 * r) * P * (d * B ^ r + Real.sqrt d * B ^ (2 * r))) ^ (1 / (2 * (r : ℝ)))) ≤
      (B⁻¹ * Aset ^ (-(1 / (r : ℝ))) * H ^ (1 - 1 / (r : ℝ))) *
      ((4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
        (A ^ (1 / (2 * (r : ℝ))) * H ^ (1 / (2 * (r : ℝ))) * d ^ (ε0 / (r : ℝ)) *
         d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ))))) := by
    have hprod23 :
        (2 * A * H * (Real.log A + 1) ^ 2) ^ (1 / (2 * (r : ℝ))) *
        ((2 : ℝ) ^ (2 * r) * P * (d * B ^ r + Real.sqrt d * B ^ (2 * r))) ^ (1 / (2 * (r : ℝ))) ≤
        (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
        (A ^ (1 / (2 * (r : ℝ))) * H ^ (1 / (2 * (r : ℝ))) * d ^ (ε0 / (r : ℝ)) *
         d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ)))) := by
      have hmul := mul_le_mul hfac2 hfac3 (Real.rpow_nonneg (by positivity) _) (by positivity)
      calc
        _ ≤ _ := hmul
        _ = ((2 * Clog ^ 2) ^ (1 / (2 * (r : ℝ))) *
              ((2 : ℝ) * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ)))) *
            (A ^ (1 / (2 * (r : ℝ))) * H ^ (1 / (2 * (r : ℝ))) * d ^ (ε0 / (r : ℝ)) *
             d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ)))) := by ring
        _ = _ := by rw [hconst_comb]
    have hlhs_assoc : (Aset * B)⁻¹ *
        ((Aset * H) ^ (1 - 1 / (r : ℝ)) *
         (2 * A * H * (Real.log A + 1) ^ 2) ^ (1 / (2 * (r : ℝ))) *
         ((2 : ℝ) ^ (2 * r) * P * (d * B ^ r + Real.sqrt d * B ^ (2 * r))) ^ (1 / (2 * (r : ℝ)))) =
        ((Aset * B)⁻¹ * (Aset * H) ^ (1 - 1 / (r : ℝ))) *
        ((2 * A * H * (Real.log A + 1) ^ 2) ^ (1 / (2 * (r : ℝ))) *
         ((2 : ℝ) ^ (2 * r) * P * (d * B ^ r + Real.sqrt d * B ^ (2 * r))) ^ (1 / (2 *
             (r : ℝ)))) := by ring
    rw [hlhs_assoc, hlhs_rew]
    exact mul_le_mul_of_nonneg_left hprod23 (by positivity)
  have hstep2 :
      (B⁻¹ * Aset ^ (-(1 / (r : ℝ))) * H ^ (1 - 1 / (r : ℝ))) *
      ((4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
        (A ^ (1 / (2 * (r : ℝ))) * H ^ (1 / (2 * (r : ℝ))) * d ^ (ε0 / (r : ℝ)) *
         d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ))))) ≤
      (2 * (2 * C2) ^ (1 / (r : ℝ)) * (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) *
          Cpf) ^ (1 / (2 * (r : ℝ)))) *
      (A ^ (-(1 / (2 * (r : ℝ)))) * H ^ (1 - 1 / (r : ℝ)) * H ^ (1 / (2 * (r : ℝ))) *
        d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) *
        d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ)))) := by
    have hBA : B⁻¹ * Aset ^ (-(1 / (r : ℝ))) ≤
        (2 * d ^ (-(1 / (2 * (r : ℝ))))) *
        ((2 * C2) ^ (1 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) * A ^ (-(1 / (r : ℝ)))) :=
      mul_le_mul hB_inv hAset_inv (Real.rpow_nonneg (le_of_lt hAset_pos) _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hBA
      (by positivity : 0 ≤ H ^ (1 - 1 / (r : ℝ)) *
        ((4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
          (A ^ (1 / (2 * (r : ℝ))) * H ^ (1 / (2 * (r : ℝ))) * d ^ (ε0 / (r : ℝ)) *
           d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ))))))
    calc
      _ = (B⁻¹ * Aset ^ (-(1 / (r : ℝ)))) *
          (H ^ (1 - 1 / (r : ℝ)) *
            ((4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
              (A ^ (1 / (2 * (r : ℝ))) * H ^ (1 / (2 * (r : ℝ))) * d ^ (ε0 / (r : ℝ)) *
               d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ)))))) := by ring
      _ ≤ _ := hmul
      _ = (2 * (2 * C2) ^ (1 / (r : ℝ)) * (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) *
          Cpf) ^ (1 / (2 * (r : ℝ)))) *
          ((A ^ (-(1 / (r : ℝ))) * A ^ (1 / (2 * (r : ℝ)))) * H ^ (1 - 1 / (r : ℝ)) *
              H ^ (1 / (2 * (r : ℝ))) *
            d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) *
            d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ)))) := by ring
      _ = _ := by rw [hA_comb]
  have hstep3 :
      (2 * (2 * C2) ^ (1 / (r : ℝ)) * (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) *
          Cpf) ^ (1 / (2 * (r : ℝ)))) *
      (A ^ (-(1 / (2 * (r : ℝ)))) * H ^ (1 - 1 / (r : ℝ)) * H ^ (1 / (2 * (r : ℝ))) *
        d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) *
        d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ)))) ≤
      (4 * (2 * C2) ^ (1 / (r : ℝ)) * (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) *
          Cpf) ^ (1 / (2 * (r : ℝ))) *
        (2 : ℝ) ^ (1 / (2 * (r : ℝ)))) *
        H * d ^ (1 / (4 * (r : ℝ) ^ 2) - δ / (r : ℝ) + η / (2 * (r : ℝ)) +
            5 * ε0 / (2 * (r : ℝ))) := by
    have hmulA := mul_le_mul_of_nonneg_right hA_inv
      (by positivity : 0 ≤ H ^ (1 - 1 / (r : ℝ)) * H ^ (1 / (2 * (r : ℝ))) *
        d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) *
        d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ))))
    have h1 : A ^ (-(1 / (2 * (r : ℝ)))) * H ^ (1 - 1 / (r : ℝ)) * H ^ (1 / (2 * (r : ℝ))) *
        d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) *
        d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ))) ≤
        (2 : ℝ) ^ (1 / (2 * (r : ℝ))) * H * H ^ (-(1 / (r : ℝ))) *
        (d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) *
         d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ))) *
         d ^ (η / (2 * (r : ℝ)) + 1 / (4 * (r : ℝ) ^ 2))) := by
      calc
        _ = A ^ (-(1 / (2 * (r : ℝ)))) * (H ^ (1 - 1 / (r : ℝ)) * H ^ (1 / (2 * (r : ℝ))) *
            d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) *
            d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ)))) := by ring
        _ ≤ _ := hmulA
        _ = (2 : ℝ) ^ (1 / (2 * (r : ℝ))) *
            (H ^ (1 - 1 / (r : ℝ)) * H ^ (1 / (2 * (r : ℝ))) * H ^ (-(1 / (2 * (r : ℝ))))) *
            (d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) *
             d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ))) *
             d ^ (η / (2 * (r : ℝ)) + 1 / (4 * (r : ℝ) ^ 2))) := by ring
        _ = _ := by rw [hH_comb]; ring
    have h2 : (2 : ℝ) ^ (1 / (2 * (r : ℝ))) * H * H ^ (-(1 / (r : ℝ))) *
        (d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) *
         d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ))) *
         d ^ (η / (2 * (r : ℝ)) + 1 / (4 * (r : ℝ) ^ 2))) ≤
        (2 : ℝ) ^ (1 / (2 * (r : ℝ))) * H *
        d ^ (1 / (4 * (r : ℝ) ^ 2) - δ / (r : ℝ) + η / (2 * (r : ℝ)) + 5 * ε0 / (2 * (r : ℝ))) := by
      have hmulH := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hH_inv
          (by positivity : 0 ≤ d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) *
              d ^ (ε0 / (r : ℝ)) *
            d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ))) *
            d ^ (η / (2 * (r : ℝ)) + 1 / (4 * (r : ℝ) ^ 2))))
        (by positivity : 0 ≤ (2 : ℝ) ^ (1 / (2 * (r : ℝ))) * H)
      calc
        _ = ((2 : ℝ) ^ (1 / (2 * (r : ℝ))) * H) *
            (H ^ (-(1 / (r : ℝ))) *
              (d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) *
               d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ))) *
               d ^ (η / (2 * (r : ℝ)) + 1 / (4 * (r : ℝ) ^ 2)))) := by ring
        _ ≤ _ := hmulH
        _ = (2 : ℝ) ^ (1 / (2 * (r : ℝ))) * H *
            (d ^ (-(1 / (2 * (r : ℝ)))) * d ^ (ε0 / (r : ℝ)) * d ^ (ε0 / (r : ℝ)) *
             d ^ (ε0 / (2 * (r : ℝ))) * d ^ (3 / (4 * (r : ℝ))) *
             d ^ (η / (2 * (r : ℝ)) + 1 / (4 * (r : ℝ) ^ 2)) *
             d ^ (-(1 / (4 * (r : ℝ))) - δ / (r : ℝ))) := by ring
        _ = _ := by rw [hd_comb]
    have h12 := h1.trans h2
    have hmul_c := mul_le_mul_of_nonneg_left h12
      (by positivity : 0 ≤ 2 * (2 * C2) ^ (1 / (r : ℝ)) *
        (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))))
    have h2le4 : (2 : ℝ) * (2 * C2) ^ (1 / (r : ℝ)) *
        (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
        (2 : ℝ) ^ (1 / (2 * (r : ℝ))) ≤
        4 * (2 * C2) ^ (1 / (r : ℝ)) *
        (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
        (2 : ℝ) ^ (1 / (2 * (r : ℝ))) := by
      have hnn : 0 ≤ (2 * C2) ^ (1 / (r : ℝ)) *
          (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
          (2 : ℝ) ^ (1 / (2 * (r : ℝ))) := by positivity
      linarith
    calc
      _ ≤ _ := hmul_c
      _ = ((2 : ℝ) * (2 * C2) ^ (1 / (r : ℝ)) *
            (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
            (2 : ℝ) ^ (1 / (2 * (r : ℝ)))) *
          (H * d ^ (1 / (4 * (r : ℝ) ^ 2) - δ / (r : ℝ) + η / (2 * (r : ℝ)) + 5 *
              ε0 / (2 * (r : ℝ)))) := by ring
      _ ≤ _ := by
          rw [mul_assoc _ H]
          exact mul_le_mul_of_nonneg_right h2le4 (by positivity)
  exact hstep1.trans (hstep2.trans hstep3)

/-- Power saving on intervals with exponent between `1/4 + δ` and `3/8`. -/
theorem burgess_squarefree_saving (hWeil : QuadraticWeilHyp) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ D0 : ℕ, 1 ≤ D0 ∧
      ∀ (d : ℕ), D0 ≤ d → Squarefree d → Odd d →
        ∀ (M : ℤ) (H : ℕ),
          (d : ℝ) ^ (1 / 4 + δ) ≤ (H : ℝ) → (H : ℝ) ≤ (d : ℝ) ^ (3 / 8 : ℝ) →
          |shiftedCharSum d M H| ≤ (H : ℝ) * (d : ℝ) ^ (-η) := by
  let δ' : ℝ := min δ (1 / 16)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  let r : ℕ := max 3 (Nat.ceil (1 / (2 * δ')))
  have hr3 : 3 ≤ r := le_max_left _ _
  have hr2 : 2 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hrδ : (1 / 2 : ℝ) ≤ (r : ℝ) * δ' := by
    have h1 : 1 / (2 * δ') ≤ (Nat.ceil (1 / (2 * δ')) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / (2 * δ')) : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right 3 _
    have h3 : 1 / (2 * δ') ≤ (r : ℝ) := h1.trans h2
    have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hδ')
    have heq : 1 / (2 * δ') * δ' = 1 / 2 := by field_simp
    rwa [heq] at h4
  let η0 : ℝ := 1 / (8 * (r : ℝ))
  let ε0 : ℝ := 1 / (40 * (r : ℝ))
  let η : ℝ := 1 / (16 * (r : ℝ) ^ 2)
  have hη_pos : 0 < η := by positivity
  have hε0_pos : 0 < ε0 := by positivity
  obtain ⟨C2, hC2, hpf2⟩ := primeFactors_pow_le 2 (by norm_num) hε0_pos
  have hKpf : (1 : ℝ) ≤ (4 * r * (2 * r + 1) ^ (2 * r) : ℝ) := by
    have : (1 : ℕ) ≤ 4 * r * (2 * r + 1) ^ (2 * r) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    exact_mod_cast this
  obtain ⟨Cpf, hCpf, hpf_big⟩ := primeFactors_pow_le (4 * r * (2 * r + 1) ^ (2 *
      r) : ℝ) hKpf hε0_pos
  obtain ⟨Clog, hClog, hlog_bound⟩ := log_add_one_le_mul_rpow hε0_pos
  obtain ⟨Cmain, hCmain_pos, hCmain_eq⟩ : ∃ C : ℝ, 0 < C ∧
      C = 4 * (2 * C2) ^ (1 / (r : ℝ)) *
        (4 * Clog ^ 2 * (2 : ℝ) ^ (2 * r) * Cpf) ^ (1 / (2 * (r : ℝ))) *
            (2 : ℝ) ^ (1 / (2 * (r : ℝ))) :=
    ⟨_, by positivity, rfl⟩
  -- Thresholds for large d
  obtain ⟨N1, _, hN1⟩ := eventually_le_rpow (C := 2) (α := 1 / (2 * (r : ℝ))) (by positivity)
  obtain ⟨N2, _, hN2⟩ := eventually_le_rpow (C := 2) (α := (1 / 24 : ℝ)) (by norm_num)
  obtain ⟨N3, _, hN3⟩ := eventually_le_rpow (C := 4 * C2 ^ 2) (α := (1 / 24 : ℝ) - 2 * ε0) (by
    have hr3R : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    have : 2 * ε0 ≤ 1 / 60 := by
      dsimp only [ε0]
      rw [show 2 * (1 / (40 * (r : ℝ))) = 1 / (20 * (r : ℝ)) by ring]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith)
  obtain ⟨N4, _, hN4⟩ := eventually_le_rpow (C := 2 * Cmain + 4) (α := η) hη_pos
  let D0 : ℕ := max (max (max N1 N2) (max N3 N4)) 17
  refine ⟨η, hη_pos, D0, by omega, fun d hd_ge hd_sqf hd_odd M H hH_low hH_up ↦ ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hdR1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hH_low' : (d : ℝ) ^ (1 / 4 + δ') ≤ (H : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hdR1 (by linarith)).trans hH_low
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ (H : ℝ) := (Real.one_le_rpow hdR1 (by linarith)).trans hH_low'
    exact_mod_cast this
  let B : ℕ := Nat.floor ((d : ℝ) ^ (1 / (2 * (r : ℝ))))
  have hB_up : (B : ℝ) ≤ (d : ℝ) ^ (1 / (2 * (r : ℝ))) := Nat.floor_le (by positivity)
  have hB_ge2 : (2 : ℝ) ≤ (d : ℝ) ^ (1 / (2 * (r : ℝ))) := hN1 d (by omega)
  have hB_low : (1 / 2 : ℝ) * (d : ℝ) ^ (1 / (2 * (r : ℝ))) ≤ (B : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((d : ℝ) ^ (1 / (2 * (r : ℝ))))
    linarith
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this
  let A : ℕ := Nat.floor ((H : ℝ) * (d : ℝ) ^ (-η0) / (B : ℝ))
  have hA_up : (A : ℝ) ≤ (H : ℝ) * (d : ℝ) ^ (-η0) / (B : ℝ) := Nat.floor_le (by positivity)
  have hA_target_ge : (d : ℝ) ^ (1 / 24 : ℝ) ≤ (H : ℝ) * (d : ℝ) ^ (-η0) / (B : ℝ) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have h1 : (d : ℝ) ^ (1 / 4 + δ') * (d : ℝ) ^ (-η0) / (d : ℝ) ^ (1 / (2 * (r : ℝ))) ≤
        (H : ℝ) * (d : ℝ) ^ (-η0) / (B : ℝ) := by
      have hn : (d : ℝ) ^ (1 / 4 + δ') * (d : ℝ) ^ (-η0) ≤ (H : ℝ) * (d : ℝ) ^ (-η0) :=
        mul_le_mul_of_nonneg_right hH_low' (by positivity)
      exact (div_le_div_of_nonneg_right hn (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) hB_pos hB_up)
    have h2 : (d : ℝ) ^ (1 / 4 + δ') * (d : ℝ) ^ (-η0) / (d : ℝ) ^ (1 / (2 * (r : ℝ))) =
        (d : ℝ) ^ (1 / 4 + δ' - η0 - 1 / (2 * (r : ℝ))) := by
      rw [← Real.rpow_add hd_pos, ← Real.rpow_sub hd_pos, ← sub_eq_add_neg]
    have hexp : (1 / 24 : ℝ) ≤ 1 / 4 + δ' - η0 - 1 / (2 * (r : ℝ)) := by
      have hr3R : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      have h1 : η0 + 1 / (2 * (r : ℝ)) = 5 / (8 * (r : ℝ)) := by dsimp only [η0]; field_simp; ring
      have h2 : 5 / (8 * (r : ℝ)) ≤ 5 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hdR1 hexp).trans (h2 ▸ h1)
  have hA_half_eq : (1 / 2 : ℝ) * (H : ℝ) * (d : ℝ) ^ (-η0) / (B : ℝ) =
      (1 / 2 : ℝ) * ((H : ℝ) * (d : ℝ) ^ (-η0) / (B : ℝ)) := by ring
  have hA_low : (1 / 2 : ℝ) * (H : ℝ) * (d : ℝ) ^ (-η0) / (B : ℝ) ≤ (A : ℝ) := by
    have hge2 : (2 : ℝ) ≤ (H : ℝ) * (d : ℝ) ^ (-η0) / (B : ℝ) :=
      (hN2 d (by omega)).trans hA_target_ge
    have hlt : (H : ℝ) * (d : ℝ) ^ (-η0) / (B : ℝ) < (A : ℝ) + 1 :=
      Nat.lt_floor_add_one ((H : ℝ) * (d : ℝ) ^ (-η0) / (B : ℝ))
    linarith only [hA_half_eq, hge2, hlt]
  have hA1 : 1 ≤ A := by
    have hge2 : (2 : ℝ) ≤ (H : ℝ) * (d : ℝ) ^ (-η0) / (B : ℝ) :=
      (hN2 d (by omega)).trans hA_target_ge
    have : (1 : ℝ) ≤ (A : ℝ) := by linarith only [hA_half_eq, hA_low, hge2]
    exact_mod_cast this
  have hA_le_H : A ≤ H := by
    have hη0_pos : 0 < η0 := by positivity
    have hdn : (d : ℝ) ^ (-η0) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hdR1 (by linarith)
    have h1 : (A : ℝ) ≤ (H : ℝ) := by
      calc (A : ℝ) ≤ (H : ℝ) * (d : ℝ) ^ (-η0) / (B : ℝ) := hA_up
        _ ≤ (H : ℝ) * 1 / 1 := by
            refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdn (by positivity))
                (by positivity)).trans ?_
            exact div_le_div_of_nonneg_left (by positivity) zero_lt_one (by exact_mod_cast hB1
                : (1 : ℝ) ≤ (B : ℝ))
        _ = (H : ℝ) := by ring
    exact_mod_cast h1
  have h2AH : 2 * A * H < d := by
    have hR : (2 * (A : ℝ) * (H : ℝ)) < (d : ℝ) := by
      have hH2 : (H : ℝ) * (H : ℝ) ≤ (d : ℝ) ^ (3 / 4 : ℝ) := by
        calc (H : ℝ) * (H : ℝ) ≤ (d : ℝ) ^ (3 / 8 : ℝ) * (d : ℝ) ^ (3 / 8 : ℝ) :=
              mul_le_mul hH_up hH_up (by positivity) (by positivity)
          _ = (d : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hd_pos]; norm_num
      have hd14 : (2 : ℝ) < (d : ℝ) ^ (1 / 4 : ℝ) := by
        have hd17 : (16 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 16 < d)
        have h16 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
          have : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
          rw [← this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h16]
        exact Real.rpow_lt_rpow (by norm_num) hd17 (by norm_num)
      have hAH_le : (A : ℝ) * (H : ℝ) ≤ (H : ℝ) * (H : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hA_le_H) (Nat.cast_nonneg H)
      have h2d34 : 2 * (d : ℝ) ^ (3 / 4 : ℝ) < (d : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hd14 (Real.rpow_pos_of_pos hd_pos (3 / 4 : ℝ))
        rw [← Real.rpow_add hd_pos] at h1
        norm_num at h1
        exact h1
      linarith
    exact_mod_cast hR
  -- Lower bound on Aset.card
  let Aset := (Finset.Icc 1 A).filter fun a ↦ Nat.Coprime a d
  have h2pf : (2 : ℝ) ^ d.primeFactors.card ≤ C2 * (d : ℝ) ^ ε0 := hpf2 d hd1
  have hA_ge_half : (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 24 : ℝ) ≤ (A : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 24 : ℝ) ≤ (1 / 2 : ℝ) * ((H : ℝ) *
        (d : ℝ) ^ (-η0) / (B : ℝ)) :=
      mul_le_mul_of_nonneg_left hA_target_ge (by norm_num)
    linarith only [h1, hA_half_eq, hA_low]
  have hAset_low : (A : ℝ) / (2 * C2 * (d : ℝ) ^ ε0) ≤ (Aset.card : ℝ) := by
    have hge := card_coprime_Icc_ge hd_sqf.ne_zero hd_odd A
    have h1 : (A : ℝ) / (C2 * (d : ℝ) ^ ε0) ≤ (A : ℝ) / (2 : ℝ) ^ d.primeFactors.card :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg A) (by positivity) h2pf
    have h2 : C2 * (d : ℝ) ^ ε0 ≤ (A : ℝ) / (2 * C2 * (d : ℝ) ^ ε0) := by
      rw [le_div_iff₀ (by positivity)]
      have hN3' := hN3 d (by omega)
      have h3 : 4 * C2 ^ 2 * (d : ℝ) ^ (2 * ε0) ≤ (d : ℝ) ^ (1 / 24 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hN3' (Real.rpow_nonneg (le_of_lt hd_pos) (2 * ε0))
        rw [← Real.rpow_add hd_pos] at hmul
        convert hmul using 2
        ring
      have h4 : (2 * C2 * (d : ℝ) ^ ε0) * (C2 * (d : ℝ) ^ ε0) =
          2 * C2 ^ 2 * (d : ℝ) ^ (2 * ε0) := by
        have hsq : (d : ℝ) ^ ε0 * (d : ℝ) ^ ε0 = (d : ℝ) ^ (2 * ε0) := by
          rw [← Real.rpow_add hd_pos]; congr 1; ring
        calc (2 * C2 * (d : ℝ) ^ ε0) * (C2 * (d : ℝ) ^ ε0)
            = 2 * C2 ^ 2 * ((d : ℝ) ^ ε0 * (d : ℝ) ^ ε0) := by ring
          _ = 2 * C2 ^ 2 * (d : ℝ) ^ (2 * ε0) := by rw [hsq]
      linarith
    have hsplit : (A : ℝ) / (C2 * (d : ℝ) ^ ε0) =
        (A : ℝ) / (2 * C2 * (d : ℝ) ^ ε0) + (A : ℝ) / (2 * C2 * (d : ℝ) ^ ε0) := by ring
    linarith
  have hAset1 : 1 ≤ Aset.card := by
    have hpos : (0 : ℝ) < (Aset.card : ℝ) := lt_of_lt_of_le (by positivity) hAset_low
    have hne : Aset.card ≠ 0 := by
      intro h0; rw [h0] at hpos; norm_num at hpos
    omega
  -- Apply burgess_squarefree_explicit
  have hburg := burgess_squarefree_explicit hWeil hd_sqf hd_odd M hr2 hH1 hA1 hB1 hA_le_H h2AH
      hAset1
  -- Bound 2 * A * B ≤ 2 * H * d^(-η0)
  have hterm1 : 2 * (A : ℝ) * (B : ℝ) ≤ 2 * (H : ℝ) * (d : ℝ) ^ (-η0) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have h1 := mul_le_mul_of_nonneg_right hA_up (le_of_lt hB_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hB_pos)] at h1
    linarith
  -- Bound log A + 1 ≤ Clog * d^ε0
  have hlogA : Real.log (A : ℝ) + 1 ≤ Clog * (d : ℝ) ^ ε0 := by
    have hA_le_d : (A : ℝ) ≤ (d : ℝ) := by
      have : (A : ℝ) ≤ (H : ℝ) := by exact_mod_cast hA_le_H
      have hd38 : (d : ℝ) ^ (3 / 8 : ℝ) ≤ (d : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (d : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hdR1 (by norm_num)
      linarith
    exact (hlog_bound (A : ℝ) (by exact_mod_cast hA1)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hA_le_d (le_of_lt hε0_pos))
          (le_of_lt hClog))
  -- Apply burgess_main_term_le
  have hterm2 := burgess_main_term_le hr2 hδ' hdR1 hH_low' (by exact_mod_cast hA1)
    (by exact_mod_cast hB1) (by exact_mod_cast hAset1) hC2 hClog hCpf (by positivity)
    hB_low hB_up hA_low hAset_low hlogA (hpf_big d hd1)
  -- Check exponent ≤ -2 * η
  have hexp_le : 1 / (4 * (r : ℝ) ^ 2) - δ' / (r : ℝ) + η0 / (2 * (r : ℝ)) + 5 *
      ε0 / (2 * (r : ℝ)) ≤
      -(2 * η) := by
    have h1 : δ' / (r : ℝ) ≥ 1 / (2 * (r : ℝ) ^ 2) := by
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) hr_pos]
      have hmul : (1 / 2 : ℝ) * (r : ℝ) ≤ (r : ℝ) * δ' * (r : ℝ) :=
        mul_le_mul_of_nonneg_right hrδ hr_pos.le
      have hmul2 : (r : ℝ) ≤ 2 * ((r : ℝ) * δ' * (r : ℝ)) := by linarith only [hmul]
      have heq : 2 * ((r : ℝ) * δ' * (r : ℝ)) = δ' * (2 * (r : ℝ) ^ 2) := by ring
      linarith only [hmul2, heq]
    have h2 : η0 / (2 * (r : ℝ)) = 1 / (16 * (r : ℝ) ^ 2) := by dsimp only [η0]; field_simp; ring
    have h3 : 5 * ε0 / (2 * (r : ℝ)) = 1 / (16 * (r : ℝ) ^ 2) :=
        by dsimp only [ε0]; field_simp; ring
    have h4 : 2 * η = 1 / (8 * (r : ℝ) ^ 2) := by dsimp only [η]; field_simp; ring
    have h5 : 1 / (4 * (r : ℝ) ^ 2) - 1 / (2 * (r : ℝ) ^ 2) + 1 / (16 * (r : ℝ) ^ 2) +
        1 / (16 * (r : ℝ) ^ 2) = -(1 / (8 * (r : ℝ) ^ 2)) := by field_simp; ring
    linarith only [h1, h2, h3, h4, h5]
  have hη0_ge : 2 * η ≤ η0 := by
    dsimp only [η, η0]
    rw [show 2 * (1 / (16 * (r : ℝ) ^ 2)) = 1 / (8 * (r : ℝ) ^ 2) by ring]
    have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hr2R, hr_pos])
  have hd_pow1 : (d : ℝ) ^ (-η0) ≤ (d : ℝ) ^ (-(2 * η)) :=
    Real.rpow_le_rpow_of_exponent_le hdR1 (by linarith)
  have hd_pow2 : (d : ℝ) ^ (1 / (4 * (r : ℝ) ^ 2) - δ' / (r : ℝ) + η0 / (2 * (r : ℝ)) +
      5 * ε0 / (2 * (r : ℝ))) ≤
      (d : ℝ) ^ (-(2 * η)) :=
    Real.rpow_le_rpow_of_exponent_le hdR1 hexp_le
  have hcomb : |shiftedCharSum d M H| ≤ (2 + Cmain) * (H : ℝ) * (d : ℝ) ^ (-(2 * η)) := by
    have h1 : 2 * (H : ℝ) * (d : ℝ) ^ (-η0) ≤ 2 * (H : ℝ) * (d : ℝ) ^ (-(2 * η)) :=
      mul_le_mul_of_nonneg_left hd_pow1 (by positivity)
    have h2 : Cmain * (H : ℝ) * (d : ℝ) ^ (1 / (4 * (r : ℝ) ^ 2) - δ' / (r : ℝ) +
        η0 / (2 * (r : ℝ)) + 5 * ε0 / (2 * (r : ℝ))) ≤
        Cmain * (H : ℝ) * (d : ℝ) ^ (-(2 * η)) :=
      mul_le_mul_of_nonneg_left hd_pow2 (by positivity)
    rw [← hCmain_eq] at hterm2
    have hburg' : |shiftedCharSum d M H| ≤
        2 * (H : ℝ) * (d : ℝ) ^ (-η0) +
        Cmain * (H : ℝ) * (d : ℝ) ^ (1 / (4 * (r : ℝ) ^ 2) - δ' / (r : ℝ) +
            η0 / (2 * (r : ℝ)) + 5 * ε0 / (2 * (r : ℝ))) :=
      hburg.trans (add_le_add hterm1 hterm2)
    linarith only [hburg', h1, h2]
  have hfinal : (2 + Cmain) * (d : ℝ) ^ (-(2 * η)) ≤ (d : ℝ) ^ (-η) := by
    have hN4' : 2 + Cmain ≤ (d : ℝ) ^ η := by
      have := hN4 d (by omega)
      linarith only [this, hCmain_pos]
    calc
      (2 + Cmain) * (d : ℝ) ^ (-(2 * η)) ≤ (d : ℝ) ^ η * (d : ℝ) ^ (-(2 * η)) :=
        mul_le_mul_of_nonneg_right hN4' (by positivity)
      _ = (d : ℝ) ^ (-η) := by rw [← Real.rpow_add hd_pos]; congr 1; ring
  calc
    |shiftedCharSum d M H| ≤ (2 + Cmain) * (H : ℝ) * (d : ℝ) ^ (-(2 * η)) := hcomb
    _ = (H : ℝ) * ((2 + Cmain) * (d : ℝ) ^ (-(2 * η))) := by ring
    _ ≤ (H : ℝ) * (d : ℝ) ^ (-η) := mul_le_mul_of_nonneg_left hfinal (Nat.cast_nonneg H)

end Zaharescu

end
