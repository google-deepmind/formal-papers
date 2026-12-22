/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Dyadic Binary-Tree Rademacher–Menchov Maximal `L²` Inequality

This file proves the dyadic binary-tree maximal `L²` inequality for orthonormal sequences
`ψ : ℕ → Lp 𝕜 2 μ` over an arbitrary measure space `(D, μ)` (without `[SigmaFinite μ]`) and
scalars `[RCLike 𝕜]`.

Every prefix `[a, a + m)` with `m ≤ 2 ^ K` decomposes into at most one dyadic block per level
`j ≤ K`, and Cauchy–Schwarz across the `K + 1` levels bounds the `L²(μ)` norm squared of the
maximal partial sum by `(K + 1) ^ 2` times the block `ℓ²` energy.

## Main declarations

* `MeasureTheory.lintegral_dyadicMax_sq_le`, `MeasureTheory.eLpNorm_dyadicMax_sq_le`:
  dyadic maximal `L²` inequality for prefixes `m ≤ 2 ^ K` starting at `a`.
* `MeasureTheory.lintegral_IcoMax_sq_le`, `MeasureTheory.eLpNorm_IcoMax_sq_le`,
  `MeasureTheory.lintegral_rangeMax_sq_le`, `MeasureTheory.eLpNorm_rangeMax_sq_le`,
  `MeasureTheory.eLpNorm_rangeMax_sq_le_clog`: finite-block maximal `L²` bounds for arbitrary
  `N ≤ 2 ^ K`.

## Formalization Notes

None.

## References

* Matthieu Dolbeault, David Krieg, Mario Ullrich, *A sharp upper bound for sampling numbers in
  $L_{2}$*, arXiv:2204.12621 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace MeasureTheory

private def dyadicBlock (a K j r : ℕ) : Finset ℕ :=
  Finset.Ico (a + r * 2 ^ (K - j)) (a + (r + 1) * 2 ^ (K - j))

private lemma dyadicBlock_index_lt {K j m : ℕ} (hm : m ≤ 2 ^ K) (hj : j ≤ K)
    (hodd : (m / 2 ^ (K - j)) % 2 = 1) : m / 2 ^ (K - j) - 1 < 2 ^ j := by
  have hdiv : m / 2 ^ (K - j) ≤ 2 ^ j := by
    refine Nat.div_le_of_le_mul ?_
    calc
      m ≤ 2 ^ K := hm
      _ = 2 ^ (j + (K - j)) := by rw [Nat.add_sub_of_le hj]
      _ = 2 ^ (K - j) * 2 ^ j := by rw [pow_add, mul_comm]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have hq1 : m / 2 ^ (K - 0) ≤ 1 := by simpa using hdiv
    omega
  · set q : ℕ := m / 2 ^ (K - j)
    have hpow : 0 < 2 ^ j := pow_pos zero_lt_two j
    have hlt : q < 2 ^ j := lt_of_le_of_ne hdiv (fun heq ↦ by
      have hmod : (2 ^ j) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 hjpos.ne')
      rw [heq] at hodd
      omega)
    omega

private lemma sum_Ico_dyadic_prefix {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (a K m : ℕ) (hm : m ≤ 2 ^ K) :
    ∀ n ≤ K,
      ∑ k ∈ Finset.Ico a (a + (m / 2 ^ (K - n)) * 2 ^ (K - n)), f k =
        ∑ j ∈ Finset.range (n + 1),
          if (m / 2 ^ (K - j)) % 2 = 1 then
            ∑ k ∈ dyadicBlock a K j (m / 2 ^ (K - j) - 1), f k
          else 0 := by
  intro n hn
  induction n with
  | zero =>
    rw [Nat.sub_zero, Finset.range_one, Finset.sum_singleton]
    have hle : m / 2 ^ K ≤ 1 := Nat.div_le_of_le_mul (by simpa only [mul_one] using hm)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hq | hq
    · simp [hq]
    · simp [hq, dyadicBlock]
  | succ n ih =>
    have hnle : n ≤ K := Nat.le_of_succ_le hn
    rw [Finset.sum_range_succ, ← ih hnle]
    have hpow : 2 ^ (K - n) = 2 * 2 ^ (K - (n + 1)) := by
      have hexp : K - n = 1 + (K - (n + 1)) := by omega
      rw [hexp, pow_add, pow_one]
    have hdiv : m / 2 ^ (K - n) = (m / 2 ^ (K - (n + 1))) / 2 := by
      rw [hpow, mul_comm, Nat.div_div_eq_div_mul]
    set q : ℕ := m / 2 ^ (K - (n + 1))
    by_cases hodd : q % 2 = 1
    · have hsub1 : q - 1 = 2 * (q / 2) := by omega
      have hle1 : a ≤ a + (m / 2 ^ (K - n)) * 2 ^ (K - n) := Nat.le_add_right _ _
      have hle2 :
          a + (m / 2 ^ (K - n)) * 2 ^ (K - n) ≤ a + q * 2 ^ (K - (n + 1)) := by
        rw [hdiv, hpow]
        calc
          a + (q / 2) * (2 * 2 ^ (K - (n + 1))) = a + (2 * (q / 2)) * 2 ^ (K - (n + 1)) := by
            ring
          _ ≤ a + q * 2 ^ (K - (n + 1)) := by gcongr; omega
      have hblk :
          dyadicBlock a K (n + 1) (q - 1) =
            Finset.Ico (a + (m / 2 ^ (K - n)) * 2 ^ (K - n)) (a + q * 2 ^ (K - (n + 1))) := by
        dsimp only [dyadicBlock]
        have hq_eq : 2 * (q / 2) + 1 = q := by omega
        rw [hdiv, hpow, hsub1, show 2 * (q / 2) + 1 = q by omega]
        congr 2
        ring
      split_ifs
      rw [hblk]
      exact (Finset.sum_Ico_consecutive f hle1 hle2).symm
    · have hq_eq : q = 2 * (q / 2) := by omega
      have hleft : (m / 2 ^ (K - n)) * 2 ^ (K - n) = q * 2 ^ (K - (n + 1)) := by
        rw [hdiv, hpow]
        calc
          (q / 2) * (2 * 2 ^ (K - (n + 1))) = (2 * (q / 2)) * 2 ^ (K - (n + 1)) := by ring
          _ = q * 2 ^ (K - (n + 1)) := by rw [← hq_eq]
      split_ifs
      rw [hleft, add_zero]

private lemma sum_Ico_dyadic_split {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {a K m : ℕ} (hm : m ≤ 2 ^ K) :
    ∑ k ∈ Finset.Ico a (a + m), f k =
      ∑ j ∈ Finset.range (K + 1),
        if (m / 2 ^ (K - j)) % 2 = 1 then
          ∑ k ∈ dyadicBlock a K j (m / 2 ^ (K - j) - 1), f k
        else 0 := by
  have h := sum_Ico_dyadic_prefix f a K m hm K le_rfl
  simpa only [Nat.sub_self, pow_zero, Nat.div_one, mul_one] using h

private lemma sum_range_dyadicBlock {M : Type*} [AddCommMonoid M] (g : ℕ → M)
    (a K j : ℕ) (hj : j ≤ K) :
    ∑ r ∈ Finset.range (2 ^ j), ∑ k ∈ dyadicBlock a K j r, g k =
      ∑ k ∈ Finset.Ico a (a + 2 ^ K), g k := by
  have hind : ∀ R : ℕ,
      ∑ r ∈ Finset.range R, ∑ k ∈ dyadicBlock a K j r, g k =
        ∑ k ∈ Finset.Ico a (a + R * 2 ^ (K - j)), g k := by
    intro R
    induction R with
    | zero => simp
    | succ R ih =>
      rw [Finset.sum_range_succ, ih, dyadicBlock]
      have h1 : a ≤ a + R * 2 ^ (K - j) := Nat.le_add_right _ _
      have h2 : a + R * 2 ^ (K - j) ≤ a + (R + 1) * 2 ^ (K - j) := by
        gcongr
        exact Nat.le_succ R
      exact Finset.sum_Ico_consecutive g h1 h2
  rw [hind (2 ^ j), ← pow_add, Nat.add_sub_of_le hj]

private lemma enorm_sum_Ico_sq_le_dyadic {𝕜 : Type*} [NormedField 𝕜]
    (v : ℕ → 𝕜) {a K m : ℕ} (hm : m ≤ 2 ^ K) :
    ‖∑ k ∈ Finset.Ico a (a + m), v k‖ₑ ^ 2 ≤
      (K + 1 : ℝ≥0∞) * ∑ j ∈ Finset.range (K + 1), ∑ r ∈ Finset.range (2 ^ j),
        ‖∑ k ∈ dyadicBlock a K j r, v k‖ₑ ^ 2 := by
  let u : ℕ → ℝ := fun j ↦
    if (m / 2 ^ (K - j)) % 2 = 1 then
      ‖∑ k ∈ dyadicBlock a K j (m / 2 ^ (K - j) - 1), v k‖
    else 0
  have hnorm_le : ‖∑ k ∈ Finset.Ico a (a + m), v k‖ ≤ ∑ j ∈ Finset.range (K + 1), u j := by
    rw [sum_Ico_dyadic_split v hm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    dsimp only [u]
    split_ifs <;> simp
  have hcs : (∑ j ∈ Finset.range (K + 1), u j) ^ 2 ≤
      ((K + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (K + 1), u j ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (K + 1)) (f := u)
    simpa only [Finset.card_range, Nat.cast_add, Nat.cast_one] using h
  have hsq_le : ‖∑ k ∈ Finset.Ico a (a + m), v k‖ ^ 2 ≤
      ((K + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (K + 1), ∑ r ∈ Finset.range (2 ^ j),
        ‖∑ k ∈ dyadicBlock a K j r, v k‖ ^ 2 := by
    calc
      ‖∑ k ∈ Finset.Ico a (a + m), v k‖ ^ 2 ≤ (∑ j ∈ Finset.range (K + 1), u j) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ ((K + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (K + 1), u j ^ 2 := hcs
      _ ≤ ((K + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (K + 1), ∑ r ∈ Finset.range (2 ^ j),
            ‖∑ k ∈ dyadicBlock a K j r, v k‖ ^ 2 := by
        gcongr with j hj
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        dsimp only [u]
        split_ifs with hodd
        · exact Finset.single_le_sum (f := fun r ↦ ‖∑ k ∈ dyadicBlock a K j r, v k‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_range.mpr (dyadicBlock_index_lt hm hjK hodd))
        · rw [zero_pow two_ne_zero]
          exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcast := ENNReal.ofReal_le_ofReal hsq_le
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one] at hcast
  refine hcast.trans_eq ?_
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma lintegral_enorm_finset_sum_sq {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) (c : ℕ → 𝕜) (S : Finset ℕ) :
    ∫⁻ x, ‖∑ k ∈ S, c k * (ψ k : D → 𝕜) x‖ₑ ^ 2 ∂μ = ∑ k ∈ S, ‖c k‖ₑ ^ 2 := by
  let f : Lp 𝕜 2 μ := ∑ k ∈ S, c k • ψ k
  have hae : (f : D → 𝕜) =ᵐ[μ] fun x ↦ ∑ k ∈ S, c k * (ψ k : D → 𝕜) x := by
    have hsum : (f : D → 𝕜) =ᵐ[μ] fun x ↦ ∑ k ∈ S, (c k • ψ k : Lp 𝕜 2 μ) x :=
      Lp.coeFn_fun_finsetSum S (fun k ↦ c k • ψ k)
    have hsmul : ∀ᵐ x ∂μ, ∀ k : ℕ, (c k • ψ k : Lp 𝕜 2 μ) x = c k * (ψ k : D → 𝕜) x :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [Lp.coeFn_smul (c k) (ψ k)] with x hx
        simpa only [Pi.smul_apply, smul_eq_mul] using hx
    filter_upwards [hsum, hsmul] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun k _ ↦ hx2 k
  have hlin :
      ∫⁻ x, ‖∑ k ∈ S, c k * (ψ k : D → 𝕜) x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hnorm2 : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ‖f‖ₑ ^ 2 := by
    have hp := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := (f : D → 𝕜))
      (p := (2 : ℝ≥0)) two_ne_zero (Lp.aestronglyMeasurable f)
    have hp' : (eLpNorm (f : D → 𝕜) 2 μ) ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
      simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using hp
    rw [← hp', Lp.eNorm_def]
  have hortho : ‖f‖ ^ 2 = ∑ k ∈ S, ‖c k‖ ^ 2 := by
    have hfam := hψ.orthogonalFamily
    have hns := hfam.norm_sum c S
    simpa only [f, LinearIsometry.toSpanSingleton_apply] using hns
  have hen : ‖f‖ₑ ^ 2 = ∑ k ∈ S, ‖c k‖ₑ ^ 2 := by
    have hof := congrArg ENNReal.ofReal hortho
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hof
    refine hof.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hlin, hnorm2, hen]

private lemma aestronglyMeasurable_finsetSum_mul {D 𝕜 : Type*} [RCLike 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} (ψ : ℕ → Lp 𝕜 2 μ) (c : ℕ → 𝕜) (S : Finset ℕ) :
    AEStronglyMeasurable (fun x ↦ ∑ k ∈ S, c k * (ψ k : D → 𝕜) x) μ :=
  Finset.aestronglyMeasurable_fun_sum S fun k _ ↦ (Lp.aestronglyMeasurable (ψ k)).const_mul (c k)

private lemma iSup_le_eq_finsetSup {α : Type*} [CompleteLattice α] (N : ℕ) (f : ℕ → α) :
    (⨆ m ≤ N, f m) = (Finset.range (N + 1)).sup f := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun m hm ↦ ?_
    exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  · refine Finset.sup_le fun m hm ↦ ?_
    exact le_iSup₂ (f := fun m (_ : m ≤ N) ↦ f m) m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))

private lemma finsetSup_sq_eq {s : Finset ℕ} (f : ℕ → ℝ≥0∞) :
    (s.sup f) ^ 2 = s.sup (fun m ↦ f m ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← ih]
    rcases le_total (f a) (s.sup f) with h | h
    · rw [sup_eq_right.mpr h, sup_eq_right.mpr (pow_le_pow_left h 2)]
    · rw [sup_eq_left.mpr h, sup_eq_left.mpr (pow_le_pow_left h 2)]

private lemma iSup_le_real_eq_finsetSup' {N : ℕ} {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    (⨆ m ≤ N, f m) =
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ f := by
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let M : ℝ := (Finset.range (N + 1)).sup' hne f
  have hM_nonneg : 0 ≤ M := by
    rw [← hf0]
    exact Finset.le_sup' f (Finset.mem_range.mpr (Nat.succ_pos N))
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ ⨆ (_ : m ≤ N), f m) := by
    refine ⟨M, ?_⟩
    rintro y ⟨m, rfl⟩
    change (⨆ (_ : m ≤ N), f m) ≤ M
    by_cases hm : m ≤ N
    · rw [ciSup_pos (f := fun _ ↦ f m) hm]
      exact Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    · rw [ciSup_neg (f := fun _ ↦ f m) hm, Real.sSup_empty]
      exact hM_nonneg
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun m ↦ ?_
    by_cases hm : m ≤ N
    · rw [ciSup_pos (f := fun _ ↦ f m) hm]
      exact Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    · rw [ciSup_neg (f := fun _ ↦ f m) hm, Real.sSup_empty]
      exact hM_nonneg
  · refine Finset.sup'_le _ _ fun m hm ↦ ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    calc
      f m = ⨆ (_ : m ≤ N), f m := (ciSup_pos (f := fun _ ↦ f m) hmN).symm
      _ ≤ ⨆ m ≤ N, f m := le_ciSup hbdd m

/-- The finite maximal norm `x ↦ ⨆ m ≤ N, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖`
is `AEStronglyMeasurable` with respect to `μ`. -/
lemma aestronglyMeasurable_iSup_norm_Ico {D 𝕜 : Type*} [RCLike 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} (ψ : ℕ → Lp 𝕜 2 μ) (c : ℕ → 𝕜) (a N : ℕ) :
    AEStronglyMeasurable
      (fun x ↦ ⨆ m ≤ N, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖) μ := by
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  have heq :
      (fun x ↦ ⨆ m ≤ N, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖) =
        fun x ↦ (Finset.range (N + 1)).sup' hne
          (fun m ↦ ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖) := by
    ext x
    exact iSup_le_real_eq_finsetSup' (by simp)
  rw [heq]
  clear heq
  suffices h : ∀ {s : Finset ℕ} (hs : s.Nonempty),
      AEStronglyMeasurable
        (fun x ↦ s.sup' hs (fun m ↦ ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖)) μ from
    h hne
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton m =>
    simpa only [Finset.sup'_singleton] using (aestronglyMeasurable_finsetSum_mul ψ c _).norm
  | cons m s hms hs ih =>
    have heq' :
        (fun x ↦ (Finset.cons m s hms).sup' (Finset.cons_nonempty _)
          (fun k ↦ ‖∑ j ∈ Finset.Ico a (a + k), c j * (ψ j : D → 𝕜) x‖)) =
          (fun x ↦ ‖∑ j ∈ Finset.Ico a (a + m), c j * (ψ j : D → 𝕜) x‖) ⊔
            (fun x ↦ s.sup' hs
              (fun k ↦ ‖∑ j ∈ Finset.Ico a (a + k), c j * (ψ j : D → 𝕜) x‖)) := by
      ext x
      exact Finset.sup'_cons (f := fun k ↦ ‖∑ j ∈ Finset.Ico a (a + k), c j * (ψ j : D → 𝕜) x‖) hs
    rw [heq']
    exact ((aestronglyMeasurable_finsetSum_mul ψ c _).norm).sup ih

/-- Pointwise `enorm` commutes with the finite supremum `⨆ m ≤ N` of partial-sum norms on
`Finset.Ico a (a + m)`. -/
lemma enorm_iSup_norm_Ico {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D} {μ : Measure D}
    (ψ : ℕ → Lp 𝕜 2 μ) (c : ℕ → 𝕜) (a N : ℕ) (x : D) :
    ‖⨆ m ≤ N, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖‖ₑ =
      ⨆ m ≤ N, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖ₑ := by
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  have heq :
      (⨆ m ≤ N, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖) =
        (Finset.range (N + 1)).sup' hne
          (fun m ↦ ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖) :=
    iSup_le_real_eq_finsetSup' (by simp)
  have hnonneg :
      0 ≤ (Finset.range (N + 1)).sup' hne
        (fun m ↦ ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖) := by
    have h0 : 0 ≤ ‖∑ k ∈ Finset.Ico a (a + 0), c k * (ψ k : D → 𝕜) x‖ := norm_nonneg _
    exact h0.trans (Finset.le_sup'
      (fun m ↦ ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖)
      (Finset.mem_range.mpr (Nat.succ_pos N)))
  rw [heq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnonneg, iSup_le_eq_finsetSup]
  clear heq hnonneg
  suffices h : ∀ {s : Finset ℕ} (hs : s.Nonempty),
      ENNReal.ofReal (s.sup' hs (fun m ↦ ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖)) =
        s.sup (fun m ↦ ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖ₑ) from
    h hne
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton m =>
    simp only [Finset.sup'_singleton, Finset.sup_singleton, ofReal_norm]
  | cons m s hms hs ih =>
    rw [Finset.sup'_cons, Finset.sup_cons, ← ih, ENNReal.ofReal_max, ofReal_norm]

/-- **Dyadic Rademacher–Menchov Maximal `L²` Inequality (`lintegral` form):**
for any orthonormal sequence `ψ : ℕ → Lp 𝕜 2 μ`, coefficient sequence `c : ℕ → 𝕜`, and integers
`a K : ℕ`, the maximal partial-sum square over prefixes `m ≤ 2 ^ K` starting at `a` is bounded in
`L²(μ)` by `(K + 1) ^ 2` times the block `ℓ²` energy `∑ k ∈ Finset.Ico a (a + 2 ^ K), ‖c k‖ₑ ^ 2`.
Valid on any measure space `(D, μ)` without `[SigmaFinite μ]`. -/
theorem lintegral_dyadicMax_sq_le {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) (c : ℕ → 𝕜) (a K : ℕ) :
    ∫⁻ x, (⨆ m ≤ 2 ^ K, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖ₑ) ^ 2 ∂μ ≤
      ((K + 1 : ℝ≥0∞) ^ 2) * ∑ k ∈ Finset.Ico a (a + 2 ^ K), ‖c k‖ₑ ^ 2 := by
  have hpt : ∀ x : D,
      (⨆ m ≤ 2 ^ K, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖ₑ) ^ 2 ≤
        (K + 1 : ℝ≥0∞) * ∑ j ∈ Finset.range (K + 1), ∑ r ∈ Finset.range (2 ^ j),
          ‖∑ k ∈ dyadicBlock a K j r, c k * (ψ k : D → 𝕜) x‖ₑ ^ 2 := by
    intro x
    rw [iSup_le_eq_finsetSup, finsetSup_sq_eq]
    refine Finset.sup_le fun m hm ↦ ?_
    exact enorm_sum_Ico_sq_le_dyadic (fun k ↦ c k * (ψ k : D → 𝕜) x)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have hmono := lintegral_mono (μ := μ) hpt
  have hconst : (K + 1 : ℝ≥0∞) ≠ ∞ := by finiteness
  rw [lintegral_const_mul' (K + 1 : ℝ≥0∞) _ hconst] at hmono
  have hsum_j :
      ∫⁻ x, ∑ j ∈ Finset.range (K + 1), ∑ r ∈ Finset.range (2 ^ j),
          ‖∑ k ∈ dyadicBlock a K j r, c k * (ψ k : D → 𝕜) x‖ₑ ^ 2 ∂μ =
        ∑ j ∈ Finset.range (K + 1), ∑ r ∈ Finset.range (2 ^ j),
          ∫⁻ x, ‖∑ k ∈ dyadicBlock a K j r, c k * (ψ k : D → 𝕜) x‖ₑ ^ 2 ∂μ := by
    rw [lintegral_finsetSum']
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine lintegral_finsetSum' _ fun r _ ↦ ?_
      exact (aestronglyMeasurable_finsetSum_mul ψ c _).eNorm.pow_const 2
    · intro j _
      exact Finset.aemeasurable_fun_sum _ fun r _ ↦
        (aestronglyMeasurable_finsetSum_mul ψ c _).eNorm.pow_const 2
  rw [hsum_j] at hmono
  refine hmono.trans_eq ?_
  have hblock : ∀ j ∈ Finset.range (K + 1),
      ∑ r ∈ Finset.range (2 ^ j),
          ∫⁻ x, ‖∑ k ∈ dyadicBlock a K j r, c k * (ψ k : D → 𝕜) x‖ₑ ^ 2 ∂μ =
        ∑ k ∈ Finset.Ico a (a + 2 ^ K), ‖c k‖ₑ ^ 2 := by
    intro j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      ∑ r ∈ Finset.range (2 ^ j),
          ∫⁻ x, ‖∑ k ∈ dyadicBlock a K j r, c k * (ψ k : D → 𝕜) x‖ₑ ^ 2 ∂μ
          = ∑ r ∈ Finset.range (2 ^ j), ∑ k ∈ dyadicBlock a K j r, ‖c k‖ₑ ^ 2 := by
        refine Finset.sum_congr rfl fun r _ ↦ lintegral_enorm_finset_sum_sq hψ c _
      _ = ∑ k ∈ Finset.Ico a (a + 2 ^ K), ‖c k‖ₑ ^ 2 :=
        sum_range_dyadicBlock (fun k ↦ ‖c k‖ₑ ^ 2) a K j hjK
  rw [Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← mul_assoc, ← sq]

/-- **Dyadic Rademacher–Menchov Maximal `L²` Inequality (`eLpNorm` form):**
`eLpNorm` squared of the dyadic maximal function over prefixes `m ≤ 2 ^ K` starting at `a`. -/
theorem eLpNorm_dyadicMax_sq_le {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) (c : ℕ → 𝕜) (a K : ℕ) :
    eLpNorm (fun x ↦ ⨆ m ≤ 2 ^ K, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖) 2 μ ^ 2 ≤
      ((K + 1 : ℝ≥0∞) ^ 2) * ∑ k ∈ Finset.Ico a (a + 2 ^ K), ‖c k‖ₑ ^ 2 := by
  have hm := aestronglyMeasurable_iSup_norm_Ico ψ c a (2 ^ K)
  have hp := eLpNorm_nnreal_pow_eq_lintegral (μ := μ)
    (f := fun x ↦ ⨆ m ≤ 2 ^ K, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖)
    (p := (2 : ℝ≥0)) two_ne_zero hm
  have hp' :
      eLpNorm (fun x ↦ ⨆ m ≤ 2 ^ K, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖) 2 μ ^ 2 =
        ∫⁻ x, (⨆ m ≤ 2 ^ K, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖ₑ) ^ 2 ∂μ := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two,
      enorm_iSup_norm_Ico ψ c a (2 ^ K)] using hp
  rw [hp']
  exact lintegral_dyadicMax_sq_le hψ c a K

/-- **Finite-Block Rademacher–Menchov Maximal `L²` Inequality (`lintegral` form):**
for arbitrary `N ≤ 2 ^ K`, the maximal partial-sum square over prefixes `m ≤ N` starting at `a`
only pays for coefficients in `Finset.Ico a (a + N)` with factor `(K + 1) ^ 2`. -/
theorem lintegral_IcoMax_sq_le {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) (c : ℕ → 𝕜) {a N K : ℕ}
    (hN : N ≤ 2 ^ K) :
    ∫⁻ x, (⨆ m ≤ N, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖ₑ) ^ 2 ∂μ ≤
      ((K + 1 : ℝ≥0∞) ^ 2) * ∑ k ∈ Finset.Ico a (a + N), ‖c k‖ₑ ^ 2 := by
  let c' : ℕ → 𝕜 := fun k ↦ if k < a + N then c k else 0
  have hleft :
      ∫⁻ x, (⨆ m ≤ N, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖ₑ) ^ 2 ∂μ ≤
        ∫⁻ x, (⨆ m ≤ 2 ^ K, ‖∑ k ∈ Finset.Ico a (a + m), c' k * (ψ k : D → 𝕜) x‖ₑ) ^ 2 ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    refine pow_le_pow_left (iSup₂_le fun m hm ↦ ?_) 2
    have hsum :
        ∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x =
          ∑ k ∈ Finset.Ico a (a + m), c' k * (ψ k : D → 𝕜) x := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < a + N := (Finset.mem_Ico.mp hk).2.trans_le (Nat.add_le_add_left hm a)
      simp [c', hklt]
    rw [hsum]
    exact le_iSup₂ (f := fun m (_ : m ≤ 2 ^ K) ↦
      ‖∑ k ∈ Finset.Ico a (a + m), c' k * (ψ k : D → 𝕜) x‖ₑ) m (hm.trans hN)
  have hright :
      ∑ k ∈ Finset.Ico a (a + 2 ^ K), ‖c' k‖ₑ ^ 2 = ∑ k ∈ Finset.Ico a (a + N), ‖c k‖ₑ ^ 2 := by
    have hsub : Finset.Ico a (a + N) ⊆ Finset.Ico a (a + 2 ^ K) :=
      Finset.Ico_subset_Ico_right (Nat.add_le_add_left hN a)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [c', (Finset.mem_Ico.mp hk).2]
    · intro k hk hkn
      have hnot : ¬ k < a + N := fun hklt ↦
        hkn (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, hklt⟩)
      simp [c', hnot]
  exact hleft.trans ((lintegral_dyadicMax_sq_le hψ c' a K).trans_eq (by rw [hright]))

/-- **Finite-Block Rademacher–Menchov Maximal `L²` Inequality (`eLpNorm` form, `Ico`):**
for arbitrary `N ≤ 2 ^ K`, `eLpNorm` squared of the maximal `Ico a (a + m)` sum for `m ≤ N`. -/
theorem eLpNorm_IcoMax_sq_le {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) (c : ℕ → 𝕜) {a N K : ℕ}
    (hN : N ≤ 2 ^ K) :
    eLpNorm (fun x ↦ ⨆ m ≤ N, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖) 2 μ ^ 2 ≤
      ((K + 1 : ℝ≥0∞) ^ 2) * ∑ k ∈ Finset.Ico a (a + N), ‖c k‖ₑ ^ 2 := by
  have hm := aestronglyMeasurable_iSup_norm_Ico ψ c a N
  have hp := eLpNorm_nnreal_pow_eq_lintegral (μ := μ)
    (f := fun x ↦ ⨆ m ≤ N, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖)
    (p := (2 : ℝ≥0)) two_ne_zero hm
  have hp' :
      eLpNorm (fun x ↦ ⨆ m ≤ N, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖) 2 μ ^ 2 =
        ∫⁻ x, (⨆ m ≤ N, ‖∑ k ∈ Finset.Ico a (a + m), c k * (ψ k : D → 𝕜) x‖ₑ) ^ 2 ∂μ := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two,
      enorm_iSup_norm_Ico ψ c a N] using hp
  rw [hp']
  exact lintegral_IcoMax_sq_le hψ c hN

/-- **Finite-Range Rademacher–Menchov Maximal `L²` Inequality (`lintegral` form):**
for arbitrary `N ≤ 2 ^ K`, the maximal partial-sum square over `m ≤ N` is bounded by
`(K + 1) ^ 2 * ∑ k ∈ Finset.range N, ‖c k‖ₑ ^ 2`. -/
theorem lintegral_rangeMax_sq_le {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) (c : ℕ → 𝕜) {N K : ℕ}
    (hN : N ≤ 2 ^ K) :
    ∫⁻ x, (⨆ m ≤ N, ‖∑ k ∈ Finset.range m, c k * (ψ k : D → 𝕜) x‖ₑ) ^ 2 ∂μ ≤
      ((K + 1 : ℝ≥0∞) ^ 2) * ∑ k ∈ Finset.range N, ‖c k‖ₑ ^ 2 := by
  simpa only [Nat.Ico_zero_eq_range, zero_add] using lintegral_IcoMax_sq_le hψ c (a := 0) hN

/-- **Finite-Range Rademacher–Menchov Maximal `L²` Inequality (`eLpNorm` form):**
for arbitrary `N ≤ 2 ^ K`, `eLpNorm` squared of the maximal partial sum over `m ≤ N`. -/
theorem eLpNorm_rangeMax_sq_le {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) (c : ℕ → 𝕜) {N K : ℕ}
    (hN : N ≤ 2 ^ K) :
    eLpNorm (fun x ↦ ⨆ m ≤ N, ‖∑ k ∈ Finset.range m, c k * (ψ k : D → 𝕜) x‖) 2 μ ^ 2 ≤
      ((K + 1 : ℝ≥0∞) ^ 2) * ∑ k ∈ Finset.range N, ‖c k‖ₑ ^ 2 := by
  simpa only [Nat.Ico_zero_eq_range, zero_add] using eLpNorm_IcoMax_sq_le hψ c (a := 0) hN

/-- **Finite-Range Rademacher–Menchov Maximal `L²` Inequality (`Nat.clog` form):**
automatic dyadic depth `K = Nat.clog 2 N` for any `N : ℕ`. -/
theorem eLpNorm_rangeMax_sq_le_clog {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) (c : ℕ → 𝕜) (N : ℕ) :
    eLpNorm (fun x ↦ ⨆ m ≤ N, ‖∑ k ∈ Finset.range m, c k * (ψ k : D → 𝕜) x‖) 2 μ ^ 2 ≤
      ((Nat.clog 2 N + 1 : ℝ≥0∞) ^ 2) * ∑ k ∈ Finset.range N, ‖c k‖ₑ ^ 2 :=
  eLpNorm_rangeMax_sq_le hψ c (Nat.le_pow_clog one_lt_two N)

end MeasureTheory
