/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Classification of Archimedean Absolute Values on Number Fields

This module proves that any real absolute value `w` on a number field `M` agreeing with `|·|` on
`ℚ` (and in particular any absolute value lying over an infinite place `v` of a subfield `K`) is
the absolute value of an `InfinitePlace M` lying over `v`, and that every infinite place of `M`
extends to any larger number field `E / M`.
-/

public section

open scoped Polynomial
open AbsoluteValue Filter Finset Module NumberField Polynomial Real Topology

namespace NumberField.SchmidtReduction


section ArchimedeanClassification

/-- Rational real and imaginary parts of `(s + t * I)^n` for `s, t : ℚ`. -/
private def reImPow (s t : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 =>
    let p := reImPow s t n
    (s * p.1 - t * p.2, s * p.2 + t * p.1)

private lemma reImPow_complex (s t : ℚ) (n : ℕ) :
    (((reImPow s t n).1 : ℚ) : ℂ) + (((reImPow s t n).2 : ℚ) : ℂ) * Complex.I =
      ((s : ℂ) + (t : ℂ) * Complex.I) ^ n := by
  induction n with
  | zero => simp [reImPow]
  | succ n ih =>
    simp only [reImPow, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, pow_succ, ← ih]
    ring_nf
    simp [Complex.I_sq]
    ring

private lemma abs_reImPow_le (s t : ℚ) (n : ℕ) :
    |((reImPow s t n).1 : ℝ)| ≤ ‖(s : ℂ) + (t : ℂ) * Complex.I‖ ^ n ∧
    |((reImPow s t n).2 : ℝ)| ≤ ‖(s : ℂ) + (t : ℂ) * Complex.I‖ ^ n := by
  have h := reImPow_complex s t n
  have hre : ((reImPow s t n).1 : ℝ) = (((s : ℂ) + (t : ℂ) * Complex.I) ^ n).re := by
    have := congrArg Complex.re h
    simpa using this
  have him : ((reImPow s t n).2 : ℝ) = (((s : ℂ) + (t : ℂ) * Complex.I) ^ n).im := by
    have := congrArg Complex.im h
    simpa using this
  rw [hre, him, ← norm_pow]
  exact ⟨Complex.abs_re_le_norm _, Complex.abs_im_le_norm _⟩

/-- Explicit bound on the `w`-norm of the error `(s + t * ι)^n - (re + im * ι)` when `w(ι) ≤ B`. -/
private lemma apply_pow_sub_reImPow_le {M : Type*} [Field M] [Algebra ℚ M]
    (w : AbsoluteValue M ℝ) (hwQ : ∀ q : ℚ, w (algebraMap ℚ M q) = |(q : ℝ)|)
    (s t : ℚ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ι : M, w ι ≤ B →
      w ((algebraMap ℚ M s + algebraMap ℚ M t * ι) ^ n -
        (algebraMap ℚ M (reImPow s t n).1 + algebraMap ℚ M (reImPow s t n).2 * ι)) ≤
          C * w (ι ^ 2 + 1) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun ι _ ↦ ?_⟩
    simp [reImPow]
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    set z := |(s : ℝ)| + |(t : ℝ)| * B
    have hz0 : 0 ≤ z := by positivity
    refine ⟨C * z + |(t : ℝ)| * |((reImPow s t n).2 : ℝ)|, by positivity, fun ι hι ↦ ?_⟩
    set a := algebraMap ℚ M s
    set b := algebraMap ℚ M t
    set r := algebraMap ℚ M (reImPow s t n).1
    set m := algebraMap ℚ M (reImPow s t n).2
    have hstep :
        (a + b * ι) ^ (n + 1) -
          (algebraMap ℚ M (reImPow s t (n + 1)).1 + algebraMap ℚ M (reImPow s t (n + 1)).2 * ι) =
        ((a + b * ι) ^ n - (r + m * ι)) * (a + b * ι) + b * m * (ι ^ 2 + 1) := by
      simp only [reImPow, map_sub, map_add, map_mul, pow_succ]
      ring
    rw [hstep]
    have hab : w (a + b * ι) ≤ z := by
      calc w (a + b * ι) ≤ w a + w (b * ι) := w.add_le _ _
        _ = |(s : ℝ)| + |(t : ℝ)| * w ι := by rw [map_mul, hwQ, hwQ]
        _ ≤ |(s : ℝ)| + |(t : ℝ)| * B := by gcongr
    calc w (((a + b * ι) ^ n - (r + m * ι)) * (a + b * ι) + b * m * (ι ^ 2 + 1))
        ≤ w (((a + b * ι) ^ n - (r + m * ι)) * (a + b * ι)) + w (b * m * (ι ^ 2 + 1)) :=
          w.add_le _ _
      _ = w ((a + b * ι) ^ n - (r + m * ι)) * w (a + b * ι) +
            |(t : ℝ)| * |((reImPow s t n).2 : ℝ)| * w (ι ^ 2 + 1) := by
          rw [map_mul, map_mul, map_mul, hwQ, hwQ]
      _ ≤ (C * w (ι ^ 2 + 1)) * z + |(t : ℝ)| * |((reImPow s t n).2 : ℝ)| * w (ι ^ 2 + 1) := by
          gcongr
          exact hC ι hι
      _ = (C * z + |(t : ℝ)| * |((reImPow s t n).2 : ℝ)|) * w (ι ^ 2 + 1) := by ring

private lemma abs_sub_apply_le {M : Type*} [Ring M] (w : AbsoluteValue M ℝ) (x y : M) :
    |w x - w y| ≤ w (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · have := w.add_le (x - y) y
    rw [sub_add_cancel] at this
    linarith
  · have := w.add_le (y - x) x
    rw [sub_add_cancel, ← neg_sub, w.map_neg] at this
    linarith

private lemma tendsto_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If `w` agrees with `|·|` on `ℚ` and `ι_k : M` satisfies `w (ι_k^2 + 1) → 0`, then
`w (s + t * ι_k) → ‖s + t * I‖` for every `s, t : ℚ`. -/
private lemma tendsto_apply_add_mul_of_sq_add_one {M : Type*} [Field M] [Algebra ℚ M]
    (w : AbsoluteValue M ℝ) (hwQ : ∀ q : ℚ, w (algebraMap ℚ M q) = |(q : ℝ)|)
    (ι : ℕ → M) (hι : Tendsto (fun k ↦ w (ι k ^ 2 + 1)) atTop (𝓝 0)) (s t : ℚ) :
    Tendsto (fun k ↦ w (algebraMap ℚ M s + algebraMap ℚ M t * ι k)) atTop
      (𝓝 ‖(s : ℂ) + (t : ℂ) * Complex.I‖) := by
  have hι_sq : Tendsto (fun k ↦ w (ι k) ^ 2) atTop (𝓝 1) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hι ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (w.nonneg _)] at hlt
    rw [Real.dist_eq]
    have h1 : |w (ι k ^ 2) - w (-1)| ≤ w (ι k ^ 2 - (-1)) := abs_sub_apply_le w _ _
    rw [map_pow, w.map_neg, map_one, sub_neg_eq_add] at h1
    exact h1.trans_lt hlt
  have hι_one : Tendsto (fun k ↦ w (ι k)) atTop (𝓝 1) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hι_sq
    rw [Real.sqrt_one] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (w.nonneg _)
  have hι_bdd : ∀ᶠ k in atTop, w (ι k) ≤ 2 :=
    hι_one.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have h_upper (a b : ℚ) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ k in atTop, w (algebraMap ℚ M a + algebraMap ℚ M b * ι k) ≤
        ‖(a : ℂ) + (b : ℂ) * Complex.I‖ + ε := by
    set R := ‖(a : ℂ) + (b : ℂ) * Complex.I‖
    by_cases hR : R = 0
    · have hab : (a : ℂ) + (b : ℂ) * Complex.I = 0 := norm_eq_zero.mp hR
      have ha0 : a = 0 := by
        have := congrArg Complex.re hab
        exact_mod_cast (by simpa using this : (a : ℝ) = 0)
      have hb0 : b = 0 := by
        have := congrArg Complex.im hab
        exact_mod_cast (by simpa using this : (b : ℝ) = 0)
      filter_upwards with k
      simp [ha0, hb0, hR, hε.le]
    · have hRpos : 0 < R := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR)
      have htend : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ ((n : ℝ)⁻¹) * R) atTop (𝓝 R) := by
        have h1 : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
          have h0 : ContinuousAt (fun x : ℝ ↦ (4 : ℝ) ^ x) 0 :=
            Real.continuousAt_const_rpow (by norm_num)
          have hcomp := h0.tendsto.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          simpa [Function.comp_def] using hcomp
        simpa using h1.mul_const R
      obtain ⟨n, hn1, hnR⟩ : ∃ n : ℕ, 1 ≤ n ∧ (4 : ℝ) ^ ((n : ℝ)⁻¹) * R < R + ε := by
        have h1 := (htend.eventually (gt_mem_nhds (by linarith : R < R + ε))).and
          (eventually_ge_atTop 1)
        obtain ⟨n, h1, h2⟩ := h1.exists
        exact ⟨n, h2, h1⟩
      obtain ⟨C, hC0, hC⟩ := apply_pow_sub_reImPow_le w hwQ a b n (by norm_num : (0 : ℝ) ≤ 2)
      have herr : ∀ᶠ k in atTop, C * w (ι k ^ 2 + 1) ≤ R ^ n := by
        have h0 : Tendsto (fun k ↦ C * w (ι k ^ 2 + 1)) atTop (𝓝 0) := by
          simpa using hι.const_mul C
        exact h0.eventually (ge_mem_nhds (pow_pos hRpos n))
      filter_upwards [hι_bdd, herr] with k hkB hkerr
      have htri := w.add_le
        ((algebraMap ℚ M a + algebraMap ℚ M b * ι k) ^ n -
          (algebraMap ℚ M (reImPow a b n).1 + algebraMap ℚ M (reImPow a b n).2 * ι k))
        (algebraMap ℚ M (reImPow a b n).1 + algebraMap ℚ M (reImPow a b n).2 * ι k)
      rw [sub_add_cancel, map_pow] at htri
      have hreim := abs_reImPow_le a b n
      have hlin : w (algebraMap ℚ M (reImPow a b n).1 + algebraMap ℚ M (reImPow a b n).2 * ι k) ≤
          3 * R ^ n := by
        calc w (algebraMap ℚ M (reImPow a b n).1 + algebraMap ℚ M (reImPow a b n).2 * ι k)
            ≤ w (algebraMap ℚ M (reImPow a b n).1) +
                w (algebraMap ℚ M (reImPow a b n).2 * ι k) := w.add_le _ _
          _ = |((reImPow a b n).1 : ℝ)| + |((reImPow a b n).2 : ℝ)| * w (ι k) := by
              rw [map_mul, hwQ, hwQ]
          _ ≤ R ^ n + R ^ n * 2 := by
              gcongr
              · exact hreim.1
              · exact hreim.2
          _ = 3 * R ^ n := by ring
      have hpow_le : w (algebraMap ℚ M a + algebraMap ℚ M b * ι k) ^ n ≤ 4 * R ^ n := by
        calc w (algebraMap ℚ M a + algebraMap ℚ M b * ι k) ^ n
            ≤ C * w (ι k ^ 2 + 1) + 3 * R ^ n :=
              htri.trans (add_le_add (hC (ι k) hkB) hlin)
          _ ≤ R ^ n + 3 * R ^ n := by linarith
          _ = 4 * R ^ n := by ring
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hroot := Real.rpow_le_rpow (pow_nonneg (w.nonneg _) n) hpow_le (inv_nonneg.mpr hn_pos.le)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (w.nonneg _), mul_inv_cancel₀ hn_pos.ne',
        Real.rpow_one, Real.mul_rpow (by norm_num) (pow_nonneg hRpos.le n),
        ← Real.rpow_natCast, ← Real.rpow_mul hRpos.le, mul_inv_cancel₀ hn_pos.ne',
        Real.rpow_one] at hroot
      exact hroot.trans hnR.le
  have hprod : Tendsto (fun k ↦ w (algebraMap ℚ M s + algebraMap ℚ M t * ι k) *
      w (algebraMap ℚ M s + algebraMap ℚ M (-t) * ι k)) atTop
      (𝓝 (‖(s : ℂ) + (t : ℂ) * Complex.I‖ ^ 2)) := by
    have hnormsq : ‖(s : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = (s : ℝ) ^ 2 + (t : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [hnormsq]
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have h0 : Tendsto (fun k ↦ (t : ℝ) ^ 2 * w (ι k ^ 2 + 1)) atTop (𝓝 0) := by
      simpa using hι.const_mul ((t : ℝ) ^ 2)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) (w.nonneg _))] at hlt
    rw [Real.dist_eq, ← map_mul]
    have halg : (algebraMap ℚ M s + algebraMap ℚ M t * ι k) *
        (algebraMap ℚ M s + algebraMap ℚ M (-t) * ι k) =
        algebraMap ℚ M (s ^ 2 + t ^ 2) - algebraMap ℚ M (t ^ 2) * (ι k ^ 2 + 1) := by
      simp only [map_add, map_neg, map_pow]
      ring
    rw [halg]
    have hst_nn : (0 : ℝ) ≤ (s : ℝ) ^ 2 + (t : ℝ) ^ 2 := by positivity
    have hst_val : w (algebraMap ℚ M (s ^ 2 + t ^ 2)) = (s : ℝ) ^ 2 + (t : ℝ) ^ 2 := by
      rw [hwQ]
      push_cast
      exact abs_of_nonneg hst_nn
    have htri : |w (algebraMap ℚ M (s ^ 2 + t ^ 2) - algebraMap ℚ M (t ^ 2) * (ι k ^ 2 + 1)) -
        w (algebraMap ℚ M (s ^ 2 + t ^ 2))| ≤ w (algebraMap ℚ M (t ^ 2) * (ι k ^ 2 + 1)) := by
      have hsub := abs_sub_apply_le w
        (algebraMap ℚ M (s ^ 2 + t ^ 2) - algebraMap ℚ M (t ^ 2) * (ι k ^ 2 + 1))
        (algebraMap ℚ M (s ^ 2 + t ^ 2))
      rwa [sub_sub_cancel_left, w.map_neg] at hsub
    rw [hst_val, map_mul, hwQ, Rat.cast_pow] at htri
    rw [abs_of_nonneg (sq_nonneg (t : ℝ))] at htri
    exact htri.trans_lt hlt
  set R := ‖(s : ℂ) + (t : ℂ) * Complex.I‖
  have hRconj : ‖(s : ℂ) + ((-t : ℚ) : ℂ) * Complex.I‖ = R := by
    rw [show (s : ℂ) + ((-t : ℚ) : ℂ) * Complex.I = star ((s : ℂ) + (t : ℂ) * Complex.I) by
      simp]
    exact norm_star _
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  by_cases hR0 : R = 0
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h_upper s t (half_pos hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, hR0, sub_zero, abs_of_nonneg (w.nonneg _)]
    have hk' : w (algebraMap ℚ M s + algebraMap ℚ M t * ι k) ≤ R + ε / 2 := hN k hk
    rw [hR0, zero_add] at hk'
    linarith
  · have hRpos : 0 < R := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR0)
    set δ := min (ε / 2) (R * ε / (2 * (R + 1)))
    have hδpos : 0 < δ := lt_min (half_pos hε) (div_pos (mul_pos hRpos hε) (by linarith))
    have h1 := h_upper s t hδpos
    have h2 := h_upper s (-t) hδpos
    have h3 := hprod.eventually (Ioo_mem_nhds (by linarith : R ^ 2 - δ < R ^ 2)
      (by linarith : R ^ 2 < R ^ 2 + δ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and (h2.and h3))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hu1, hu2, hp1, _⟩ := hN k hk
    rw [hRconj] at hu2
    rw [Real.dist_eq, abs_lt]
    constructor
    · have hmul : R ^ 2 - δ < w (algebraMap ℚ M s + algebraMap ℚ M t * ι k) * (R + δ) :=
        hp1.trans_le (mul_le_mul_of_nonneg_left hu2 (w.nonneg _))
      have hδ1 : δ ≤ R * ε / (2 * (R + 1)) := min_le_right _ _
      have hδ2 : δ ≤ ε / 2 := min_le_left _ _
      have hkey : (R - ε) * (R + δ) ≤ R ^ 2 - δ := by
        have hδR : δ * (R + 1) ≤ R * ε / 2 := by
          have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (R + 1))).mp hδ1
          linarith
        nlinarith
      nlinarith
    · have hδ2 : δ ≤ ε / 2 := min_le_left _ _
      linarith

/-- Over `ℂ`, the minimal polynomial of a primitive element `α` of a number field `M` factors as
the product over all complex embeddings `φ : M →+* ℂ` of `X - C (φ α)`. -/
private lemma minpoly_map_eq_prod_embeddings {M : Type*} [Field M] [NumberField M]
    {α : M} (hα : IntermediateField.adjoin ℚ ({α} : Set M) = ⊤) :
    (minpoly ℚ α).map (algebraMap ℚ ℂ) =
      ∏ φ : M →+* ℂ, (X - C (φ α)) := by
  classical
  have hP_monic : (minpoly ℚ α).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hP_deg : (minpoly ℚ α).natDegree = Module.finrank ℚ M := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hα]
    exact IntermediateField.finrank_top'
  have hcard : Fintype.card (M →+* ℂ) = Module.finrank ℚ M :=
    NumberField.Embeddings.card M ℂ
  have hinj : Function.Injective (fun φ : M →+* ℂ ↦ φ α) := by
    intro φ ψ hφψ
    have hmem : ∀ x ∈ (IntermediateField.adjoin ℚ ({α} : Set M) : Set M), φ x = ψ x := by
      intro x hx
      let S : IntermediateField ℚ M :=
        { carrier := {y : M | φ y = ψ y}
          mul_mem' := fun {a b} ha hb ↦ by
            change φ (a * b) = ψ (a * b)
            simp [Set.mem_ofPred_eq] at ha hb
            simp [ha, hb]
          one_mem' := by change φ 1 = ψ 1; simp
          add_mem' := fun {a b} ha hb ↦ by
            change φ (a + b) = ψ (a + b)
            simp [Set.mem_ofPred_eq] at ha hb
            simp [ha, hb]
          zero_mem' := by change φ 0 = ψ 0; simp
          inv_mem' := fun {a} ha ↦ by
            change φ a⁻¹ = ψ a⁻¹
            simp [Set.mem_ofPred_eq] at ha
            simp [ha]
          algebraMap_mem' := fun q ↦ by
            change φ (algebraMap ℚ M q) = ψ (algebraMap ℚ M q)
            simp }
      have hle : IntermediateField.adjoin ℚ ({α} : Set M) ≤ S :=
        IntermediateField.adjoin_le_iff.mpr (by simpa [S] using hφψ)
      exact hle hx
    ext x
    exact hmem x (by simp [hα])
  have hdiv : (∏ φ : M →+* ℂ, (X - C (φ α))) ∣ (minpoly ℚ α).map (algebraMap ℚ ℂ) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro φ _ ψ _ hne
      exact Polynomial.pairwise_coprime_X_sub_C hinj hne
    · intro φ _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map,
        ← Polynomial.aeval_def]
      have hcomp : φ.comp (algebraMap ℚ M) = algebraMap ℚ ℂ := RingHom.ext fun q ↦ by simp
      have h0 : φ (Polynomial.aeval α (minpoly ℚ α)) = 0 := by rw [minpoly.aeval, map_zero]
      simpa [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp] using h0
  have hprod_monic : (∏ φ : M →+* ℂ, (X - C (φ α))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hprod_deg : (∏ φ : M →+* ℂ, (X - C (φ α))).natDegree = (minpoly ℚ α).natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _,
      Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard, hP_deg]
  have hmap_monic : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).Monic :=
    hP_monic.map (algebraMap ℚ ℂ)
  have hmap_deg : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).natDegree = (minpoly ℚ α).natDegree :=
    hP_monic.natDegree_map (algebraMap ℚ ℂ)
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hmap_monic.ne_zero (by simpa using hq)
  have hq_deg : q.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [hmap_deg, Polynomial.natDegree_mul hprod_monic.ne_zero hq0, hprod_deg] at h1
    omega
  have hq_monic : q.Monic := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [hmap_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul]
      at this
    exact this.symm
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
  rw [hq, hq1, mul_one]

/-- Real quadratic/linear factor of `minpoly ℚ α` at an infinite place `u : InfinitePlace M`. -/
private noncomputable def realFactor {M : Type*} [Field M] (α : M) (u : InfinitePlace M) : ℝ[X] :=
  @ite _ u.IsReal (Classical.propDecidable _)
    (X - C (u.embedding α).re)
    ((X - C (u.embedding α).re) ^ 2 + C ((u.embedding α).im ^ 2))

private lemma realFactor_map_complex_of_isReal {M : Type*} [Field M] (α : M)
    {u : InfinitePlace M} (h : u.IsReal) :
    (realFactor α u).map (algebraMap ℝ ℂ) = X - C (u.embedding α) := by
  simp only [realFactor, h, ↓reduceIte, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have him : (u.embedding α).im = 0 := by
    rw [InfinitePlace.isReal_iff] at h
    have hconj : starRingEnd ℂ (u.embedding α) = u.embedding α := by
      simpa [ComplexEmbedding.conjugate] using RingHom.congr_fun h α
    exact Complex.conj_eq_iff_im.mp hconj
  congr 2
  rw [Complex.coe_algebraMap]
  exact Complex.ext (by simp) (by simp [him])

private lemma realFactor_map_complex_of_not_isReal {M : Type*} [Field M] (α : M)
    {u : InfinitePlace M} (h : ¬ u.IsReal) :
    (realFactor α u).map (algebraMap ℝ ℂ) =
      (X - C (u.embedding α)) * (X - C (starRingEnd ℂ (u.embedding α))) := by
  simp only [realFactor, h, ↓reduceIte, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  set z := u.embedding α
  have hz : (X - C z) * (X - C (starRingEnd ℂ z)) =
      (X - C (z.re : ℂ)) ^ 2 + C ((z.im : ℂ) ^ 2) := by
    set a : ℂ := (z.re : ℂ)
    set b : ℂ := (z.im : ℂ)
    have h1 : z = a + b * Complex.I := (Complex.re_add_im z).symm
    have h2 : starRingEnd ℂ z = a - b * Complex.I := by
      rw [h1]
      simp only [map_add, map_mul, a, b, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [h2, h1]
    simp only [map_add, map_sub, map_mul, map_pow]
    ring_nf
    have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
      rw [← Polynomial.C_pow, Complex.I_sq, map_neg, map_one]
    rw [hI2]
    ring
  rw [hz]
  simp

private lemma minpoly_map_real_eq_prod_realFactor {M : Type*} [Field M] [NumberField M]
    {α : M} (hα : IntermediateField.adjoin ℚ ({α} : Set M) = ⊤) :
    (minpoly ℚ α).map (algebraMap ℚ ℝ) = ∏ u : InfinitePlace M, realFactor α u := by
  classical
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [Polynomial.map_map]
  have hcomp : (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
    RingHom.ext fun q ↦ by simp
  rw [hcomp, minpoly_map_eq_prod_embeddings hα, Polynomial.map_prod,
    ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ : M →+* ℂ ↦ X - C (φ α))]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  have hcc (ψ : M →+* ℂ) : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate ψ) = ψ :=
    RingHom.ext fun x ↦ by simp [ComplexEmbedding.conjugate]
  have hmk_iff : ∀ φ : M →+* ℂ, InfinitePlace.mk φ = u ↔
      φ = u.embedding ∨ φ = ComplexEmbedding.conjugate u.embedding := fun φ ↦ by
    conv_lhs => rw [← InfinitePlace.mk_embedding u]
    rw [InfinitePlace.mk_eq_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ?_
        have := congrArg ComplexEmbedding.conjugate h
        simpa [hcc] using this
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by rw [h, hcc])
  by_cases hu : u.IsReal
  · rw [realFactor_map_complex_of_isReal α hu]
    have hfib : (Finset.univ.filter fun φ : M →+* ℂ ↦ InfinitePlace.mk φ = u) = {u.embedding} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmk_iff]
      have hconj : ComplexEmbedding.conjugate u.embedding = u.embedding :=
        InfinitePlace.isReal_iff.mp hu
      rw [hconj, or_self]
    rw [hfib, Finset.prod_singleton]
  · rw [realFactor_map_complex_of_not_isReal α hu]
    have hne : u.embedding ≠ ComplexEmbedding.conjugate u.embedding := by
      intro heq
      exact hu (InfinitePlace.isReal_iff.mpr heq.symm)
    have hfib : (Finset.univ.filter fun φ : M →+* ℂ ↦ InfinitePlace.mk φ = u) =
        {u.embedding, ComplexEmbedding.conjugate u.embedding} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hmk_iff]
    rw [hfib, Finset.prod_pair hne]
    rfl

/-- Any real absolute value `w` on a number field `M` agreeing with `|·|` on `ℚ` equals `u.1`
for some `u : InfinitePlace M`. -/
theorem exists_infinitePlace_eq_of_apply_rat {M : Type*} [Field M] [NumberField M]
    (w : AbsoluteValue M ℝ) (hwQ : ∀ q : ℚ, w (algebraMap ℚ M q) = |(q : ℝ)|) :
    ∃ u : InfinitePlace M, u.val = w := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ M
  have happrox (r : ℝ) : ∃ seq : ℕ → ℚ, Tendsto (fun m ↦ (seq m : ℝ)) atTop (𝓝 r) := by
    have h : ∀ m : ℕ, ∃ q : ℚ, |(q : ℝ) - r| < ((m : ℝ) + 1)⁻¹ := fun m ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r - ((m : ℝ) + 1)⁻¹ < r + ((m : ℝ) + 1)⁻¹ by
        have : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        linarith)
      exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    choose seq hseq using h
    refine ⟨seq, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : ((m : ℝ) + 1)⁻¹ < ε := by
      rw [inv_lt_comm₀ (by positivity) hε]
      exact hN.trans_le (by exact_mod_cast (by omega : N ≤ m + 1))
    exact (hseq m).trans h1
  choose reSeq hreSeq using fun u : InfinitePlace M ↦ happrox (u.embedding α).re
  choose imSeq himSeq using fun u : InfinitePlace M ↦ happrox (u.embedding α).im
  let qPoly (u : InfinitePlace M) (m : ℕ) : ℚ[X] :=
    if u.IsReal then X - C (reSeq u m)
    else (X - C (reSeq u m)) ^ 2 + C (imSeq u m ^ 2)
  have hdeg_q (u : InfinitePlace M) (m : ℕ) : (qPoly u m).natDegree ≤ 2 := by
    by_cases hu : u.IsReal
    · simp only [qPoly, hu, ↓reduceIte]
      exact (Polynomial.natDegree_X_sub_C _).le.trans (by decide)
    · simp only [qPoly, hu, ↓reduceIte]
      have h1 : ((X - C (reSeq u m)) ^ 2).natDegree ≤ 2 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
      have h2 : (C (imSeq u m ^ 2) : ℚ[X]).natDegree ≤ 2 := by simp
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  have hcoeff_q (u : InfinitePlace M) (d : ℕ) :
      Tendsto (fun m ↦ ((qPoly u m).coeff d : ℝ)) atTop (𝓝 ((realFactor α u).coeff d)) := by
    by_cases hu : u.IsReal
    · simp only [qPoly, realFactor, hu, ↓reduceIte]
      rcases d with _ | _ | d
      · simpa using (hreSeq u).neg
      · simp
      · simp [Polynomial.coeff_X]
    · simp only [qPoly, realFactor, hu, ↓reduceIte]
      have hsq : ∀ (R : Type) [CommRing R] (a b : R),
          (X - C a) ^ 2 + C (b ^ 2) = X ^ 2 - C (2 * a) * X + C (a ^ 2 + b ^ 2) := fun R _ a b ↦ by
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      simp_rw [hsq ℚ, hsq ℝ]
      have hcoeff_quad : ∀ (R : Type) [CommRing R] (a b : R) (k : ℕ),
          (X ^ 2 - C (2 * a) * X + C (a ^ 2 + b ^ 2)).coeff k =
            match k with
            | 0 => a ^ 2 + b ^ 2
            | 1 => -(2 * a)
            | 2 => 1
            | _ + 3 => 0 := fun R _ a b k ↦ by
        rcases k with _ | _ | _ | k <;>
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] <;>
          norm_num
      simp_rw [hcoeff_quad ℚ, hcoeff_quad ℝ]
      rcases d with _ | _ | _ | d
      · simpa using ((hreSeq u).pow 2).add ((himSeq u).pow 2)
      · simpa using ((hreSeq u).const_mul 2).neg
      · simp
      · simp
  have hcoeff_prod : ∀ (s : Finset (InfinitePlace M)) (d : ℕ),
      Tendsto (fun m ↦ ((∏ u ∈ s, qPoly u m).coeff d : ℝ)) atTop
        (𝓝 ((∏ u ∈ s, realFactor α u).coeff d)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro d
      rcases d with _ | d <;> simp [Polynomial.coeff_one]
    | @insert a s ha ih =>
      intro d
      simp only [Finset.prod_insert ha, Polynomial.coeff_mul, Rat.cast_sum, Rat.cast_mul]
      refine tendsto_sum _ _ _ fun p _ ↦ ?_
      exact (hcoeff_q a p.1).mul (ih p.2)
  have hprod_zero : Tendsto (fun m ↦ ∏ u : InfinitePlace M, w (Polynomial.aeval α (qPoly u m)))
      atTop (𝓝 0) := by
    set D := 2 * Fintype.card (InfinitePlace M) + (minpoly ℚ α).natDegree + 1
    have hdeg_le (m : ℕ) : (∏ u : InfinitePlace M, qPoly u m - minpoly ℚ α).natDegree < D := by
      have h1 : (∏ u : InfinitePlace M, qPoly u m).natDegree ≤ 2 * Fintype.card (InfinitePlace M) :=
        (Polynomial.natDegree_prod_le _ _).trans <| by
          calc ∑ u : InfinitePlace M, (qPoly u m).natDegree
              ≤ ∑ _u : InfinitePlace M, 2 := Finset.sum_le_sum fun u _ ↦ hdeg_q u m
            _ = 2 * Fintype.card (InfinitePlace M) := by simp [mul_comm]
      exact (Polynomial.natDegree_sub_le _ _).trans_lt (by omega)
    have hdiff_coeff (d : ℕ) :
        Tendsto (fun m ↦ |(((∏ u : InfinitePlace M, qPoly u m) - minpoly ℚ α).coeff d : ℝ)|)
          atTop (𝓝 0) := by
      have h1 := hcoeff_prod Finset.univ d
      rw [← minpoly_map_real_eq_prod_realFactor hα, Polynomial.coeff_map] at h1
      have h2 := (h1.sub_const (((minpoly ℚ α).coeff d : ℝ))).abs
      simpa [Polynomial.coeff_sub] using h2
    have hsum_zero : Tendsto (fun m ↦ ∑ d ∈ Finset.range D,
        |(((∏ u : InfinitePlace M, qPoly u m) - minpoly ℚ α).coeff d : ℝ)| * w α ^ d)
        atTop (𝓝 0) := by
      have := tendsto_sum (Finset.range D)
        (fun d m ↦ |(((∏ u : InfinitePlace M, qPoly u m) - minpoly ℚ α).coeff d : ℝ)| * w α ^ d)
        (fun _ ↦ 0) fun d _ ↦ by simpa using (hdiff_coeff d).mul_const (w α ^ d)
      simpa using this
    refine squeeze_zero (fun m ↦ Finset.prod_nonneg fun _ _ ↦ w.nonneg _) (fun m ↦ ?_) hsum_zero
    rw [← AbsoluteValue.map_prod, ← _root_.map_prod]
    have hsub : Polynomial.aeval α (∏ u : InfinitePlace M, qPoly u m) =
        Polynomial.aeval α (∏ u : InfinitePlace M, qPoly u m - minpoly ℚ α) := by
      rw [map_sub, minpoly.aeval, sub_zero]
    rw [hsub]
    set P := ∏ u : InfinitePlace M, qPoly u m - minpoly ℚ α
    have hsum_P : Polynomial.aeval α P =
        ∑ d ∈ Finset.range D, algebraMap ℚ M (P.coeff d) * α ^ d := by
      rw [Polynomial.aeval_eq_sum_range' (hdeg_le m)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Algebra.smul_def]
    rw [hsum_P]
    calc w (∑ d ∈ Finset.range D, algebraMap ℚ M (P.coeff d) * α ^ d)
        ≤ ∑ d ∈ Finset.range D, w (algebraMap ℚ M (P.coeff d) * α ^ d) :=
          w.sum_le _ _
      _ = ∑ d ∈ Finset.range D, |(P.coeff d : ℝ)| * w α ^ d := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [map_mul, map_pow, hwQ]
  have hexists_u : ∃ u : InfinitePlace M,
      ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ w (Polynomial.aeval α (qPoly u m)) < ((k : ℝ) + 1)⁻¹ := by
    by_contra hall
    push Not at hall
    choose k0 hk0 using hall
    set K0 := Finset.univ.sup k0
    have hpos : (0 : ℝ) < ∏ u : InfinitePlace M, ((k0 u : ℝ) + 1)⁻¹ :=
      Finset.prod_pos fun u _ ↦ inv_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hprod_zero _ hpos
    set m := max K0 N
    have hlt := hN m (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ w.nonneg _)] at hlt
    have hge : ∏ u : InfinitePlace M, ((k0 u : ℝ) + 1)⁻¹ ≤
        ∏ u : InfinitePlace M, w (Polynomial.aeval α (qPoly u m)) := by
      refine Finset.prod_le_prod₀ (fun u _ ↦ inv_nonneg.mpr (by positivity)) fun u _ ↦ ?_
      exact hk0 u m ((Finset.le_sup (f := k0) (Finset.mem_univ u)).trans (le_max_left _ _))
    linarith
  obtain ⟨u, hu_sub⟩ := hexists_u
  choose sub hsub_ge hsub_lt using hu_sub
  have hsub_tendsto : Tendsto sub atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ hk.trans (hsub_ge k)⟩
  have hq_zero : Tendsto (fun k ↦ w (Polynomial.aeval α (qPoly u (sub k)))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ w.nonneg _) (fun k ↦ (hsub_lt k).le) ?_
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine ⟨u, AbsoluteValue.ext fun x ↦ ?_⟩
  have hx_mem : x ∈ Algebra.adjoin ℚ ({α} : Set M) := by
    have h1 : x ∈ IntermediateField.adjoin ℚ ({α} : Set M) := by simp [hα]
    change x ∈ (IntermediateField.adjoin ℚ ({α} : Set M)).toSubalgebra at h1
    rwa [IntermediateField.adjoin_toSubalgebra] at h1
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_mem
  obtain ⟨f, rfl⟩ := hx_mem
  have hr_lim : Tendsto (fun k ↦ (reSeq u (sub k) : ℝ)) atTop (𝓝 (u.embedding α).re) :=
    (hreSeq u).comp hsub_tendsto
  have hi_lim : Tendsto (fun k ↦ (imSeq u (sub k) : ℝ)) atTop (𝓝 (u.embedding α).im) :=
    (himSeq u).comp hsub_tendsto
  by_cases hu : u.IsReal
  · have hα_lim : Tendsto (fun k ↦ w (α - algebraMap ℚ M (reSeq u (sub k)))) atTop (𝓝 0) := by
      simpa [qPoly, hu] using hq_zero
    have hdiff_zero : Tendsto (fun k ↦ w (Polynomial.aeval α f -
        algebraMap ℚ M (f.eval (reSeq u (sub k))))) atTop (𝓝 0) := by
      have hfactor (r : ℚ) : Polynomial.aeval α f - algebraMap ℚ M (f.eval r) =
          (α - algebraMap ℚ M r) *
            ∑ j ∈ Finset.range (f.natDegree + 1), algebraMap ℚ M (f.coeff j) *
              ∑ t ∈ Finset.range j, α ^ t * (algebraMap ℚ M r) ^ (j - 1 - t) := by
        rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Algebra.smul_def, map_mul, map_pow]
        have hgeom : (α - algebraMap ℚ M r) *
            ∑ t ∈ Finset.range j, α ^ t * (algebraMap ℚ M r) ^ (j - 1 - t) =
            α ^ j - (algebraMap ℚ M r) ^ j := by
          rw [mul_comm, geom_sum₂_mul]
        calc algebraMap ℚ M (f.coeff j) * α ^ j -
              algebraMap ℚ M (f.coeff j) * (algebraMap ℚ M r) ^ j
            = algebraMap ℚ M (f.coeff j) * (α ^ j - (algebraMap ℚ M r) ^ j) := by ring
          _ = algebraMap ℚ M (f.coeff j) * ((α - algebraMap ℚ M r) *
                ∑ t ∈ Finset.range j, α ^ t * (algebraMap ℚ M r) ^ (j - 1 - t)) := by rw [hgeom]
          _ = (α - algebraMap ℚ M r) * (algebraMap ℚ M (f.coeff j) *
                ∑ t ∈ Finset.range j, α ^ t * (algebraMap ℚ M r) ^ (j - 1 - t)) := by ring
      set B : ℝ := |(u.embedding α).re| + 1
      have hrbdd : ∀ᶠ k in atTop, |(reSeq u (sub k) : ℝ)| ≤ B := by
        have h1 := hr_lim.abs
        exact h1.eventually (ge_mem_nhds (by linarith : |(u.embedding α).re| < B))
      set C : ℝ := ∑ j ∈ Finset.range (f.natDegree + 1), |(f.coeff j : ℝ)| *
          ∑ t ∈ Finset.range j, w α ^ t * B ^ (j - 1 - t)
      have h0 : Tendsto (fun k ↦ w (α - algebraMap ℚ M (reSeq u (sub k))) * C) atTop (𝓝 0) := by
        simpa using hα_lim.mul_const C
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ w.nonneg _) ?_ h0
      filter_upwards [hrbdd] with k hk
      rw [hfactor, map_mul]
      refine mul_le_mul_of_nonneg_left ?_ (w.nonneg _)
      calc w (∑ j ∈ Finset.range (f.natDegree + 1), algebraMap ℚ M (f.coeff j) *
              ∑ t ∈ Finset.range j, α ^ t * (algebraMap ℚ M (reSeq u (sub k))) ^ (j - 1 - t))
          ≤ ∑ j ∈ Finset.range (f.natDegree + 1),
              w (algebraMap ℚ M (f.coeff j) *
                ∑ t ∈ Finset.range j, α ^ t * (algebraMap ℚ M (reSeq u (sub k))) ^ (j - 1 - t)) :=
            w.sum_le _ _
        _ ≤ C := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [map_mul, hwQ]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc w (∑ t ∈ Finset.range j, α ^ t * (algebraMap ℚ M (reSeq u (sub k))) ^ (j - 1 - t))
                ≤ ∑ t ∈ Finset.range j,
                    w (α ^ t * (algebraMap ℚ M (reSeq u (sub k))) ^ (j - 1 - t)) := w.sum_le _ _
              _ ≤ ∑ t ∈ Finset.range j, w α ^ t * B ^ (j - 1 - t) := by
                  refine Finset.sum_le_sum fun t _ ↦ ?_
                  rw [map_mul, map_pow, map_pow, hwQ]
                  gcongr
    have heval_lim : Tendsto (fun k ↦ |((f.eval (reSeq u (sub k)) : ℚ) : ℝ)|) atTop
        (𝓝 (u.val (Polynomial.aeval α f))) := by
      have him0 : (u.embedding α).im = 0 := by
        have hconj : starRingEnd ℂ (u.embedding α) = u.embedding α := by
          simpa [ComplexEmbedding.conjugate] using
            RingHom.congr_fun (InfinitePlace.isReal_iff.mp hu) α
        exact Complex.conj_eq_iff_im.mp hconj
      have hα_eq : u.embedding α = ((u.embedding α).re : ℂ) :=
        Complex.ext (by simp) (by simp [him0])
      have hu_val : u.val (Polynomial.aeval α f) =
          |Polynomial.aeval (u.embedding α).re f| := by
        rw [show u.val (Polynomial.aeval α f) = u (Polynomial.aeval α f) from rfl,
          ← InfinitePlace.norm_embedding_eq]
        have h1 : u.embedding (Polynomial.aeval α f) = Polynomial.aeval (u.embedding α) f := by
          rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
          congr 1
          exact RingHom.ext fun q ↦ by simp
        conv_lhs => rw [h1, hα_eq]
        have h2 : Polynomial.aeval ((u.embedding α).re : ℂ) f =
            ((Polynomial.aeval (u.embedding α).re f : ℝ) : ℂ) := by
          rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          simp [Algebra.smul_def]
        rw [h2, Complex.norm_real, Real.norm_eq_abs]
      rw [hu_val]
      have hcont : Continuous (fun r : ℝ ↦ |Polynomial.aeval r f|) := by
        have hpoly : (fun r : ℝ ↦ |Polynomial.aeval r f|) =
            fun r ↦ |(f.map (algebraMap ℚ ℝ)).eval r| :=
          funext fun r ↦ by rw [Polynomial.aeval_def, Polynomial.eval_map]
        rw [hpoly]
        exact (f.map (algebraMap ℚ ℝ)).continuous.abs
      have ht := (hcont.tendsto (u.embedding α).re).comp hr_lim
      refine ht.congr fun k ↦ ?_
      simp [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, Algebra.smul_def]
    have hw_lim : Tendsto (fun k ↦ |((f.eval (reSeq u (sub k)) : ℚ) : ℝ)|) atTop
        (𝓝 (w (Polynomial.aeval α f))) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff_zero ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hlt := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (w.nonneg _)] at hlt
      rw [Real.dist_eq, abs_sub_comm, ← hwQ]
      exact (abs_sub_apply_le w _ _).trans_lt hlt
    exact tendsto_nhds_unique heval_lim hw_lim
  · have him_ne : (u.embedding α).im ≠ 0 := by
      intro him0
      apply hu
      rw [InfinitePlace.isReal_iff]
      ext y
      have hy_mem : y ∈ Algebra.adjoin ℚ ({α} : Set M) := by
        have h1 : y ∈ IntermediateField.adjoin ℚ ({α} : Set M) := by simp [hα]
        change y ∈ (IntermediateField.adjoin ℚ ({α} : Set M)).toSubalgebra at h1
        rwa [IntermediateField.adjoin_toSubalgebra] at h1
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy_mem
      obtain ⟨g, rfl⟩ := hy_mem
      have hα_conj : starRingEnd ℂ (u.embedding α) = u.embedding α :=
        Complex.conj_eq_iff_im.mpr him0
      have hmap : ∀ (φ : M →+* ℂ), φ (Polynomial.aeval α g) = Polynomial.aeval (φ α) g := fun φ ↦ by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1; exact RingHom.ext fun q ↦ by simp
      change starRingEnd ℂ (u.embedding (Polynomial.aeval α g)) = u.embedding (Polynomial.aeval α g)
      have hcomp : starRingEnd ℂ (u.embedding (Polynomial.aeval α g)) =
          ((starRingEnd ℂ).comp u.embedding) (Polynomial.aeval α g) := rfl
      rw [hcomp, hmap, hmap]
      simp [hα_conj]
    have hb_ne : ∀ᶠ k in atTop, imSeq u (sub k) ≠ 0 := by
      have h1 : ∀ᶠ k in atTop, (imSeq u (sub k) : ℝ) ≠ 0 :=
        hi_lim.eventually (isOpen_ne.mem_nhds him_ne)
      filter_upwards [h1] with k hk
      exact_mod_cast hk
    let ι : ℕ → M := fun k ↦
      (α - algebraMap ℚ M (reSeq u (sub k))) / algebraMap ℚ M (imSeq u (sub k))
    have hι_zero : Tendsto (fun k ↦ w (ι k ^ 2 + 1)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun k ↦ w ((α - algebraMap ℚ M (reSeq u (sub k))) ^ 2 +
          algebraMap ℚ M (imSeq u (sub k) ^ 2))) atTop (𝓝 0) := by
        simpa [qPoly, hu] using hq_zero
      have hden : Tendsto (fun k ↦ ((imSeq u (sub k) : ℝ) ^ 2)⁻¹) atTop
          (𝓝 (((u.embedding α).im ^ 2)⁻¹)) :=
        (hi_lim.pow 2).inv₀ (pow_ne_zero 2 him_ne)
      have hmul : Tendsto (fun k ↦ w ((α - algebraMap ℚ M (reSeq u (sub k))) ^ 2 +
          algebraMap ℚ M (imSeq u (sub k) ^ 2)) * ((imSeq u (sub k) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa using hnum.mul hden
      refine hmul.congr' ?_
      filter_upwards [hb_ne] with k hk
      have hbM : algebraMap ℚ M (imSeq u (sub k)) ≠ 0 :=
        (map_ne_zero (algebraMap ℚ M)).mpr hk
      have hdiv : ι k ^ 2 + 1 =
          ((α - algebraMap ℚ M (reSeq u (sub k))) ^ 2 + algebraMap ℚ M (imSeq u (sub k) ^ 2)) /
            (algebraMap ℚ M (imSeq u (sub k))) ^ 2 := by
        simp only [ι, map_pow]
        field_simp [hbM]
      rw [hdiv, map_div₀, AbsoluteValue.map_pow, hwQ, sq_abs, div_eq_mul_inv]
    have hι_one : Tendsto (fun k ↦ w (ι k)) atTop (𝓝 1) := by
      have h := tendsto_apply_add_mul_of_sq_add_one w hwQ ι hι_zero 0 1
      simpa using h
    let sSeq (k : ℕ) : ℚ :=
      ∑ j ∈ Finset.range (f.natDegree + 1),
        f.coeff j * (reImPow (reSeq u (sub k)) (imSeq u (sub k)) j).1
    let tSeq (k : ℕ) : ℚ :=
      ∑ j ∈ Finset.range (f.natDegree + 1),
        f.coeff j * (reImPow (reSeq u (sub k)) (imSeq u (sub k)) j).2
    have hst_complex (k : ℕ) :
        ((sSeq k : ℚ) : ℂ) + ((tSeq k : ℚ) : ℂ) * Complex.I =
          Polynomial.aeval ((reSeq u (sub k) : ℂ) + (imSeq u (sub k) : ℂ) * Complex.I) f := by
      simp only [sSeq, tSeq, Polynomial.aeval_eq_sum_range, Rat.cast_sum, Rat.cast_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, mul_assoc, ← mul_add, reImPow_complex]
      rfl
    have hst_tendsto : Tendsto (fun k ↦ ((sSeq k : ℚ) : ℂ) + ((tSeq k : ℚ) : ℂ) * Complex.I)
        atTop (𝓝 (u.embedding (Polynomial.aeval α f))) := by
      have hα_lim_C : Tendsto (fun k ↦ (reSeq u (sub k) : ℂ) + (imSeq u (sub k) : ℂ) * Complex.I)
          atTop (𝓝 (u.embedding α)) := by
        have h1 := (Complex.continuous_ofReal.tendsto _).comp hr_lim
        have h2 := ((Complex.continuous_ofReal.tendsto _).comp hi_lim).mul_const Complex.I
        simpa [Complex.re_add_im] using h1.add h2
      have hcont : Continuous (fun z : ℂ ↦ Polynomial.aeval z f) := by
        have hpoly : (fun z : ℂ ↦ Polynomial.aeval z f) = fun z ↦ (f.map (algebraMap ℚ ℂ)).eval z :=
          funext fun z ↦ by rw [Polynomial.aeval_def, Polynomial.eval_map]
        rw [hpoly]
        exact (f.map (algebraMap ℚ ℂ)).continuous
      have h1 : u.embedding (Polynomial.aeval α f) = Polynomial.aeval (u.embedding α) f := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1; exact RingHom.ext fun q ↦ by simp
      rw [h1]
      exact ((hcont.tendsto _).comp hα_lim_C).congr fun k ↦ (hst_complex k).symm
    have hs_tendsto : Tendsto (fun k ↦ (sSeq k : ℝ)) atTop
        (𝓝 (u.embedding (Polynomial.aeval α f)).re) :=
      ((Complex.continuous_re.tendsto _).comp hst_tendsto).congr fun k ↦ by simp
    have ht_tendsto : Tendsto (fun k ↦ (tSeq k : ℝ)) atTop
        (𝓝 (u.embedding (Polynomial.aeval α f)).im) :=
      ((Complex.continuous_im.tendsto _).comp hst_tendsto).congr fun k ↦ by simp
    have herr_zero : Tendsto (fun k ↦ w (Polynomial.aeval α f -
        (algebraMap ℚ M (sSeq k) + algebraMap ℚ M (tSeq k) * ι k))) atTop (𝓝 0) := by
      set A : ℝ := |(u.embedding α).re| + 1
      set B : ℝ := |(u.embedding α).im| + 1
      have hab_bdd : ∀ᶠ k in atTop,
          |(reSeq u (sub k) : ℝ)| ≤ A ∧ |(imSeq u (sub k) : ℝ)| ≤ B ∧ w (ι k) ≤ 2 := by
        have h1 := hr_lim.abs.eventually (ge_mem_nhds (by linarith : |(u.embedding α).re| < A))
        have h2 := hi_lim.abs.eventually (ge_mem_nhds (by linarith : |(u.embedding α).im| < B))
        have h3 := hι_one.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
        exact h1.and (h2.and h3)
      have hunif (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℚ) (z : M),
          |(a : ℝ)| ≤ A → |(b : ℝ)| ≤ B → w z ≤ 2 →
          w ((algebraMap ℚ M a + algebraMap ℚ M b * z) ^ j -
            (algebraMap ℚ M (reImPow a b j).1 + algebraMap ℚ M (reImPow a b j).2 * z)) ≤
              C * w (z ^ 2 + 1) := by
        induction j with
        | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp [reImPow]⟩
        | succ j ih =>
          obtain ⟨C, hC0, hC⟩ := ih
          refine ⟨C * (A + B * 2) + B * (A + B) ^ j, by positivity, fun a b z ha hb hz ↦ ?_⟩
          set ma := algebraMap ℚ M a
          set mb := algebraMap ℚ M b
          set r := algebraMap ℚ M (reImPow a b j).1
          set m := algebraMap ℚ M (reImPow a b j).2
          have hstep :
              (ma + mb * z) ^ (j + 1) -
                (algebraMap ℚ M (reImPow a b (j + 1)).1 +
                  algebraMap ℚ M (reImPow a b (j + 1)).2 * z) =
              ((ma + mb * z) ^ j - (r + m * z)) * (ma + mb * z) + mb * m * (z ^ 2 + 1) := by
            simp only [reImPow, map_sub, map_add, map_mul, pow_succ]
            ring
          rw [hstep]
          have habz : w (ma + mb * z) ≤ A + B * 2 := by
            calc w (ma + mb * z) ≤ w ma + w (mb * z) := w.add_le _ _
              _ = |(a : ℝ)| + |(b : ℝ)| * w z := by rw [map_mul, hwQ, hwQ]
              _ ≤ A + B * 2 := by gcongr
          have hm_le : |((reImPow a b j).2 : ℝ)| ≤ (A + B) ^ j := by
            have h1 := (abs_reImPow_le a b j).2
            have hnorm : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ A + B := by
              calc ‖(a : ℂ) + (b : ℂ) * Complex.I‖
                  ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * Complex.I‖ := norm_add_le _ _
                _ = |(a : ℝ)| + |(b : ℝ)| := by simp
                _ ≤ A + B := add_le_add ha hb
            exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm j)
          calc w (((ma + mb * z) ^ j - (r + m * z)) * (ma + mb * z) + mb * m * (z ^ 2 + 1))
              ≤ w (((ma + mb * z) ^ j - (r + m * z)) * (ma + mb * z)) +
                  w (mb * m * (z ^ 2 + 1)) := w.add_le _ _
            _ = w ((ma + mb * z) ^ j - (r + m * z)) * w (ma + mb * z) +
                  |(b : ℝ)| * |((reImPow a b j).2 : ℝ)| * w (z ^ 2 + 1) := by
                rw [map_mul, map_mul, map_mul, hwQ, hwQ]
            _ ≤ (C * w (z ^ 2 + 1)) * (A + B * 2) + B * (A + B) ^ j * w (z ^ 2 + 1) := by
                gcongr
                exact hC a b z ha hb hz
            _ = (C * (A + B * 2) + B * (A + B) ^ j) * w (z ^ 2 + 1) := by ring
      choose Cj hCj0 hCj using hunif
      set Ctot : ℝ := ∑ j ∈ Finset.range (f.natDegree + 1), |(f.coeff j : ℝ)| * Cj j
      have h0 : Tendsto (fun k ↦ Ctot * w (ι k ^ 2 + 1)) atTop (𝓝 0) := by
        simpa using hι_zero.const_mul Ctot
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ w.nonneg _) ?_ h0
      filter_upwards [hb_ne, hab_bdd] with k hk ⟨ha, hb, hz⟩
      have hα_eq : α = algebraMap ℚ M (reSeq u (sub k)) +
          algebraMap ℚ M (imSeq u (sub k)) * ι k := by
        have hbM : algebraMap ℚ M (imSeq u (sub k)) ≠ 0 :=
          (map_ne_zero (algebraMap ℚ M)).mpr hk
        simp only [ι]
        field_simp [hbM]
        ring
      have hdiff :
          Polynomial.aeval α f - (algebraMap ℚ M (sSeq k) + algebraMap ℚ M (tSeq k) * ι k) =
          ∑ j ∈ Finset.range (f.natDegree + 1), algebraMap ℚ M (f.coeff j) *
            ((algebraMap ℚ M (reSeq u (sub k)) + algebraMap ℚ M (imSeq u (sub k)) * ι k) ^ j -
              (algebraMap ℚ M (reImPow (reSeq u (sub k)) (imSeq u (sub k)) j).1 +
                algebraMap ℚ M (reImPow (reSeq u (sub k)) (imSeq u (sub k)) j).2 * ι k)) := by
        rw [Polynomial.aeval_eq_sum_range]
        simp only [sSeq, tSeq, map_sum, map_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, Algebra.smul_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hα_eq]
        ring
      rw [hdiff]
      calc w (∑ j ∈ Finset.range (f.natDegree + 1), algebraMap ℚ M (f.coeff j) * _)
          ≤ ∑ j ∈ Finset.range (f.natDegree + 1), w (algebraMap ℚ M (f.coeff j) * _) :=
            w.sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (f.natDegree + 1),
              |(f.coeff j : ℝ)| * (Cj j * w (ι k ^ 2 + 1)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [map_mul, hwQ]
            exact mul_le_mul_of_nonneg_left (hCj j _ _ (ι k) ha hb hz) (abs_nonneg _)
        _ = Ctot * w (ι k ^ 2 + 1) := by
            simp only [Ctot, Finset.sum_mul, mul_assoc]
    set z := u.embedding (Polynomial.aeval α f)
    suffices h : ∀ ε > 0, |u.val (Polynomial.aeval α f) - w (Polynomial.aeval α f)| ≤ ε by
      by_contra hne
      have hpos : 0 < |u.val (Polynomial.aeval α f) - w (Polynomial.aeval α f)| :=
        abs_pos.mpr (sub_ne_zero.mpr hne)
      linarith [h _ (half_pos hpos)]
    intro ε hε
    obtain ⟨s', hs1, hs2⟩ := exists_rat_btwn (show z.re - ε / 10 < z.re + ε / 10 by linarith)
    obtain ⟨t', ht1, ht2⟩ := exists_rat_btwn (show z.im - ε / 10 < z.im + ε / 10 by linarith)
    have hs'_dist : |(s' : ℝ) - z.re| < ε / 10 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have ht'_dist : |(t' : ℝ) - z.im| < ε / 10 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hnorm_z : |‖z‖ - ‖(s' : ℂ) + (t' : ℂ) * Complex.I‖| < ε / 5 := by
      have h1 : |‖z‖ - ‖(s' : ℂ) + (t' : ℂ) * Complex.I‖| ≤
          ‖z - ((s' : ℂ) + (t' : ℂ) * Complex.I)‖ := abs_norm_sub_norm_le _ _
      have h2 : ‖z - ((s' : ℂ) + (t' : ℂ) * Complex.I)‖ ≤
          |z.re - (s' : ℝ)| + |z.im - (t' : ℝ)| := by
        have hdecomp : z - ((s' : ℂ) + (t' : ℂ) * Complex.I) =
            ((z.re - (s' : ℝ) : ℝ) : ℂ) + ((z.im - (t' : ℝ) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        rw [hdecomp]
        calc ‖((z.re - (s' : ℝ) : ℝ) : ℂ) + ((z.im - (t' : ℝ) : ℝ) : ℂ) * Complex.I‖
            ≤ ‖((z.re - (s' : ℝ) : ℝ) : ℂ)‖ + ‖((z.im - (t' : ℝ) : ℝ) : ℂ) * Complex.I‖ :=
              norm_add_le _ _
          _ = |z.re - (s' : ℝ)| + |z.im - (t' : ℝ)| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
      rw [abs_sub_comm z.re, abs_sub_comm z.im] at h2
      linarith
    have hlim_st' := tendsto_apply_add_mul_of_sq_add_one w hwQ ι hι_zero s' t'
    have hev : ∀ᶠ k in atTop,
        |w (algebraMap ℚ M s' + algebraMap ℚ M t' * ι k) - ‖(s' : ℂ) + (t' : ℂ) * Complex.I‖| <
          ε / 10 ∧
        w (Polynomial.aeval α f - (algebraMap ℚ M (sSeq k) + algebraMap ℚ M (tSeq k) * ι k)) <
          ε / 10 ∧
        |(sSeq k : ℝ) - z.re| < ε / 10 ∧
        |(tSeq k : ℝ) - z.im| < ε / 10 ∧
        w (ι k) ≤ 2 := by
      refine (hlim_st'.eventually (Metric.ball_mem_nhds _ (by linarith))).and ?_
      refine (herr_zero.eventually (gt_mem_nhds (by linarith))).and ?_
      refine (hs_tendsto.eventually (Metric.ball_mem_nhds _ (by linarith))).and ?_
      refine (ht_tendsto.eventually (Metric.ball_mem_nhds _ (by linarith))).and ?_
      exact hι_one.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
    obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := hev.exists
    have hwk : |w (Polynomial.aeval α f) - w (algebraMap ℚ M s' + algebraMap ℚ M t' * ι k)| <
        ε / 10 + ε / 5 + 2 * (ε / 5) := by
      have h1 := abs_sub_apply_le w (Polynomial.aeval α f)
        (algebraMap ℚ M s' + algebraMap ℚ M t' * ι k)
      have hdecomp : Polynomial.aeval α f - (algebraMap ℚ M s' + algebraMap ℚ M t' * ι k) =
          (Polynomial.aeval α f - (algebraMap ℚ M (sSeq k) + algebraMap ℚ M (tSeq k) * ι k)) +
            (algebraMap ℚ M (sSeq k - s') + algebraMap ℚ M (tSeq k - t') * ι k) := by
        simp only [map_sub]
        ring
      rw [hdecomp] at h1
      have h2 := w.add_le
        (Polynomial.aeval α f - (algebraMap ℚ M (sSeq k) + algebraMap ℚ M (tSeq k) * ι k))
        (algebraMap ℚ M (sSeq k - s') + algebraMap ℚ M (tSeq k - t') * ι k)
      have h3 := w.add_le (algebraMap ℚ M (sSeq k - s')) (algebraMap ℚ M (tSeq k - t') * ι k)
      rw [map_mul, hwQ, hwQ, Rat.cast_sub, Rat.cast_sub] at h3
      have hds : |(sSeq k : ℝ) - (s' : ℝ)| < ε / 5 := by
        have := abs_sub_le (sSeq k : ℝ) z.re (s' : ℝ)
        rw [abs_sub_comm z.re (s' : ℝ)] at this
        linarith
      have hdt : |(tSeq k : ℝ) - (t' : ℝ)| < ε / 5 := by
        have := abs_sub_le (tSeq k : ℝ) z.im (t' : ℝ)
        rw [abs_sub_comm z.im (t' : ℝ)] at this
        linarith
      have hmul : |(tSeq k : ℝ) - (t' : ℝ)| * w (ι k) ≤ (ε / 5) * 2 := by
        nlinarith [abs_nonneg ((tSeq k : ℝ) - (t' : ℝ)), w.nonneg (ι k)]
      linarith
    have hu_eq : u.val (Polynomial.aeval α f) = ‖z‖ := by
      rw [show u.val (Polynomial.aeval α f) = u (Polynomial.aeval α f) from rfl,
        ← InfinitePlace.norm_embedding_eq]
    rw [hu_eq]
    have htri := abs_sub_le ‖z‖ ‖(s' : ℂ) + (t' : ℂ) * Complex.I‖ (w (Polynomial.aeval α f))
    have htri2 := abs_sub_le ‖(s' : ℂ) + (t' : ℂ) * Complex.I‖
      (w (algebraMap ℚ M s' + algebraMap ℚ M t' * ι k)) (w (Polynomial.aeval α f))
    rw [abs_sub_comm ‖(s' : ℂ) + (t' : ℂ) * Complex.I‖
      (w (algebraMap ℚ M s' + algebraMap ℚ M t' * ι k))] at htri2
    rw [abs_sub_comm (w (algebraMap ℚ M s' + algebraMap ℚ M t' * ι k))
      (w (Polynomial.aeval α f))] at htri2
    linarith

/-- Any real absolute value `w` on a number field `M` lying over an infinite place `v` of a
subfield `K` is the absolute value of an `InfinitePlace M` lying over `v`. -/
theorem exists_infinitePlace_eq_of_liesOver {K M : Type*} [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M]
    (v : InfinitePlace K) (w : AbsoluteValue M ℝ) [w.LiesOver v.val] :
    ∃ u : InfinitePlace M, u.val = w ∧ u.LiesOver v := by
  have hwQ (q : ℚ) : w (algebraMap ℚ M q) = |(q : ℝ)| := by
    have hcomp : algebraMap ℚ M q = algebraMap K M (algebraMap ℚ K q) :=
      IsScalarTower.algebraMap_apply ℚ K M q
    rw [hcomp, LiesOver.apply_algebraMap v.val,
      show v.val (algebraMap ℚ K q) = v (algebraMap ℚ K q) from rfl,
      ← InfinitePlace.norm_embedding_eq]
    have hq : v.embedding (algebraMap ℚ K q) = (q : ℂ) := by simp
    rw [hq, Complex.norm_ratCast]
  obtain ⟨u, hu⟩ := exists_infinitePlace_eq_of_apply_rat w hwQ
  refine ⟨u, hu, ?_⟩
  rw [InfinitePlace.liesOver_iff_comap_eq]
  apply InfinitePlace.ext
  intro x
  change u (algebraMap K M x) = v x
  have hu' : u (algebraMap K M x) = w (algebraMap K M x) := by
    simpa only [InfinitePlace.coe_apply] using
      congrFun (congrArg DFunLike.coe hu) (algebraMap K M x)
  rw [hu', LiesOver.apply_algebraMap v.val]
  rfl

/-- Every infinite place of a number field `M` extends to an infinite place of any larger number
field `E / M`. -/
theorem exists_infinitePlace_liesOver {M E : Type*} [Field M] [NumberField M]
    [Field E] [NumberField E] [Algebra M E] (u : InfinitePlace M) :
    ∃ uE : InfinitePlace E, uE.LiesOver u := by
  have _ : Algebra.IsAlgebraic M E := Algebra.IsAlgebraic.of_finite M E
  obtain ⟨uE, huE⟩ := InfinitePlace.comap_surjective (K := E) u
  exact ⟨uE, InfinitePlace.liesOver_iff_comap_eq.mpr huE⟩

end ArchimedeanClassification

end NumberField.SchmidtReduction
