module

public import PaperLib.NumberTheory.LSeries.DirichletLargeValues

import PaperLib.NumberTheory.LFunctions.DirichletFourthMoment
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Fourth-Moment Halász–Montgomery Large-Values Estimate for Dirichlet Characters

This module establishes, under standard Lean axioms, the fourth-moment Halász–Montgomery
large-values estimate (`PaperLib.DirichletCharacter.exists_large_values_fourthMoment_le`) for dyadic
Dirichlet polynomials twisted by Dirichlet characters of a fixed modulus `l`, deduced from the
Gaussian Halász–Montgomery duality inequality
(`PaperLib.DirichletCharacter.halasz_duality_dirGaussKernel`)
and the hybrid fourth moment of Dirichlet $L$-functions on the critical line.

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real MeasureTheory Filter Topology Set DirichletCharacter PaperLib

namespace PaperLib.DirichletCharacter

/-! ### Section 1: Shifted fourth-moment decomposition -/

private lemma integrable_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma weighted_integral_sq_le {μ a b : ℝ → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (ha : Integrable (fun x ↦ μ x * a x ^ 2)) (hb : Integrable (fun x ↦ μ x * b x ^ 2))
    (hab : Integrable (fun x ↦ μ x * (a x * b x))) :
    (∫ x, μ x * (a x * b x)) ^ 2 ≤ (∫ x, μ x * a x ^ 2) * (∫ x, μ x * b x ^ 2) := by
  set A := ∫ x, μ x * a x ^ 2
  set B := ∫ x, μ x * (a x * b x)
  set C := ∫ x, μ x * b x ^ 2
  have hC : 0 ≤ C := integral_nonneg fun x ↦ mul_nonneg (hμ x) (sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := fun t ↦ by
    have h1 : 0 ≤ ∫ x, μ x * (a x - t * b x) ^ 2 :=
      integral_nonneg fun x ↦ mul_nonneg (hμ x) (sq_nonneg _)
    have hsub : Integrable (fun x ↦ μ x * a x ^ 2 - (2 * t) * (μ x * (a x * b x))) :=
      ha.sub (hab.const_mul (2 * t))
    have hrew : (fun x ↦ μ x * (a x - t * b x) ^ 2) =
        (fun x ↦ (μ x * a x ^ 2 - (2 * t) * (μ x * (a x * b x))) +
          t ^ 2 * (μ x * b x ^ 2)) := funext fun x ↦ by ring
    rw [hrew, integral_add hsub (hb.const_mul (t ^ 2)),
      integral_sub ha (hab.const_mul (2 * t)), integral_const_mul, integral_const_mul] at h1
    linarith
  by_cases hC0 : C = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have := hquad ((A + 1) / (2 * B))
      rw [hC0, mul_zero, add_zero] at this
      have : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hne]
      linarith
    rw [hB0, hC0]; norm_num
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hq := hquad (B / C)
    have : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp [hCpos.ne']; ring
    rw [this] at hq
    exact (div_le_iff₀ hCpos).mp (by linarith : B ^ 2 / C ≤ A)

private lemma weighted_integral_pow_four_le {μ f : ℝ → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (h0 : Integrable μ) (h1 : Integrable (fun x ↦ μ x * f x))
    (h2 : Integrable (fun x ↦ μ x * f x ^ 2)) (h4 : Integrable (fun x ↦ μ x * f x ^ 4)) :
    (∫ x, μ x * f x) ^ 4 ≤ (∫ x, μ x) ^ 3 * (∫ x, μ x * f x ^ 4) := by
  have hcs1 := weighted_integral_sq_le hμ (a := fun _ ↦ 1) (b := f)
    (by simpa using h0) h2 (by simpa using h1)
  have hcs2 := weighted_integral_sq_le hμ (a := fun _ ↦ 1) (b := fun x ↦ f x ^ 2)
    (by simpa using h0) (by simpa [← pow_mul] using h4) (by simpa using h2)
  simp only [one_pow, mul_one, one_mul, ← pow_mul] at hcs1 hcs2
  have hI0 : 0 ≤ ∫ x, μ x := integral_nonneg hμ
  have hI2 : 0 ≤ ∫ x, μ x * f x ^ 2 := integral_nonneg fun x ↦ mul_nonneg (hμ x) (sq_nonneg _)
  calc (∫ x, μ x * f x) ^ 4 = ((∫ x, μ x * f x) ^ 2) ^ 2 := by ring
    _ ≤ ((∫ x, μ x) * ∫ x, μ x * f x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (∫ x, μ x) ^ 2 * (∫ x, μ x * f x ^ 2) ^ 2 := by ring
    _ ≤ (∫ x, μ x) ^ 2 * ((∫ x, μ x) * ∫ x, μ x * f x ^ 4) := by gcongr
    _ = (∫ x, μ x) ^ 3 * ∫ x, μ x * f x ^ 4 := by ring

private lemma finset_sum_pow_four_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by
  have h1 : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  have h2 : (∑ i ∈ s, f i ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ f i ^ 2)
    have h4 : ∑ i ∈ s, (f i ^ 2) ^ 2 = ∑ i ∈ s, f i ^ 4 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    simpa [h4] using h
  calc (∑ i ∈ s, f i) ^ 4 = ((∑ i ∈ s, f i) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, f i ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 4) := by gcongr
    _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by ring

private lemma sum_integral_shifted_fourth_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {l : ℕ} [NeZero l] {T : ℝ}
      (R : DirichletCharacter ℂ l → Finset ℂ), 1 ≤ T →
      (∀ χ, ∀ ρ ∈ R χ, |ρ.im| ≤ T) →
      (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      ∀ (χ₀ : DirichletCharacter ℂ l) (t₀ : ℝ), |t₀| ≤ T →
        ∑ q ∈ (Finset.univ : Finset (DirichletCharacter ℂ l)).sigma R,
          ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
            ‖(χ₀ * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((t₀ - q.2.im + v : ℝ) : ℂ) * I)‖ ^ 4 ≤
          C * ((l : ℝ) * T) ^ (1 + ε) := by
  classical
  obtain ⟨C₄, hC₄, h4th⟩ := exists_sum_integral_norm_LFunction_fourth_le hε
  set ck : ℕ → ℝ := fun k ↦ Real.exp (-((k : ℝ) ^ 2 / 8)) * ((k : ℝ) + 3) ^ (1 + ε)
  have hck_sum : Summable ck := by
    set m : ℕ := ⌈1 + ε⌉₊ + 2
    have hdom : Summable (fun k : ℕ ↦ ((32 : ℝ) ^ m * (m.factorial : ℝ)) * ((k : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _
    refine Summable.of_norm_bounded_eventually_nat hdom ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    rw [Real.norm_of_nonneg (by dsimp [ck]; positivity)]
    have hpow1 : ((k : ℝ) + 3) ^ (1 + ε) ≤ (4 * (k : ℝ)) ^ m := by
      calc ((k : ℝ) + 3) ^ (1 + ε) ≤ ((k : ℝ) + 3) ^ (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith)
              ((Nat.le_ceil (1 + ε)).trans (by norm_cast; omega))
        _ = ((k : ℝ) + 3) ^ m := Real.rpow_natCast _ m
        _ ≤ (4 * (k : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    have hpow2 : (k : ℝ) ^ m * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (2 * m) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hk1 (by omega)
    have hexp := Real.pow_div_factorial_le_exp ((k : ℝ) ^ 2 / 8) (by positivity) m
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hexp
    have hkm : ((k : ℝ) ^ 2 / 8) ^ m = (k : ℝ) ^ (2 * m) / (8 : ℝ) ^ m := by
      rw [div_pow, ← pow_mul]
    rw [hkm, div_le_iff₀ (by positivity)] at hexp
    have hcomb : ((k : ℝ) + 3) ^ (1 + ε) * (k : ℝ) ^ 2 ≤
        ((32 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp ((k : ℝ) ^ 2 / 8) := by
      calc ((k : ℝ) + 3) ^ (1 + ε) * (k : ℝ) ^ 2
          ≤ (4 * (k : ℝ)) ^ m * (k : ℝ) ^ 2 := by gcongr
        _ = (4 : ℝ) ^ m * ((k : ℝ) ^ m * (k : ℝ) ^ 2) := by rw [mul_pow]; ring
        _ ≤ (4 : ℝ) ^ m * (k : ℝ) ^ (2 * m) := by gcongr
        _ ≤ (4 : ℝ) ^ m * (Real.exp ((k : ℝ) ^ 2 / 8) * (m.factorial : ℝ) * (8 : ℝ) ^ m) := by
              gcongr
        _ = ((4 * 8 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp ((k : ℝ) ^ 2 / 8) := by
            rw [mul_pow]; ring
        _ = ((32 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp ((k : ℝ) ^ 2 / 8) := by norm_num
    dsimp only [ck]
    rw [Real.exp_neg, mul_comm (Real.exp _)⁻¹, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h1 := (le_div_iff₀ (sq_pos_of_pos hk_pos)).mpr hcomb
    calc ((k : ℝ) + 3) ^ (1 + ε)
        ≤ ((32 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp ((k : ℝ) ^ 2 / 8) / (k : ℝ) ^ 2 := h1
      _ = (32 : ℝ) ^ m * (m.factorial : ℝ) * ((k : ℝ) ^ 2)⁻¹ * Real.exp ((k : ℝ) ^ 2 / 8) := by
          rw [div_eq_mul_inv]; ring
  set Sc : ℝ := ∑' k : ℕ, ck k
  have hSc_nn : 0 ≤ Sc := tsum_nonneg fun k ↦ by dsimp [ck]; positivity
  refine ⟨10 * C₄ * (Sc + 1), by positivity, fun {l} _ {T} R hT him hsep χ₀ t₀ ht₀ ↦ ?_⟩
  have hshift_int : ∀ (χ : DirichletCharacter ℂ l) (ρ : ℂ),
      Integrable (fun u : ℝ ↦ Real.exp (-((u - (t₀ - ρ.im)) ^ 2 / 4)) *
        ‖(χ₀ * χ⁻¹).LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4) := fun χ ρ ↦ by
    have h := (integrable_exp_neg_quarter_sq_mul_norm_LFunction_pow
      (χ₀ * χ⁻¹) (t₀ - ρ.im) 4).comp_sub_right (t₀ - ρ.im)
    exact h.congr (Filter.Eventually.of_forall fun u ↦ by simp only [add_sub_cancel])
  set g : DirichletCharacter ℂ l → ℝ → ℝ := fun χ u ↦
    (∑ ρ ∈ R χ, Real.exp (-((u - (t₀ - ρ.im)) ^ 2 / 4))) *
      ‖(χ₀ * χ⁻¹).LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4
  have hg_int : ∀ χ : DirichletCharacter ℂ l, Integrable (g χ) := fun χ ↦ by
    have heq : g χ = fun u ↦ ∑ ρ ∈ R χ, Real.exp (-((u - (t₀ - ρ.im)) ^ 2 / 4)) *
        ‖(χ₀ * χ⁻¹).LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4 :=
      funext fun u ↦ Finset.sum_mul ..
    rw [heq]; exact integrable_sum_fun _ fun ρ _ ↦ hshift_int χ ρ
  set H : ℝ → ℝ := fun u ↦ ∑ χ : DirichletCharacter ℂ l, g χ u
  have hH_int : Integrable H := integrable_sum_fun _ fun χ _ ↦ hg_int χ
  have hlhs_eq : ∑ q ∈ (Finset.univ : Finset (DirichletCharacter ℂ l)).sigma R,
        ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
          ‖(χ₀ * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((t₀ - q.2.im + v : ℝ) : ℂ) * I)‖ ^ 4 =
      ∫ u : ℝ, H u := by
    rw [Finset.sum_sigma, integral_sum_fun _ fun χ _ ↦ hg_int χ]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hterm_eq : ∀ ρ ∈ R χ,
        ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
          ‖(χ₀ * χ⁻¹).LFunction ((1 / 2 : ℂ) + ((t₀ - ρ.im + v : ℝ) : ℂ) * I)‖ ^ 4 =
        ∫ u : ℝ, Real.exp (-((u - (t₀ - ρ.im)) ^ 2 / 4)) *
          ‖(χ₀ * χ⁻¹).LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4 := fun ρ _ ↦ by
      have h := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun u : ℝ ↦ Real.exp (-((u - (t₀ - ρ.im)) ^ 2 / 4)) *
          ‖(χ₀ * χ⁻¹).LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4) (t₀ - ρ.im)
      exact (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by simp)).trans h
    rw [Finset.sum_congr rfl hterm_eq, ← integral_sum_fun _ fun ρ _ ↦ hshift_int χ ρ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ (Finset.sum_mul ..).symm)
  set A : ℕ → Set ℝ := fun k ↦ match k with
    | 0 => Set.Icc (-3 * T) (3 * T)
    | k + 1 => {u : ℝ | ((k : ℝ) + 3) * T < |u| ∧ |u| ≤ ((k : ℝ) + 4) * T}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦ by
    cases k with
    | zero => exact measurableSet_Icc
    | succ k =>
      exact (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun m n hmn ↦ by
    wlog hlt : m < n generalizing m n
    · exact (this n m hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    rw [Function.onFun, Set.disjoint_left]; intro u hm hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hlo : ((k : ℝ) + 3) * T < |u| := hn.1
    have hhi : |u| ≤ ((m : ℝ) + 3) * T := by
      cases m with
      | zero => simpa [A, abs_le] using hm
      | succ m' =>
        have : ((m' : ℝ) + 4) = ((m' + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
        rw [← this]; exact hm.2
    have hmk : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
    nlinarith
  have hA_univ : ⋃ k : ℕ, A k = Set.univ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hu : |u| ≤ 3 * T
    · exact ⟨0, by simpa [A, abs_le] using hu⟩
    · push Not at hu
      set m : ℕ := ⌈|u| / T⌉₊
      have hm_gt : (3 : ℝ) < m := by
        have : 3 < |u| / T := (lt_div_iff₀ (by linarith)).mpr (by linarith)
        exact this.trans_le (Nat.le_ceil _)
      have hm4 : 4 ≤ m := by
        by_contra h; push Not at h
        have : (m : ℝ) ≤ 3 := by exact_mod_cast (by omega : m ≤ 3)
        linarith
      refine ⟨m - 3, ?_⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, m - 3 = k + 1 := ⟨m - 4, by omega⟩
      rw [hk]
      have hkm : ((k : ℝ) + 4) = (m : ℝ) := by exact_mod_cast (by omega : k + 4 = m)
      have hkm3 : ((k : ℝ) + 3) = (m : ℝ) - 1 := by linarith
      have hlt_m : (m : ℝ) - 1 < |u| / T := by
        have := Nat.ceil_lt_add_one (div_nonneg (abs_nonneg u) (by linarith : 0 ≤ T))
        dsimp only [m]; linarith
      have hle_m : |u| / T ≤ (m : ℝ) := Nat.le_ceil _
      exact ⟨by rw [hkm3]; exact (lt_div_iff₀ (by linarith)).mp hlt_m,
             by rw [hkm]; exact (div_le_iff₀ (by linarith)).mp hle_m⟩
  have hpiece_bd : ∀ k : ℕ,
      ∫ u in A k, H u ≤ (10 * C₄ * ((l : ℝ) * T) ^ (1 + ε)) * ck k := fun k ↦ by
    set Rk : ℝ := ((k : ℝ) + 3) * T
    have hRk1 : 1 ≤ Rk := by dsimp [Rk]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hA_sub : A k ⊆ Set.Icc (-Rk) Rk := fun u hu ↦ by
      apply abs_le.mp
      cases k with
      | zero => simpa [A, Rk, abs_le] using hu
      | succ k' =>
        have : ((k' : ℝ) + 4) * T = Rk := by dsimp [Rk]; push_cast; ring
        exact this ▸ hu.2
    have hW_bd : ∀ (χ : DirichletCharacter ℂ l) (u : ℝ), u ∈ A k →
        ∑ ρ ∈ R χ, Real.exp (-((u - (t₀ - ρ.im)) ^ 2 / 4)) ≤
          10 * Real.exp (-((k : ℝ) ^ 2 / 8)) := fun χ u hu ↦ by
      have hinj : Set.InjOn (fun ρ : ℂ ↦ t₀ - ρ.im) (R χ : Set ℂ) := fun ρ₁ h₁ ρ₂ h₂ heq ↦ by
        by_contra hne
        have hsep' := hsep χ ρ₁ h₁ ρ₂ h₂ hne
        have him_eq : ρ₁.im = ρ₂.im := by linarith
        rw [him_eq, sub_self, abs_zero] at hsep'; linarith
      have hsep_im : ∀ t₁ ∈ (R χ).image (fun ρ : ℂ ↦ t₀ - ρ.im),
          ∀ t₂ ∈ (R χ).image (fun ρ : ℂ ↦ t₀ - ρ.im), t₁ ≠ t₂ → 1 ≤ |t₁ - t₂| :=
        fun t₁ ht₁ t₂ ht₂ hne ↦ by
          obtain ⟨ρ₁, hρ₁, rfl⟩ := Finset.mem_image.mp ht₁
          obtain ⟨ρ₂, hρ₂, rfl⟩ := Finset.mem_image.mp ht₂
          have h := hsep χ ρ₁ hρ₁ ρ₂ hρ₂ (fun h0 ↦ hne (by rw [h0]))
          rwa [show (t₀ - ρ₁.im) - (t₀ - ρ₂.im) = -(ρ₁.im - ρ₂.im) by ring, abs_neg]
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
        rw [(Finset.sum_image (f := fun t : ℝ ↦ Real.exp (-((u - t) ^ 2 / 4)))
          fun x hx y hy hxy ↦ hinj hx hy hxy).symm]
        exact sum_sep_exp_neg_div_le (c := 4) le_rfl (by norm_num) hsep_im u
      | succ k' =>
        have hterm : ∀ ρ ∈ R χ, Real.exp (-((u - (t₀ - ρ.im)) ^ 2 / 4)) ≤
            Real.exp (-((((k' + 1 : ℕ) : ℝ) ^ 2) / 8)) *
              Real.exp (-((u - (t₀ - ρ.im)) ^ 2 / 8)) := fun ρ hρ ↦ by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have ht_le : |t₀ - ρ.im| ≤ 2 * T := by
            have := abs_sub_le t₀ 0 ρ.im; simp only [sub_zero, zero_sub, abs_neg] at this
            linarith [him χ ρ hρ]
          have hge : ((k' + 1 : ℕ) : ℝ) ≤ |u - (t₀ - ρ.im)| := by
            have htri := abs_add_le (u - (t₀ - ρ.im)) (t₀ - ρ.im)
            rw [sub_add_cancel] at htri
            have hu_lo : ((k' : ℝ) + 3) * T < |u| := hu.1
            have : ((k' + 1 : ℕ) : ℝ) * T ≤ |u| - 2 * T := by push_cast; linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) (k' + 1)]
          have hsq : ((k' + 1 : ℕ) : ℝ) ^ 2 ≤ (u - (t₀ - ρ.im)) ^ 2 := by
            rw [← sq_abs (u - (t₀ - ρ.im))]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hge 2
          linarith
        calc ∑ ρ ∈ R χ, Real.exp (-((u - (t₀ - ρ.im)) ^ 2 / 4))
            ≤ Real.exp (-((((k' + 1 : ℕ) : ℝ) ^ 2) / 8)) *
                ∑ ρ ∈ R χ, Real.exp (-((u - (t₀ - ρ.im)) ^ 2 / 8)) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
          _ = Real.exp (-((((k' + 1 : ℕ) : ℝ) ^ 2) / 8)) *
                ∑ t ∈ (R χ).image (fun ρ : ℂ ↦ t₀ - ρ.im), Real.exp (-((u - t) ^ 2 / 8)) := by
              rw [Finset.sum_image fun x hx y hy hxy ↦ hinj hx hy hxy]
          _ ≤ Real.exp (-((((k' + 1 : ℕ) : ℝ) ^ 2) / 8)) * 10 := by
              gcongr; exact sum_sep_exp_neg_div_le (c := 8) (by norm_num) le_rfl hsep_im u
          _ = 10 * Real.exp (-((((k' + 1 : ℕ) : ℝ) ^ 2) / 8)) := mul_comm _ _
    have hcont4 : ∀ ψ : DirichletCharacter ℂ l,
        Continuous (fun u : ℝ ↦ ‖ψ.LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4) := fun ψ ↦ by
      refine (Continuous.norm (continuous_iff_continuousAt.mpr fun u ↦ ?_)).pow 4
      have hs1 : (1 / 2 : ℂ) + (u : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this
      have hc : ContinuousAt (fun y : ℝ ↦ (1 / 2 : ℂ) + (y : ℂ) * I) u := by fun_prop
      exact (differentiableAt_LFunction ψ _ (Or.inl hs1)).continuousAt.comp
        (f := fun y : ℝ ↦ (1 / 2 : ℂ) + (y : ℂ) * I) hc
    have hsum_chi : ∫ u in A k, H u ≤ 10 * Real.exp (-((k : ℝ) ^ 2 / 8)) *
        ∑ ψ : DirichletCharacter ℂ l,
          ∫ u in (-Rk)..Rk, ‖ψ.LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4 := by
      rw [integral_sum_fun _ fun χ _ ↦ (hg_int χ).integrableOn]
      have hreidx : ∑ χ : DirichletCharacter ℂ l,
            ∫ u in (-Rk)..Rk, ‖(χ₀ * χ⁻¹).LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4 =
          ∑ ψ : DirichletCharacter ℂ l,
            ∫ u in (-Rk)..Rk, ‖ψ.LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4 :=
        Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft χ₀)) _ _ fun _ ↦ rfl
      rw [← hreidx, Finset.mul_sum]
      refine Finset.sum_le_sum fun χ _ ↦ ?_
      have hint_Icc : IntegrableOn
          (fun u : ℝ ↦ ‖(χ₀ * χ⁻¹).LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4)
          (Set.Icc (-Rk) Rk) volume := (hcont4 (χ₀ * χ⁻¹)).continuousOn.integrableOn_Icc
      calc ∫ u in A k, g χ u
          ≤ ∫ u in A k, (10 * Real.exp (-((k : ℝ) ^ 2 / 8))) *
              ‖(χ₀ * χ⁻¹).LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4 := by
            refine setIntegral_mono_on (hg_int χ).integrableOn
              ((hint_Icc.mono_set hA_sub).const_mul _) (hA_meas k) fun u hu ↦ ?_
            exact mul_le_mul_of_nonneg_right (hW_bd χ u hu) (by positivity)
        _ = (10 * Real.exp (-((k : ℝ) ^ 2 / 8))) *
              ∫ u in A k, ‖(χ₀ * χ⁻¹).LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4 :=
            integral_const_mul _ _
        _ ≤ (10 * Real.exp (-((k : ℝ) ^ 2 / 8))) *
              ∫ u in Set.Icc (-Rk) Rk,
                ‖(χ₀ * χ⁻¹).LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4 :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_Icc
              (Filter.Eventually.of_forall fun _ ↦ by positivity)
              (MeasureTheory.ae_subset.mpr (by simp [Set.sdiff_eq_empty.mpr hA_sub])))
              (by positivity)
        _ = (10 * Real.exp (-((k : ℝ) ^ 2 / 8))) *
              ∫ u in (-Rk)..Rk, ‖(χ₀ * χ⁻¹).LFunction ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 4 := by
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
              intervalIntegral.integral_of_le (by linarith)]
    calc ∫ u in A k, H u
        ≤ 10 * Real.exp (-((k : ℝ) ^ 2 / 8)) * (C₄ * ((l : ℝ) * Rk) ^ (1 + ε)) :=
          hsum_chi.trans (mul_le_mul_of_nonneg_left (h4th l Rk hRk1) (by positivity))
      _ = (10 * C₄ * ((l : ℝ) * T) ^ (1 + ε)) * ck k := by
          have : ((l : ℝ) * Rk) ^ (1 + ε) =
              ((l : ℝ) * T) ^ (1 + ε) * ((k : ℝ) + 3) ^ (1 + ε) := by
            rw [show (l : ℝ) * Rk = ((l : ℝ) * T) * ((k : ℝ) + 3) by dsimp [Rk]; ring,
              Real.mul_rpow (by positivity) (by positivity)]
          rw [this]; dsimp only [ck]; ring
  rw [hlhs_eq, ← MeasureTheory.setIntegral_univ, ← hA_univ,
    MeasureTheory.integral_iUnion hA_meas hA_disj (by rw [hA_univ]; exact hH_int.integrableOn)]
  have hsum_A : Summable (fun k : ℕ ↦ ∫ u in A k, H u) :=
    (MeasureTheory.hasSum_integral_iUnion hA_meas hA_disj
      (by rw [hA_univ]; exact hH_int.integrableOn)).summable
  calc ∑' k : ℕ, ∫ u in A k, H u
      ≤ ∑' k : ℕ, (10 * C₄ * ((l : ℝ) * T) ^ (1 + ε)) * ck k :=
        hsum_A.tsum_le_tsum hpiece_bd (hck_sum.mul_left _)
    _ = 10 * C₄ * Sc * ((l : ℝ) * T) ^ (1 + ε) := by rw [tsum_mul_left]; ring
    _ ≤ 10 * C₄ * (Sc + 1) * ((l : ℝ) * T) ^ (1 + ε) := by gcongr; linarith

/-! ### Section 2: Fourth-moment Halász–Montgomery large-values theorem -/

/-- **Fourth-moment Halász–Montgomery large-values theorem** for a fixed modulus `l`:
for every `ε > 0`, there exists `C > 0` such that for any `l ≥ 1`, `T ≥ 1`, `M ≥ 1`,
`3 / 4 ≤ σ ≤ 1`, `V > 0`, coefficients `a : ℕ → ℂ`, and `1`-separated sets `R χ` in
`[σ, 1] × [-T, T]` where `V ≤ ‖∑_{M < n ≤ 2M} a n * χ n * n ^ (-ρ)‖`,
`∑ χ, |R χ| ≤ C * (l * T) ^ ε * (G * M / V ^ 2 + G ^ 4 * M ^ 2 * (l * T) / V ^ 8)`. -/
theorem exists_large_values_fourthMoment_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {l : ℕ} [NeZero l] {T : ℝ} {M : ℕ} {σ V : ℝ}
      (a : ℕ → ℂ) (R : DirichletCharacter ℂ l → Finset ℂ),
      1 ≤ T → 1 ≤ M → 3 / 4 ≤ σ → σ ≤ 1 → 0 < V →
      (∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
      (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ χ, ∀ ρ ∈ R χ,
        V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * χ n * (n : ℂ) ^ (-ρ)‖) →
      let G : ℝ := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
      (∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ)) ≤
        C * ((l : ℝ) * T) ^ ε * (G * (M : ℝ) / V ^ 2 +
          G ^ 4 * (M : ℝ) ^ 2 * ((l : ℝ) * T) / V ^ 8) := by
  obtain ⟨C₄, hC₄, h4th⟩ := sum_integral_shifted_fourth_le hε
  set I₀ : ℝ := ∫ v : ℝ, Real.exp (-(v ^ 2 / 4))
  have hI₀_int : Integrable (fun v : ℝ ↦ Real.exp (-(v ^ 2 / 4))) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).congr
      (Filter.Eventually.of_forall fun v ↦ congrArg Real.exp (by ring))
  have hI₀_eq : I₀ = 2 * Real.sqrt π := by
    have h1 : I₀ = ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * v ^ 2) :=
      integral_congr_ae (Filter.Eventually.of_forall fun v ↦ congrArg Real.exp (by ring))
    rw [h1, integral_gaussian (1 / 4 : ℝ), show π / (1 / 4 : ℝ) = 4 * π by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hI₀_pos : 0 < I₀ := by rw [hI₀_eq]; positivity
  set C₁ : ℝ := 60 * Real.exp 1
  set C₂ : ℝ := (2 * Real.exp 1) ^ 4 * I₀ ^ 3 * C₄
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity),
    fun {l} _ {T M σ V} a R hT hM hσ_lo _ hV hbox hsep hlarge ↦ ?_⟩
  dsimp only
  set G : ℝ := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
  set P := (Finset.univ : Finset (DirichletCharacter ℂ l)).sigma R
  have hcard : (∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ)) = (P.card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
  rw [hcard]
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos l)
  have hlT1 : (1 : ℝ) ≤ (l : ℝ) * T := one_le_mul_of_one_le_of_one_le hl1 hT
  have hhal := halasz_duality_dirGaussKernel a R hM hσ_lo hV
    (fun χ ρ hρ ↦ ⟨(hbox χ ρ hρ).1, (hbox χ ρ hρ).2.1⟩) hsep hlarge
  set S_crit : ℝ := ∑ p ∈ P, ∑ q ∈ P,
    ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
      ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖
  have hSp_bd : ∀ p ∈ P,
      (∑ q ∈ P, ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
        ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖) ^ 4 ≤
      (P.card : ℝ) ^ 3 * I₀ ^ 3 * (C₄ * ((l : ℝ) * T) ^ (1 + ε)) := fun p hp ↦ by
    have hpim : |p.2.im| ≤ T := (hbox p.1 p.2 (Finset.mem_sigma.mp hp).2).2.2
    have hq4 : ∀ q ∈ P,
        (∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
          ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖) ^ 4 ≤
        I₀ ^ 3 * ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
          ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖ ^ 4 :=
      fun q _ ↦ weighted_integral_pow_four_le (fun _ ↦ (Real.exp_pos _).le) hI₀_int
        ((integrable_exp_neg_quarter_sq_mul_norm_LFunction_pow
          (p.1 * q.1⁻¹) (p.2.im - q.2.im) 1).congr
          (Filter.Eventually.of_forall fun _ ↦ by simp only [pow_one]))
        (integrable_exp_neg_quarter_sq_mul_norm_LFunction_pow (p.1 * q.1⁻¹) (p.2.im - q.2.im) 2)
        (integrable_exp_neg_quarter_sq_mul_norm_LFunction_pow (p.1 * q.1⁻¹) (p.2.im - q.2.im) 4)
    calc (∑ q ∈ P, _) ^ 4
        ≤ (P.card : ℝ) ^ 3 * ∑ q ∈ P, (∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
            ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖) ^ 4 :=
          finset_sum_pow_four_le P _
      _ ≤ (P.card : ℝ) ^ 3 * (I₀ ^ 3 * ∑ q ∈ P, ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
            ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖ ^ 4) := by
          gcongr; rw [Finset.mul_sum]; exact Finset.sum_le_sum hq4
      _ ≤ (P.card : ℝ) ^ 3 * (I₀ ^ 3 * (C₄ * ((l : ℝ) * T) ^ (1 + ε))) := by
          gcongr; exact h4th R hT (fun χ ρ hρ ↦ (hbox χ ρ hρ).2.2) hsep p.1 p.2.im hpim
      _ = _ := by ring
  have hScrit4 : S_crit ^ 4 ≤ (P.card : ℝ) ^ 7 * I₀ ^ 3 * (C₄ * ((l : ℝ) * T) ^ (1 + ε)) := by
    calc S_crit ^ 4
        ≤ (P.card : ℝ) ^ 3 * ∑ p ∈ P, (∑ q ∈ P, ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
            ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖) ^ 4 :=
          finset_sum_pow_four_le P _
      _ ≤ (P.card : ℝ) ^ 3 * ∑ _p ∈ P,
            ((P.card : ℝ) ^ 3 * I₀ ^ 3 * (C₄ * ((l : ℝ) * T) ^ (1 + ε))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hSp_bd) (by positivity)
      _ = _ := by simp; ring
  by_cases hP0 : P.card = 0
  · rw [hP0, Nat.cast_zero]; positivity
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP0)
  have hlT_eps : (1 : ℝ) ≤ ((l : ℝ) * T) ^ ε := Real.one_le_rpow hlT1 hε.le
  rcases le_total ((30 * Real.exp 1) * G * (M : ℝ) * (P.card : ℝ))
      (Real.exp 1 * G * Real.sqrt (M : ℝ) * S_crit) with hcase | hcase
  · have h2 : (P.card : ℝ) ^ 2 * V ^ 2 ≤ 2 * Real.exp 1 * G * Real.sqrt (M : ℝ) * S_crit := by
      linarith
    have h8 : ((P.card : ℝ) ^ 2 * V ^ 2) ^ 4 ≤
        (2 * Real.exp 1 * G * Real.sqrt (M : ℝ)) ^ 4 * S_crit ^ 4 :=
      (pow_le_pow_left₀ (by positivity) h2 4).trans_eq (mul_pow _ _ 4)
    have hM4 : (Real.sqrt (M : ℝ)) ^ 4 = (M : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg M)]
    have h8' : (P.card : ℝ) ^ 8 * V ^ 8 ≤
        C₂ * G ^ 4 * (M : ℝ) ^ 2 * ((l : ℝ) * T) ^ (1 + ε) * (P.card : ℝ) ^ 7 := by
      calc (P.card : ℝ) ^ 8 * V ^ 8 = ((P.card : ℝ) ^ 2 * V ^ 2) ^ 4 := by ring
        _ ≤ (2 * Real.exp 1 * G * Real.sqrt (M : ℝ)) ^ 4 *
              ((P.card : ℝ) ^ 7 * I₀ ^ 3 * (C₄ * ((l : ℝ) * T) ^ (1 + ε))) :=
            h8.trans (by gcongr)
        _ = C₂ * G ^ 4 * ((Real.sqrt (M : ℝ)) ^ 4) * ((l : ℝ) * T) ^ (1 + ε) *
              (P.card : ℝ) ^ 7 := by dsimp only [C₂]; ring
        _ = _ := by rw [hM4]
    have hP_le : (P.card : ℝ) * V ^ 8 ≤
        C₂ * G ^ 4 * (M : ℝ) ^ 2 * ((l : ℝ) * T) ^ (1 + ε) := by
      have hP7 : (0 : ℝ) < (P.card : ℝ) ^ 7 := pow_pos hPpos 7
      nlinarith [show (P.card : ℝ) ^ 8 * V ^ 8 = ((P.card : ℝ) * V ^ 8) * (P.card : ℝ) ^ 7 by ring]
    have hdiv : (P.card : ℝ) ≤
        C₂ * ((l : ℝ) * T) ^ ε * (G ^ 4 * (M : ℝ) ^ 2 * ((l : ℝ) * T) / V ^ 8) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hV 8)]
      have hlT_add : ((l : ℝ) * T) ^ (1 + ε) = ((l : ℝ) * T) ^ ε * ((l : ℝ) * T) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
      rw [hlT_add] at hP_le; linarith
    refine hdiv.trans ?_
    have hadd : G ^ 4 * (M : ℝ) ^ 2 * ((l : ℝ) * T) / V ^ 8 ≤
        G * (M : ℝ) / V ^ 2 + G ^ 4 * (M : ℝ) ^ 2 * ((l : ℝ) * T) / V ^ 8 :=
      le_add_of_nonneg_left (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)) hadd
      (by positivity) (by positivity)
  · have h1 : (P.card : ℝ) ^ 2 * V ^ 2 ≤ C₁ * G * (M : ℝ) * (P.card : ℝ) := by
      dsimp only [C₁]; linarith
    have hP_le : (P.card : ℝ) ≤ C₁ * (G * (M : ℝ) / V ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hV)]
      nlinarith [show (P.card : ℝ) ^ 2 * V ^ 2 = ((P.card : ℝ) * V ^ 2) * (P.card : ℝ) by ring]
    calc (P.card : ℝ) ≤ C₁ * 1 * (G * (M : ℝ) / V ^ 2) := by linarith
      _ ≤ max C₁ C₂ * ((l : ℝ) * T) ^ ε * (G * (M : ℝ) / V ^ 2 +
            G ^ 4 * (M : ℝ) ^ 2 * ((l : ℝ) * T) / V ^ 8) := by
          gcongr
          · exact le_max_left _ _
          · exact le_add_of_nonneg_right (by positivity)

end PaperLib.DirichletCharacter
