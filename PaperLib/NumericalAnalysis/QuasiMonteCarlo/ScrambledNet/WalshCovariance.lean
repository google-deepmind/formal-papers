module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ScrambledNet.OwenScrambling

import Mathlib.Algebra.Star.BigOperators
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Two-Point Walsh Covariance Under Owen Scrambling

This module establishes the measurability of base-`b` Walsh functions (`QMC.measurable_walsh`,
`QMC.measurable_walshMulti`), defines Owen's one-dimensional scrambling kernel `QMC.owenKernel1D`,
and proves the exact two-point Walsh covariance and orthogonality identity
`QMC.integral_owenScramble_walshMulti_mul_star`.

## Main declarations

- `QMC.owenKernel1D`, `QMC.owenKernel1D_zero`, `QMC.owenKernel1D_self`, `QMC.owenKernel1D_symm`,
  `QMC.abs_owenKernel1D_le_one`, `QMC.owenKernel1D_eq_linear_comb`: one-dimensional Owen scrambling
  kernel and its algebraic/analytic properties.
- `QMC.measurable_walsh`, `QMC.measurable_walshMulti`: Borel measurability of univariate and
  multivariate base-`b` Walsh functions.
- `QMC.integral_owenScramble_walshMulti_mul_star`: exact two-point Walsh orthogonality and
  covariance identity under `owenMeasure b s`.

## References

* Yang Liu, *Integrability of weak mixed first-order derivatives and convergence rates of
  scrambled digital nets*, arXiv:2502.02266 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal QMC
open MeasureTheory Set

namespace QMC

/-! ### One-dimensional Owen kernel and Walsh measurability -/

/-- One-dimensional Owen scrambling kernel at precision `ℓ` for points `x, y ∈ ℝ`. -/
noncomputable def owenKernel1D (b ℓ : ℕ) (x y : ℝ) : ℝ :=
  if ℓ = 0 then 1
  else if ∀ a < ℓ, realDigit b x a = realDigit b y a then 1
  else if ∀ a < ℓ - 1, realDigit b x a = realDigit b y a then -((b : ℝ) - 1)⁻¹
  else 0

lemma owenKernel1D_def (b ℓ : ℕ) (x y : ℝ) :
    owenKernel1D b ℓ x y =
      if ℓ = 0 then 1
      else if ∀ a < ℓ, realDigit b x a = realDigit b y a then 1
      else if ∀ a < ℓ - 1, realDigit b x a = realDigit b y a then -((b : ℝ) - 1)⁻¹
      else 0 := rfl

@[simp, grind =]
lemma owenKernel1D_zero (b : ℕ) (x y : ℝ) : owenKernel1D b 0 x y = 1 := by
  simp [owenKernel1D_def]

@[simp, grind =]
lemma owenKernel1D_self (b ℓ : ℕ) (x : ℝ) : owenKernel1D b ℓ x x = 1 := by
  by_cases hℓ : ℓ = 0 <;> simp [owenKernel1D_def, hℓ]

lemma owenKernel1D_symm (b ℓ : ℕ) (x y : ℝ) : owenKernel1D b ℓ x y = owenKernel1D b ℓ y x := by
  simp only [owenKernel1D_def, eq_comm]

/-- Pointwise bound `|owenKernel1D b ℓ x y| ≤ 1` for `1 < b`. -/
lemma abs_owenKernel1D_le_one {b : ℕ} (hb : 1 < b) (ℓ : ℕ) (x y : ℝ) :
    |owenKernel1D b ℓ x y| ≤ 1 := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rw [owenKernel1D_def]; split_ifs
  · norm_num
  · norm_num
  · rw [abs_neg, abs_of_nonneg (inv_nonneg.2 (by linarith))]
    exact inv_le_one_of_one_le₀ (by linarith)
  · norm_num

/-- Linear-combination representation of `owenKernel1D` for `1 < b` and `0 < ℓ` in terms of
digit-agreement indicators at depths `ℓ` and `ℓ - 1`. -/
lemma owenKernel1D_eq_linear_comb {b ℓ : ℕ} (hb : 1 < b) (hℓ : 0 < ℓ) (x y : ℝ) :
    owenKernel1D b ℓ x y =
      ((b : ℝ) / ((b : ℝ) - 1)) *
          (if ∀ a < ℓ, realDigit b x a = realDigit b y a then 1 else 0) -
        ((b : ℝ) - 1)⁻¹ *
          (if ∀ a < ℓ - 1, realDigit b x a = realDigit b y a then 1 else 0) := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbne : (b : ℝ) - 1 ≠ 0 := by linarith
  rw [owenKernel1D_def, ite_eq_right_of_eq_false _ _ (eq_false hℓ.ne')]
  by_cases h1 : ∀ a < ℓ, realDigit b x a = realDigit b y a
  · have h2 : ∀ a < ℓ - 1, realDigit b x a = realDigit b y a := fun a ha ↦ h1 a (by omega)
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_left_of_eq_true _ _ (eq_true h2)]; field_simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : ∀ a < ℓ - 1, realDigit b x a = realDigit b y a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2)]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false h2)]; ring

/-- Univariate base-`b` Walsh functions are measurable. -/
lemma measurable_walsh (b k : ℕ) : Measurable (walsh b k) := by
  have hdig : ∀ j : ℕ, Measurable (fun x : ℝ ↦ realDigit b x j) := fun j ↦
    (measurable_from_top : Measurable (fun n : ℕ ↦ n % b)).comp
      (Nat.measurable_floor.comp (measurable_id.mul_const _))
  rw [show walsh b k = fun x ↦ ∏ j ∈ Finset.range (digitLen b k),
      walshRoot b ^ (digit b k j * realDigit b x j) from funext (walsh_def b k)]
  exact Finset.measurable_prod _ fun j _ ↦
    (measurable_from_top : Measurable (fun n : ℕ ↦ walshRoot b ^ (digit b k j * n))).comp (hdig j)

/-- Multivariate base-`b` Walsh functions are measurable. -/
lemma measurable_walshMulti (b : ℕ) {s : ℕ} (k : Fin s → ℕ) : Measurable (walshMulti b k) := by
  rw [show walshMulti b k = fun x ↦ ∏ j : Fin s, walsh b (k j) (x j) from
    funext (walshMulti_def b k)]
  exact Finset.measurable_prod _ fun j _ ↦ (measurable_walsh b (k j)).comp (measurable_pi_apply j)

/-! ### Exact two-point Walsh covariance under Owen scrambling -/

private lemma sum_walshRoot_mul_star {b d d' : ℕ} (hb : 0 < b) :
    ∑ r ∈ Finset.range b, walshRoot b ^ (d * r) * star (walshRoot b ^ (d' * r)) =
      if b ∣ d + (b - d' % b) then (b : ℂ) else 0 := by
  have hterm : ∀ r ∈ Finset.range b,
      walshRoot b ^ (d * r) * star (walshRoot b ^ (d' * r)) =
        (walshRoot b ^ (d + (b - d' % b))) ^ r := fun r _ ↦ by
    have hst : star (walshRoot b ^ (d' * r)) = (walshRoot b ^ (b - d' % b)) ^ r := by
      rw [pow_mul, star_pow, star_walshRoot_pow hb]
    rw [hst, pow_mul, pow_add, mul_pow]
  rw [Finset.sum_congr rfl hterm]; exact sum_walshRoot_pow hb

private lemma dvd_add_sub_mod_iff {b d d' : ℕ} (hd : d < b) (hd' : d' < b) :
    b ∣ d + (b - d' % b) ↔ d = d' := by
  rw [Nat.mod_eq_of_lt hd']; constructor
  · rintro ⟨q, hq⟩; have hpos : 0 < d + (b - d') := by omega
    have hlt2 : d + (b - d') < 2 * b := by omega
    have hq1 : q = 1 := by nlinarith
    subst hq1; omega
  · intro heq; exact ⟨1, by omega⟩

private lemma integral_uniformPerm_eq {b : ℕ} (f : Equiv.Perm (Fin b) → ℂ) :
    ∫ π : Equiv.Perm (Fin b), f π ∂(uniformPermMeasure b) =
      (((Fintype.card (Equiv.Perm (Fin b)) : ℝ)⁻¹ : ℝ) : ℂ) * ∑ π : Equiv.Perm (Fin b), f π := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Complex.real_smul]; congr 1
  rw [Measure.real, uniformPermMeasure_def, Measure.uniformOfFinset_apply, Finset.card_univ]
  have hcard : ∀ inst : DecidablePred (· ∈ ({π} : Set (Equiv.Perm (Fin b)))),
      (@Finset.univ (Equiv.Perm (Fin b)) _).filter (· ∈ ({π} : Set _)) = {π} := fun _ ↦ by
    ext a; simp
  rw [hcard _, Finset.card_singleton, Nat.cast_one, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

private lemma integral_uniformPerm_eval_fun {b : ℕ} (c : Fin b) (f : Fin b → ℂ) :
    ∫ π : Equiv.Perm (Fin b), f (π c) ∂(uniformPermMeasure b) =
      (((b : ℝ)⁻¹ : ℝ) : ℂ) * ∑ r : Fin b, f r := by
  classical
  rw [integral_uniformPerm_eq,
    ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin b))))
      (t := (Finset.univ : Finset (Fin b))) (g := fun π ↦ π c) (fun _ _ ↦ Finset.mem_univ _),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.1 hπ).2], Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc]
  congr 1
  have heval := uniformPermMeasure_eval_eq c r
  rw [uniformPermMeasure_def, Measure.uniformOfFinset_apply, Finset.card_univ] at heval
  have hreal : ((Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π c = r).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin b)) : ℝ) = (b : ℝ)⁻¹ := by
    simpa [ENNReal.toReal_div, ENNReal.toReal_inv] using congrArg ENNReal.toReal heval
  exact_mod_cast (by simpa [div_eq_mul_inv, mul_comm] using hreal)

private lemma integral_uniformPerm_single {b : ℕ} (hb : 1 < b) (d : ℕ) (hd : d < b) (c : Fin b) :
    ∫ π : Equiv.Perm (Fin b), walshRoot b ^ (d * (π c).val) ∂(uniformPermMeasure b) =
      if d = 0 then 1 else 0 := by
  have hbpos : 0 < b := by omega
  rw [integral_uniformPerm_eval_fun c (fun r ↦ walshRoot b ^ (d * r.val)),
    Fin.sum_univ_eq_sum_range (fun r ↦ walshRoot b ^ (d * r)),
    Finset.sum_congr rfl (fun r _ ↦ by rw [← pow_mul] :
      ∀ r ∈ Finset.range b, walshRoot b ^ (d * r) = (walshRoot b ^ d) ^ r),
    sum_walshRoot_pow hbpos]
  by_cases hd0 : d = 0
  · subst hd0; simp only [dvd_zero, ↓reduceIte, Complex.ofReal_inv, Complex.ofReal_natCast]
    have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hbpos.ne'; field_simp
  · simp [hd0, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hd0) hd]

private lemma integral_uniformPerm_same {b : ℕ} (hb : 1 < b) {d d' : ℕ} (hd : d < b) (hd' : d' < b)
    (c : Fin b) :
    ∫ π : Equiv.Perm (Fin b),
        walshRoot b ^ (d * (π c).val) * star (walshRoot b ^ (d' * (π c).val))
        ∂(uniformPermMeasure b) =
      if d = d' then 1 else 0 := by
  have hbpos : 0 < b := by omega
  rw [integral_uniformPerm_eval_fun c
      (fun r ↦ walshRoot b ^ (d * r.val) * star (walshRoot b ^ (d' * r.val))),
    Fin.sum_univ_eq_sum_range (fun r ↦ walshRoot b ^ (d * r) * star (walshRoot b ^ (d' * r))),
    sum_walshRoot_mul_star hbpos]
  simp only [dvd_add_sub_mod_iff hd hd', Complex.ofReal_inv, Complex.ofReal_natCast]
  by_cases hdd' : d = d'
  · subst hdd'; simp only [↓reduceIte]
    have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hbpos.ne'; field_simp
  · simp [hdd']

private lemma integral_uniformPerm_pair {b : ℕ} (hb : 1 < b) {d d' : ℕ} (hd : d < b) (hd' : d' < b)
    {c c' : Fin b} (hcc : c ≠ c') :
    ∫ π : Equiv.Perm (Fin b),
        walshRoot b ^ (d * (π c).val) * star (walshRoot b ^ (d' * (π c').val))
        ∂(uniformPermMeasure b) =
      if d = d' then (if d = 0 then 1 else -(((b : ℝ) - 1)⁻¹ : ℂ)) else 0 := by
  classical
  have hbpos : 0 < b := by omega
  let offDiag : Finset (Fin b × Fin b) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  rw [integral_uniformPerm_eq, ← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm (Fin b)))) (t := offDiag)
      (g := fun π ↦ (π c, π c')) (fun π _ ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ _, fun heq ↦ hcc (π.injective heq)⟩), Finset.mul_sum]
  have hfib_eq : ∀ p ∈ offDiag,
      (((Fintype.card (Equiv.Perm (Fin b)) : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin b) ↦ (π c, π c') = p),
          walshRoot b ^ (d * (π c).val) * star (walshRoot b ^ (d' * (π c').val)) =
      ((((b * (b - 1) : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
        (walshRoot b ^ (d * p.1.val) * star (walshRoot b ^ (d' * p.2.val))) := fun p hp ↦ by
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    rw [Finset.sum_congr rfl fun π hπ ↦ by
        have hp1 : π c = p.1 := congrArg Prod.fst (Finset.mem_filter.1 hπ).2
        have hp2 : π c' = p.2 := congrArg Prod.snd (Finset.mem_filter.1 hπ).2
        rw [hp1, hp2], Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; congr 1
    have hpair := uniformPermMeasure_pair_eq hcc hpne
    rw [uniformPermMeasure_def, Measure.uniformOfFinset_apply, Finset.card_univ] at hpair
    have hcard : ∀ inst : DecidablePred (· ∈ {π : Equiv.Perm (Fin b) | π c = p.1 ∧ π c' = p.2}),
        (@Finset.univ (Equiv.Perm (Fin b)) _).filter (· ∈ {π | π c = p.1 ∧ π c' = p.2}) =
        Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ (π c, π c') = p := fun _ ↦ by
      ext π; simp [Prod.ext_iff]
    rw [hcard _] at hpair
    have hreal : ((Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ (π c, π c') = p).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin b)) : ℝ) = ((b * (b - 1) : ℕ) : ℝ)⁻¹ := by
      simpa only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_natCast] using
        congrArg ENNReal.toReal hpair
    exact_mod_cast (by simpa [div_eq_mul_inv, mul_comm] using hreal)
  rw [Finset.sum_congr rfl hfib_eq, ← Finset.mul_sum]
  have hoff_sum : ∑ p ∈ offDiag, walshRoot b ^ (d * p.1.val) * star (walshRoot b ^ (d' * p.2.val)) =
      (∑ r₁ : Fin b, walshRoot b ^ (d * r₁.val)) * (∑ r₂ : Fin b, star (walshRoot b ^
          (d' * r₂.val))) -
        ∑ r : Fin b, walshRoot b ^ (d * r.val) * star (walshRoot b ^ (d' * r.val)) := by
    have hfull : (∑ r₁ : Fin b, walshRoot b ^ (d * r₁.val)) *
        (∑ r₂ : Fin b, star (walshRoot b ^ (d' * r₂.val))) =
        ∑ p : Fin b × Fin b, walshRoot b ^ (d * p.1.val) * star (walshRoot b ^ (d' * p.2.val)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin b × Fin b))) (p := fun p ↦ p.1 ≠ p.2)
      (fun p ↦ walshRoot b ^ (d * p.1.val) * star (walshRoot b ^ (d' * p.2.val)))
    have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin b × Fin b ↦ ¬ p.1 ≠ p.2),
        walshRoot b ^ (d * p.1.val) * star (walshRoot b ^ (d' * p.2.val)) =
        ∑ r : Fin b, walshRoot b ^ (d * r.val) * star (walshRoot b ^ (d' * r.val)) :=
      Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ hp₁ _ hp₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp₁ hp₂
          exact Prod.ext h (hp₁.symm.trans (h.trans hp₂)))
        (fun r _ ↦ ⟨(r, r), by simp, rfl⟩)
        fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp; rw [hp]
    change _ = _ - _; rw [hfull, ← hsplit, hdiag]; ring
  have hs1 : ∑ r₁ : Fin b, walshRoot b ^ (d * r₁.val) = if d = 0 then (b : ℂ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ walshRoot b ^ (d * r)),
      Finset.sum_congr rfl (fun r _ ↦ by rw [← pow_mul] :
        ∀ r ∈ Finset.range b, walshRoot b ^ (d * r) = (walshRoot b ^ d) ^ r),
      sum_walshRoot_pow hbpos]
    by_cases hd0 : d = 0 <;> simp [hd0, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero _) hd]
  have hs2 : ∑ r₂ : Fin b, star (walshRoot b ^ (d' * r₂.val)) = if d' = 0 then (b : ℂ) else 0 := by
    rw [← star_sum, Fin.sum_univ_eq_sum_range (fun r ↦ walshRoot b ^ (d' * r)),
      Finset.sum_congr rfl (fun r _ ↦ by rw [← pow_mul] :
        ∀ r ∈ Finset.range b, walshRoot b ^ (d' * r) = (walshRoot b ^ d') ^ r),
      sum_walshRoot_pow hbpos]
    by_cases hd0 : d' = 0 <;> simp [hd0, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero _) hd']
  have hs3 : ∑ r : Fin b, walshRoot b ^ (d * r.val) * star (walshRoot b ^ (d' * r.val)) =
      if d = d' then (b : ℂ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ walshRoot b ^ (d * r) * star (walshRoot b ^ (d' * r))),
      sum_walshRoot_mul_star hbpos]
    simp only [dvd_add_sub_mod_iff hd hd']
  rw [hoff_sum, hs1, hs2, hs3]
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hbpos.ne'
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1 : ((b : ℂ) - 1) ≠ 0 := by exact_mod_cast (by linarith : (b : ℝ) - 1 ≠ 0)
  by_cases hd0 : d = 0 <;> by_cases hd'0 : d' = 0 <;> by_cases hdd' : d = d'
  all_goals try omega
  all_goals try (simp [hd0, hd'0, hdd', eq_comm (a := (0 : ℕ))]; done)
  all_goals simp [hd0, hd'0, hdd', Complex.ofReal_inv, Complex.ofReal_natCast,
    Nat.cast_sub (by omega : 1 ≤ b)]
  all_goals field_simp

private noncomputable def owenWalshFactor {b s : ℕ} (hb : 0 < b) (k : Fin s → ℕ)
    (x : Fin s → ℝ) (M : Fin s → ℕ) (p : OwenNode b s) (σ : Equiv.Perm (Fin b)) : ℂ :=
  if p.2.1 < M p.1 ∧ p = owenNodeOf hb x p.1 p.2.1 then
    walshRoot b ^ (digit b (k p.1) p.2.1 *
      (σ ⟨realDigit b (x p.1) p.2.1, realDigit_lt hb (x p.1) p.2.1⟩).val)
  else 1

private lemma owenWalshFactor_of_eq {b s : ℕ} (hb : 0 < b) (k : Fin s → ℕ) (x : Fin s → ℝ)
    (M : Fin s → ℕ) {p : OwenNode b s} (ha : p.2.1 < M p.1)
    (hx : p = owenNodeOf hb x p.1 p.2.1) (σ : Equiv.Perm (Fin b)) :
    owenWalshFactor hb k x M p σ =
      walshRoot b ^ (digit b (k p.1) p.2.1 *
        (σ ⟨realDigit b (x p.1) p.2.1, realDigit_lt hb (x p.1) p.2.1⟩).val) := by
  dsimp only [owenWalshFactor]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨ha, hx⟩)

private lemma owenWalshFactor_of_ne {b s : ℕ} (hb : 0 < b) (k : Fin s → ℕ) (x : Fin s → ℝ)
    (M : Fin s → ℕ) {p : OwenNode b s}
    (h : ¬ (p.2.1 < M p.1 ∧ p = owenNodeOf hb x p.1 p.2.1)) (σ : Equiv.Perm (Fin b)) :
    owenWalshFactor hb k x M p σ = 1 := by
  dsimp only [owenWalshFactor]; exact ite_eq_right_of_eq_false _ _ (eq_false h)

private lemma prod_owenWalshFactor {b s : ℕ} (hb : 1 < b) (k : Fin s → ℕ) (x : Fin s → ℝ)
    (M : Fin s → ℕ) (hM : ∀ j, digitLen b (k j) ≤ M j) (S : Finset (OwenNode b s))
    (hS : ∀ j a, a < M j → owenNodeOf (by omega : 0 < b) x j a ∈ S) (ω : OwenSpace b s)
    (hdx : ∀ j a, realDigit b (owenScramble b ω x j) a = scrambledDigit b ω x j a) :
    (∏ p : S, owenWalshFactor (by omega : 0 < b) k x M p.val (S.restrict ω p)) =
      walshMulti b k (owenScramble b ω x) := by
  classical
  have hbpos : 0 < b := by omega
  let idx : Finset ((j : Fin s) × ℕ) := Finset.univ.sigma fun j : Fin s ↦ Finset.range (M j)
  let nodeX : Fin s → ℕ → OwenNode b s := fun j a ↦ owenNodeOf hbpos x j a
  have hinj : Set.InjOn (fun p : (j : Fin s) × ℕ ↦ nodeX p.1 p.2) idx := by
    rintro ⟨j₁, a₁⟩ _ ⟨j₂, a₂⟩ _ h
    have h1 : j₁ = j₂ := congrArg Prod.fst h
    have h2 : a₁ = a₂ := congrArg (fun q : OwenNode b s ↦ q.2.1) h
    subst h1; subst h2; rfl
  let filt : Finset S := Finset.univ.filter fun p : S ↦
    p.val ∈ idx.image (fun p : (j : Fin s) × ℕ ↦ nodeX p.1 p.2)
  have h1 : (∏ p : S, owenWalshFactor hbpos k x M p.val (S.restrict ω p)) =
      ∏ p ∈ filt, owenWalshFactor hbpos k x M p.val (S.restrict ω p) := by
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_).symm
    rw [Finset.mem_filter] at hp; push Not at hp
    refine owenWalshFactor_of_ne hbpos k x M ?_ _
    rintro ⟨ha, heq⟩
    exact hp (Finset.mem_univ p) (Finset.mem_image.2 ⟨⟨p.val.1, p.val.2.1⟩,
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_range.2 ha⟩, heq.symm⟩)
  have h2 : (∏ p ∈ filt, owenWalshFactor hbpos k x M p.val (S.restrict ω p)) =
      ∏ q ∈ idx.image (fun p : (j : Fin s) × ℕ ↦ nodeX p.1 p.2),
        owenWalshFactor hbpos k x M q (ω q) := by
    refine Finset.prod_bij (fun p _ ↦ p.val) (fun _ hp ↦ (Finset.mem_filter.1 hp).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    rcases Finset.mem_image.1 hq with ⟨⟨j, a⟩, hja, rfl⟩
    exact ⟨⟨nodeX j a, hS j a (Finset.mem_range.1 (Finset.mem_sigma.1 hja).2)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, rfl⟩
  let g : Fin s → ℕ → ℂ := fun j a ↦
    walshRoot b ^ (digit b (k j) a * realDigit b (owenScramble b ω x j) a)
  have hterm : ∀ p ∈ idx, owenWalshFactor hbpos k x M (nodeX p.1 p.2) (ω (nodeX p.1 p.2)) =
      g p.1 p.2 := fun p hp ↦ by
    have ha : p.2 < M p.1 := Finset.mem_range.1 (Finset.mem_sigma.1 hp).2
    rw [owenWalshFactor_of_eq hbpos k x M (by simpa [nodeX] using ha) (by simp [nodeX])]
    dsimp only [g]
    rw [hdx p.1 p.2, scrambledDigit_eq_perm_apply hbpos]
    simp [nodeX]
  have hsig : (∏ p ∈ idx, g p.1 p.2) = ∏ j : Fin s, ∏ a ∈ Finset.range (M j), g j a :=
    (Finset.prod_sigma' Finset.univ (fun j ↦ Finset.range (M j)) g).symm
  rw [h1, h2, Finset.prod_image hinj, Finset.prod_congr rfl hterm, hsig, walshMulti_def]
  exact Finset.prod_congr rfl fun j _ ↦ (walsh_eq_prod_of_le hb (hM j) _).symm

private lemma integral_owenScramble_walsh_eq_prod {b s : ℕ} (hb : 1 < b)
    (k k' : Fin s → ℕ) (x y : Fin s → ℝ) (M : Fin s → ℕ)
    (hk : ∀ j, digitLen b (k j) ≤ M j) (hk' : ∀ j, digitLen b (k' j) ≤ M j)
    (S : Finset (OwenNode b s))
    (hSX : ∀ j a, a < M j → owenNodeOf (by omega : 0 < b) x j a ∈ S)
    (hSY : ∀ j a, a < M j → owenNodeOf (by omega : 0 < b) y j a ∈ S) :
    ∫ ω, walshMulti b k (owenScramble b ω x) * star (walshMulti b k' (owenScramble b ω y))
        ∂(owenMeasure b s) =
      ∏ p : S, ∫ σ : Equiv.Perm (Fin b),
        owenWalshFactor (by omega : 0 < b) k x M p.val σ *
          star (owenWalshFactor (by omega : 0 < b) k' y M p.val σ) ∂(uniformPermMeasure b) := by
  classical
  have hbpos : 0 < b := by omega
  have hae : (fun ω : OwenSpace b s ↦
      walshMulti b k (owenScramble b ω x) * star (walshMulti b k' (owenScramble b ω y))) =ᵐ[
      owenMeasure b s]
      fun ω ↦ ∏ p : S,
        owenWalshFactor hbpos k x M p.val (S.restrict ω p) *
          star (owenWalshFactor hbpos k' y M p.val (S.restrict ω p)) := by
    filter_upwards [ae_realDigit_owenScramble hb x, ae_realDigit_owenScramble hb y] with ω hdx hdy
    rw [Finset.prod_mul_distrib, prod_owenWalshFactor hb k x M hk S hSX ω hdx,
      ← star_prod, prod_owenWalshFactor hb k' y M hk' S hSY ω hdy]
  have hmeas : AEStronglyMeasurable
      (fun π : (p : S) → Equiv.Perm (Fin b) ↦ ∏ p : S,
        owenWalshFactor hbpos k x M p.val (π p) * star (owenWalshFactor hbpos k' y M p.val (π p)))
      (Measure.pi fun _ : S ↦ uniformPermMeasure b) :=
    (Finset.measurable_prod Finset.univ fun p _ ↦
      (measurable_from_top : Measurable fun σ : Equiv.Perm (Fin b) ↦
        owenWalshFactor hbpos k x M p.val σ * star (owenWalshFactor hbpos k' y M p.val σ)).comp
        (measurable_pi_apply p)).aestronglyMeasurable
  rw [integral_congr_ae hae, owenMeasure_def]
  exact (integral_restrict_infinitePi (ι := OwenNode b s) (X := fun _ ↦ Equiv.Perm (Fin b))
      (μ := fun _ ↦ uniformPermMeasure b) (s := S) hmeas).trans
    (integral_fintype_prod_eq_prod fun (p : S) (σ : Equiv.Perm (Fin b)) ↦
      owenWalshFactor hbpos k x M p.val σ * star (owenWalshFactor hbpos k' y M p.val σ))

private lemma nodeInt_eval_both {b s : ℕ} (hb : 1 < b) (k k' : Fin s → ℕ) (x y : Fin s → ℝ)
    (M : Fin s → ℕ) (p : OwenNode b s) (ha : p.2.1 < M p.1)
    (hx : p = owenNodeOf (by omega : 0 < b) x p.1 p.2.1)
    (hy : p = owenNodeOf (by omega : 0 < b) y p.1 p.2.1) :
    (∫ σ : Equiv.Perm (Fin b), owenWalshFactor (by omega : 0 < b) k x M p σ *
        star (owenWalshFactor (by omega : 0 < b) k' y M p σ) ∂(uniformPermMeasure b)) =
    if realDigit b (x p.1) p.2.1 = realDigit b (y p.1) p.2.1 then
      (if digit b (k p.1) p.2.1 = digit b (k' p.1) p.2.1 then 1 else 0)
    else (if digit b (k p.1) p.2.1 = digit b (k' p.1) p.2.1 then
        (if digit b (k p.1) p.2.1 = 0 then 1 else -(((b : ℝ) - 1)⁻¹ : ℂ)) else 0) := by
  have hbpos : 0 < b := by omega
  simp_rw [owenWalshFactor_of_eq hbpos k x M ha hx, owenWalshFactor_of_eq hbpos k' y M ha hy]
  by_cases hdig : realDigit b (x p.1) p.2.1 = realDigit b (y p.1) p.2.1
  · have hfin : (⟨realDigit b (y p.1) p.2.1, realDigit_lt hbpos (y p.1) p.2.1⟩ : Fin b) =
        ⟨realDigit b (x p.1) p.2.1, realDigit_lt hbpos (x p.1) p.2.1⟩ := Fin.ext hdig.symm
    simp only [hdig, ↓reduceIte]; simp_rw [hfin]
    exact integral_uniformPerm_same hb (digit_lt hbpos _ _) (digit_lt hbpos _ _) _
  · simp only [hdig, ↓reduceIte]
    exact integral_uniformPerm_pair hb (digit_lt hbpos _ _) (digit_lt hbpos _ _)
      fun h ↦ hdig (congrArg Fin.val h)

private lemma nodeInt_eval_left {b s : ℕ} (hb : 1 < b) (k k' : Fin s → ℕ) (x y : Fin s → ℝ)
    (M : Fin s → ℕ) (p : OwenNode b s) (ha : p.2.1 < M p.1)
    (hx : p = owenNodeOf (by omega : 0 < b) x p.1 p.2.1)
    (hny : p ≠ owenNodeOf (by omega : 0 < b) y p.1 p.2.1) :
    (∫ σ : Equiv.Perm (Fin b), owenWalshFactor (by omega : 0 < b) k x M p σ *
        star (owenWalshFactor (by omega : 0 < b) k' y M p σ) ∂(uniformPermMeasure b)) =
    if digit b (k p.1) p.2.1 = 0 then 1 else 0 := by
  have hbpos : 0 < b := by omega
  simp_rw [owenWalshFactor_of_eq hbpos k x M ha hx,
    owenWalshFactor_of_ne hbpos k' y M (fun h ↦ hny h.2), star_one, mul_one]
  exact integral_uniformPerm_single hb _ (digit_lt hbpos _ _) _

private lemma nodeInt_eval_right {b s : ℕ} (hb : 1 < b) (k k' : Fin s → ℕ) (x y : Fin s → ℝ)
    (M : Fin s → ℕ) (p : OwenNode b s) (ha : p.2.1 < M p.1)
    (hnx : p ≠ owenNodeOf (by omega : 0 < b) x p.1 p.2.1)
    (hy : p = owenNodeOf (by omega : 0 < b) y p.1 p.2.1) :
    (∫ σ : Equiv.Perm (Fin b), owenWalshFactor (by omega : 0 < b) k x M p σ *
        star (owenWalshFactor (by omega : 0 < b) k' y M p σ) ∂(uniformPermMeasure b)) =
    if digit b (k' p.1) p.2.1 = 0 then 1 else 0 := by
  have hbpos : 0 < b := by omega
  simp_rw [owenWalshFactor_of_ne hbpos k x M (fun h ↦ hnx h.2),
    owenWalshFactor_of_eq hbpos k' y M ha hy, one_mul, Complex.star_def]
  rw [integral_conj, integral_uniformPerm_single hb _ (digit_lt hbpos _ _) _]
  split_ifs <;> simp

/-- **Exact two-point Walsh covariance under Owen scrambling**: for `1 < b`, distinct Walsh modes
`k ≠ k'` are orthogonal in expectation, while matching modes `k = k'` give the product of
`owenKernel1D b (digitLen b (k j)) (x j) (y j)`. -/
theorem integral_owenScramble_walshMulti_mul_star {b s : ℕ} (hb : 1 < b)
    (k k' : Fin s → ℕ) (x y : Fin s → ℝ) :
    ∫ ω, walshMulti b k (owenScramble b ω x) * star (walshMulti b k' (owenScramble b ω y))
        ∂(owenMeasure b s) =
      if k = k' then
        ((∏ j : Fin s, owenKernel1D b (digitLen b (k j)) (x j) (y j) : ℝ) : ℂ)
      else 0 := by
  classical
  have hbpos : 0 < b := by omega
  let M : Fin s → ℕ := fun j ↦ max (digitLen b (k j)) (digitLen b (k' j))
  let idx : Finset ((j : Fin s) × ℕ) := Finset.univ.sigma fun j : Fin s ↦ Finset.range (M j)
  let nodeX : Fin s → ℕ → OwenNode b s := fun j a ↦ owenNodeOf hbpos x j a
  let nodeY : Fin s → ℕ → OwenNode b s := fun j a ↦ owenNodeOf hbpos y j a
  let S : Finset (OwenNode b s) :=
    (idx.image fun p ↦ nodeX p.1 p.2) ∪ (idx.image fun p ↦ nodeY p.1 p.2)
  have hSX : ∀ j a, a < M j → nodeX j a ∈ S := fun j a ha ↦
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨j, a⟩,
      Finset.mem_sigma.2 ⟨Finset.mem_univ j, Finset.mem_range.2 ha⟩, rfl⟩)
  have hSY : ∀ j a, a < M j → nodeY j a ∈ S := fun j a ha ↦
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨j, a⟩,
      Finset.mem_sigma.2 ⟨Finset.mem_univ j, Finset.mem_range.2 ha⟩, rfl⟩)
  rw [integral_owenScramble_walsh_eq_prod hb k k' x y M
    (fun j ↦ le_max_left _ _) (fun j ↦ le_max_right _ _) S hSX hSY]
  have hltM : ∀ p : S, p.val.2.1 < M p.val.1 := fun p ↦ by
    rcases Finset.mem_union.1 p.property with hp | hp <;> rcases Finset.mem_image.1 hp with ⟨q,
        hq, hqe⟩
    · have ha : q.2 < M q.1 := Finset.mem_range.1 (Finset.mem_sigma.1 hq).2
      rw [← congrArg Prod.fst hqe, ← congrArg (fun r : OwenNode b s ↦ r.2.1) hqe]; exact ha
    · have ha : q.2 < M q.1 := Finset.mem_range.1 (Finset.mem_sigma.1 hq).2
      rw [← congrArg Prod.fst hqe, ← congrArg (fun r : OwenNode b s ↦ r.2.1) hqe]; exact ha
  by_cases hkk' : k = k'
  · subst hkk'; simp only [↓reduceIte, Complex.ofReal_prod]
    rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset S))
      (t := (Finset.univ : Finset (Fin s))) (g := fun p ↦ p.val.1) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    set ℓ := digitLen b (k j); have hMj : M j = ℓ := max_self _
    have hp_agree : ∀ (p : S) (m : ℕ), p.val.1 = j → p.val.2.1 ≤ m →
        (∀ a < m, realDigit b (x j) a = realDigit b (y j) a) →
        p.val = nodeX j p.val.2.1 ∧ p.val = nodeY j p.val.2.1 := by
      intro p m hj hm hagr
      have hxy : nodeX j p.val.2.1 = nodeY j p.val.2.1 :=
        owenNodeOf_eq_of_digit_eq hbpos fun a ha ↦ hagr a (lt_of_lt_of_le ha hm)
      have hpx : p.val = nodeX j p.val.2.1 := by
        rcases Finset.mem_union.1 p.property with hp' | hp' <;>
          rcases Finset.mem_image.1 hp' with ⟨⟨j', a'⟩, _, hqe⟩
        · have hj' : j' = j := (congrArg Prod.fst hqe).trans hj
          have ha' : a' = p.val.2.1 := congrArg (fun r : OwenNode b s ↦ r.2.1) hqe
          subst hj'; subst ha'; exact hqe.symm
        · have hj' : j' = j := (congrArg Prod.fst hqe).trans hj
          have ha' : a' = p.val.2.1 := congrArg (fun r : OwenNode b s ↦ r.2.1) hqe
          subst hj'; subst ha'; exact hqe.symm.trans hxy.symm
      exact ⟨hpx, hpx.trans hxy⟩
    change _ = ((owenKernel1D b ℓ (x j) (y j) : ℝ) : ℂ)
    by_cases hℓ0 : ℓ = 0
    · have hemp : Finset.univ.filter (fun p : S ↦ p.val.1 = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p _ hj
        have ha := hltM p; rw [hj, hMj, hℓ0] at ha; exact Nat.not_lt_zero _ ha
      rw [hemp, Finset.prod_empty, hℓ0, owenKernel1D_zero, Complex.ofReal_one]
    · have hkj_ne : k j ≠ 0 := fun h0 ↦ hℓ0 (by simp [ℓ, h0])
      have htop_nz : digit b (k j) (ℓ - 1) ≠ 0 := by
        have h := digit_log_ne_zero hb hkj_ne
        rwa [← show ℓ - 1 = Nat.log b (k j) by
          simp [ℓ, digitLen_def, ite_eq_right (fun h0 ↦ absurd h0 hkj_ne)]] at h
      by_cases h1 : ∀ a < ℓ, realDigit b (x j) a = realDigit b (y j) a
      · have hprod1 : ∏ p ∈ Finset.univ.filter (fun p : S ↦ p.val.1 = j),
            ∫ σ : Equiv.Perm (Fin b), owenWalshFactor hbpos k x M p.val σ *
              star (owenWalshFactor hbpos k y M p.val σ) ∂(uniformPermMeasure b) = 1 :=
          Finset.prod_eq_one fun p hp ↦ by
            have hj : p.val.1 = j := (Finset.mem_filter.1 hp).2
            have ha := hltM p; have ha' : p.val.2.1 < ℓ := by simpa [hj, hMj] using ha
            obtain ⟨hpx, hpy⟩ := hp_agree p ℓ hj ha'.le h1
            rw [nodeInt_eval_both hb k k x y M p.val ha (hj ▸ hpx) (hj ▸ hpy)]
            simp [hj, h1 _ ha']
        rw [hprod1, owenKernel1D_def, ite_eq_right_of_eq_false _ _ (eq_false hℓ0),
          ite_eq_left_of_eq_true _ _ (eq_true h1), Complex.ofReal_one]
      · by_cases h2 : ∀ a < ℓ - 1, realDigit b (x j) a = realDigit b (y j) a
        · have hne_top : realDigit b (x j) (ℓ - 1) ≠ realDigit b (y j) (ℓ - 1) := fun heq ↦
            h1 fun a ha ↦ (Nat.lt_or_eq_of_le (Nat.le_pred_of_lt ha)).elim (h2 a) (fun h ↦ h ▸ heq)
          let ptop : S := ⟨nodeX j (ℓ - 1), hSX j (ℓ - 1) (by rw [hMj]; omega)⟩
          have hptop_mem : ptop ∈ Finset.univ.filter (fun p : S ↦ p.val.1 = j) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
          have hptop_eqY : ptop.val = nodeY j (ℓ - 1) := owenNodeOf_eq_of_digit_eq hbpos h2
          have hother : ∀ p ∈ Finset.univ.filter (fun p : S ↦ p.val.1 = j), p ≠ ptop →
              (∫ σ : Equiv.Perm (Fin b), owenWalshFactor hbpos k x M p.val σ *
                star (owenWalshFactor hbpos k y M p.val σ) ∂(uniformPermMeasure b)) = 1 := by
            intro p hp hne
            have hj : p.val.1 = j := (Finset.mem_filter.1 hp).2
            have ha := hltM p; have ha' : p.val.2.1 < ℓ := by simpa [hj, hMj] using ha
            have hlt_pred : p.val.2.1 < ℓ - 1 := by
              by_contra hge; have haeq : p.val.2.1 = ℓ - 1 := by omega
              apply hne; refine Subtype.ext ?_
              rcases Finset.mem_union.1 p.property with hp' | hp' <;>
                rcases Finset.mem_image.1 hp' with ⟨⟨j', a'⟩, _, hqe⟩
              · have hj' : j' = j := (congrArg Prod.fst hqe).trans hj
                have ha'' : a' = ℓ - 1 :=
                  (congrArg (fun r : OwenNode b s ↦ r.2.1) hqe).trans haeq
                subst hj'; subst ha''; exact hqe.symm
              · have hj' : j' = j := (congrArg Prod.fst hqe).trans hj
                have ha'' : a' = ℓ - 1 :=
                  (congrArg (fun r : OwenNode b s ↦ r.2.1) hqe).trans haeq
                subst hj'; subst ha''; exact hqe.symm.trans hptop_eqY.symm
            obtain ⟨hpx, hpy⟩ := hp_agree p (ℓ - 1) hj hlt_pred.le h2
            rw [nodeInt_eval_both hb k k x y M p.val ha (hj ▸ hpx) (hj ▸ hpy)]
            simp [hj, h2 _ hlt_pred]
          rw [Finset.prod_eq_single_of_mem ptop hptop_mem hother,
            nodeInt_eval_both hb k k x y M ptop.val (hltM ptop) rfl hptop_eqY,
            owenKernel1D_def, ite_eq_right_of_eq_false _ _ (eq_false hℓ0),
            ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
          simp [ptop, nodeX, hne_top, htop_nz]
        · push Not at h2; rcases h2 with ⟨a₀, ha₀, hne₀⟩
          let ptop : S := ⟨nodeX j (ℓ - 1), hSX j (ℓ - 1) (by rw [hMj]; omega)⟩
          have hptop_mem : ptop ∈ Finset.univ.filter (fun p : S ↦ p.val.1 = j) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
          have hne_XY : ptop.val ≠ nodeY j (ℓ - 1) := fun heq ↦
            hne₀ ((owenNodeOf_eq_iff hbpos).1 heq a₀ ha₀)
          have hptop_zero : (∫ σ : Equiv.Perm (Fin b), owenWalshFactor hbpos k x M ptop.val σ *
              star (owenWalshFactor hbpos k y M ptop.val σ) ∂(uniformPermMeasure b)) = 0 := by
            rw [nodeInt_eval_left hb k k x y M ptop.val (hltM ptop) rfl hne_XY]
            simp [ptop, nodeX, htop_nz]
          rw [Finset.prod_eq_zero hptop_mem hptop_zero, owenKernel1D_def,
            ite_eq_right_of_eq_false _ _ (eq_false hℓ0), ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hne₀ (h a₀ ha₀)), Complex.ofReal_zero]
  · simp only [hkk', ↓reduceIte]
    have hex_j : ∃ j₀ : Fin s, k j₀ ≠ k' j₀ := by
      by_contra hall; push Not at hall; exact hkk' (funext hall)
    rcases hex_j with ⟨j₀, hj₀⟩
    have hex_a : ∃ a₀ : ℕ, digit b (k j₀) a₀ ≠ digit b (k' j₀) a₀ := by
      by_contra hall; push Not at hall; exact hj₀ (nat_eq_of_digit_eq hb hall)
    rcases hex_a with ⟨a₀, ha₀⟩
    have ha₀_lt : a₀ < M j₀ := by
      by_contra hge; push Not at hge
      rw [digit_eq_zero_of_ge_digitLen hb (le_trans (le_max_left _ _) hge),
        digit_eq_zero_of_ge_digitLen hb (le_trans (le_max_right _ _) hge)] at ha₀
      exact ha₀ rfl
    by_cases hxy : nodeX j₀ a₀ = nodeY j₀ a₀
    · let p₀ : S := ⟨nodeX j₀ a₀, hSX j₀ a₀ ha₀_lt⟩
      refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
      rw [nodeInt_eval_both hb k k' x y M p₀.val (hltM p₀) rfl hxy]
      have hne_d : digit b (k p₀.val.1) p₀.val.2.1 ≠ digit b (k' p₀.val.1) p₀.val.2.1 := ha₀
      by_cases hdig : realDigit b (x p₀.val.1) p₀.val.2.1 = realDigit b (y p₀.val.1) p₀.val.2.1 <;>
        simp [hdig, hne_d]
    · by_cases hdk : digit b (k j₀) a₀ = 0
      · have hdk' : digit b (k' j₀) a₀ ≠ 0 := by rw [← hdk]; exact ha₀.symm
        let p₀ : S := ⟨nodeY j₀ a₀, hSY j₀ a₀ ha₀_lt⟩
        refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
        rw [nodeInt_eval_right hb k k' x y M p₀.val (hltM p₀) (Ne.symm hxy) rfl]
        simp [p₀, nodeY, hdk']
      · let p₀ : S := ⟨nodeX j₀ a₀, hSX j₀ a₀ ha₀_lt⟩
        refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
        rw [nodeInt_eval_left hb k k' x y M p₀.val (hltM p₀) rfl hxy]
        simp [p₀, nodeX, hdk]

end QMC
