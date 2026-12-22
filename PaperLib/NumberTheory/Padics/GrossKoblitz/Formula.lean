module

public import PaperLib.NumberTheory.Padics.GrossKoblitz.DworkSeries
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Boyarsky's Intertwining Functional and the Gross--Koblitz Formula

Boyarsky--Robert series coefficients `PaperLib.PadicComplex.boyarskyCoeff` and the shifted linear
functional `PaperLib.PadicComplex.boyarskyShiftFunctional` on Dwork's splitting power series `θ_π`,
telescoping trace evaluation at `α = j / (p - 1)`, negative-integer evaluation at `α = -k` via
`PadicInt.moritaGamma`, the Gross--Koblitz formula
`PaperLib.PadicComplex.gaussSum_teichmullerMulChar_inv_pow_eq` expressing prime-field Gauss sums in
`ℂ_[p]` in terms of Dwork's uniformizer and Morita's `p`-adic Gamma function, and fractional-part
Gamma reflection `PaperLib.PadicInt.moritaGamma_fract_mul_one_sub`.

## Main declarations

* `PaperLib.PadicComplex.boyarskyCoeff`: the Boyarsky--Robert functional coefficients
  `(-π)⁻¹ ^ m * (α)_m` in `ℂ_[p]`, with recursive unfolding and polynomial growth bounds on `ℤ_[p]`.
* `PaperLib.PadicComplex.boyarskyShiftFunctional`: the Boyarsky--Robert functional evaluated on
  Dwork's shifted splitting series `D_r(1)(X) = ∑_{n ≥ 0} c_{p n + r} X^n`, continuous on `ℤ_[p]`.
* `PaperLib.PadicComplex.boyarskyShiftFunctional_eq_neg_gaussSum`,
  `PaperLib.PadicComplex.boyarskyShiftFunctional_eq_mul_moritaGamma`: telescoping trace evaluation
  `Λ_{j/(p-1)}(D_j(1)) = -g(ω_p⁻¹ ^ j, ψ_ζ)` for `0 ≤ j ≤ p - 2` and `p`-adic interpolation
  `Λ_z(D_r(1)) = π ^ r * Γ_p(p z - r)` for `z ∈ ℤ_[p]` and `0 ≤ r ≤ p - 1`.
* `PaperLib.PadicComplex.gaussSum_teichmullerMulChar_inv_pow_nat_eq`,
  `PaperLib.PadicComplex.gaussSum_teichmullerMulChar_inv_pow_eq`,
  `PaperLib.PadicComplex.gaussSum_quadraticChar_eq`: the Gross--Koblitz formula for
  `0 ≤ j ≤ p - 2`, for arbitrary `j : ℤ`, and specialized to the Legendre quadratic character for
  odd primes `p`.
* `PaperLib.PadicInt.moritaGamma_fract_mul_one_sub`: the fractional-part `p`-adic Gamma reflection
  identity `Γ_p(⟨1 - j / (p - 1)⟩) * Γ_p(⟨j / (p - 1)⟩) = -ω_p(-1) ^ j` for `1 ≤ j ≤ p - 2`.

## References

* Neelam Saikia, *Values of $p$-adic hypergeometric functions, and $p$-adic analogue of Kummer's
  linear identity*, arXiv:2301.10661 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.PadicComplex

open _root_.PadicComplex

section Boyarsky

open PadicInt.GrossKoblitz

variable {p : ℕ} [hp : Fact p.Prime]

/-- The `m`-th Boyarsky--Robert linear-functional coefficient `(-π)⁻¹ ^ m * (α)_m` in `ℂ_[p]`. -/
noncomputable def boyarskyCoeff (π α : ℂ_[p]) (m : ℕ) : ℂ_[p] :=
  (-π)⁻¹ ^ m * (ascPochhammer ℂ_[p] m).eval α

/-- Definitional unfolding of `PadicComplex.boyarskyCoeff`. -/
theorem boyarskyCoeff_def (π α : ℂ_[p]) (m : ℕ) :
    boyarskyCoeff π α m = (-π)⁻¹ ^ m * (ascPochhammer ℂ_[p] m).eval α := by rfl

@[simp, grind =]
theorem boyarskyCoeff_zero (π α : ℂ_[p]) : boyarskyCoeff π α 0 = 1 := by
  simp [boyarskyCoeff_def]

/-- Recurrence relation `boyarskyCoeff π α (m + 1) = (-π)⁻¹ * (α + m) * boyarskyCoeff π α m`. -/
theorem boyarskyCoeff_succ (π α : ℂ_[p]) (m : ℕ) :
    boyarskyCoeff π α (m + 1) = (-π)⁻¹ * (α + (m : ℂ_[p])) * boyarskyCoeff π α m := by
  rw [boyarskyCoeff_def, boyarskyCoeff_def, pow_succ', ascPochhammer_succ_eval]
  ring

private lemma linear_le_prime_sub_one_mul_padicValNat_factorial (m : ℕ) :
    m ≤ (p - 1) * padicValNat p (m.factorial) + (p - 1) * (Nat.log p m + 1) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hmp : m < p
    · have hlog0 : Nat.log p m = 0 := Nat.log_of_lt hmp
      rw [hlog0]
      omega
    · push Not at hmp
      set q : ℕ := m / p
      set r : ℕ := m % p
      have hq_pos : 0 < q := Nat.div_pos hmp hp.out.pos
      have hq_lt : q < m := Nat.div_lt_self (by omega) hp.out.one_lt
      have hr_lt : r < p := Nat.mod_lt m hp.out.pos
      have hm_eq : m = p * q + r := (Nat.div_add_mod m p).symm
      have hlog_eq : Nat.log p m = Nat.log p q + 1 := by
        have hdiv_log : Nat.log p q = Nat.log p m - 1 := Nat.log_div_base p m
        have hlog_pos : 1 ≤ Nat.log p m := Nat.log_pos hp.out.one_lt hmp
        omega
      have hfac := Nat.factorial_eq_pow_mul_factorial_mul_coprimeFactorial hp.out m
      have hcop : Nat.Coprime p (Nat.coprimeFactorial p m) :=
        (Nat.coprime_coprimeFactorial hp.out m).symm
      have hval_fac : padicValNat p (m.factorial) = q + padicValNat p (q.factorial) := by
        have hvq_dvd : p ^ padicValNat p q.factorial ∣ q.factorial := by simp [padicValNat]
        have hvq_ndvd : ¬ p ^ (padicValNat p q.factorial + 1) ∣ q.factorial := fun hd ↦ by
          simp [padicValNat, multiplicity_dvd_iff, Nat.factorial_ne_zero] at hd
        have hvm_dvd : p ^ padicValNat p m.factorial ∣ m.factorial := by simp [padicValNat]
        have hvm_ndvd : ¬ p ^ (padicValNat p m.factorial + 1) ∣ m.factorial := fun hd ↦ by
          simp [padicValNat, multiplicity_dvd_iff, Nat.factorial_ne_zero] at hd
        have h1 : p ^ (q + padicValNat p q.factorial) ∣ m.factorial := by
          rw [pow_add, hfac]
          exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hvq_dvd) _
        have hle1 : q + padicValNat p q.factorial ≤ padicValNat p m.factorial := by
          by_contra hlt
          exact hvm_ndvd (dvd_trans (pow_dvd_pow p (by omega)) h1)
        have h2 : ¬ p ^ (q + padicValNat p q.factorial + 1) ∣ m.factorial := fun hd ↦ by
          rw [hfac] at hd
          have hd1 : p ^ (q + padicValNat p q.factorial + 1) ∣ p ^ q * q.factorial :=
            (hcop.pow_left _).dvd_of_dvd_mul_right hd
          rw [show q + padicValNat p q.factorial + 1 =
              q + (padicValNat p q.factorial + 1) by omega, pow_add] at hd1
          exact hvq_ndvd ((mul_dvd_mul_iff_left (pow_ne_zero q hp.out.ne_zero)).mp hd1)
        have hle2 : padicValNat p m.factorial ≤ q + padicValNat p q.factorial := by
          by_contra hlt
          exact h2 (dvd_trans (pow_dvd_pow p (by omega)) hvm_dvd)
        omega
      have hih := ih q hq_lt
      have hpq : (p - 1) * q + q = p * q := by
        zify [hp.out.one_lt.le]; ring
      rw [hval_fac, hlog_eq]
      have hlin : (p - 1) * (q + padicValNat p (q.factorial)) + (p - 1) * (Nat.log p q + 1 + 1) =
          (p - 1) * q + (p - 1) +
            ((p - 1) * padicValNat p (q.factorial) + (p - 1) * (Nat.log p q + 1)) := by ring
      omega

private lemma norm_ascPochhammer_toPadicComplex_le_factorial (z : ℤ_[p]) (m : ℕ) :
    ‖(ascPochhammer ℂ_[p] m).eval (PadicInt.toPadicComplex p z)‖ ≤
      ‖(m.factorial : ℂ_[p])‖ := by
  have hcast_eval : (ascPochhammer ℂ_[p] m).eval (PadicInt.toPadicComplex p z) =
      PadicInt.toPadicComplex p ((ascPochhammer ℤ_[p] m).eval z) := by
    rw [← ascPochhammer_map (PadicInt.toPadicComplex p) m, Polynomial.eval_map_apply]
  rw [hcast_eval, PadicInt.norm_toPadicComplex,
    ← map_natCast (PadicInt.toPadicComplex p) m.factorial, PadicInt.norm_toPadicComplex]
  have hnat (n : ℕ) : ‖(ascPochhammer ℤ_[p] m).eval (-(n : ℤ_[p]))‖ ≤ ‖(m.factorial : ℤ_[p])‖ := by
    have hZ_eq : (ascPochhammer ℤ_[p] m).eval (-(n : ℤ_[p])) =
        (-1 : ℤ_[p]) ^ m * (n.choose m : ℤ_[p]) * (m.factorial : ℤ_[p]) := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer]
      have hdesc : ∀ k : ℕ, (descPochhammer ℤ_[p] k).eval (n : ℤ_[p]) =
          ((k.factorial * n.choose k : ℕ) : ℤ_[p]) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [descPochhammer_succ_eval, ihk]
          by_cases hnk : n < k
          · simp [Nat.choose_eq_zero_of_lt hnk, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
          · push Not at hnk
            have hsub : (n : ℤ_[p]) - (k : ℤ_[p]) = ((n - k : ℕ) : ℤ_[p]) := by
              rw [Nat.cast_sub hnk]
            rw [hsub, ← Nat.cast_mul]
            congr 1
            have hch := Nat.choose_succ_right_eq n k
            rw [Nat.factorial_succ]
            nlinarith
      rw [hdesc m, Nat.cast_mul, mul_assoc, mul_comm (m.factorial : ℤ_[p])]
    rw [hZ_eq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℤ_[p] _)
  have hdense : DenseRange (fun n : ℕ ↦ -(n : ℤ_[p])) :=
    (Homeomorph.neg ℤ_[p]).surjective.denseRange.comp PadicInt.denseRange_natCast
      (Homeomorph.neg ℤ_[p]).continuous
  have hcont : Continuous (fun w : ℤ_[p] ↦ ‖(ascPochhammer ℤ_[p] m).eval w‖) :=
    continuous_norm.comp ((ascPochhammer ℤ_[p] m).continuous)
  exact isClosed_le hcont continuous_const |>.closure_subset_iff.mpr
    (Set.range_subset_iff.mpr hnat) (hdense z)

/-- Polynomial growth bound
`‖boyarskyCoeff (dworkUniformizer hζ) (toPadicComplex p z) m‖ ≤ p * (m + 1)`
for every `p`-adic integer `z : ℤ_[p]` and `m : ℕ`. -/
theorem norm_boyarskyCoeff_le {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (z : ℤ_[p]) (m : ℕ) :
    ‖boyarskyCoeff (dworkUniformizer hζ) (PadicInt.toPadicComplex p z) m‖ ≤
      (p : ℝ) * ((m : ℝ) + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    linarith
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    linarith
  have hπ_norm : ‖dworkUniformizer hζ‖ = (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) :=
    norm_dworkUniformizer hζ
  have hπ_ne : dworkUniformizer hζ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hπ_norm]; positivity)
  rw [boyarskyCoeff_def, norm_mul, norm_pow, norm_inv, norm_neg, hπ_norm]
  have hfac_norm : ‖(m.factorial : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValNat p (m.factorial) : ℝ)) := by
    have hdvd : p ^ padicValNat p (m.factorial) ∣ m.factorial := by
      simp [padicValNat]
    obtain ⟨c, hc⟩ := hdvd
    have hc_ndvd : ¬ p ∣ c := fun hd ↦ by
      have hvm_ndvd : ¬ p ^ (padicValNat p m.factorial + 1) ∣ m.factorial := fun hd' ↦ by
        simp [padicValNat, multiplicity_dvd_iff, Nat.factorial_ne_zero] at hd'
      refine hvm_ndvd ?_
      rw [pow_succ]
      conv_rhs => rw [hc]
      exact mul_dvd_mul_left _ hd
    obtain ⟨u, hu⟩ := PadicInt.isUnit_natCast_iff.mpr hc_ndvd
    have hu_norm : ‖(u : ℤ_[p])‖ = 1 := by
      have h1 : ‖(u : ℤ_[p])‖ * ‖((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ = 1 := by
        rw [← norm_mul, Units.mul_inv, norm_one]
      have h2 := (u : ℤ_[p]).norm_le_one
      have h3 := ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).norm_le_one
      have h4 := norm_nonneg (u : ℤ_[p])
      have h5 := norm_nonneg ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
      nlinarith
    have hcast : (m.factorial : ℂ_[p]) =
        (p : ℂ_[p]) ^ padicValNat p (m.factorial) * PadicInt.toPadicComplex p (c : ℤ_[p]) := by
      conv_lhs => rw [hc]
      rw [Nat.cast_mul, Nat.cast_pow, map_natCast]
    rw [hcast, norm_mul, norm_pow, PadicComplex.norm_p, PadicInt.norm_toPadicComplex,
      ← hu, hu_norm, mul_one, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hp_pos.le]
  have hexp_bound : ((m : ℝ) / ((p : ℝ) - 1)) - (padicValNat p (m.factorial) : ℝ) ≤
      ((Nat.log p m + 1 : ℕ) : ℝ) := by
    have hlin := linear_le_prime_sub_one_mul_padicValNat_factorial (p := p) m
    have hlin_r : (m : ℝ) ≤ ((p : ℝ) - 1) * (padicValNat p (m.factorial) : ℝ) +
        ((p : ℝ) - 1) * ((Nat.log p m + 1 : ℕ) : ℝ) := by
      have h2 : (m : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (padicValNat p (m.factorial) : ℝ) +
          ((p - 1 : ℕ) : ℝ) * ((Nat.log p m + 1 : ℕ) : ℝ) := by exact_mod_cast hlin
      rwa [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at h2
    rw [sub_le_iff_le_add, div_le_iff₀ hp1_pos]
    nlinarith
  have hpow_inv : ((p : ℝ) ^ (-1 / ((p : ℝ) - 1)))⁻¹ ^ m =
      (p : ℝ) ^ ((m : ℝ) / ((p : ℝ) - 1)) := by
    rw [← Real.rpow_neg hp_pos.le, neg_div, neg_neg, ← Real.rpow_natCast,
      ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have hlog_le : (p : ℝ) ^ ((Nat.log p m + 1 : ℕ) : ℝ) ≤ (p : ℝ) * ((m : ℝ) + 1) := by
    rw [Real.rpow_natCast, pow_succ', mul_le_mul_iff_right₀ hp_pos]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have h1 : (p ^ Nat.log p m : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self p hm0
      linarith
  calc (((p : ℝ) ^ (-1 / ((p : ℝ) - 1)))⁻¹ ^ m) *
        ‖(ascPochhammer ℂ_[p] m).eval (PadicInt.toPadicComplex p z)‖
      ≤ (p : ℝ) ^ ((m : ℝ) / ((p : ℝ) - 1)) * ‖(m.factorial : ℂ_[p])‖ := by
        rw [hpow_inv]
        exact mul_le_mul_of_nonneg_left
          (norm_ascPochhammer_toPadicComplex_le_factorial z m) (by positivity)
    _ = (p : ℝ) ^ (((m : ℝ) / ((p : ℝ) - 1)) - (padicValNat p (m.factorial) : ℝ)) := by
        rw [hfac_norm, ← Real.rpow_add hp_pos, ← sub_eq_add_neg]
    _ ≤ (p : ℝ) ^ ((Nat.log p m + 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp_gt1.le hexp_bound
    _ ≤ (p : ℝ) * ((m : ℝ) + 1) := hlog_le

/-- Boyarsky's linear functional `Λ_α(D_r(1)) = ∑' n, c_{p n + r} * boyarskyCoeff π α n`
evaluated on the `r`-th shifted Dwork series `D_r(1)`. -/
noncomputable def boyarskyShiftFunctional {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (r : ℕ) (α : ℂ_[p]) : ℂ_[p] :=
  ∑' n : ℕ,
    PowerSeries.coeff (p * n + r) (dworkThetaSeries p (dworkUniformizer hζ)) *
      boyarskyCoeff (dworkUniformizer hζ) α n

/-- Definitional unfolding of `PadicComplex.boyarskyShiftFunctional`. -/
theorem boyarskyShiftFunctional_def {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (r : ℕ) (α : ℂ_[p]) :
    boyarskyShiftFunctional hζ r α =
      ∑' n : ℕ,
        PowerSeries.coeff (p * n + r) (dworkThetaSeries p (dworkUniformizer hζ)) *
          boyarskyCoeff (dworkUniformizer hζ) α n := by rfl

private lemma summable_boyarsky_majorant (r : ℕ) :
    Summable (fun n : ℕ ↦
      ((p : ℝ) * ((n : ℝ) + 1)) *
        ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ (p * n + r)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp2_r : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  set q : ℝ := ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ p
  have hq_nonneg : 0 ≤ q := by dsimp only [q]; positivity
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    refine Real.rpow_lt_one_of_one_lt_of_neg (by linarith) ?_
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    have : (0 : ℝ) < (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (p : ℝ) := by positivity
    linarith
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * q ^ n) := by
    have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq_nonneg] using hq_lt1
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * q ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
    have h2 := summable_geometric_of_lt_one hq_nonneg hq_lt1
    have hsum := h1.add h2
    refine hsum.congr fun n ↦ ?_
    ring
  have hscale := hbase.mul_left
    ((p : ℝ) * ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ r)
  refine hscale.congr fun n ↦ ?_
  dsimp only [q]
  rw [pow_add, pow_mul]
  ring

private lemma norm_boyarsky_term_le {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (r : ℕ)
    (z : ℤ_[p]) (n : ℕ) :
    ‖PowerSeries.coeff (p * n + r) (dworkThetaSeries p (dworkUniformizer hζ)) *
        boyarskyCoeff (dworkUniformizer hζ) (PadicInt.toPadicComplex p z) n‖ ≤
      ((p : ℝ) * ((n : ℝ) + 1)) *
        ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ (p * n + r) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hc : ‖PowerSeries.coeff (p * n + r) (dworkThetaSeries p (dworkUniformizer hζ))‖ ≤
      ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ (p * n + r) := by
    have hdec : ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ (p * n + r) =
        (p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2) * ((p * n + r : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    exact (norm_coeff_dworkThetaSeries_le hζ (p * n + r)).trans_eq hdec.symm
  rw [norm_mul, mul_comm ((p : ℝ) * ((n : ℝ) + 1))]
  exact mul_le_mul hc (norm_boyarskyCoeff_le hζ z n) (norm_nonneg _) (by positivity)

/-- Summability of the series defining
`PadicComplex.boyarskyShiftFunctional hζ r (toPadicComplex p z)` for every `z : ℤ_[p]`. -/
theorem summable_boyarskyShiftFunctional {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (r : ℕ) (z : ℤ_[p]) :
    Summable (fun n : ℕ ↦
      PowerSeries.coeff (p * n + r) (dworkThetaSeries p (dworkUniformizer hζ)) *
        boyarskyCoeff (dworkUniformizer hζ) (PadicInt.toPadicComplex p z) n) :=
  .of_norm_bounded (summable_boyarsky_majorant (p := p) r) (norm_boyarsky_term_le hζ r z)

private lemma continuous_sum_range_boyarsky {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (r N : ℕ) :
    Continuous (fun z : ℤ_[p] ↦
      ∑ n ∈ Finset.range N,
        PowerSeries.coeff (p * n + r) (dworkThetaSeries p (dworkUniformizer hζ)) *
          boyarskyCoeff (dworkUniformizer hζ) (PadicInt.toPadicComplex p z) n) := by
  induction N with
  | zero => simp [continuous_const]
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    refine ih.add (continuous_const.mul ?_)
    dsimp only [boyarskyCoeff]
    refine continuous_const.mul ?_
    exact ((ascPochhammer ℂ_[p] N).continuous).comp
      (PadicInt.continuous_toPadicComplex (p := p))

/-- Continuity of `z ↦ boyarskyShiftFunctional hζ r (toPadicComplex p z)` on `ℤ_[p]`. -/
theorem continuous_boyarskyShiftFunctional_comp_toPadicComplex {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (r : ℕ) :
    Continuous (fun z : ℤ_[p] ↦
      boyarskyShiftFunctional hζ r (PadicInt.toPadicComplex p z)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℕ → ℝ := fun n ↦
    ((p : ℝ) * ((n : ℝ) + 1)) *
      ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ (p * n + r)
  have hM_sum : Summable M := summable_boyarsky_majorant (p := p) r
  have htail : Filter.Tendsto (fun N : ℕ ↦ ∑' k : ℕ, M (k + N)) Filter.atTop (nhds 0) := by
    have heq : (fun N : ℕ ↦ ∑' k : ℕ, M (k + N)) =
        fun N : ℕ ↦ (∑' i : ℕ, M i) - ∑ i ∈ Finset.range N, M i := by
      ext N
      exact eq_sub_of_add_eq' (hM_sum.sum_add_tsum_nat_add N)
    rw [heq, ← sub_self (∑' i : ℕ, M i)]
    exact tendsto_const_nhds.sub hM_sum.tendsto_sum_tsum_nat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) (ε / 4) (by linarith)
  have hN_bound : ∑' k : ℕ, M (k + N) < ε / 4 := by
    have h0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦ by dsimp only [M]; positivity)]
      at h0
    exact h0
  let S : ℤ_[p] → ℂ_[p] := fun z ↦
    ∑ n ∈ Finset.range N,
      PowerSeries.coeff (p * n + r) (dworkThetaSeries p (dworkUniformizer hζ)) *
        boyarskyCoeff (dworkUniformizer hζ) (PadicInt.toPadicComplex p z) n
  have hS_cont : Continuous S := continuous_sum_range_boyarsky hζ r N
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hS_cont.continuousAt (ε / 4) (by linarith)
  refine ⟨δ, hδ_pos, fun {z} hz ↦ ?_⟩
  have hsplit (w : ℤ_[p]) :
      boyarskyShiftFunctional hζ r (PadicInt.toPadicComplex p w) =
        S w + ∑' k : ℕ,
          PowerSeries.coeff (p * (k + N) + r) (dworkThetaSeries p (dworkUniformizer hζ)) *
            boyarskyCoeff (dworkUniformizer hζ) (PadicInt.toPadicComplex p w) (k + N) :=
    ((summable_boyarskyShiftFunctional hζ r w).sum_add_tsum_nat_add N).symm
  have htail_norm (w : ℤ_[p]) :
      ‖∑' k : ℕ,
        PowerSeries.coeff (p * (k + N) + r) (dworkThetaSeries p (dworkUniformizer hζ)) *
          boyarskyCoeff (dworkUniformizer hζ) (PadicInt.toPadicComplex p w) (k + N)‖ ≤
      ∑' k : ℕ, M (k + N) := by
    have hsum_w : Summable (fun k : ℕ ↦
        ‖PowerSeries.coeff (p * (k + N) + r) (dworkThetaSeries p (dworkUniformizer hζ)) *
          boyarskyCoeff (dworkUniformizer hζ) (PadicInt.toPadicComplex p w) (k + N)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_boyarsky_term_le hζ r w (k + N))
        (hM_sum.comp_injective (add_left_injective N))
    refine (norm_tsum_le_tsum_norm hsum_w).trans ?_
    exact Summable.tsum_le_tsum (fun k ↦ norm_boyarsky_term_le hζ r w (k + N))
      hsum_w (hM_sum.comp_injective (add_left_injective N))
  let T : ℤ_[p] → ℂ_[p] := fun w ↦ ∑' k : ℕ,
    PowerSeries.coeff (p * (k + N) + r) (dworkThetaSeries p (dworkUniformizer hζ)) *
      boyarskyCoeff (dworkUniformizer hζ) (PadicInt.toPadicComplex p w) (k + N)
  rw [dist_eq_norm, hsplit z, hsplit z₀]
  have hS_norm : ‖S z - S z₀‖ < ε / 4 := by simpa [dist_eq_norm] using hδ hz
  have htri : ‖(S z + T z) - (S z₀ + T z₀)‖ ≤ ‖S z - S z₀‖ + (‖T z‖ + ‖T z₀‖) := by
    have heq : (S z + T z) - (S z₀ + T z₀) = (S z - S z₀) + (T z - T z₀) := by abel
    rw [heq]
    linarith [norm_add_le (S z - S z₀) (T z - T z₀), norm_sub_le (T z) (T z₀)]
  linarith [htail_norm z, htail_norm z₀]

/-! ### 1. Telescoping Evaluation at `α = j / (p - 1)` -/

private noncomputable def boyarskyQ (π α : ℂ_[p]) (n : ℕ) : Polynomial ℂ_[p] :=
  ∑ k ∈ Finset.range n,
    Polynomial.C (π⁻¹ * boyarskyCoeff π (α + (k : ℂ_[p]) + 1) (n - 1 - k)) * Polynomial.X ^ k

private lemma boyarskyQ_zero (π α : ℂ_[p]) : boyarskyQ π α 0 = 0 := by simp [boyarskyQ]

private lemma coeff_boyarskyQ (π α : ℂ_[p]) (n k : ℕ) :
    (boyarskyQ π α n).coeff k =
      if k < n then π⁻¹ * boyarskyCoeff π (α + (k : ℂ_[p]) + 1) (n - 1 - k) else 0 := by
  dsimp only [boyarskyQ]
  have hsum_coeff : ∀ m : ℕ,
      (∑ i ∈ Finset.range m,
        Polynomial.C (π⁻¹ * boyarskyCoeff π (α + (i : ℂ_[p]) + 1) (n - 1 - i)) *
          Polynomial.X ^ i).coeff k =
      ∑ i ∈ Finset.range m,
        (Polynomial.C (π⁻¹ * boyarskyCoeff π (α + (i : ℂ_[p]) + 1) (n - 1 - i)) *
          Polynomial.X ^ i).coeff k := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, Polynomial.coeff_add, ihm, Finset.sum_range_succ]
  rw [hsum_coeff n]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < n
  · rw [ite_eq_left hk, Finset.sum_eq_single k
      (fun i _ hik ↦ by rw [ite_eq_right hik.symm, mul_zero])
      (fun h ↦ (h (Finset.mem_range.mpr hk)).elim), ite_eq_left rfl, mul_one]
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have : i ≠ k := by have := Finset.mem_range.mp hi; omega
      rw [ite_eq_right this.symm, mul_zero]

private lemma boyarskyQ_succ {π : ℂ_[p]} (hπ : π ≠ 0) (α : ℂ_[p]) (n : ℕ) :
    boyarskyQ π α (n + 1) =
      Polynomial.C π⁻¹ *
        (Polynomial.X ^ n - Polynomial.C ((n : ℂ_[p]) + α) * boyarskyQ π α n) := by
  ext k
  rw [coeff_boyarskyQ, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, coeff_boyarskyQ]
  by_cases hkn : k < n
  · have hkn1 : k < n + 1 := by omega
    rw [ite_eq_left hkn1, ite_eq_right hkn.ne, ite_eq_left hkn, zero_sub]
    have hsub : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
    rw [hsub, boyarskyCoeff_succ]
    have hcast : α + (k : ℂ_[p]) + 1 + ((n - 1 - k : ℕ) : ℂ_[p]) = (n : ℂ_[p]) + α := by
      have : ((k + 1 + (n - 1 - k) : ℕ) : ℂ_[p]) = (n : ℂ_[p]) := by
        congr 1; omega
      push_cast at this
      linear_combination this
    rw [hcast]
    field_simp [hπ]
  · rcases eq_or_ne k n with rfl | hne
    · simp [boyarskyCoeff_zero]
    · have hk_not1 : ¬ k < n + 1 := by omega
      rw [ite_eq_right hk_not1, ite_eq_right hne, ite_eq_right hkn]
      ring

private lemma boyarskyQ_deriv_id {π : ℂ_[p]} (hπ : π ≠ 0) (α : ℂ_[p]) (n : ℕ) :
    Polynomial.X * Polynomial.derivative (boyarskyQ π α n) +
        (Polynomial.C α + Polynomial.C π * Polynomial.X) * boyarskyQ π α n =
      -Polynomial.C (boyarskyCoeff π α n) + Polynomial.X ^ n := by
  induction n with
  | zero =>
    simp [boyarskyQ_zero, boyarskyCoeff_zero]
  | succ n ih =>
    rw [boyarskyQ_succ hπ, Polynomial.derivative_C_mul, map_sub,
      Polynomial.derivative_X_pow, Polynomial.derivative_C_mul]
    have h1 : Polynomial.X * (Polynomial.C π⁻¹ *
          (Polynomial.C (n : ℂ_[p]) * Polynomial.X ^ (n - 1) -
            Polynomial.C ((n : ℂ_[p]) + α) * Polynomial.derivative (boyarskyQ π α n))) +
        (Polynomial.C α + Polynomial.C π * Polynomial.X) *
          (Polynomial.C π⁻¹ * (Polynomial.X ^ n -
            Polynomial.C ((n : ℂ_[p]) + α) * boyarskyQ π α n)) =
        Polynomial.C π⁻¹ * ((Polynomial.C ((n : ℂ_[p]) + α) * Polynomial.X ^ n +
            Polynomial.C π * Polynomial.X ^ (n + 1)) -
          Polynomial.C ((n : ℂ_[p]) + α) *
            (Polynomial.X * Polynomial.derivative (boyarskyQ π α n) +
              (Polynomial.C α + Polynomial.C π * Polynomial.X) * boyarskyQ π α n)) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [boyarskyQ_zero]; ring
      · have hxn : Polynomial.X * (Polynomial.C (n : ℂ_[p]) * Polynomial.X ^ (n - 1)) =
            Polynomial.C (n : ℂ_[p]) * Polynomial.X ^ n := by
          calc Polynomial.X * (Polynomial.C (n : ℂ_[p]) * Polynomial.X ^ (n - 1))
              = Polynomial.C (n : ℂ_[p]) * (Polynomial.X * Polynomial.X ^ (n - 1)) := by ring
            _ = Polynomial.C (n : ℂ_[p]) * Polynomial.X ^ ((n - 1) + 1) := by rw [pow_succ']
            _ = Polynomial.C (n : ℂ_[p]) * Polynomial.X ^ n := by
              rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)]
        have hxn1 : (Polynomial.X : Polynomial ℂ_[p]) * Polynomial.X ^ n = Polynomial.X ^ (n + 1) :=
          (pow_succ' (Polynomial.X : Polynomial ℂ_[p]) n).symm
        calc Polynomial.X * (Polynomial.C π⁻¹ *
              (Polynomial.C (n : ℂ_[p]) * Polynomial.X ^ (n - 1) -
                Polynomial.C ((n : ℂ_[p]) + α) * Polynomial.derivative (boyarskyQ π α n))) +
            (Polynomial.C α + Polynomial.C π * Polynomial.X) *
              (Polynomial.C π⁻¹ * (Polynomial.X ^ n -
                Polynomial.C ((n : ℂ_[p]) + α) * boyarskyQ π α n))
            = Polynomial.C π⁻¹ *
                ((Polynomial.X * (Polynomial.C (n : ℂ_[p]) * Polynomial.X ^ (n - 1)) +
                  Polynomial.C α * Polynomial.X ^ n +
                  Polynomial.C π * (Polynomial.X * Polynomial.X ^ n)) -
                Polynomial.C ((n : ℂ_[p]) + α) *
                  (Polynomial.X * Polynomial.derivative (boyarskyQ π α n) +
                    (Polynomial.C α + Polynomial.C π * Polynomial.X) * boyarskyQ π α n)) := by
              ring
          _ = Polynomial.C π⁻¹ * ((Polynomial.C ((n : ℂ_[p]) + α) * Polynomial.X ^ n +
                Polynomial.C π * Polynomial.X ^ (n + 1)) -
              Polynomial.C ((n : ℂ_[p]) + α) *
                (Polynomial.X * Polynomial.derivative (boyarskyQ π α n) +
                  (Polynomial.C α + Polynomial.C π * Polynomial.X) * boyarskyQ π α n)) := by
              rw [hxn, hxn1, map_add]
              ring
    rw [h1, ih, boyarskyCoeff_succ, map_mul, map_mul]
    have hπ_inv : Polynomial.C π⁻¹ * Polynomial.C π = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hπ, map_one]
    calc Polynomial.C π⁻¹ * ((Polynomial.C ((n : ℂ_[p]) + α) * Polynomial.X ^ n +
            Polynomial.C π * Polynomial.X ^ (n + 1)) -
          Polynomial.C ((n : ℂ_[p]) + α) *
            (-Polynomial.C (boyarskyCoeff π α n) + Polynomial.X ^ n))
        = (Polynomial.C π⁻¹ * Polynomial.C π) * Polynomial.X ^ (n + 1) +
            Polynomial.C π⁻¹ * Polynomial.C ((n : ℂ_[p]) + α) *
              Polynomial.C (boyarskyCoeff π α n) := by
          ring
      _ = -(Polynomial.C (-π)⁻¹ * Polynomial.C (α + (n : ℂ_[p])) *
            Polynomial.C (boyarskyCoeff π α n)) + Polynomial.X ^ (n + 1) := by
          rw [hπ_inv, one_mul, show (-π)⁻¹ = -π⁻¹ from inv_neg, map_neg,
            show α + (n : ℂ_[p]) = (n : ℂ_[p]) + α from add_comm _ _]
          ring

private lemma coeff_dworkTheta_mul_boyarskyQ_bound {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (z : ℤ_[p]) (j N : ℕ) :
    ‖PowerSeries.coeff (p * N + j)
      (dworkThetaSeries p (dworkUniformizer hζ) *
        (boyarskyQ (dworkUniformizer hζ) (PadicInt.toPadicComplex p z) N : PowerSeries ℂ_[p]))‖ ≤
      (p : ℝ) ^ 2 * (N : ℝ) *
        ((p : ℝ) ^ (-(((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2))) ^ N := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp2_r : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  set π : ℂ_[p] := dworkUniformizer hζ
  set α : ℂ_[p] := PadicInt.toPadicComplex p z
  have hπ_norm : ‖π‖ = (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) := norm_dworkUniformizer hζ
  have hπ_inv_le : ‖π⁻¹‖ ≤ (p : ℝ) := by
    rw [norm_inv, hπ_norm, ← Real.rpow_neg hp_pos.le, neg_div, neg_neg]
    calc (p : ℝ) ^ (1 / ((p : ℝ) - 1))
        ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
          ((div_le_one hp1_pos).mpr (by linarith))
      _ = (p : ℝ) := Real.rpow_one _
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ik hik ↦ ?_
  rw [norm_mul, Polynomial.coeff_coe, coeff_boyarskyQ]
  split_ifs with hkn
  · have hik_sum : ik.1 + ik.2 = p * N + j := Finset.mem_antidiagonal.mp hik
    have hsub : (p - 1) * N + N = p * N := by
      zify [hp.out.one_lt.le]; ring
    have hdeg_ge : (p - 1) * N + 1 ≤ ik.1 := by omega
    have hq_norm : ‖π⁻¹ * boyarskyCoeff π (α + (ik.2 : ℂ_[p]) + 1) (N - 1 - ik.2)‖ ≤
        (p : ℝ) ^ 2 * (N : ℝ) := by
      have hz_shift : α + (ik.2 : ℂ_[p]) + 1 =
          PadicInt.toPadicComplex p (z + (ik.2 : ℤ_[p]) + 1) := by
        simp [α]
      rw [norm_mul, hz_shift]
      have hN1 : ((N - 1 - ik.2 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
        have : N - 1 - ik.2 + 1 ≤ N := by omega
        exact_mod_cast this
      calc ‖π⁻¹‖ * ‖boyarskyCoeff π (PadicInt.toPadicComplex p (z + (ik.2 : ℤ_[p]) + 1))
            (N - 1 - ik.2)‖
          ≤ (p : ℝ) * ((p : ℝ) * (((N - 1 - ik.2 : ℕ) : ℝ) + 1)) :=
            mul_le_mul hπ_inv_le (norm_boyarskyCoeff_le hζ _ _) (norm_nonneg _) hp_pos.le
        _ ≤ (p : ℝ) * ((p : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN1 hp_pos.le) hp_pos.le
        _ = (p : ℝ) ^ 2 * (N : ℝ) := by ring
    have hc_norm : ‖PowerSeries.coeff ik.1 (dworkThetaSeries p π)‖ ≤
        ((p : ℝ) ^ (-(((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2))) ^ N := by
      have hr0_lt1 : (p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by
          have : (0 : ℝ) < ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by positivity
          linarith)
      have hdec : (p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2) * (ik.1 : ℝ)) =
          ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ ik.1 := by
        calc (p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2) * (ik.1 : ℝ))
            = ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ (ik.1 : ℝ) :=
              Real.rpow_mul hp_pos.le _ _
          _ = ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ ik.1 :=
              Real.rpow_natCast _ _
      calc ‖PowerSeries.coeff ik.1 (dworkThetaSeries p π)‖
          ≤ (p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2) * (ik.1 : ℝ)) :=
            norm_coeff_dworkThetaSeries_le hζ ik.1
        _ = ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ ik.1 := hdec
        _ ≤ ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ ((p - 1) * N) :=
            pow_le_pow_of_le_one (by positivity) hr0_lt1 (by omega)
        _ = ((p : ℝ) ^ (-(((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2))) ^ N := by
            rw [pow_mul, ← Real.rpow_natCast _ (p - 1), ← Real.rpow_mul hp_pos.le]
            congr 2
            rw [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
            ring
    calc ‖PowerSeries.coeff ik.1 (dworkThetaSeries p π)‖ *
          ‖π⁻¹ * boyarskyCoeff π (α + (ik.2 : ℂ_[p]) + 1) (N - 1 - ik.2)‖
        ≤ ((p : ℝ) ^ (-(((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2))) ^ N * ((p : ℝ) ^ 2 * (N : ℝ)) :=
          mul_le_mul hc_norm hq_norm (norm_nonneg _) (by positivity)
      _ = (p : ℝ) ^ 2 * (N : ℝ) *
            ((p : ℝ) ^ (-(((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2))) ^ N := by ring
  · rw [norm_zero, mul_zero]
    positivity

private lemma derivative_coe_polynomial (P : Polynomial ℂ_[p]) :
    PowerSeries.derivative (P : PowerSeries ℂ_[p]) =
      ((Polynomial.derivative P : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) := by
  ext d
  simp [PowerSeries.coeff_derivative, Polynomial.coeff_derivative, mul_comm]

/-- Telescoping trace identity at `α = j / (p - 1)` (`0 ≤ j ≤ p - 2`):
`boyarskyShiftFunctional hζ j (j / (p - 1)) = -gaussSum (ω_p⁻¹ ^ j) (zmodChar p hζ.pow_eq_one)`. -/
theorem boyarskyShiftFunctional_eq_neg_gaussSum {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    {j : ℕ} (hj : j ≤ p - 2) :
    boyarskyShiftFunctional hζ j ((j : ℂ_[p]) / ((p : ℂ_[p]) - 1)) =
      -gaussSum ((teichmullerMulChar p)⁻¹ ^ j) (AddChar.zmodChar p hζ.pow_eq_one) := by
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp2_r : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp1_ne : (p : ℂ_[p]) - 1 ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.out.one_lt.le]
    exact Nat.cast_ne_zero.mpr hp1_pos.ne'
  set π : ℂ_[p] := dworkUniformizer hζ
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_dworkUniformizer hζ]; positivity)
  set α : ℂ_[p] := (j : ℂ_[p]) / ((p : ℂ_[p]) - 1)
  set θ : PowerSeries ℂ_[p] := dworkThetaSeries p π
  let h : ℕ → PowerSeries ℂ_[p] := fun n ↦ θ * (boyarskyQ π α n : PowerSeries ℂ_[p])
  have hstep_series (n : ℕ) :
      PowerSeries.X * PowerSeries.derivative (h n) +
          (PowerSeries.C α + (p : ℂ_[p]) • PowerSeries.C π * PowerSeries.X ^ p) * h n =
        θ * ((-Polynomial.C (R := ℂ_[p]) (boyarskyCoeff π α n) +
            (Polynomial.X : Polynomial ℂ_[p]) ^ n : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) := by
    dsimp only [h]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_coe_polynomial, mul_add]
    have hθ_deriv :
        PowerSeries.X * ((boyarskyQ π α n : PowerSeries ℂ_[p]) * PowerSeries.derivative θ) =
        ((π • (PowerSeries.X - (p : ℂ_[p]) • PowerSeries.X ^ p)) * dworkThetaSeries p π) *
          (boyarskyQ π α n : PowerSeries ℂ_[p]) := by
      dsimp only [θ]
      calc PowerSeries.X * ((boyarskyQ π α n : PowerSeries ℂ_[p]) *
              PowerSeries.derivative (dworkThetaSeries p π))
          = (PowerSeries.X * PowerSeries.derivative (dworkThetaSeries p π)) *
              (boyarskyQ π α n : PowerSeries ℂ_[p]) := by ring
        _ = ((π • (PowerSeries.X - (p : ℂ_[p]) • PowerSeries.X ^ p)) * dworkThetaSeries p π) *
              (boyarskyQ π α n : PowerSeries ℂ_[p]) := by
            rw [X_mul_derivative_dworkThetaSeries]
    rw [hθ_deriv]
    have hcoeff_poly :
        ((-Polynomial.C (R := ℂ_[p]) (boyarskyCoeff π α n) +
            (Polynomial.X : Polynomial ℂ_[p]) ^ n : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) =
        ((Polynomial.X * Polynomial.derivative (boyarskyQ π α n) +
          (Polynomial.C α + Polynomial.C π * Polynomial.X) * boyarskyQ π α n : Polynomial ℂ_[p]) :
            PowerSeries ℂ_[p]) := by
      rw [boyarskyQ_deriv_id hπ_ne]
    rw [hcoeff_poly]
    dsimp only [θ]
    have halg (x : ℂ_[p]) : algebraMap ℂ_[p] ℂ_[p] x = x := rfl
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C,
      Algebra.smul_def, PowerSeries.algebraMap_apply, halg]
    ring
  have hcoeff_step (n : ℕ) :
      PowerSeries.coeff (j + (p - 1) * n) θ -
          PowerSeries.coeff (p * n + j) θ * boyarskyCoeff π α n =
        (p : ℂ_[p]) * (((n : ℂ_[p]) + α) * PowerSeries.coeff (p * n + j) (h n) +
          if 1 ≤ n then π * PowerSeries.coeff (p * (n - 1) + j) (h n) else 0) := by
    have hc := congrArg (PowerSeries.coeff (p * n + j)) (hstep_series n)
    have hrhs : PowerSeries.coeff (p * n + j)
        (θ * ((-Polynomial.C (R := ℂ_[p]) (boyarskyCoeff π α n) +
            (Polynomial.X : Polynomial ℂ_[p]) ^ n : Polynomial ℂ_[p]) : PowerSeries ℂ_[p])) =
        PowerSeries.coeff (j + (p - 1) * n) θ -
          PowerSeries.coeff (p * n + j) θ * boyarskyCoeff π α n := by
      rw [Polynomial.coe_add, Polynomial.coe_neg,
        Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
        mul_add, mul_neg, map_add, map_neg, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow']
      have hle_n : n ≤ p * n + j := by nlinarith [hp.out.two_le]
      have hidx_eq : p * n + j - n = j + (p - 1) * n := by
        zify [hp.out.one_lt.le, hle_n]; ring
      rw [ite_eq_left hle_n, hidx_eq, neg_add_eq_sub]
    have hlhs1 : PowerSeries.coeff (p * n + j)
        (PowerSeries.X * PowerSeries.derivative (h n) + PowerSeries.C α * h n) =
        (p : ℂ_[p]) * ((n : ℂ_[p]) + α) * PowerSeries.coeff (p * n + j) (h n) := by
      rw [map_add, PowerSeries.coeff_C_mul]
      rcases eq_or_ne (p * n + j) 0 with h0 | hpos
      · have hn0 : n = 0 := by have := hp.out.two_le; nlinarith
        have hj0 : j = 0 := by omega
        subst hn0 hj0
        simp [α]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
        rw [hm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        have hα_m : (m : ℂ_[p]) + 1 + α = (p : ℂ_[p]) * ((n : ℂ_[p]) + α) := by
          have hcast_m : ((p * n + j : ℕ) : ℂ_[p]) = (m : ℂ_[p]) + 1 := by
            rw [hm]; push_cast; ring
          dsimp only [α]; rw [← hcast_m]; push_cast; field_simp [hp1_ne]; ring
        linear_combination PowerSeries.coeff (m + 1) (h n) * hα_m
    have hlhs2 : PowerSeries.coeff (p * n + j)
        ((p : ℂ_[p]) • PowerSeries.C π * PowerSeries.X ^ p * h n) =
        (p : ℂ_[p]) * (if 1 ≤ n then π * PowerSeries.coeff (p * (n - 1) + j) (h n) else 0) := by
      rw [mul_assoc, smul_mul_assoc, PowerSeries.coeff_smul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', smul_eq_mul]
      by_cases hn1 : 1 ≤ n
      · have hp_le : p ≤ p * n + j := by nlinarith
        have hsub : p * n + j - p = p * (n - 1) + j := by
          zify [hn1, hp_le]; ring
        rw [ite_eq_left hp_le, hsub, ite_eq_left hn1]
      · have hn0 : n = 0 := by omega
        subst hn0
        have hp_not : ¬ p ≤ p * 0 + j := by have := hp.out.two_le; omega
        rw [ite_eq_right hp_not, ite_eq_right hn1, mul_zero]
    have hsplit_lhs :
        PowerSeries.X * PowerSeries.derivative (h n) +
          (PowerSeries.C α + (p : ℂ_[p]) • PowerSeries.C π * PowerSeries.X ^ p) * h n =
        (PowerSeries.X * PowerSeries.derivative (h n) + PowerSeries.C α * h n) +
          ((p : ℂ_[p]) • PowerSeries.C π * PowerSeries.X ^ p) * h n := by ring
    rw [hrhs, hsplit_lhs, map_add, hlhs1, hlhs2] at hc
    linear_combination -hc
  have hrec_h (n : ℕ) :
      ((n : ℂ_[p]) + α) * PowerSeries.coeff (p * n + j) (h n) +
        π * PowerSeries.coeff (p * n + j) (h (n + 1)) =
      PowerSeries.coeff (j + (p - 1) * n) θ := by
    have hq := boyarskyQ_succ hπ_ne α n
    have hmul : h (n + 1) =
        PowerSeries.C π⁻¹ * (θ * PowerSeries.X ^ n -
          PowerSeries.C ((n : ℂ_[p]) + α) * h n) := by
      dsimp only [h]
      rw [hq]
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X]
      ring
    have hc := congrArg (PowerSeries.coeff (p * n + j)) hmul
    rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul_X_pow'] at hc
    have hle_n : n ≤ p * n + j := by nlinarith [hp.out.two_le]
    have hidx_eq : p * n + j - n = j + (p - 1) * n := by
      zify [hp.out.one_lt.le, hle_n]; ring
    rw [ite_eq_left hle_n, hidx_eq] at hc
    have hπc := congrArg (π * ·) hc
    rw [← mul_assoc, mul_inv_cancel₀ hπ_ne, one_mul] at hπc
    calc ((n : ℂ_[p]) + α) * PowerSeries.coeff (p * n + j) (h n) +
          π * PowerSeries.coeff (p * n + j) (h (n + 1))
        = ((n : ℂ_[p]) + α) * PowerSeries.coeff (p * n + j) (h n) +
            (PowerSeries.coeff (j + (p - 1) * n) θ -
              ((n : ℂ_[p]) + α) * PowerSeries.coeff (p * n + j) (h n)) := by rw [hπc]
      _ = PowerSeries.coeff (j + (p - 1) * n) θ := by ring
  have htele (N : ℕ) :
      ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff (j + (p - 1) * n) θ -
        ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff (p * n + j) θ * boyarskyCoeff π α n =
      (p : ℂ_[p]) * ∑ n ∈ Finset.range N, PowerSeries.coeff (j + (p - 1) * n) θ +
        (p : ℂ_[p]) * ((N : ℂ_[p]) + α) * PowerSeries.coeff (p * N + j) (h N) := by
    induction N with
    | zero =>
      simp only [Finset.sum_range_one, Finset.sum_range_zero, mul_zero, zero_add]
      have h0 := hcoeff_step 0
      rw [ite_eq_right (by decide : ¬ (1 : ℕ) ≤ 0)] at h0
      simp only [mul_zero, add_zero, Nat.cast_zero, zero_add, mul_assoc] at h0 ⊢
      exact h0
    | succ N ih =>
      rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1),
        add_sub_add_comm, ih, Finset.sum_range_succ _ N, hcoeff_step (N + 1)]
      have hge1 : 1 ≤ N + 1 := Nat.succ_pos N
      rw [ite_eq_left hge1, Nat.add_sub_cancel]
      have hr := hrec_h N
      linear_combination (p : ℂ_[p]) * hr
  let zα : ℤ_[p] := ofRat ((j : ℚ) / ((p : ℚ) - 1))
    (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j))
  have hzα_cast : PadicInt.toPadicComplex p zα = α := by
    rw [toPadicComplex_ofRat]
    dsimp only [α]
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one]
  have hsum_lhs : Summable (fun n : ℕ ↦ PowerSeries.coeff (j + (p - 1) * n) θ) :=
    summable_coeff_dworkThetaSeries_arithProg hζ j
  have hsum_rhs : Summable (fun n : ℕ ↦
      PowerSeries.coeff (p * n + j) θ * boyarskyCoeff π α n) := by
    rw [← hzα_cast]
    exact summable_boyarskyShiftFunctional hζ j zα
  have hlim_rem : Filter.Tendsto
      (fun N : ℕ ↦ (p : ℂ_[p]) * ((N : ℂ_[p]) + α) * PowerSeries.coeff (p * N + j) (h N))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set q : ℝ := (p : ℝ) ^ (-(((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2))
    have hq_nonneg : 0 ≤ q := by dsimp only [q]; positivity
    have hq_lt1 : q < 1 := by
      dsimp only [q]
      refine Real.rpow_lt_one_of_one_lt_of_neg (by linarith) ?_
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      have : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by positivity
      linarith
    have hbound (N : ℕ) :
        ‖(p : ℂ_[p]) * ((N : ℂ_[p]) + α) * PowerSeries.coeff (p * N + j) (h N)‖ ≤
          (p : ℝ) ^ 3 * ((N : ℝ) ^ 2 * q ^ N) := by
      have hNα : ‖(N : ℂ_[p]) + α‖ ≤ 1 := by
        rw [← hzα_cast, ← map_natCast (PadicInt.toPadicComplex p) N, ← map_add,
          PadicInt.norm_toPadicComplex]
        exact ((N : ℤ_[p]) + zα).norm_le_one
      have hcN := coeff_dworkTheta_mul_boyarskyQ_bound hζ zα j N
      rw [hzα_cast] at hcN
      rw [norm_mul, norm_mul, PadicComplex.norm_p]
      have hp_inv_le : (p : ℝ)⁻¹ ≤ (p : ℝ) :=
        (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
      have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
        rcases eq_or_ne N 0 with rfl | hN0
        · simp
        · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
          nlinarith
      have h1 : (p : ℝ)⁻¹ * ‖(N : ℂ_[p]) + α‖ ≤ (p : ℝ) * 1 :=
        mul_le_mul hp_inv_le hNα (norm_nonneg _) hp_pos.le
      calc (p : ℝ)⁻¹ * ‖(N : ℂ_[p]) + α‖ * ‖PowerSeries.coeff (p * N + j) (h N)‖
          ≤ ((p : ℝ) * 1) * ((p : ℝ) ^ 2 * (N : ℝ) * q ^ N) :=
            mul_le_mul h1 hcN (norm_nonneg _) (by positivity)
        _ ≤ ((p : ℝ) * 1) * ((p : ℝ) ^ 2 * (N : ℝ) ^ 2 * q ^ N) := by
            gcongr
        _ = (p : ℝ) ^ 3 * ((N : ℝ) ^ 2 * q ^ N) := by ring
    have htend_poly : Filter.Tendsto (fun N : ℕ ↦ (p : ℝ) ^ 3 * ((N : ℝ) ^ 2 * q ^ N))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hq_nonneg hq_lt1).const_mul
        ((p : ℝ) ^ 3)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend_poly
  have hlim_lhs : Filter.Tendsto
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff (j + (p - 1) * n) θ -
          ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff (p * n + j) θ * boyarskyCoeff π α n)
      Filter.atTop
      (nhds ((∑' n : ℕ, PowerSeries.coeff (j + (p - 1) * n) θ) -
        boyarskyShiftFunctional hζ j α)) :=
    (hsum_lhs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).sub
      (hsum_rhs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
  have hlim_rhs : Filter.Tendsto
      (fun N : ℕ ↦
        (p : ℂ_[p]) * ∑ n ∈ Finset.range N, PowerSeries.coeff (j + (p - 1) * n) θ +
          (p : ℂ_[p]) * ((N : ℂ_[p]) + α) * PowerSeries.coeff (p * N + j) (h N))
      Filter.atTop
      (nhds ((p : ℂ_[p]) * ∑' n : ℕ, PowerSeries.coeff (j + (p - 1) * n) θ + 0)) :=
    (hsum_lhs.hasSum.tendsto_sum_nat.const_mul (p : ℂ_[p])).add hlim_rem
  have heq_tsum := tendsto_nhds_unique hlim_lhs (by
    simpa only [← htele] using hlim_rhs)
  rw [add_zero] at heq_tsum
  rw [gaussSum_teichmullerMulChar_inv_pow_eq_mul_tsum hζ hj]
  linear_combination -heq_tsum

/-! ### 2. Negative-Integer Evaluation and Continuity on `ℤ_[p]` -/

private lemma boyarskyCoeff_neg_natCast (π : ℂ_[p]) (k n : ℕ) :
    boyarskyCoeff π (-(k : ℂ_[p])) n =
      if n ≤ k then
        (-π)⁻¹ ^ n * (-1 : ℂ_[p]) ^ n * ((k.factorial / (k - n).factorial : ℕ) : ℂ_[p])
      else 0 := by
  rw [boyarskyCoeff_def]
  split_ifs with hnk
  · have heval : (ascPochhammer ℂ_[p] n).eval (-(k : ℂ_[p])) =
        (-1 : ℂ_[p]) ^ n * ((k.factorial / (k - n).factorial : ℕ) : ℂ_[p]) := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer]
      have hdesc : ∀ m ≤ k, (descPochhammer ℂ_[p] m).eval (k : ℂ_[p]) =
          ((k.descFactorial m : ℕ) : ℂ_[p]) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hmk1
          have hmk : m ≤ k := by omega
          rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_natCast, ihm hmk, Nat.descFactorial_succ,
            Nat.cast_mul, Nat.cast_sub hmk]
          ring
      rw [hdesc n hnk, Nat.descFactorial_eq_div hnk]
    rw [heval, mul_assoc]
  · rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), mul_zero]

private lemma moritaGamma_neg_mul_coprimeFactorial (N : ℕ) :
    PadicInt.moritaGamma (-(N : ℤ_[p])) * (Nat.coprimeFactorial p N : ℤ_[p]) *
      (-1 : ℤ_[p]) ^ (N / p) = 1 := by
  induction N with
  | zero => simp [Nat.coprimeFactorial_zero]
  | succ N ih =>
    by_cases hdvd : p ∣ (N + 1)
    · have hdvd_z : (p : ℤ_[p]) ∣ -((N + 1 : ℕ) : ℤ_[p]) := by
        obtain ⟨c, hc⟩ := hdvd
        exact ⟨-(c : ℤ_[p]), by rw [hc, Nat.cast_mul]; ring⟩
      have hfunc := PadicInt.moritaGamma_add_one_of_dvd hdvd_z
      rw [show -((N + 1 : ℕ) : ℤ_[p]) + 1 = -(N : ℤ_[p]) by push_cast; ring] at hfunc
      have hdiv : (N + 1) / p = N / p + 1 := by
        obtain ⟨c, hc⟩ := hdvd
        have hc_pos : 1 ≤ c := by
          rcases eq_or_ne c 0 with rfl | hc0
          · omega
          · omega
        have hpc : p * c = p * (c - 1) + p := by
          conv_lhs => rw [show c = (c - 1) + 1 by omega, mul_add, mul_one]
        have hN_eq : N = p * (c - 1) + (p - 1) := by
          have := hp.out.two_le; omega
        rw [hc, Nat.mul_div_cancel_left c hp.out.pos, hN_eq,
          Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (Nat.sub_lt hp.out.pos zero_lt_one),
          add_zero]
        omega
      rw [Nat.coprimeFactorial_succ, ite_eq_left hdvd, hdiv, pow_succ]
      calc PadicInt.moritaGamma (-((N + 1 : ℕ) : ℤ_[p])) *
              (Nat.coprimeFactorial p N : ℤ_[p]) *
              ((-1 : ℤ_[p]) ^ (N / p) * (-1 : ℤ_[p]))
          = (-PadicInt.moritaGamma (-((N + 1 : ℕ) : ℤ_[p]))) *
              (Nat.coprimeFactorial p N : ℤ_[p]) * (-1 : ℤ_[p]) ^ (N / p) := by ring
        _ = PadicInt.moritaGamma (-(N : ℤ_[p])) * (Nat.coprimeFactorial p N : ℤ_[p]) *
              (-1 : ℤ_[p]) ^ (N / p) := by rw [← hfunc]
        _ = 1 := ih
    · have hunit : IsUnit (-((N + 1 : ℕ) : ℤ_[p])) :=
        (PadicInt.isUnit_natCast_iff.mpr hdvd).neg
      have hfunc := PadicInt.moritaGamma_add_one_of_isUnit hunit
      rw [show -((N + 1 : ℕ) : ℤ_[p]) + 1 = -(N : ℤ_[p]) by push_cast; ring, neg_neg] at hfunc
      have hdiv : (N + 1) / p = N / p := Nat.succ_div_of_not_dvd hdvd
      rw [Nat.coprimeFactorial_succ, ite_eq_right hdvd, Nat.cast_mul, hdiv]
      calc PadicInt.moritaGamma (-((N + 1 : ℕ) : ℤ_[p])) *
              (((N + 1 : ℕ) : ℤ_[p]) * (Nat.coprimeFactorial p N : ℤ_[p])) *
              (-1 : ℤ_[p]) ^ (N / p)
          = (((N + 1 : ℕ) : ℤ_[p]) * PadicInt.moritaGamma (-((N + 1 : ℕ) : ℤ_[p]))) *
              (Nat.coprimeFactorial p N : ℤ_[p]) * (-1 : ℤ_[p]) ^ (N / p) := by ring
        _ = PadicInt.moritaGamma (-(N : ℤ_[p])) * (Nat.coprimeFactorial p N : ℤ_[p]) *
              (-1 : ℤ_[p]) ^ (N / p) := by rw [hfunc]
        _ = 1 := ih

private lemma moritaGamma_neg_prime_mul_sub (r k : ℕ) (hr : r ≤ p - 1) :
    PadicInt.moritaGamma (-((p * k + r : ℕ) : ℤ_[p])) *
      (Nat.coprimeFactorial p (p * k + r) : ℤ_[p]) = (-1 : ℤ_[p]) ^ k := by
  have hdiv : (p * k + r) / p = k := by
    rw [Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (by have := hp.out.two_le; omega), add_zero]
  have h := moritaGamma_neg_mul_coprimeFactorial (p := p) (p * k + r)
  rw [hdiv] at h
  have hsq : (-1 : ℤ_[p]) ^ k * (-1 : ℤ_[p]) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc PadicInt.moritaGamma (-((p * k + r : ℕ) : ℤ_[p])) *
          (Nat.coprimeFactorial p (p * k + r) : ℤ_[p])
      = (PadicInt.moritaGamma (-((p * k + r : ℕ) : ℤ_[p])) *
          (Nat.coprimeFactorial p (p * k + r) : ℤ_[p]) * (-1 : ℤ_[p]) ^ k) *
          (-1 : ℤ_[p]) ^ k := by rw [mul_assoc, hsq, mul_one]
    _ = (-1 : ℤ_[p]) ^ k := by rw [h, one_mul]

/-- Negative-integer evaluation `boyarskyShiftFunctional hζ r (-k) = π ^ r * Γ_p(-p k - r)` for
`0 ≤ r ≤ p - 1` and `k : ℕ`. -/
theorem boyarskyShiftFunctional_neg_natCast {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    {r : ℕ} (hr : r ≤ p - 1) (k : ℕ) :
    boyarskyShiftFunctional hζ r (-(k : ℂ_[p])) =
      (dworkUniformizer hζ) ^ r *
        PadicInt.toPadicComplex p (PadicInt.moritaGamma (-((p * k + r : ℕ) : ℤ_[p]))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  set π : ℂ_[p] := dworkUniformizer hζ
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_dworkUniformizer hζ]; positivity)
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hsum_eq : boyarskyShiftFunctional hζ r (-(k : ℂ_[p])) =
      ∑ n ∈ Finset.range (k + 1),
        PowerSeries.coeff (p * n + r) (dworkThetaSeries p π) *
          ((-π)⁻¹ ^ n * (-1 : ℂ_[p]) ^ n * ((k.factorial / (k - n).factorial : ℕ) : ℂ_[p])) := by
    rw [boyarskyShiftFunctional_def, tsum_eq_sum (s := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [boyarskyCoeff_neg_natCast, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [boyarskyCoeff_neg_natCast, ite_eq_right (by omega), mul_zero]
  have hprod := congrArg (PowerSeries.coeff (p * k + r)) (dworkThetaSeries_mul_exp_X_pow (p := p) π)
  rw [PowerSeries.coeff_mul] at hprod
  have h_exp_rhs : PowerSeries.coeff (p * k + r)
      ((PowerSeries.exp ℂ_[p]).subst (π • PowerSeries.X)) =
      π ^ (p * k + r) / ((p * k + r).factorial : ℂ_[p]) := by
    rw [← PowerSeries.rescale_eq_subst, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      map_div₀, map_one, map_natCast]
    ring
  have hexp_xp :
      (PowerSeries.exp ℂ_[p]).subst (π • (PowerSeries.X : PowerSeries ℂ_[p]) ^ p) =
        (PowerSeries.rescale π (PowerSeries.exp ℂ_[p])).subst
          ((PowerSeries.X : PowerSeries ℂ_[p]) ^ p) := by
    rw [PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (R := ℂ_[p]) (S := ℂ_[p]) (T := ℂ_[p])
        (PowerSeries.HasSubst.smul_X' _) (.X_pow hp.out.ne_zero),
      PowerSeries.subst_smul (.X_pow hp.out.ne_zero), PowerSeries.subst_X (.X_pow hp.out.ne_zero)]
  have h_exp_lhs :
      (∑ ij ∈ Finset.antidiagonal (p * k + r),
        PowerSeries.coeff ij.1 (dworkThetaSeries p π) *
          PowerSeries.coeff ij.2 ((PowerSeries.exp ℂ_[p]).subst (π • PowerSeries.X ^ p))) =
      ∑ n ∈ Finset.range (k + 1),
        PowerSeries.coeff (p * n + r) (dworkThetaSeries p π) *
          (π ^ (k - n) / ((k - n).factorial : ℂ_[p])) := by
    simp only [hexp_xp]
    rw [← Finset.sum_subset (s₁ := (Finset.range (k + 1)).image
      (fun n ↦ (p * n + r, p * (k - n))))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        congr 1
        rw [PowerSeries.coeff_subst_X_pow hp.out.ne_zero, ite_eq_left ⟨k - n, rfl⟩,
          Nat.mul_div_cancel_left _ hp.out.pos, PowerSeries.coeff_rescale,
          PowerSeries.coeff_exp, map_div₀, map_one, map_natCast,
          Algebra.algebraMap_self_apply]
        ring
      · intro n₁ _ n₂ _ heq
        have h1 : p * n₁ + r = p * n₂ + r := congrArg Prod.fst heq
        exact Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_right_cancel h1)
    · refine Finset.image_subset_iff.mpr fun n hn ↦ ?_
      have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [Finset.mem_antidiagonal]
      zify [hnk]; ring
    · intro ij hij hnot
      rw [Finset.mem_antidiagonal] at hij
      by_cases hdvd : p ∣ ij.2
      · exfalso
        apply hnot
        obtain ⟨m, hm⟩ := hdvd
        have hle_m : m ≤ k := by
          have : p * m ≤ p * k + r := by omega
          have hdiv : (p * k + r) / p = k := by
            rw [Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (by have := hp.out.two_le; omega),
              add_zero]
          have : (p * m) / p ≤ (p * k + r) / p := Nat.div_le_div_right this
          rwa [Nat.mul_div_cancel_left m hp.out.pos, hdiv] at this
        have h1 : ij.1 + p * m = p * k + r := hm ▸ hij
        rw [Finset.mem_image]
        refine ⟨k - m, Finset.mem_range.mpr (by omega), Prod.ext ?_ ?_⟩
        · zify [hle_m] at h1 ⊢; linarith
        · rw [hm, Nat.sub_sub_self hle_m]
      · rw [PowerSeries.coeff_subst_X_pow hp.out.ne_zero, ite_eq_right hdvd, mul_zero]
  rw [h_exp_lhs, h_exp_rhs] at hprod
  have hterm_eq (n : ℕ) (hn : n ∈ Finset.range (k + 1)) :
      PowerSeries.coeff (p * n + r) (dworkThetaSeries p π) *
          ((-π)⁻¹ ^ n * (-1 : ℂ_[p]) ^ n * ((k.factorial / (k - n).factorial : ℕ) : ℂ_[p])) =
        (k.factorial : ℂ_[p]) * π⁻¹ ^ k *
          (PowerSeries.coeff (p * n + r) (dworkThetaSeries p π) *
            (π ^ (k - n) / ((k - n).factorial : ℂ_[p]))) := by
    have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hfac_ne : (((k - n).factorial : ℕ) : ℂ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_div : ((k.factorial / (k - n).factorial : ℕ) : ℂ_[p]) =
        (k.factorial : ℂ_[p]) / ((k - n).factorial : ℂ_[p]) :=
      Nat.cast_div (Nat.factorial_dvd_factorial (Nat.sub_le k n)) hfac_ne
    have hsign_inv : (-π)⁻¹ ^ n * (-1 : ℂ_[p]) ^ n = π⁻¹ ^ n := by
      rw [← mul_pow, inv_neg, neg_mul_neg, mul_one]
    have hpow_split : π⁻¹ ^ k * π ^ (k - n) = π⁻¹ ^ n := by
      have hk_eq : k = n + (k - n) := (Nat.add_sub_cancel' hnk).symm
      calc π⁻¹ ^ k * π ^ (k - n)
          = π⁻¹ ^ (n + (k - n)) * π ^ (k - n) := by rw [← hk_eq]
        _ = (π⁻¹ ^ n * π⁻¹ ^ (k - n)) * π ^ (k - n) := by rw [pow_add]
        _ = π⁻¹ ^ n * (π⁻¹ * π) ^ (k - n) := by rw [mul_assoc, ← mul_pow]
        _ = π⁻¹ ^ n := by rw [inv_mul_cancel₀ hπ_ne, one_pow, mul_one]
    rw [hsign_inv, hfac_div]
    calc PowerSeries.coeff (p * n + r) (dworkThetaSeries p π) *
            (π⁻¹ ^ n * ((k.factorial : ℂ_[p]) / ((k - n).factorial : ℂ_[p])))
        = (k.factorial : ℂ_[p]) * (π⁻¹ ^ k * π ^ (k - n)) *
            PowerSeries.coeff (p * n + r) (dworkThetaSeries p π) /
            ((k - n).factorial : ℂ_[p]) := by
          rw [hpow_split]; ring
      _ = (k.factorial : ℂ_[p]) * π⁻¹ ^ k *
            (PowerSeries.coeff (p * n + r) (dworkThetaSeries p π) *
              (π ^ (k - n) / ((k - n).factorial : ℂ_[p]))) := by ring
  rw [hsum_eq, Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, hprod]
  have hfac_split := Nat.factorial_eq_pow_mul_factorial_mul_coprimeFactorial hp.out (p * k + r)
  have hdiv_k : (p * k + r) / p = k := by
    rw [Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (by have := hp.out.two_le; omega), add_zero]
  rw [hdiv_k] at hfac_split
  have hπ_pow : π ^ (p * k + r) = (-1 : ℂ_[p]) ^ k * (p : ℂ_[p]) ^ k * π ^ k * π ^ r := by
    have hidx : p * k + r = (p - 1) * k + (k + r) := by
      zify [hp.out.one_lt.le]; ring
    rw [hidx, pow_add, pow_mul, dworkUniformizer_pow_sub_one, neg_pow, pow_add]
    ring
  have hfac_cast : (((p * k + r).factorial : ℕ) : ℂ_[p]) =
      (p : ℂ_[p]) ^ k * (k.factorial : ℂ_[p]) * (Nat.coprimeFactorial p (p * k + r) : ℂ_[p]) := by
    rw [hfac_split]; push_cast; ring
  have hk_fac_ne : (k.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpk_ne : (p : ℂ_[p]) ^ k ≠ 0 := pow_ne_zero k hp_ne
  have hcop_ne : (Nat.coprimeFactorial p (p * k + r) : ℂ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr fun h0 ↦ hp.out.ne_one
      (by simpa [h0] using Nat.coprime_coprimeFactorial hp.out (p * k + r))
  have hgam_rel := congrArg (PadicInt.toPadicComplex p)
    (moritaGamma_neg_prime_mul_sub (p := p) r k hr)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one] at hgam_rel
  have hgam_eq : PadicInt.toPadicComplex p (PadicInt.moritaGamma (-((p * k + r : ℕ) : ℤ_[p]))) =
      (-1 : ℂ_[p]) ^ k / (Nat.coprimeFactorial p (p * k + r) : ℂ_[p]) :=
    eq_div_of_mul_eq hcop_ne hgam_rel
  rw [hπ_pow, hfac_cast, hgam_eq]
  have hπ_inv_k : π⁻¹ ^ k * π ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hπ_ne, one_pow]
  field_simp [hk_fac_ne, hpk_ne, hcop_ne]
  rw [one_div, hπ_inv_k]

/-- `p`-adic interpolation of Boyarsky's functional on `D_r(1)` for all `z : ℤ_[p]` and
`0 ≤ r ≤ p - 1`: `boyarskyShiftFunctional hζ r (toPadicComplex p z) = π ^ r * Γ_p(p z - r)`. -/
theorem boyarskyShiftFunctional_eq_mul_moritaGamma {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    {r : ℕ} (hr : r ≤ p - 1) (z : ℤ_[p]) :
    boyarskyShiftFunctional hζ r (PadicInt.toPadicComplex p z) =
      (dworkUniformizer hζ) ^ r *
        PadicInt.toPadicComplex p (PadicInt.moritaGamma ((p : ℤ_[p]) * z - (r : ℤ_[p]))) := by
  have hdense : DenseRange (fun k : ℕ ↦ -(k : ℤ_[p])) :=
    (Homeomorph.neg ℤ_[p]).surjective.denseRange.comp PadicInt.denseRange_natCast
      (Homeomorph.neg ℤ_[p]).continuous
  have hcont1 : Continuous (fun w : ℤ_[p] ↦
      boyarskyShiftFunctional hζ r (PadicInt.toPadicComplex p w)) :=
    continuous_boyarskyShiftFunctional_comp_toPadicComplex hζ r
  have hcont2 : Continuous (fun w : ℤ_[p] ↦
      (dworkUniformizer hζ) ^ r *
        PadicInt.toPadicComplex p (PadicInt.moritaGamma ((p : ℤ_[p]) * w - (r : ℤ_[p])))) := by
    refine continuous_const.mul ((PadicInt.continuous_toPadicComplex (p := p)).comp
      ((PadicInt.moritaGamma (p := p)).continuous.comp
        ((continuous_const.mul continuous_id).sub continuous_const)))
  refine congrFun (hcont1.ext_on hdense hcont2 ?_) z
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [map_neg, map_natCast, boyarskyShiftFunctional_neg_natCast hζ hr k]
  congr 3
  push_cast
  ring

/-! ### 3. The Gross--Koblitz Formula and Fractional-Part Gamma Reflection -/

/-- **Gross--Koblitz formula** on `{0, ..., p - 2}`: for any prime `p`, primitive `p`-th root of
unity `ζ : ℂ_[p]`, and `0 ≤ j ≤ p - 2`,
`gaussSum (ω_p⁻¹ ^ j) (zmodChar p hζ.pow_eq_one) = -π ^ j * Γ_p(j / (p - 1))`. -/
theorem gaussSum_teichmullerMulChar_inv_pow_nat_eq {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) {j : ℕ} (hj : j ≤ p - 2) :
    gaussSum ((teichmullerMulChar p)⁻¹ ^ j) (AddChar.zmodChar p hζ.pow_eq_one) =
      -(dworkUniformizer hζ) ^ j *
        PadicInt.toPadicComplex p
          (PadicInt.moritaGamma
            (ofRat ((j : ℚ) / ((p : ℚ) - 1))
              (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j)))) := by
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hj_le : j ≤ p - 1 := by omega
  let zα : ℤ_[p] := ofRat ((j : ℚ) / ((p : ℚ) - 1))
    (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j))
  have hzα_cast : PadicInt.toPadicComplex p zα = (j : ℂ_[p]) / ((p : ℂ_[p]) - 1) := by
    rw [toPadicComplex_ofRat, Rat.cast_div, Rat.cast_natCast, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_one]
  have hzα_rel : (p : ℤ_[p]) * zα - (j : ℤ_[p]) = zα := by
    apply PadicInt.toPadicComplex_injective (p := p)
    rw [map_sub, map_mul, map_natCast, map_natCast, hzα_cast]
    have hp1_ne : (p : ℂ_[p]) - 1 ≠ 0 := by
      rw [← Nat.cast_one, ← Nat.cast_sub hp.out.one_lt.le]
      exact Nat.cast_ne_zero.mpr hp1_pos.ne'
    field_simp [hp1_ne]
    ring
  have h1 := boyarskyShiftFunctional_eq_neg_gaussSum hζ hj
  have h2 := boyarskyShiftFunctional_eq_mul_moritaGamma hζ hj_le zα
  rw [hzα_cast, hzα_rel] at h2
  have h3 : -gaussSum ((teichmullerMulChar p)⁻¹ ^ j) (AddChar.zmodChar p hζ.pow_eq_one) =
      (dworkUniformizer hζ) ^ j * PadicInt.toPadicComplex p (PadicInt.moritaGamma zα) :=
    h1.symm.trans h2
  calc gaussSum ((teichmullerMulChar p)⁻¹ ^ j) (AddChar.zmodChar p hζ.pow_eq_one)
      = -(-gaussSum ((teichmullerMulChar p)⁻¹ ^ j) (AddChar.zmodChar p hζ.pow_eq_one)) :=
        (neg_neg _).symm
    _ = -(dworkUniformizer hζ) ^ j * PadicInt.toPadicComplex p (PadicInt.moritaGamma zα) := by
        rw [h3]; ring

/-- **Gross--Koblitz formula** for an arbitrary integer exponent `j : ℤ`:
`g(ω_p⁻¹ ^ j, ψ_ζ) = -π ^ ((p - 1) * ⟨j / (p - 1)⟩) * Γ_p(⟨j / (p - 1)⟩)`. -/
theorem gaussSum_teichmullerMulChar_inv_pow_eq {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (j : ℤ) :
    gaussSum ((teichmullerMulChar p)⁻¹ ^ j) (AddChar.zmodChar p hζ.pow_eq_one) =
      -(dworkUniformizer hζ) ^
          (Nat.floor (((p : ℚ) - 1) * Int.fract ((j : ℚ) / ((p : ℚ) - 1)))) *
        PadicInt.toPadicComplex p
          (PadicInt.moritaGamma
            (ofRat (Int.fract ((j : ℚ) / ((p : ℚ) - 1)))
              (not_dvd_den_fract
                (not_dvd_den_div_prime_sub_one (not_dvd_den_intCast j))))) := by
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hp1_z_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := Nat.cast_pos.mpr hp1_pos
  have hp1_q_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
    linarith
  set m : ℤ := ((p - 1 : ℕ) : ℤ)
  set q : ℤ := j / m
  set r_z : ℤ := j % m
  have hr_nonneg : 0 ≤ r_z := Int.emod_nonneg j hp1_z_pos.ne'
  have hr_lt : r_z < m := Int.emod_lt_of_pos j hp1_z_pos
  set r : ℕ := r_z.toNat
  have hr_cast : (r : ℤ) = r_z := Int.toNat_of_nonneg hr_nonneg
  have hr_le : r ≤ p - 2 := by
    have : (r : ℤ) < ((p - 1 : ℕ) : ℤ) := hr_cast ▸ hr_lt
    omega
  have hj_div_eq : (j : ℚ) / ((p : ℚ) - 1) = (q : ℚ) + (r : ℚ) / ((p : ℚ) - 1) := by
    have hj_id : j = m * q + r_z := (Int.mul_ediv_add_emod j m).symm
    have hm_q : (m : ℚ) = (p : ℚ) - 1 := by
      dsimp only [m]; rw [Int.cast_natCast, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
    have hj_q : (j : ℚ) = ((p : ℚ) - 1) * (q : ℚ) + (r : ℚ) := by
      have h1 : (j : ℚ) = (m : ℚ) * (q : ℚ) + (r_z : ℚ) := by exact_mod_cast hj_id
      rwa [hm_q, ← hr_cast, Int.cast_natCast] at h1
    rw [hj_q]; field_simp [hp1_q_pos.ne']
  have hfract_eq : Int.fract ((j : ℚ) / ((p : ℚ) - 1)) = (r : ℚ) / ((p : ℚ) - 1) := by
    rw [hj_div_eq, add_comm, Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨by positivity, by
      rw [div_lt_one hp1_q_pos]
      have : (r : ℚ) ≤ (p - 2 : ℕ) := by exact_mod_cast hr_le
      have : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
      have hsub : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
        rw [Nat.cast_sub hp.out.two_le]; norm_num
      linarith⟩
  have hexp_eq : Nat.floor (((p : ℚ) - 1) * Int.fract ((j : ℚ) / ((p : ℚ) - 1))) = r := by
    rw [hfract_eq, mul_div_cancel₀ _ hp1_q_pos.ne', Nat.floor_natCast]
  have hchar_eq : (teichmullerMulChar p)⁻¹ ^ j = (teichmullerMulChar p)⁻¹ ^ r := by
    have hj_id : j = m * q + r_z := (Int.mul_ediv_add_emod j m).symm
    have hpow_sub1 : (teichmullerMulChar p) ^ (p - 1) = 1 :=
      PadicComplex.orderOf_teichmullerMulChar p ▸ pow_orderOf_eq_one _
    have hpow_m : ((teichmullerMulChar p)⁻¹) ^ m = 1 := by
      dsimp only [m]
      rw [zpow_natCast, inv_pow, hpow_sub1, inv_one]
    rw [hj_id, zpow_add, zpow_mul, hpow_m, one_zpow, one_mul, ← hr_cast, zpow_natCast]
  rw [hchar_eq, hexp_eq, gaussSum_teichmullerMulChar_inv_pow_nat_eq hζ hr_le]
  congr 3
  exact ofRat_inj.mpr hfract_eq.symm

/-- Gross--Koblitz specialization at `j = (p - 1) / 2` for an odd prime `p ≠ 2`:
`gaussSum (quadraticChar (ZMod p) ↪ ℂ_[p]) (zmodChar p hζ.pow_eq_one) =`
`-π ^ ((p - 1) / 2) * Γ_p(1 / 2)`. -/
theorem gaussSum_quadraticChar_eq (hp2 : p ≠ 2) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]))
        (AddChar.zmodChar p hζ.pow_eq_one) =
      -(dworkUniformizer hζ) ^ ((p - 1) / 2) *
        PadicInt.toPadicComplex p
          (PadicInt.moritaGamma
            (ofRat (1 / 2 : ℚ)
              (not_dvd_den_div_natCast (not_dvd_den_natCast 1)
                (fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd))))) := by
  set s : ℕ := (p - 1) / 2
  have hs_pos : 0 < s := by have := hp.out.two_le; dsimp only [s]; omega
  have hs_mul : 2 * s = p - 1 := (mul_comm 2 s).trans
    (Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one)))
  have hs_le : s ≤ p - 2 := by have := hp.out.two_le; omega
  have hchar_eq : (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]) =
      (teichmullerMulChar p)⁻¹ ^ s := by
    have h1 : (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]) =
        (teichmullerMulChar p) ^ s := by
      ext x
      have hhalf := PadicInt.teichmullerMulChar_pow_half hp2 x
      have hcast := congrArg (PadicInt.toPadicComplex p) hhalf
      rw [map_intCast] at hcast
      simp only [MulChar.ringHomComp_apply, eq_intCast]
      rw [MulChar.pow_apply' _ hs_pos.ne'] at hcast
      rw [MulChar.pow_apply' _ hs_pos.ne', PadicComplex.teichmullerMulChar_apply, ← map_pow]
      exact hcast.symm
    have hpow_sub1 : (teichmullerMulChar p) ^ (p - 1) = 1 :=
      PadicComplex.orderOf_teichmullerMulChar p ▸ pow_orderOf_eq_one _
    have hinv : (teichmullerMulChar p)⁻¹ ^ s = (teichmullerMulChar p) ^ s := by
      rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, show s + s = 2 * s by omega, hs_mul,
        hpow_sub1]
    exact h1.trans hinv.symm
  have hq_eq : (s : ℚ) / ((p : ℚ) - 1) = 1 / 2 := by
    have hp1_ne : (p : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
      linarith
    have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    have h2s : (2 : ℚ) * (s : ℚ) = (p : ℚ) - 1 := by
      have h1 : ((2 * s : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hs_mul
      rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at h1
    rw [← h2s]; field_simp [hs_ne]
  rw [hchar_eq, gaussSum_teichmullerMulChar_inv_pow_nat_eq hζ hs_le]
  congr 3
  exact ofRat_inj.mpr hq_eq

end Boyarsky

end PaperLib.PadicComplex

namespace PaperLib.PadicInt

open _root_.PadicInt

section Reflection

open GrossKoblitz

variable {p : ℕ} [hp : Fact p.Prime]

/-- Fractional-part `p`-adic Gamma reflection identity on `{1, ..., p - 2}`:
`Γ_p(⟨1 - j / (p - 1)⟩) * Γ_p(⟨j / (p - 1)⟩) = -ω_p(-1) ^ j`. -/
theorem moritaGamma_fract_mul_one_sub {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ p - 2)
    (h1 : ¬ p ∣ (Int.fract (1 - (j : ℚ) / ((p : ℚ) - 1))).den :=
      not_dvd_den_fract (not_dvd_den_sub (not_dvd_den_natCast 1)
        (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j))))
    (h2 : ¬ p ∣ (Int.fract ((j : ℚ) / ((p : ℚ) - 1))).den :=
      not_dvd_den_fract (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j))) :
    moritaGamma (ofRat (Int.fract (1 - (j : ℚ) / ((p : ℚ) - 1))) h1) *
      moritaGamma (ofRat (Int.fract ((j : ℚ) / ((p : ℚ) - 1))) h2) =
    -(teichmullerMulChar p (-1) ^ j) := by
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hp1_q_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
    linarith
  set k : ℕ := p - 1 - j
  have hk_le : k ≤ p - 2 := by omega
  have hjk : j + k = p - 1 := by omega
  have hf1 : Int.fract (1 - (j : ℚ) / ((p : ℚ) - 1)) = (k : ℚ) / ((p : ℚ) - 1) := by
    have hrew : 1 - (j : ℚ) / ((p : ℚ) - 1) = (k : ℚ) / ((p : ℚ) - 1) := by
      have hk_q : (k : ℚ) = ((p : ℚ) - 1) - (j : ℚ) := by
        have h1 : ((p - 1 - j : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) - (j : ℚ) :=
          Nat.cast_sub (by omega)
        rwa [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at h1
      rw [hk_q]; field_simp [hp1_q_pos.ne']
    rw [hrew]
    exact Int.fract_eq_self.mpr ⟨by positivity, by
      rw [div_lt_one hp1_q_pos]
      have : (k : ℚ) ≤ (p - 2 : ℕ) := by exact_mod_cast hk_le
      have : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
      have hsub : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
        rw [Nat.cast_sub hp.out.two_le]; norm_num
      linarith⟩
  have hf2 : Int.fract ((j : ℚ) / ((p : ℚ) - 1)) = (j : ℚ) / ((p : ℚ) - 1) := by
    exact Int.fract_eq_self.mpr ⟨by positivity, by
      rw [div_lt_one hp1_q_pos]
      have : (j : ℚ) ≤ (p - 2 : ℕ) := by exact_mod_cast hj2
      have : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
      have hsub : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
        rw [Nat.cast_sub hp.out.two_le]; norm_num
      linarith⟩
  obtain ⟨ζ, hζ⟩ := PadicComplex.exists_isPrimitiveRoot_prime p
  set ψ : AddChar (ZMod p) ℂ_[p] := AddChar.zmodChar p hζ.pow_eq_one
  set ωC : MulChar (ZMod p) ℂ_[p] := PadicComplex.teichmullerMulChar p
  have hχ_ne1 : ωC⁻¹ ^ j ≠ 1 := by
    intro h1
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [orderOf_inv, PadicComplex.orderOf_teichmullerMulChar p] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hpow_sub1 : ωC ^ (p - 1) = 1 :=
    PadicComplex.orderOf_teichmullerMulChar p ▸ pow_orderOf_eq_one _
  have hχ_inv : (ωC⁻¹ ^ j)⁻¹ = ωC⁻¹ ^ k := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add, hjk, inv_pow, hpow_sub1, inv_one]
  have hgauss_refl : gaussSum (ωC⁻¹ ^ k) ψ * gaussSum (ωC⁻¹ ^ j) ψ =
      (p : ℂ_[p]) * (ωC⁻¹ ^ j) (-1) := by
    have hinv_g : gaussSum (ωC⁻¹ ^ j)⁻¹ ψ =
        (ωC⁻¹ ^ j) (-1) * gaussSum (ωC⁻¹ ^ j)⁻¹ ψ⁻¹ := by
      rw [← _root_.mul_gaussSum_inv_eq_gaussSum (ωC⁻¹ ^ j)⁻¹ ψ,
        MulChar.inv_apply', inv_neg, inv_one]
    rw [← hχ_inv, mul_comm, hinv_g, ← mul_assoc,
      mul_right_comm (gaussSum (ωC⁻¹ ^ j) ψ) ((ωC⁻¹ ^ j) (-1)) _,
      _root_.gaussSum_mul_gaussSum_eq_card hχ_ne1
        (PadicComplex.isPrimitive_zmodChar hζ), ZMod.card p, mul_comm]
  have hgk_k := PadicComplex.gaussSum_teichmullerMulChar_inv_pow_nat_eq hζ hk_le
  have hgk_j := PadicComplex.gaussSum_teichmullerMulChar_inv_pow_nat_eq hζ hj2
  have hgk_prod : gaussSum (ωC⁻¹ ^ k) ψ * gaussSum (ωC⁻¹ ^ j) ψ =
      -(p : ℂ_[p]) *
        (toPadicComplex p (moritaGamma (ofRat (Int.fract (1 - (j : ℚ) / ((p : ℚ) - 1))) h1)) *
          toPadicComplex p (moritaGamma (ofRat (Int.fract ((j : ℚ) / ((p : ℚ) - 1))) h2))) := by
    rw [hgk_k, hgk_j]
    have hπ_pow : (PadicComplex.dworkUniformizer hζ) ^ k *
        (PadicComplex.dworkUniformizer hζ) ^ j = -(p : ℂ_[p]) := by
      rw [← pow_add, add_comm k j, hjk, PadicComplex.dworkUniformizer_pow_sub_one]
    have hc1 : ofRat (Int.fract (1 - (j : ℚ) / ((p : ℚ) - 1))) h1 =
        ofRat ((k : ℚ) / ((p : ℚ) - 1))
          (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast k)) :=
      ofRat_inj.mpr hf1
    have hc2 : ofRat (Int.fract ((j : ℚ) / ((p : ℚ) - 1))) h2 =
        ofRat ((j : ℚ) / ((p : ℚ) - 1))
          (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j)) :=
      ofRat_inj.mpr hf2
    rw [hc1, hc2]
    set Gk : ℂ_[p] := toPadicComplex p (moritaGamma (ofRat ((k : ℚ) / ((p : ℚ) - 1))
      (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast k))))
    set Gj : ℂ_[p] := toPadicComplex p (moritaGamma (ofRat ((j : ℚ) / ((p : ℚ) - 1))
      (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j))))
    calc (-(PadicComplex.dworkUniformizer hζ) ^ k * Gk) *
          (-(PadicComplex.dworkUniformizer hζ) ^ j * Gj)
        = ((PadicComplex.dworkUniformizer hζ) ^ k * (PadicComplex.dworkUniformizer hζ) ^ j) *
            (Gk * Gj) := by ring
      _ = -(p : ℂ_[p]) * (Gk * Gj) := by rw [hπ_pow]
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hχ_neg1 : (ωC⁻¹ ^ j) (-1) = toPadicComplex p (teichmullerMulChar p (-1) ^ j) := by
    rw [MulChar.pow_apply' _ (by omega), MulChar.inv_apply', inv_neg, inv_one,
      map_pow, PadicComplex.teichmullerMulChar_apply]
  apply toPadicComplex_injective (p := p)
  rw [map_mul, map_neg, map_pow]
  have hcomb : -(p : ℂ_[p]) *
      (toPadicComplex p (moritaGamma (ofRat (Int.fract (1 - (j : ℚ) / ((p : ℚ) - 1))) h1)) *
        toPadicComplex p (moritaGamma (ofRat (Int.fract ((j : ℚ) / ((p : ℚ) - 1))) h2))) =
      (p : ℂ_[p]) * toPadicComplex p (teichmullerMulChar p (-1)) ^ j := by
    rw [← hgk_prod, hgauss_refl, hχ_neg1, map_pow]
  apply mul_left_cancel₀ hp_ne
  linear_combination -hcomb

end Reflection

end PaperLib.PadicInt

end

