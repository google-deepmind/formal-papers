module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Artin–Hasse Exponential Series and Dieudonné–Dwork $p$-Integrality

Construction (under standard Lean axioms) of the formal Artin–Hasse exponential
$E_p(X) = \exp(\sum_{m \ge 0} X^{p^m} / p^m)$ and its inverse in `PowerSeries ℚ`, the functional
equation $E_p(X)^p = \exp(p X) E_p(X^p)$, ultrametric `ℂ_[p]` helpers, and Dieudonné–Dwork
$p$-adic integrality valid for every prime $p \ge 2$.

## Main declarations

- `Dwork.artinHasseCoeff`, `Dwork.artinHasseSeries`, `Dwork.artinHasseLog`,
  `Dwork.artinHasseInvCoeff`, `Dwork.artinHasseInvSeries`: formal Artin–Hasse series, logarithm,
  and inverse.
- `Dwork.artinHasseSeries_eq_exp_subst`, `Dwork.artinHasseSeries_pow_eq`: exponential identity
  $E_p(X) = \exp(\sum_{m \ge 0} X^{p^m} / p^m)$ and functional equation
  $E_p(X)^p = \exp(p X) E_p(X^p)$.
- `Dwork.norm_artinHasseCoeff_le_one`, `Dwork.norm_artinHasseInvCoeff_le_one`: Dieudonné–Dwork
  $p$-integrality of $E_p(X)$ and $E_p(X)^{-1}$ over `ℂ_[p]`.
-/

public section

noncomputable section

namespace Dwork

open scoped BigOperators NNReal
open PowerSeries

section FormalArtinHasse

/-- Coefficients of the Artin–Hasse exponential $E_p(X) = \exp(\sum_{m \ge 0} X^{p^m} / p^m)$,
defined by the recurrence $k c_k = \sum_{p^m \le k} c_{k - p^m}$ for $k \ge 1$ and $c_0 = 1$. -/
@[expose]
def artinHasseCoeff (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 =>
    if hp : 1 < p then
      ((Finset.range (k + 2)).sum fun m =>
        if hm : p ^ m ≤ k + 1 then
          have : k + 1 - p ^ m < k + 1 := by
            have hpos : 0 < p ^ m := Nat.pow_pos (by omega)
            omega
          artinHasseCoeff p (k + 1 - p ^ m)
        else 0) / (k + 1 : ℚ)
    else 0
termination_by k => k

@[simp]
lemma artinHasseCoeff_zero (p : ℕ) : artinHasseCoeff p 0 = 1 := by
  rw [artinHasseCoeff]

lemma artinHasseCoeff_succ {p : ℕ} (hp : 1 < p) (k : ℕ) :
    artinHasseCoeff p (k + 1) =
      ((Finset.range (k + 2)).sum fun m =>
        if p ^ m ≤ k + 1 then artinHasseCoeff p (k + 1 - p ^ m) else 0) / (k + 1 : ℚ) := by
  rw [artinHasseCoeff]
  simp [hp]

/-- Formal Artin–Hasse exponential power series $E_p(X) \in \mathbb{Q}[[X]]$. -/
@[expose]
def artinHasseSeries (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (artinHasseCoeff p)

@[simp]
lemma coeff_artinHasseSeries (p k : ℕ) :
    PowerSeries.coeff k (artinHasseSeries p) = artinHasseCoeff p k := by
  simp [artinHasseSeries]

@[simp]
lemma constantCoeff_artinHasseSeries (p : ℕ) :
    PowerSeries.constantCoeff (artinHasseSeries p) = 1 := by
  simp [artinHasseSeries]

/-- Indicator power series $\sum_{m \ge 0} X^{p^m} \in \mathbb{Q}[[X]]$. -/
@[expose]
def primePowIndicator (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k ≠ 0 ∧ p ^ (Nat.log p k) = k then 1 else 0

@[simp]
lemma coeff_primePowIndicator (p k : ℕ) :
    PowerSeries.coeff k (primePowIndicator p) =
      if k ≠ 0 ∧ p ^ (Nat.log p k) = k then 1 else 0 := by
  simp [primePowIndicator]

@[simp]
lemma constantCoeff_primePowIndicator (p : ℕ) :
    PowerSeries.constantCoeff (primePowIndicator p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_primePowIndicator]
  simp

lemma mul_coeff_artinHasse_eq {p : ℕ} (hp : 1 < p) (k : ℕ) :
    (k : ℚ) * artinHasseCoeff p k =
      PowerSeries.coeff k (primePowIndicator p * artinHasseSeries p) := by
  cases k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      constantCoeff_primePowIndicator, zero_mul]
  | succ k =>
    rw [artinHasseCoeff_succ hp k, Nat.cast_add, Nat.cast_one,
      mul_div_cancel₀ _ (by positivity), PowerSeries.coeff_mul]
    have h1 :
        ((Finset.range (k + 2)).sum fun m =>
          if p ^ m ≤ k + 1 then artinHasseCoeff p (k + 1 - p ^ m) else 0) =
        ((Finset.range (k + 2)).filter (fun m => p ^ m ≤ k + 1)).sum
          (fun m => artinHasseCoeff p (k + 1 - p ^ m)) := by
      rw [Finset.sum_filter]
    rw [h1]
    have h2 :
        (Finset.antidiagonal (k + 1)).sum
          (fun ij => PowerSeries.coeff ij.1 (primePowIndicator p) *
            PowerSeries.coeff ij.2 (artinHasseSeries p)) =
        ((Finset.antidiagonal (k + 1)).filter
          (fun ij => ij.1 ≠ 0 ∧ p ^ (Nat.log p ij.1) = ij.1)).sum
          (fun ij => artinHasseCoeff p ij.2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [coeff_primePowIndicator, coeff_artinHasseSeries]
      split_ifs <;> simp
    rw [h2]
    refine Finset.sum_nbij' (fun m => (p ^ m, k + 1 - p ^ m)) (fun ij => Nat.log p ij.1)
      ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_antidiagonal]
      refine ⟨Nat.add_sub_of_le hm.2, (Nat.pow_pos (by omega : 0 < p)).ne', ?_⟩
      rw [Nat.log_pow hp]
    · intro ij hij
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij
      simp only [Finset.mem_filter, Finset.mem_range]
      have hlt : Nat.log p ij.1 < p ^ Nat.log p ij.1 := Nat.lt_pow_self hp
      omega
    · intro m _
      exact Nat.log_pow hp m
    · intro ij hij
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij
      ext
      · exact hij.2.2
      · dsimp; rw [hij.2.2]; omega
    · intro m _
      rfl

lemma X_mul_derivative_artinHasseSeries {p : ℕ} (hp : 1 < p) :
    (PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative (artinHasseSeries p) =
      primePowIndicator p * artinHasseSeries p := by
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, ← mul_coeff_artinHasse_eq hp 0]
    simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_artinHasseSeries,
      ← mul_coeff_artinHasse_eq hp (k + 1)]
    push_cast
    ring

lemma X_mul_derivative_expand {p : ℕ} (hp : p ≠ 0) (f : PowerSeries ℚ) :
    (PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative (PowerSeries.expand p hp f) =
      (p : ℚ) • PowerSeries.expand p hp (PowerSeries.X * PowerSeries.derivative f) := by
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, map_smul, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_zero_X_mul, smul_zero]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_smul,
      PowerSeries.coeff_expand]
    split_ifs with hd
    · obtain ⟨m, hm⟩ := hd
      have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hm; omega
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hdiv : p * (r + 1) / p = r + 1 := Nat.mul_div_cancel_left (r + 1) (Nat.pos_of_ne_zero hp)
      rw [hm, PowerSeries.coeff_expand_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, hdiv]
      simp only [smul_eq_mul]
      have hcast : ((k : ℚ) + 1) = (p : ℚ) * ((r : ℚ) + 1) := by
        exact_mod_cast hm
      linear_combination (PowerSeries.coeff (r + 1) f) * hcast
    · rw [PowerSeries.coeff_expand_of_not_dvd p hp (PowerSeries.X * PowerSeries.derivative f) hd]
      simp

lemma primePowIndicator_eq_X_add_expand {p : ℕ} (hp : 1 < p) :
    primePowIndicator p =
      PowerSeries.X + PowerSeries.expand p (by omega) (primePowIndicator p) := by
  ext k
  rw [map_add, coeff_primePowIndicator, PowerSeries.coeff_X, PowerSeries.coeff_expand]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · by_cases hk1 : k = 1
    · subst hk1
      have hnd : ¬ p ∣ 1 := fun h => absurd (Nat.le_of_dvd one_pos h) (by omega)
      simp [hnd, Nat.log_one_right]
    · rw [ite_eq_right hk1, zero_add]
      by_cases hd : p ∣ k
      · obtain ⟨m, rfl⟩ := hd
        have hm0 : m ≠ 0 := by intro h; subst h; exact hk0 rfl
        have hdiv : p * m / p = m := Nat.mul_div_cancel_left m (by omega)
        rw [ite_eq_left (dvd_mul_right p m), hdiv, coeff_primePowIndicator]
        congr 1
        apply propext
        constructor
        · rintro ⟨_, hlog⟩
          refine ⟨hm0, ?_⟩
          have hlog_eq : Nat.log p (p * m) = Nat.log p m + 1 := by
            rw [mul_comm, Nat.log_mul_base hp hm0]
          rw [hlog_eq, pow_succ'] at hlog
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hlog
        · rintro ⟨_, hlog⟩
          refine ⟨hk0, ?_⟩
          have hlog_eq : Nat.log p (p * m) = Nat.log p m + 1 := by
            rw [mul_comm, Nat.log_mul_base hp hm0]
          rw [hlog_eq, pow_succ', hlog]
      · rw [ite_eq_right hd]
        have hnot : ¬ (k ≠ 0 ∧ p ^ Nat.log p k = k) := by
          rintro ⟨_, hlog⟩
          have hlog_pos : 0 < Nat.log p k := by
            by_contra h0
            have h0' : Nat.log p k = 0 := by omega
            rw [h0', pow_zero] at hlog
            exact hk1 hlog.symm
          have hdvd : p ∣ p ^ Nat.log p k := dvd_pow_self p (by omega)
          rw [hlog] at hdvd
          exact hd hdvd
        rw [ite_eq_right hnot]

lemma eq_of_X_mul_derivative_eq {f g A : PowerSeries ℚ}
    (hA0 : PowerSeries.constantCoeff A = 0)
    (hf : PowerSeries.X * PowerSeries.derivative f = A * f)
    (hg : PowerSeries.X * PowerSeries.derivative g = A * g)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) :
    f = g := by
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    | succ k =>
      have hfk : ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) f =
          PowerSeries.coeff (k + 1) (A * f) := by
        have h := congr_arg (PowerSeries.coeff (k + 1)) hf
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h
        simpa [mul_comm] using h
      have hgk : ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) g =
          PowerSeries.coeff (k + 1) (A * g) := by
        have h := congr_arg (PowerSeries.coeff (k + 1)) hg
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h
        simpa [mul_comm] using h
      have hmul : PowerSeries.coeff (k + 1) (A * f) = PowerSeries.coeff (k + 1) (A * g) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ij hij => ?_
        rw [Finset.mem_antidiagonal] at hij
        by_cases h1 : ij.1 = 0
        · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hA0, zero_mul, zero_mul]
        · have hlt : ij.2 < k + 1 := by omega
          rw [ih ij.2 hlt]
      have heq : ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) f =
          ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) g := by
        rw [hfk, hmul, ← hgk]
      have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne heq

lemma derivative_rescale_exp (c : ℚ) :
    PowerSeries.derivative (PowerSeries.rescale c (PowerSeries.exp ℚ)) =
      c • PowerSeries.rescale c (PowerSeries.exp ℚ) := by
  ext k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    map_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hk, hf]
  ring

lemma artinHasseSeries_pow_eq {p : ℕ} (hp : 1 < p) :
    (artinHasseSeries p) ^ p =
      PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) *
        PowerSeries.expand p (by omega) (artinHasseSeries p) := by
  apply eq_of_X_mul_derivative_eq (A := (p : ℚ) • primePowIndicator p)
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_smul,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_primePowIndicator, smul_zero]
  · have hdp : PowerSeries.derivative ((artinHasseSeries p) ^ p) =
        (p : ℚ) • ((artinHasseSeries p) ^ (p - 1) *
          PowerSeries.derivative (artinHasseSeries p)) := by
      rw [PowerSeries.derivative_pow, Algebra.smul_def, map_natCast, mul_assoc]
    rw [hdp, mul_smul_comm]
    have hcomm : PowerSeries.X *
          ((artinHasseSeries p) ^ (p - 1) * PowerSeries.derivative (artinHasseSeries p)) =
        (artinHasseSeries p) ^ (p - 1) *
          (PowerSeries.X * PowerSeries.derivative (artinHasseSeries p)) := by
      ring
    rw [hcomm, X_mul_derivative_artinHasseSeries hp]
    have hpow : (artinHasseSeries p) ^ (p - 1) * artinHasseSeries p = (artinHasseSeries p) ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc
      (p : ℚ) • ((artinHasseSeries p) ^ (p - 1) * (primePowIndicator p * artinHasseSeries p))
          = (p : ℚ) • (primePowIndicator p *
              ((artinHasseSeries p) ^ (p - 1) * artinHasseSeries p)) := by congr 1; ring
      _ = ((p : ℚ) • primePowIndicator p) * (artinHasseSeries p) ^ p := by
            rw [hpow, smul_mul_assoc]
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_rescale_exp, mul_add]
    have h1 : PowerSeries.X *
          (PowerSeries.expand p (by omega) (artinHasseSeries p) *
            ((p : ℚ) • PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ))) =
        ((p : ℚ) • PowerSeries.X) *
          (PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) *
            PowerSeries.expand p (by omega) (artinHasseSeries p)) := by
      rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc]
      congr 1
      ring
    have h2 : PowerSeries.X *
          (PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) *
            PowerSeries.derivative (PowerSeries.expand p (by omega) (artinHasseSeries p))) =
        ((p : ℚ) • PowerSeries.expand p (by omega) (primePowIndicator p)) *
          (PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) *
            PowerSeries.expand p (by omega) (artinHasseSeries p)) := by
      have hcomm : PowerSeries.X *
            (PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) *
              PowerSeries.derivative (PowerSeries.expand p (by omega) (artinHasseSeries p))) =
          PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) *
            (PowerSeries.X *
              PowerSeries.derivative (PowerSeries.expand p (by omega) (artinHasseSeries p))) := by
        ring
      rw [hcomm, X_mul_derivative_expand (by omega), X_mul_derivative_artinHasseSeries hp,
        map_mul, mul_smul_comm, smul_mul_assoc]
      congr 1
      ring
    rw [h1, h2, ← add_mul, ← smul_add, add_comm (PowerSeries.expand _ _ _),
      ← primePowIndicator_eq_X_add_expand hp]
  · rw [map_pow, constantCoeff_artinHasseSeries, one_pow, map_mul,
      PowerSeries.constantCoeff_expand, constantCoeff_artinHasseSeries, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]

/-- Formal Artin–Hasse logarithm $L_p(X) = \sum_{m \ge 0} X^{p^m} / p^m \in \mathbb{Q}[[X]]$. -/
@[expose]
def artinHasseLog (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n ≠ 0 ∧ p ^ (Nat.log p n) = n then (n : ℚ)⁻¹ else 0

@[simp]
lemma coeff_artinHasseLog (p n : ℕ) :
    PowerSeries.coeff n (artinHasseLog p) =
      if n ≠ 0 ∧ p ^ (Nat.log p n) = n then (n : ℚ)⁻¹ else 0 := by
  simp [artinHasseLog]

@[simp]
lemma constantCoeff_artinHasseLog (p : ℕ) :
    PowerSeries.constantCoeff (artinHasseLog p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_artinHasseLog]
  simp

lemma coeff_artinHasseLog_pow {p : ℕ} (hp : 1 < p) (k : ℕ) :
    PowerSeries.coeff (p ^ k) (artinHasseLog p) = ((p : ℚ) ^ k)⁻¹ := by
  rw [coeff_artinHasseLog, Nat.log_pow hp,
    ite_eq_left ⟨(Nat.pow_pos (by omega : 0 < p)).ne', rfl⟩]
  push_cast
  rfl

lemma coeff_artinHasseLog_of_forall_ne {p n : ℕ} (hn : ∀ k : ℕ, p ^ k ≠ n) :
    PowerSeries.coeff n (artinHasseLog p) = 0 := by
  rw [coeff_artinHasseLog, ite_eq_right]
  rintro ⟨_, h⟩
  exact hn (Nat.log p n) h

lemma X_mul_derivative_artinHasseLog (p : ℕ) :
    (PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative (artinHasseLog p) =
      primePowIndicator p := by
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_primePowIndicator]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_artinHasseLog,
      coeff_primePowIndicator]
    split_ifs with h
    · have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hk]
    · simp

/-- Exponential series identity $E_p(X) = \exp(\sum_{m \ge 0} X^{p^m} / p^m)$ in
$\mathbb{Q}[[X]]$ for every $p > 1$. -/
theorem artinHasseSeries_eq_exp_subst {p : ℕ} (hp : 1 < p) :
    artinHasseSeries p = (PowerSeries.exp ℚ).subst (artinHasseLog p) := by
  have hg : PowerSeries.HasSubst (artinHasseLog p) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_artinHasseLog p)
  apply eq_of_X_mul_derivative_eq (A := primePowIndicator p)
  · exact constantCoeff_primePowIndicator p
  · exact X_mul_derivative_artinHasseSeries hp
  · rw [PowerSeries.derivative_subst hg, PowerSeries.derivative_exp]
    rw [← mul_assoc, mul_comm PowerSeries.X _, mul_assoc, X_mul_derivative_artinHasseLog p,
      mul_comm]
  · have hconst : MvPowerSeries.constantCoeff (artinHasseLog p) = 0 := by
      rw [← PowerSeries.constantCoeff_eq]
      exact constantCoeff_artinHasseLog p
    rw [constantCoeff_artinHasseSeries, PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hconst,
      PowerSeries.constantCoeff_exp, map_one]

lemma artinHasseLog_eq_mk_sum {p : ℕ} (hp : 1 < p) :
    artinHasseLog p =
      PowerSeries.mk fun n =>
        ∑ k ∈ Finset.range (n + 1), if p ^ k = n then ((p : ℚ) ^ k)⁻¹ else 0 := by
  ext n
  rw [PowerSeries.coeff_mk]
  by_cases hex : ∃ k : ℕ, p ^ k = n
  · obtain ⟨k, rfl⟩ := hex
    rw [coeff_artinHasseLog_pow hp k, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      exact ite_eq_right_iff.mpr fun h => (hjk (Nat.pow_right_injective hp h)).elim
    · intro hk
      exact (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.lt_pow_self hp).le))).elim
  · push Not at hex
    rw [coeff_artinHasseLog_of_forall_ne hex]
    exact (Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun h => (hex k h).elim).symm

lemma artinHasseLog_eq_mk_exists {p : ℕ} (hp : 1 < p) :
    artinHasseLog p =
      PowerSeries.mk fun n =>
        @ite _ (∃ k : ℕ, n = p ^ k) (Classical.propDecidable _) (n : ℚ)⁻¹ 0 := by
  ext n
  rw [PowerSeries.coeff_mk]
  by_cases hex : ∃ k : ℕ, n = p ^ k
  · obtain ⟨k, rfl⟩ := hex
    rw [coeff_artinHasseLog_pow hp k, ite_eq_left ⟨k, rfl⟩]
    push_cast
    rfl
  · have hne : ∀ k : ℕ, p ^ k ≠ n := fun k h => hex ⟨k, h.symm⟩
    rw [coeff_artinHasseLog_of_forall_ne hne, ite_eq_right hex]

/-- Coefficients of the inverse Artin–Hasse series $E_p(X)^{-1} \in \mathbb{Q}[[X]]$. -/
@[expose]
def artinHasseInvCoeff (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 =>
    -((Finset.range (k + 1)).attach.sum fun i =>
      have : i.val < k + 1 := Finset.mem_range.mp i.property
      artinHasseCoeff p (k + 1 - i.val) * artinHasseInvCoeff p i.val)
termination_by k => k

@[simp]
lemma artinHasseInvCoeff_zero (p : ℕ) : artinHasseInvCoeff p 0 = 1 := by
  rw [artinHasseInvCoeff]

lemma artinHasseInvCoeff_succ (p k : ℕ) :
    artinHasseInvCoeff p (k + 1) =
      -((Finset.range (k + 1)).sum fun i =>
        artinHasseCoeff p (k + 1 - i) * artinHasseInvCoeff p i) := by
  rw [artinHasseInvCoeff]
  congr 1
  exact Finset.sum_attach (Finset.range (k + 1)) fun i =>
    artinHasseCoeff p (k + 1 - i) * artinHasseInvCoeff p i

/-- Formal inverse Artin–Hasse power series $E_p(X)^{-1} \in \mathbb{Q}[[X]]$. -/
@[expose]
def artinHasseInvSeries (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (artinHasseInvCoeff p)

@[simp]
lemma coeff_artinHasseInvSeries (p k : ℕ) :
    PowerSeries.coeff k (artinHasseInvSeries p) = artinHasseInvCoeff p k := by
  simp [artinHasseInvSeries]

@[simp]
lemma constantCoeff_artinHasseInvSeries (p : ℕ) :
    PowerSeries.constantCoeff (artinHasseInvSeries p) = 1 := by
  simp [artinHasseInvSeries]

lemma artinHasseSeries_mul_inv (p : ℕ) :
    artinHasseSeries p * artinHasseInvSeries p = 1 := by
  ext k
  cases k with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k =>
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (artinHasseSeries p) *
        PowerSeries.coeff b (artinHasseInvSeries p)) (k + 1)]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, coeff_artinHasseSeries, coeff_artinHasseInvSeries,
      artinHasseCoeff_zero, one_mul, Nat.add_sub_add_right]
    rw [artinHasseInvCoeff_succ]
    have hreindex :
        (Finset.range (k + 1)).sum (fun j =>
          artinHasseCoeff p (j + 1) * artinHasseInvCoeff p (k - j)) =
        (Finset.range (k + 1)).sum (fun i =>
          artinHasseCoeff p (k + 1 - i) * artinHasseInvCoeff p i) := by
      refine Finset.sum_nbij' (fun j => k - j) (fun i => k - i) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro j hj; simp only [Finset.mem_range] at hj; omega
      · intro i hi; simp only [Finset.mem_range] at hi; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        have hsub : k + 1 - (k - j) = j + 1 := by omega
        rw [hsub]
    rw [hreindex]
    ring

lemma X_mul_derivative_artinHasseInvSeries {p : ℕ} (hp : 1 < p) :
    (PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative (artinHasseInvSeries p) =
      -(primePowIndicator p) * artinHasseInvSeries p := by
  have h0 : PowerSeries.X *
      PowerSeries.derivative (artinHasseSeries p * artinHasseInvSeries p) = 0 := by
    rw [artinHasseSeries_mul_inv, Derivation.map_one_eq_zero, mul_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add] at h0
  have h1 : PowerSeries.X *
        (artinHasseInvSeries p * PowerSeries.derivative (artinHasseSeries p)) =
      primePowIndicator p := by
    calc
      PowerSeries.X *
          (artinHasseInvSeries p * PowerSeries.derivative (artinHasseSeries p))
          = (PowerSeries.X * PowerSeries.derivative (artinHasseSeries p)) *
              artinHasseInvSeries p := by ring
      _ = (primePowIndicator p * artinHasseSeries p) * artinHasseInvSeries p := by
            rw [X_mul_derivative_artinHasseSeries hp]
      _ = primePowIndicator p * (artinHasseSeries p * artinHasseInvSeries p) := by ring
      _ = primePowIndicator p := by rw [artinHasseSeries_mul_inv, mul_one]
  rw [h1] at h0
  have h2 : artinHasseSeries p *
      (PowerSeries.X * PowerSeries.derivative (artinHasseInvSeries p)) =
      -(primePowIndicator p) := by
    have hcomm : PowerSeries.X *
          (artinHasseSeries p * PowerSeries.derivative (artinHasseInvSeries p)) =
        artinHasseSeries p *
          (PowerSeries.X * PowerSeries.derivative (artinHasseInvSeries p)) := by ring
    rw [hcomm] at h0
    exact eq_neg_of_add_eq_zero_left h0
  calc
    PowerSeries.X * PowerSeries.derivative (artinHasseInvSeries p)
        = (artinHasseSeries p * artinHasseInvSeries p) *
            (PowerSeries.X * PowerSeries.derivative (artinHasseInvSeries p)) := by
          rw [artinHasseSeries_mul_inv, one_mul]
    _ = artinHasseInvSeries p *
          (artinHasseSeries p *
            (PowerSeries.X * PowerSeries.derivative (artinHasseInvSeries p))) := by ring
    _ = -(primePowIndicator p) * artinHasseInvSeries p := by rw [h2]; ring

end FormalArtinHasse

section PadicIntegrality

variable {p : ℕ} [Fact p.Prime]

lemma norm_ratCast_padicComplex (q : ℚ) : ‖(q : ℂ_[p])‖ = ‖(q : ℚ_[p])‖ := by
  have h : (q : ℂ_[p]) = ((q : ℚ_[p]) : ℂ_[p]) := by
    change (q : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (q : ℚ_[p])
    rw [map_ratCast]
  rw [h, PadicComplex.norm_extends']

lemma norm_p_padicComplex : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h : (p : ℂ_[p]) = ((p : ℚ_[p]) : ℂ_[p]) := by
    change (p : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (p : ℚ_[p])
    rw [map_natCast]
  rw [h, PadicComplex.norm_extends', Padic.norm_p]

lemma norm_intCast_padicComplex_le_one (z : ℤ) : ‖(z : ℂ_[p])‖ ≤ 1 := by
  have h : (z : ℂ_[p]) = ((z : ℚ_[p]) : ℂ_[p]) := by
    change (z : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p])
    rw [map_intCast]
  rw [h, PadicComplex.norm_extends']
  exact Padic.norm_int_le_one z

private lemma norm_natCast_padicComplex_le_one (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 := by
  simpa using norm_intCast_padicComplex_le_one (p := p) (n : ℤ)

private lemma norm_add_le_max_padicComplex (a b : ℂ_[p]) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ :=
  PadicComplex.isNonarchimedean p a b

lemma norm_sub_le_max_padicComplex (a b : ℂ_[p]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using norm_add_le_max_padicComplex a (-b)

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖s.sum f‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (norm_add_le_max_padicComplex _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma norm_add_eq_of_norm_lt {a b : ℂ_[p]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  apply le_antisymm
  · exact le_trans (norm_add_le_max_padicComplex a b) (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have ha : a = (a + b) + (-b) := by ring
    have hle : ‖a‖ ≤ max ‖a + b‖ ‖-b‖ := by
      simpa only [← ha] using norm_add_le_max_padicComplex (a + b) (-b)
    rw [norm_neg] at hle
    exact not_lt.mpr hle (max_lt hlt h)

lemma summable_of_tendsto_zero {f : ℕ → ℂ_[p]} (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Summable f := by
  rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
  intro ε hε
  rw [Metric.tendsto_atTop] at hf
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨Finset.range N, fun s hs t ht => ?_⟩
  rw [dist_eq_norm]
  have hsub : s.sum f - t.sum f = (s \ t).sum f + -((t \ s).sum f) := by
    classical
    have h1 : (s \ t).sum f + (s ∩ t).sum f = s.sum f := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
    have h2 : (t \ s).sum f + (t ∩ s).sum f = t.sum f := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter t s), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at h2
    rw [← h1, ← h2]
    abel
  rw [hsub]
  refine lt_of_le_of_lt (norm_add_le_max_padicComplex _ _) ?_
  rw [norm_neg]
  have hlt_u : ∀ u : Finset ℕ, (∀ i ∈ u, N ≤ i) → ‖u.sum f‖ < ε := by
    intro u hu
    let img : Finset ℝ := insert 0 (u.image fun i => ‖f i‖)
    let M : ℝ := img.sup' (Finset.insert_nonempty _ _) id
    have hM0 : 0 ≤ M := Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)
    have hbd : ‖u.sum f‖ ≤ M :=
      norm_sum_le_of_forall_le u f hM0 fun i hi =>
        Finset.le_sup' (f := id)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun j => ‖f j‖) hi))
    refine lt_of_le_of_lt hbd ?_
    rw [Finset.sup'_lt_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hε
    · rcases Finset.mem_image.mp hx' with ⟨i, hi, rfl⟩
      simpa [dist_zero_right] using hN i (hu i hi)
  refine max_lt (hlt_u (s \ t) ?_) (hlt_u (t \ s) ?_)
  · intro i hi
    have hnot : i ∉ Finset.range N := fun hmem => (Finset.mem_sdiff.mp hi).2 (ht hmem)
    simpa [Finset.mem_range] using hnot
  · intro i hi
    have hnot : i ∉ Finset.range N := fun hmem => (Finset.mem_sdiff.mp hi).2 (hs hmem)
    simpa [Finset.mem_range] using hnot

lemma norm_tsum_le_of_forall_le {f : ℕ → ℂ_[p]} {C : ℝ} (hC : 0 ≤ C)
    (hf : Summable f) (hbd : ∀ n, ‖f n‖ ≤ C) :
    ‖∑' n, f n‖ ≤ C := by
  have htend : Filter.Tendsto (fun N => ‖(Finset.range N).sum f‖) Filter.atTop
      (nhds ‖∑' n, f n‖) :=
    (hf.hasSum.tendsto_sum_nat).norm
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun N =>
    norm_sum_le_of_forall_le _ _ hC fun i _ => hbd i)

lemma norm_p_pow_div_factorial_le (k : ℕ) (hk : 1 ≤ k) :
    ‖(((p : ℚ) ^ k / (k.factorial : ℚ) : ℚ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [norm_ratCast_padicComplex, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast,
    norm_div, norm_pow, Padic.norm_p]
  have hfac_ne : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Padic.norm_eq_zpow_neg_valuation hfac_ne, Padic.valuation_natCast]
  have hlt : multiplicity p k.factorial < k := by
    have h1 := sub_one_mul_multiplicity_factorial_lt_of_ne_zero (p := p) (n := k) (by omega)
    have h2 : 1 ≤ p - 1 := by have := hp.two_le; omega
    calc
      multiplicity p k.factorial = 1 * multiplicity p k.factorial := (one_mul _).symm
      _ ≤ (p - 1) * multiplicity p k.factorial := Nat.mul_le_mul_right _ h2
      _ < k := h1
  have hpow_eq : ((p : ℝ)⁻¹) ^ k = (p : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hpow_eq, ← zpow_sub₀ (by positivity), ← zpow_neg_one]
  exact zpow_le_zpow_right₀ hp1.le (by omega)

lemma norm_rat_pow_p_sub_self_le {q : ℚ} (hq : ‖(q : ℚ_[p])‖ ≤ 1) :
    ‖((q ^ p - q : ℚ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  rw [norm_ratCast_padicComplex]
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden_ndvd : ¬ p ∣ q.den := by
    intro hdvd
    have hnum_cop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hnum_ndvd : ¬ p ∣ q.num.natAbs := fun h => by
      have := Nat.dvd_gcd h hdvd
      rw [hnum_cop] at this
      exact hp.not_dvd_one this
    have hnum_norm : ‖(q.num : ℚ_[p])‖ = 1 := by
      have hcop : Nat.Coprime p q.num.natAbs := hp.coprime_iff_not_dvd.mpr hnum_ndvd
      have habs : ‖(q.num : ℚ_[p])‖ = ‖(q.num.natAbs : ℚ_[p])‖ := by
        rcases Int.natAbs_eq q.num with h | h <;> conv_lhs => rw [h]
        · simp
        · simp
      rw [habs, Padic.norm_natCast_eq_one_iff]
      exact hcop
    have hden_lt : ‖(q.den : ℚ_[p])‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr hdvd
    have hden_pos : 0 < ‖(q.den : ℚ_[p])‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.den_nz)
    have hnorm : 1 < ‖(q : ℚ_[p])‖ := by
      conv_rhs => rw [hq_eq]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, norm_div, hnum_norm]
      exact one_lt_one_div hden_pos hden_lt
    exact not_lt.mpr hq hnorm
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdiff : q ^ p - q =
      (((q.num ^ p - q.num * (q.den : ℤ) ^ (p - 1) : ℤ) : ℚ) / ((q.den : ℚ) ^ p)) := by
    conv_lhs => rw [hq_eq]
    rw [div_pow]
    have hpow : (q.den : ℚ) ^ p = (q.den : ℚ) * (q.den : ℚ) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
    push_cast
    field_simp [hden_ne]
    rw [hpow]
    ring
  rw [hdiff, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast, norm_div, norm_pow]
  have hden_norm : ‖(q.den : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact hp.coprime_iff_not_dvd.mpr hden_ndvd
  rw [hden_norm, one_pow, div_one]
  have hdvd_num : (p : ℤ) ∣ q.num ^ p - q.num * (q.den : ℤ) ^ (p - 1) := by
    have hz : ((q.num ^ p - q.num * (q.den : ℤ) ^ (p - 1) : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [ZMod.pow_card]
      have hden_z : ((q.den : ZMod p)) ≠ 0 := fun h0 =>
        hden_ndvd ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
      rw [ZMod.pow_card_sub_one_eq_one hden_z, mul_one, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  obtain ⟨m, hm⟩ := hdvd_num
  rw [hm, Int.cast_mul, Int.cast_natCast, norm_mul, Padic.norm_p]
  simpa using mul_le_mul_of_nonneg_left (Padic.norm_int_le_one (p := p) m)
    (inv_nonneg.mpr (Nat.cast_nonneg p))

lemma norm_coeff_mul_le_one {f g : PowerSeries ℚ}
    (hf : ∀ j, ‖((PowerSeries.coeff j f : ℚ) : ℂ_[p])‖ ≤ 1)
    (hg : ∀ j, ‖((PowerSeries.coeff j g : ℚ) : ℂ_[p])‖ ≤ 1) (j : ℕ) :
    ‖((PowerSeries.coeff j (f * g) : ℚ) : ℂ_[p])‖ ≤ 1 := by
  rw [PowerSeries.coeff_mul, Rat.cast_sum]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun ij _ => ?_
  rw [Rat.cast_mul, norm_mul]
  calc
    ‖((PowerSeries.coeff ij.1 f : ℚ) : ℂ_[p])‖ *
        ‖((PowerSeries.coeff ij.2 g : ℚ) : ℂ_[p])‖
        ≤ 1 * 1 := mul_le_mul (hf _) (hg _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma norm_coeff_pow_le_one {f : PowerSeries ℚ} (e : ℕ)
    (hf : ∀ j, ‖((PowerSeries.coeff j f : ℚ) : ℂ_[p])‖ ≤ 1) (j : ℕ) :
    ‖((PowerSeries.coeff j (f ^ e) : ℚ) : ℂ_[p])‖ ≤ 1 := by
  induction e generalizing j with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ e ihe =>
    rw [pow_succ]
    exact norm_coeff_mul_le_one ihe hf j

lemma norm_coeff_trunc_pow_p_sub_diag_le {k : ℕ} (c : ℕ → ℚ)
    (hc : ∀ j < k, ‖(c j : ℂ_[p])‖ ≤ 1) (n : ℕ) :
    let P : PowerSeries ℚ := PowerSeries.mk fun j => if j < k then c j else 0
    let D : PowerSeries ℚ := PowerSeries.mk fun m =>
      if p ∣ m ∧ m / p < k then (c (m / p)) ^ p else 0
    ‖((PowerSeries.coeff n (P ^ p - D) : ℚ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  intro P D
  induction k generalizing n with
  | zero =>
    have hP : P = 0 := by ext j; simp [P]
    have hD : D = 0 := by ext m; simp [D]
    rw [hP, hD, zero_pow hp.ne_zero, sub_zero, map_zero, Rat.cast_zero, norm_zero]
    positivity
  | succ k ih =>
    let P0 : PowerSeries ℚ := PowerSeries.mk fun j => if j < k then c j else 0
    let D0 : PowerSeries ℚ := PowerSeries.mk fun m =>
      if p ∣ m ∧ m / p < k then (c (m / p)) ^ p else 0
    let term : PowerSeries ℚ := PowerSeries.monomial k (c k)
    have hPeq : P = P0 + term := by
      ext j
      simp only [P, P0, term, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_monomial]
      by_cases hjk : j < k
      · have h1 : j < k + 1 := Nat.lt_succ_of_lt hjk
        have hne : j ≠ k := by omega
        simp [h1, hjk, hne]
      · by_cases heq : j = k
        · subst heq; simp
        · have h1 : ¬ j < k + 1 := by omega
          simp [h1, hjk, heq]
    have hDeq : D = D0 + PowerSeries.monomial (p * k) ((c k) ^ p) := by
      ext m
      simp only [D, D0, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_monomial]
      by_cases hm : m = p * k
      · subst hm
        have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
        simp [dvd_mul_right, hdiv]
      · have hne : ¬ (p ∣ m ∧ m / p = k) := by
          rintro ⟨⟨q, rfl⟩, hq⟩
          rw [Nat.mul_div_cancel_left q hp.pos] at hq
          exact hm (by rw [hq])
        rw [ite_eq_right hm, add_zero]
        congr 1
        apply propext
        constructor
        · rintro ⟨hd, hlt⟩
          refine ⟨hd, ?_⟩
          by_contra hge
          exact hne ⟨hd, by omega⟩
        · rintro ⟨hd, hlt⟩
          exact ⟨hd, by omega⟩
    have hterm_pow : term ^ p = PowerSeries.monomial (p * k) ((c k) ^ p) := by
      rw [PowerSeries.monomial_pow, mul_comm]
    have hdiff : P ^ p - D =
        (P0 ^ p - D0) +
          (Finset.Ioo 0 p).sum fun r =>
            (Nat.choose p r : ℚ) • (P0 ^ r * term ^ (p - r)) := by
      rw [hPeq, hDeq, add_pow]
      have hsplit :
          (Finset.range (p + 1)).sum
            (fun r => P0 ^ r * term ^ (p - r) * (Nat.choose p r : PowerSeries ℚ)) =
          term ^ p + P0 ^ p +
            (Finset.Ioo 0 p).sum (fun r =>
              (Nat.choose p r : ℚ) • (P0 ^ r * term ^ (p - r))) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
          Nat.cast_one, mul_one]
        have hrange_eq : Finset.range p = insert 0 (Finset.Ioo 0 p) := by
          ext r
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
          have := hp.pos
          omega
        have h0_not : (0 : ℕ) ∉ Finset.Ioo 0 p := by simp
        rw [hrange_eq, Finset.sum_insert h0_not]
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        have hcongr :
            (Finset.Ioo 0 p).sum
              (fun r => P0 ^ r * term ^ (p - r) * (Nat.choose p r : PowerSeries ℚ)) =
            (Finset.Ioo 0 p).sum
              (fun r => (Nat.choose p r : ℚ) • (P0 ^ r * term ^ (p - r))) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Algebra.smul_def, map_natCast, mul_comm]
        rw [hcongr]
        ring
      rw [hsplit, hterm_pow]
      ring
    rw [hdiff, map_add, Rat.cast_add]
    refine le_trans (norm_add_le_max_padicComplex _ _) (max_le ?_ ?_)
    · exact ih (fun j hj => hc j (Nat.lt_succ_of_lt hj)) n
    · rw [map_sum, Rat.cast_sum]
      refine norm_sum_le_of_forall_le _ _ (by positivity) fun r hr => ?_
      simp only [Finset.mem_Ioo] at hr
      rw [map_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, norm_mul]
      have hdvd : p ∣ Nat.choose p r := Nat.Prime.dvd_choose_self hp hr.1.ne' hr.2
      obtain ⟨m, hm⟩ := hdvd
      have hch : ‖((Nat.choose p r : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
        rw [hm, Nat.cast_mul, norm_mul, norm_p_padicComplex]
        simpa using mul_le_mul_of_nonneg_left
          (norm_natCast_padicComplex_le_one (p := p) m) (inv_nonneg.mpr (Nat.cast_nonneg p))
      have hP0_le : ∀ j, ‖((PowerSeries.coeff j P0 : ℚ) : ℂ_[p])‖ ≤ 1 := by
        intro j
        simp only [P0, PowerSeries.coeff_mk]
        split_ifs with hlt
        · exact hc j (Nat.lt_succ_of_lt hlt)
        · simp
      have hterm_le : ∀ j, ‖((PowerSeries.coeff j term : ℚ) : ℂ_[p])‖ ≤ 1 := by
        intro j
        simp only [term, PowerSeries.coeff_monomial]
        split_ifs with heq
        · exact hc k (Nat.lt_succ_self k)
        · simp
      have hprod : ‖((PowerSeries.coeff n (P0 ^ r * term ^ (p - r)) : ℚ) : ℂ_[p])‖ ≤ 1 :=
        norm_coeff_mul_le_one
          (norm_coeff_pow_le_one r hP0_le) (norm_coeff_pow_le_one (p - r) hterm_le) n
      calc
        ‖((Nat.choose p r : ℕ) : ℂ_[p])‖ *
            ‖((PowerSeries.coeff n (P0 ^ r * term ^ (p - r)) : ℚ) : ℂ_[p])‖
            ≤ (p : ℝ)⁻¹ * 1 :=
              mul_le_mul hch hprod (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg p))
        _ = (p : ℝ)⁻¹ := mul_one _

lemma coeff_artinHasseSeries_pow_trunc {n : ℕ} (hn : 1 ≤ n) :
    let P : PowerSeries ℚ := PowerSeries.mk fun j => if j < n then artinHasseCoeff p j else 0
    PowerSeries.coeff n ((artinHasseSeries p) ^ p) =
      PowerSeries.coeff n (P ^ p) + (p : ℚ) * artinHasseCoeff p n := by
  have hp : p.Prime := Fact.out
  intro P
  let R : PowerSeries ℚ := PowerSeries.mk fun j => if n ≤ j then artinHasseCoeff p j else 0
  have hsplit : artinHasseSeries p = P + R := by
    ext j
    simp only [P, R, map_add, coeff_artinHasseSeries, PowerSeries.coeff_mk]
    by_cases hjn : j < n
    · simp [hjn, show ¬ n ≤ j by omega]
    · simp [hjn, show n ≤ j by omega]
  have hR_lt : ∀ j < n, PowerSeries.coeff j R = 0 := by
    intro j hj; simp [R, show ¬ n ≤ j by omega]
  have hR_eq : PowerSeries.coeff n R = artinHasseCoeff p n := by simp [R]
  have hpow_ge2 : ∀ r ≥ 2, ∀ (f : PowerSeries ℚ), PowerSeries.coeff n (f * R ^ r) = 0 := by
    intro r hr f
    have hRpow : ∀ j ≤ n, PowerSeries.coeff j (R ^ r) = 0 := by
      intro j hj
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      rw [pow_add, pow_two, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [PowerSeries.coeff_mul]
      have h2 : (Finset.antidiagonal ij.2).sum
          (fun ab => PowerSeries.coeff ab.1 R * PowerSeries.coeff ab.2 R) = 0 := by
        refine Finset.sum_eq_zero fun ab hab => ?_
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha : ab.1 < n
        · rw [hR_lt ab.1 ha, zero_mul]
        · rw [hR_lt ab.2 (by omega), mul_zero]
      rw [h2, mul_zero]
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [hRpow ij.2 (by omega), mul_zero]
  rw [hsplit, add_pow, map_sum]
  have hswap :
      (Finset.range (p + 1)).sum (fun r =>
        PowerSeries.coeff n (P ^ r * R ^ (p - r) * (Nat.choose p r : PowerSeries ℚ))) =
      (Finset.range (p + 1)).sum (fun r =>
        PowerSeries.coeff n (P ^ (p - r) * R ^ r * (Nat.choose p r : PowerSeries ℚ))) := by
    refine Finset.sum_nbij' (fun r => p - r) (fun r => p - r) ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
    · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
    · intro r hr; simp only [Finset.mem_range] at hr; omega
    · intro r hr; simp only [Finset.mem_range] at hr; omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      rw [Nat.sub_sub_self (by omega), Nat.choose_symm (by omega)]
  rw [hswap, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one]
  have hp2 : 2 ≤ p := hp.two_le
  have hrange : Finset.range p = insert 0 (Finset.Ioo 0 p) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have htail :
      (Finset.Ioo 0 p).sum (fun r =>
        PowerSeries.coeff n
          (P ^ (p - (r + 1)) * R ^ (r + 1) * (Nat.choose p (r + 1) : PowerSeries ℚ))) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    simp only [Finset.mem_Ioo] at hr
    have hassoc :
        P ^ (p - (r + 1)) * R ^ (r + 1) * (Nat.choose p (r + 1) : PowerSeries ℚ) =
          (P ^ (p - (r + 1)) * (Nat.choose p (r + 1) : PowerSeries ℚ)) * R ^ (r + 1) := by ring
    rw [hassoc]
    exact hpow_ge2 (r + 1) (by omega) _
  rw [htail, add_zero, Nat.zero_add, pow_one, Nat.choose_one_right]
  have hterm1 : PowerSeries.coeff n (P ^ (p - 1) * R * (p : PowerSeries ℚ)) =
      (p : ℚ) * artinHasseCoeff p n := by
    have hsc : P ^ (p - 1) * R * (p : PowerSeries ℚ) = (p : ℚ) • (P ^ (p - 1) * R) := by
      rw [Algebra.smul_def, map_natCast, mul_comm]
    rw [hsc, map_smul, smul_eq_mul, PowerSeries.coeff_mul]
    congr 1
    rw [Finset.sum_eq_single (0, n)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hR_eq]
      have hP0 : PowerSeries.constantCoeff P = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [P, show 0 < n by omega]
      rw [hP0, one_pow, one_mul]
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hlt : ij.2 < n := by
        by_contra hge
        have h2 : ij.2 = n := by omega
        have h1 : ij.1 = 0 := by omega
        exact hne (Prod.ext h1 h2)
      rw [hR_lt ij.2 hlt, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hmem
  rw [hterm1, add_comm]

/-- **Dieudonné–Dwork $p$-integrality**: every coefficient of the Artin–Hasse series $E_p(X)$
lies in $\mathbb{Z}_{(p)} \subset \mathcal{O}_{\mathbb{C}_p}$ for every prime $p \ge 2$. -/
theorem norm_artinHasseCoeff_le_one (k : ℕ) :
    ‖(artinHasseCoeff p k : ℂ_[p])‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      let n := k + 1
      let P : PowerSeries ℚ := PowerSeries.mk fun j => if j < n then artinHasseCoeff p j else 0
      let D : PowerSeries ℚ := PowerSeries.mk fun m =>
        if p ∣ m ∧ m / p < n then (artinHasseCoeff p (m / p)) ^ p else 0
      have hE := congr_arg (PowerSeries.coeff n) (artinHasseSeries_pow_eq hp.one_lt)
      rw [coeff_artinHasseSeries_pow_trunc (p := p) (by omega : 1 ≤ n)] at hE
      have hpc : (p : ℚ) * artinHasseCoeff p n =
          PowerSeries.coeff n
            ((PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) - 1) *
              PowerSeries.expand p hp.ne_zero (artinHasseSeries p)) +
          (PowerSeries.coeff n (PowerSeries.expand p hp.ne_zero (artinHasseSeries p)) -
            PowerSeries.coeff n D) -
          PowerSeries.coeff n (P ^ p - D) := by
        have h1 : PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) *
              PowerSeries.expand p hp.ne_zero (artinHasseSeries p) =
            (PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) - 1) *
              PowerSeries.expand p hp.ne_zero (artinHasseSeries p) +
            PowerSeries.expand p hp.ne_zero (artinHasseSeries p) := by ring
        rw [h1, map_add] at hE
        rw [map_sub]
        linarith
      have hterm1 : ‖((PowerSeries.coeff n
            ((PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) - 1) *
              PowerSeries.expand p hp.ne_zero (artinHasseSeries p)) : ℚ) : ℂ_[p])‖ ≤
          (p : ℝ)⁻¹ := by
        rw [PowerSeries.coeff_mul, Rat.cast_sum]
        refine norm_sum_le_of_forall_le _ _ (by positivity) fun ij hij => ?_
        rw [Finset.mem_antidiagonal] at hij
        rw [Rat.cast_mul, norm_mul]
        by_cases hi : ij.1 = 0
        · rw [hi, map_sub, PowerSeries.coeff_rescale, pow_zero, one_mul,
            PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp,
            map_one, sub_self, Rat.cast_zero, norm_zero, zero_mul]
          positivity
        · have hpos1 : 1 ≤ ij.1 := by omega
          have hcoeff1 : PowerSeries.coeff ij.1
                (PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) - 1) =
              (p : ℚ) ^ ij.1 / (ij.1.factorial : ℚ) := by
            rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
              PowerSeries.coeff_one, ite_eq_right hi, sub_zero]
            simp [div_eq_mul_inv]
          have hbd1 : ‖((PowerSeries.coeff ij.1
                (PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) - 1) : ℚ) : ℂ_[p])‖ ≤
              (p : ℝ)⁻¹ := by
            rw [hcoeff1]
            exact norm_p_pow_div_factorial_le ij.1 hpos1
          have hbd2 : ‖((PowerSeries.coeff ij.2
                (PowerSeries.expand p hp.ne_zero (artinHasseSeries p)) : ℚ) : ℂ_[p])‖ ≤
              1 := by
            rw [PowerSeries.coeff_expand]
            split_ifs with hd
            · rw [coeff_artinHasseSeries]
              have hle : ij.2 / p ≤ ij.2 := Nat.div_le_self _ _
              exact ih (ij.2 / p) (by omega)
            · simp
          calc
            _ ≤ (p : ℝ)⁻¹ * 1 :=
              mul_le_mul hbd1 hbd2 (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg p))
            _ = (p : ℝ)⁻¹ := mul_one _
      have hterm2 : ‖(((PowerSeries.coeff n
            (PowerSeries.expand p hp.ne_zero (artinHasseSeries p)) -
            PowerSeries.coeff n D) : ℚ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
        rw [PowerSeries.coeff_expand]
        simp only [D, PowerSeries.coeff_mk]
        by_cases hd : p ∣ n
        · have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
          rw [ite_eq_left hd, ite_eq_left ⟨hd, hlt⟩, coeff_artinHasseSeries]
          have hih : ‖(artinHasseCoeff p (n / p) : ℚ_[p])‖ ≤ 1 := by
            rw [← norm_ratCast_padicComplex (p := p)]
            exact ih (n / p) hlt
          have hneg :
              (((artinHasseCoeff p (n / p) -
                (artinHasseCoeff p (n / p)) ^ p : ℚ)) : ℂ_[p]) =
              -((((artinHasseCoeff p (n / p)) ^ p -
                artinHasseCoeff p (n / p) : ℚ) : ℂ_[p])) := by
            push_cast; ring
          rw [hneg, norm_neg]
          exact norm_rat_pow_p_sub_self_le hih
        · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.1), sub_self, Rat.cast_zero, norm_zero]
          positivity
      have hterm3 : ‖((PowerSeries.coeff n (P ^ p - D) : ℚ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ :=
        norm_coeff_trunc_pow_p_sub_diag_le (artinHasseCoeff p) ih n
      have hnorm_pc :
          ‖(((p : ℚ) * artinHasseCoeff p n : ℚ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
        rw [hpc, Rat.cast_sub, Rat.cast_add]
        refine le_trans (norm_sub_le_max_padicComplex _ _) (max_le ?_ hterm3)
        exact le_trans (norm_add_le_max_padicComplex _ _) (max_le hterm1 hterm2)
      rw [Rat.cast_mul, Rat.cast_natCast, norm_mul, norm_p_padicComplex] at hnorm_pc
      have hpinv : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp.pos)
      exact le_of_mul_le_mul_left (by simpa [mul_one] using hnorm_pc) hpinv

/-- Every coefficient of $E_p(X)^{-1}$ is $p$-adically integral. -/
theorem norm_artinHasseInvCoeff_le_one (k : ℕ) :
    ‖(artinHasseInvCoeff p k : ℂ_[p])‖ ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [artinHasseInvCoeff_succ, Rat.cast_neg, norm_neg, Rat.cast_sum]
      refine norm_sum_le_of_forall_le _ _ zero_le_one fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Rat.cast_mul, norm_mul]
      calc
        ‖(artinHasseCoeff p (k + 1 - i) : ℂ_[p])‖ * ‖(artinHasseInvCoeff p i : ℂ_[p])‖
            ≤ 1 * 1 := mul_le_mul (norm_artinHasseCoeff_le_one _)
              (ih i (by omega)) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

end PadicIntegrality

end Dwork
