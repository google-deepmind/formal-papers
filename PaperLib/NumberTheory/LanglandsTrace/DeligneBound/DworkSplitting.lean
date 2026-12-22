module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkGamma

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Dwork's Teichmüller Splitting Identity and Differential Series Estimates

Pure-proofs under standard Lean axioms (valid for all primes $p \ge 2$) of:
- the $p$-th power identity
  $\theta^+(y)^p = \exp(p \gamma y) \exp(\sum_{m \ge 0} (\gamma y)^{p^{m+1}} / p^m)$;
- $\theta^+(1)^p = 1$ and $\theta^+(1) \ne 1$;
- the Teichmüller additive character identities
  $\prod_{j = 0}^{d - 1} \theta^\pm(x^{p^j}) = \theta^\pm(1)^r$;
- Dwork's differential coefficients `dworkACoeff`, `dworkEtaCoeff` and exact radius bounds on
  `dworkB p = 1 / (p - 1) + 1 / 4` and `dworkC p = 3 / (4 * (p - 1))`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators NNReal
open PowerSeries

section DworkThetaProperties

variable {p : ℕ} [Fact p.Prime]

private lemma tsum_pow_eq_tsum_coeff_pow {f : PowerSeries ℚ} {z : ℂ_[p]}
    (hf : ∀ k, ‖((PowerSeries.coeff k f : ℚ) : ℂ_[p])‖ ≤ 1) (hz : ‖z‖ < 1) (m : ℕ) :
    (∑' k : ℕ, ((PowerSeries.coeff k f : ℚ) : ℂ_[p]) * z ^ k) ^ m =
      ∑' k : ℕ, ((PowerSeries.coeff k (f ^ m) : ℚ) : ℂ_[p]) * z ^ k := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, tsum_eq_single 0]
    · simp
    · intro k hk; simp [PowerSeries.coeff_one, ite_eq_right hk]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]
    have hs1 : Summable fun k : ℕ => ‖((PowerSeries.coeff k (f ^ m) : ℚ) : ℂ_[p]) * z ^ k‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by
          rw [norm_mul, norm_pow]
          simpa using mul_le_mul_of_nonneg_right (norm_coeff_pow_le_one m hf k)
            (pow_nonneg (norm_nonneg z) k))
        (summable_geometric_of_lt_one (norm_nonneg _) hz)
    have hs2 : Summable fun k : ℕ => ‖((PowerSeries.coeff k f : ℚ) : ℂ_[p]) * z ^ k‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by
          rw [norm_mul, norm_pow]
          simpa using mul_le_mul_of_nonneg_right (hf k) (pow_nonneg (norm_nonneg z) k))
        (summable_geometric_of_lt_one (norm_nonneg _) hz)
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2]
    refine tsum_congr fun k => ?_
    rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [Rat.cast_mul, ← hij, pow_add]; ring

lemma dworkTheta_pow_p_eq {y : ℂ_[p]} (hy : ‖y‖ ≤ 1) :
    (dworkTheta p y) ^ p =
      padicExp ((p : ℂ_[p]) * dworkGamma p * y) *
        padicExp (∑' m : ℕ, ((dworkGamma p * y) ^ p) ^ (p ^ m) / (p : ℂ_[p]) ^ m) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hgy_le : ‖dworkGamma p * y‖ ≤ ‖dworkGamma p‖ := by
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hgy_lt : ‖dworkGamma p * y‖ < 1 := lt_of_le_of_lt hgy_le norm_dworkGamma_lt_one
  have hpow := tsum_pow_eq_tsum_coeff_pow (p := p) (f := artinHasseSeries p)
    (fun k => by simpa using norm_artinHasseCoeff_le_one (p := p) k) hgy_lt p
  have htheta : dworkTheta p y =
      ∑' k : ℕ, ((PowerSeries.coeff k (artinHasseSeries p) : ℚ) : ℂ_[p]) *
        (dworkGamma p * y) ^ k := by
    rw [dworkTheta_def]
    simp only [coeff_artinHasseSeries]
  rw [htheta, hpow, artinHasseSeries_pow_eq hp.one_lt]
  have hpgy_lt : ‖(p : ℂ_[p]) * dworkGamma p * y‖ < ‖dworkGamma p‖ := by
    rw [mul_assoc, norm_mul, norm_p_padicComplex]
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    calc
      (p : ℝ)⁻¹ * ‖dworkGamma p * y‖ ≤ (p : ℝ)⁻¹ * ‖dworkGamma p‖ :=
        mul_le_mul_of_nonneg_left hgy_le (by positivity)
      _ < 1 * ‖dworkGamma p‖ := by
        refine mul_lt_mul_of_pos_right hlt ?_
        rw [norm_dworkGamma]; exact Real.rpow_pos_of_pos hp_pos _
      _ = ‖dworkGamma p‖ := one_mul _
  have hs1 : Summable fun k : ℕ =>
      ‖((PowerSeries.coeff k (PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ)) : ℚ) : ℂ_[p]) *
        (dworkGamma p * y) ^ k‖ := by
    refine (summable_norm_padicExp hpgy_lt).congr fun k => ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_inv, Rat.cast_natCast]
    congr 1
    rw [mul_assoc, mul_pow]
    ring
  have hs2 : Summable fun k : ℕ =>
      ‖((PowerSeries.coeff k
        (PowerSeries.expand p hp.ne_zero (artinHasseSeries p)) : ℚ) : ℂ_[p]) *
        (dworkGamma p * y) ^ k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (norm_nonneg _) hgy_lt)
    rw [norm_mul, norm_pow, PowerSeries.coeff_expand]
    split_ifs with hd
    · rw [coeff_artinHasseSeries]
      simpa using mul_le_mul_of_nonneg_right (norm_artinHasseCoeff_le_one (p := p) (k / p))
        (pow_nonneg (norm_nonneg (dworkGamma p * y)) k)
    · simp only [Rat.cast_zero, norm_zero, zero_mul]
      positivity
  have hprod_eval :
      (∑' k : ℕ, ((PowerSeries.coeff k
        (PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ) *
          PowerSeries.expand p hp.ne_zero (artinHasseSeries p)) : ℚ) : ℂ_[p]) *
        (dworkGamma p * y) ^ k) =
      (∑' k : ℕ, ((PowerSeries.coeff k
        (PowerSeries.rescale (p : ℚ) (PowerSeries.exp ℚ)) : ℚ) : ℂ_[p]) *
        (dworkGamma p * y) ^ k) *
      (∑' k : ℕ, ((PowerSeries.coeff k
        (PowerSeries.expand p hp.ne_zero (artinHasseSeries p)) : ℚ) : ℂ_[p]) *
        (dworkGamma p * y) ^ k) := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2]
    refine tsum_congr fun k => ?_
    rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [Rat.cast_mul, ← hij, pow_add]; ring
  rw [hprod_eval]
  congr 1
  · rw [padicExp_def]
    refine tsum_congr fun k => ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_inv, Rat.cast_natCast,
      mul_assoc, mul_pow]
    ring
  · have hxp : ‖(dworkGamma p * y) ^ p‖ ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1)) := by
      rw [norm_pow]
      calc
        ‖dworkGamma p * y‖ ^ p ≤ ‖dworkGamma p‖ ^ p := pow_le_pow_left₀ (norm_nonneg _) hgy_le p
        _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1)) := by
            rw [norm_dworkGamma, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
            congr 1; ring
    rw [← eval_artinHasseSeries_eq_padicExp hxp]
    refine tsum_eq_tsum_of_ne_zero_bij (fun r => p * r.val) ?_ ?_ ?_
    · intro r₁ r₂ h
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hp.pos h)
    · intro k hk
      rw [Function.mem_support, PowerSeries.coeff_expand] at hk
      by_cases hd : p ∣ k
      · obtain ⟨r, rfl⟩ := hd
        refine ⟨⟨r, ?_⟩, rfl⟩
        rw [Function.mem_support]
        intro h0
        apply hk
        rw [ite_eq_left (dvd_mul_right p r), Nat.mul_div_cancel_left r hp.pos,
          coeff_artinHasseSeries, pow_mul]
        exact h0
      · exfalso; apply hk; simp [hd]
    · intro ⟨r, _⟩
      rw [PowerSeries.coeff_expand, ite_eq_left (dvd_mul_right p r),
        Nat.mul_div_cancel_left r hp.pos, coeff_artinHasseSeries, pow_mul]

/-- $\theta^+(1)^p = 1$ in `ℂ_[p]`. -/
theorem dworkTheta_one_pow_p : (dworkTheta p 1) ^ p = 1 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [dworkTheta_pow_p_eq (p := p) (y := 1) (by simp)]
  simp only [mul_one]
  have h1 : ‖(p : ℂ_[p]) * dworkGamma p‖ < ‖dworkGamma p‖ := by
    rw [norm_mul, norm_p_padicComplex]
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hpos : 0 < ‖dworkGamma p‖ := by rw [norm_dworkGamma]; exact Real.rpow_pos_of_pos hp_pos _
    nlinarith
  have htail_eq :
      (∑' m : ℕ, ((dworkGamma p) ^ p) ^ (p ^ m) / (p : ℂ_[p]) ^ m) =
      -((p : ℂ_[p]) * dworkGamma p) := by
    have hs := summable_dworkGamma_series (p := p)
    have h0 := tsum_dworkGamma_eq_zero (p := p)
    rw [hs.tsum_eq_zero_add] at h0
    simp only [pow_zero, pow_one, div_one] at h0
    have hm : (∑' m : ℕ, ((dworkGamma p) ^ p) ^ (p ^ m) / (p : ℂ_[p]) ^ m) =
        (p : ℂ_[p]) * ∑' m : ℕ, (dworkGamma p) ^ (p ^ (m + 1)) / (p : ℂ_[p]) ^ (m + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [← pow_mul, ← pow_succ', pow_succ' (p : ℂ_[p]) m]
      field_simp [hp_ne]
    rw [hm]
    have heq : (∑' m : ℕ, (dworkGamma p) ^ (p ^ (m + 1)) / (p : ℂ_[p]) ^ (m + 1)) =
        -(dworkGamma p) := eq_neg_of_add_eq_zero_right h0
    rw [heq]; ring
  rw [htail_eq, ← padicExp_add h1 (by simpa [norm_neg] using h1), add_neg_cancel, padicExp_zero]

lemma norm_dworkTheta_sub_one_add {y : ℂ_[p]} (hy : ‖y‖ ≤ 1) :
    ‖dworkTheta p y - (1 + dworkGamma p * y)‖ ≤ ‖dworkGamma p‖ ^ 2 := by
  have hgy_le : ‖dworkGamma p * y‖ ≤ ‖dworkGamma p‖ := by
    rw [norm_mul]; simpa using mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hgy_lt : ‖dworkGamma p * y‖ < 1 := lt_of_le_of_lt hgy_le norm_dworkGamma_lt_one
  have hs := (summable_norm_dworkTheta hgy_lt).of_norm
  have hpeel : dworkTheta p y =
      1 + dworkGamma p * y +
        ∑' k : ℕ, (artinHasseCoeff p (k + 2) : ℂ_[p]) * (dworkGamma p * y) ^ (k + 2) := by
    rw [dworkTheta_def, hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
    have hc1 : artinHasseCoeff p 1 = 1 := by
      have hp : p.Prime := Fact.out
      rw [artinHasseCoeff_succ hp.one_lt 0]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, le_refl, ↓reduceIte, Nat.sub_self, artinHasseCoeff_zero, pow_one, Nat.cast_zero,
        div_one]
      rw [ite_eq_right (by have := hp.one_lt; omega)]
      ring
    simp [hc1]
    ring
  rw [hpeel, add_sub_cancel_left]
  refine norm_tsum_le_of_forall_le (by positivity) ((summable_nat_add_iff 2).mpr hs) fun k => ?_
  rw [norm_mul, norm_pow]
  calc
    ‖(artinHasseCoeff p (k + 2) : ℂ_[p])‖ * ‖dworkGamma p * y‖ ^ (k + 2)
        ≤ 1 * ‖dworkGamma p‖ ^ (k + 2) := mul_le_mul (norm_artinHasseCoeff_le_one _)
          (pow_le_pow_left₀ (norm_nonneg _) hgy_le _) (by positivity) zero_le_one
    _ = ‖dworkGamma p‖ ^ (k + 2) := one_mul _
    _ ≤ ‖dworkGamma p‖ ^ 2 :=
          pow_le_pow_of_le_one (norm_nonneg _) norm_dworkGamma_lt_one.le (by omega)

/-- $\theta^+(1) \ne 1$ in `ℂ_[p]`. -/
theorem dworkTheta_one_ne_one : dworkTheta p 1 ≠ 1 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpos : 0 < ‖dworkGamma p‖ := by rw [norm_dworkGamma]; exact Real.rpow_pos_of_pos hp_pos _
  have h := norm_dworkTheta_sub_one_add (p := p) (y := 1) (by simp)
  rw [mul_one] at h
  have hlt : ‖dworkTheta p 1 - (1 + dworkGamma p)‖ < ‖dworkGamma p‖ := by
    refine lt_of_le_of_lt h ?_
    have hlt1 := norm_dworkGamma_lt_one (p := p)
    nlinarith
  have heq : ‖dworkTheta p 1 - 1‖ = ‖dworkGamma p‖ := by
    rw [show dworkTheta p 1 - 1 = dworkGamma p + (dworkTheta p 1 - (1 + dworkGamma p)) by ring]
    exact norm_add_eq_of_norm_lt hlt
  intro h1
  rw [h1, sub_self, norm_zero] at heq
  linarith

lemma eq_one_of_pow_p_eq_one_of_norm_sub_lt {ω : ℂ_[p]} (hpow : ω ^ p = 1)
    (hlt : ‖ω - 1‖ < ‖dworkGamma p‖) : ω = 1 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  by_contra hne
  let d : ℂ_[p] := ω - 1
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hgeom : (1 + d) ^ p - 1 = 0 := by
    have : 1 + d = ω := by simp [d]
    rw [this, hpow, sub_self]
  have hexp : (Finset.Icc 1 p).sum (fun r => (Nat.choose p r : ℂ_[p]) * d ^ r) = 0 := by
    have hrange : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hdir : (d + 1) ^ p - 1 =
        (Finset.Icc 1 p).sum fun r => (Nat.choose p r : ℂ_[p]) * d ^ r := by
      rw [add_pow, hrange, Finset.sum_insert (by simp)]
      simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        one_pow, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [← hdir, add_comm, hgeom]
  have hrange2 : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hp.two_le; omega
  rw [hrange2, Finset.sum_insert (by simp), Nat.choose_one_right, pow_one] at hexp
  have h1_eq : ‖(p : ℂ_[p]) * d‖ = (p : ℝ)⁻¹ * ‖d‖ := by
    rw [norm_mul, norm_p_padicComplex]
  have hpinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have htail_lt :
      ‖(Finset.Icc 2 p).sum (fun r => (Nat.choose p r : ℂ_[p]) * d ^ r)‖ < (p : ℝ)⁻¹ * ‖d‖ := by
    have hlt_all : ∀ r ∈ Finset.Icc 2 p, ‖(Nat.choose p r : ℂ_[p]) * d ^ r‖ < (p : ℝ)⁻¹ * ‖d‖ := by
      intro r hr
      simp only [Finset.mem_Icc] at hr
      rw [norm_mul, norm_pow]
      by_cases hrp : r = p
      · rw [hrp, Nat.choose_self, Nat.cast_one, norm_one, one_mul]
        have hdpow : ‖d‖ ^ p = ‖d‖ ^ (p - 1) * ‖d‖ := by
          rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
        rw [hdpow]
        refine mul_lt_mul_of_pos_right ?_ hd_pos
        calc
          ‖d‖ ^ (p - 1) < ‖dworkGamma p‖ ^ (p - 1) :=
            pow_lt_pow_left₀ hlt (norm_nonneg _) (Nat.sub_pos_of_lt hp.one_lt).ne'
          _ = (p : ℝ)⁻¹ := norm_dworkGamma_pow
      · have hrlt : r < p := lt_of_le_of_ne hr.2 hrp
        have hdvd : p ∣ Nat.choose p r := Nat.Prime.dvd_choose_self hp (by omega) hrlt
        obtain ⟨m, hm⟩ := hdvd
        have hch : ‖(Nat.choose p r : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
          rw [hm, Nat.cast_mul, norm_mul, norm_p_padicComplex]
          have hm1 : ‖(m : ℂ_[p])‖ ≤ 1 := by
            simpa using norm_intCast_padicComplex_le_one (p := p) (m : ℤ)
          simpa using mul_le_mul_of_nonneg_left hm1 (inv_nonneg.mpr (Nat.cast_nonneg p))
        have hd_lt1 : ‖d‖ < 1 := lt_trans hlt norm_dworkGamma_lt_one
        have hd_pow_lt : ‖d‖ ^ r < ‖d‖ := by
          have hr1 : 1 < r := by omega
          calc ‖d‖ ^ r < ‖d‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ hd_pos hd_lt1 hr1
            _ = ‖d‖ := pow_one _
        calc
          ‖(Nat.choose p r : ℂ_[p])‖ * ‖d‖ ^ r
              ≤ (p : ℝ)⁻¹ * ‖d‖ ^ r := mul_le_mul_of_nonneg_right hch (by positivity)
          _ < (p : ℝ)⁻¹ * ‖d‖ := mul_lt_mul_of_pos_left hd_pow_lt hpinv_pos
    let img : Finset ℝ :=
      insert 0 ((Finset.Icc 2 p).image fun r => ‖(Nat.choose p r : ℂ_[p]) * d ^ r‖)
    let M : ℝ := img.sup' (Finset.insert_nonempty _ _) id
    have hM0 : 0 ≤ M := Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)
    have hle : ‖(Finset.Icc 2 p).sum (fun r => (Nat.choose p r : ℂ_[p]) * d ^ r)‖ ≤ M :=
      norm_sum_le_of_forall_le _ _ hM0 fun r hr =>
        Finset.le_sup' (f := id)
          (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem (fun s => ‖(Nat.choose p s : ℂ_[p]) * d ^ s‖) hr))
    refine lt_of_le_of_lt hle ?_
    rw [Finset.sup'_lt_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact mul_pos hpinv_pos hd_pos
    · rcases Finset.mem_image.mp hx' with ⟨r, hr, rfl⟩
      exact hlt_all r hr
  have hnorm0 : ‖(p : ℂ_[p]) * d +
      (Finset.Icc 2 p).sum (fun r => (Nat.choose p r : ℂ_[p]) * d ^ r)‖ = (p : ℝ)⁻¹ * ‖d‖ := by
    rw [norm_add_eq_of_norm_lt (by rwa [h1_eq]), h1_eq]
  rw [hexp, norm_zero] at hnorm0
  have hpos : 0 < (p : ℝ)⁻¹ * ‖d‖ := mul_pos hpinv_pos hd_pos
  linarith

private lemma norm_prod_one_add_sub_le {ι : Type*} (s : Finset ι)
    (a b : ι → ℂ_[p]) (ha : ∀ i ∈ s, ‖a i‖ ≤ ‖dworkGamma p‖)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ ‖dworkGamma p‖ ^ 2) :
    ‖s.prod (fun i => 1 + a i + b i) - (1 + s.sum a)‖ ≤ ‖dworkGamma p‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    let P : ℂ_[p] := s.prod fun j => 1 + a j + b j
    let S : ℂ_[p] := s.sum a
    have hih := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hS : ‖S‖ ≤ ‖dworkGamma p‖ :=
      norm_sum_le_of_forall_le s a (norm_nonneg _) fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hP_sub : ‖P - 1‖ ≤ ‖dworkGamma p‖ := by
      rw [show P - 1 = (P - (1 + S)) + S by ring]
      refine le_trans (PadicComplex.isNonarchimedean p _ _) (max_le ?_ hS)
      exact le_trans hih (by
        have hlt := norm_dworkGamma_lt_one (p := p)
        nlinarith [norm_nonneg (dworkGamma p)])
    have hP_le : ‖P‖ ≤ 1 := by
      rw [show P = 1 + (P - 1) by ring]
      exact le_trans (PadicComplex.isNonarchimedean p _ _)
        (max_le (by simp) (le_trans hP_sub norm_dworkGamma_lt_one.le))
    have hdecomp :
        (1 + a i + b i) * P - (1 + (a i + S)) =
        (P - (1 + S)) + a i * (P - 1) + b i * P := by ring
    rw [hdecomp]
    refine le_trans (PadicComplex.isNonarchimedean p _ _) (max_le ?_ ?_)
    · refine le_trans (PadicComplex.isNonarchimedean p _ _) (max_le hih ?_)
      rw [norm_mul, pow_two]
      exact mul_le_mul (ha i (Finset.mem_insert_self i s)) hP_sub (norm_nonneg _) (norm_nonneg _)
    · rw [norm_mul]
      simpa using mul_le_mul (hb i (Finset.mem_insert_self i s)) hP_le (norm_nonneg _)
        (by positivity)

/-- **Teichmüller splitting identity**: if $x \in \mathbb{C}_p$ satisfies $x^{p^d} = x$ ($d \ge 1$)
and $r \in \mathbb{N}$ approximates the trace $\sum_{j=0}^{d-1} x^{p^j}$ modulo $p$, then
$\prod_{j=0}^{d-1} \theta^+(x^{p^j}) = \theta^+(1)^r$. -/
theorem prod_dworkTheta_teichmuller {d : ℕ} (hd : 1 ≤ d) {x : ℂ_[p]} (hx : x ^ (p ^ d) = x)
    {r : ℕ} (hr : ‖((Finset.range d).sum fun j => x ^ (p ^ j)) - (r : ℂ_[p])‖ ≤ (p : ℝ)⁻¹) :
    (Finset.range d).prod (fun j => dworkTheta p (x ^ (p ^ j))) = (dworkTheta p 1) ^ r := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hx_le : ‖x‖ ≤ 1 := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hpow : ‖x‖ ^ (p ^ d) = ‖x‖ := by rw [← norm_pow, hx]
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hpow1 : ‖x‖ ^ (p ^ d - 1) = 1 := by
        have h1 : ‖x‖ ^ (p ^ d - 1) * ‖x‖ = 1 * ‖x‖ := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), hpow, one_mul]
        exact mul_right_cancel₀ hpos.ne' h1
      have hne : p ^ d - 1 ≠ 0 := by
        have hlt : 1 < p ^ d := one_lt_pow₀ hp.one_lt (by omega)
        omega
      have heq1 : ‖x‖ = 1 :=
        (pow_left_inj₀ (norm_nonneg _) zero_le_one hne).mp (by simpa using hpow1)
      exact heq1.le
  have hpow_le : ∀ j : ℕ, ‖x ^ (p ^ j)‖ ≤ 1 := fun j => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx_le
  -- Step 1: LHS is a p-th root of unity
  have hpow_p_lhs :
      ((Finset.range d).prod fun j => dworkTheta p (x ^ (p ^ j))) ^ p = 1 := by
    rw [← Finset.prod_pow]
    have hrew :
        (Finset.range d).prod (fun j => (dworkTheta p (x ^ (p ^ j))) ^ p) =
        (Finset.range d).prod (fun j =>
          padicExp ((p : ℂ_[p]) * dworkGamma p * x ^ (p ^ j)) *
            padicExp (∑' m : ℕ,
              ((dworkGamma p * x ^ (p ^ j)) ^ p) ^ (p ^ m) / (p : ℂ_[p]) ^ m)) :=
      Finset.prod_congr rfl fun j _ => dworkTheta_pow_p_eq (hpow_le j)
    rw [hrew, Finset.prod_mul_distrib]
    have hlt1 : ∀ j : ℕ, ‖(p : ℂ_[p]) * dworkGamma p * x ^ (p ^ j)‖ < ‖dworkGamma p‖ := by
      intro j
      rw [mul_assoc, norm_mul, norm_p_padicComplex]
      have h1 : ‖dworkGamma p * x ^ (p ^ j)‖ ≤ ‖dworkGamma p‖ := by
        rw [norm_mul]; simpa using mul_le_mul_of_nonneg_left (hpow_le j) (norm_nonneg _)
      have hltp : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      have hpos : 0 < ‖dworkGamma p‖ := by rw [norm_dworkGamma]; exact Real.rpow_pos_of_pos hp_pos _
      calc
        (p : ℝ)⁻¹ * ‖dworkGamma p * x ^ (p ^ j)‖ ≤ (p : ℝ)⁻¹ * ‖dworkGamma p‖ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ < 1 * ‖dworkGamma p‖ := mul_lt_mul_of_pos_right hltp hpos
        _ = ‖dworkGamma p‖ := one_mul _
    have hsumm_all : ∀ j : ℕ, Summable fun m : ℕ =>
        ((dworkGamma p * x ^ (p ^ j)) ^ p) ^ (p ^ m) / (p : ℂ_[p]) ^ m := by
      intro j
      have hs1 := ((summable_nat_add_iff 1).mpr (summable_dworkGamma_series (p := p))).mul_left
        (p : ℂ_[p])
      refine summable_of_tendsto_zero ?_
      refine squeeze_zero_norm
        (a := fun m : ℕ => ‖(p : ℂ_[p]) * ((dworkGamma p) ^ (p ^ (m + 1)) / (p : ℂ_[p]) ^ (m + 1))‖)
        (fun m => ?_) (by simpa using hs1.tendsto_atTop_zero.norm)
      have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hterm_eq :
          ((dworkGamma p * x ^ (p ^ j)) ^ p) ^ (p ^ m) / (p : ℂ_[p]) ^ m =
          (x ^ (p ^ j)) ^ (p ^ (m + 1)) *
            ((p : ℂ_[p]) * ((dworkGamma p) ^ (p ^ (m + 1)) / (p : ℂ_[p]) ^ (m + 1))) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ', pow_succ' (p : ℂ_[p]) m]
        field_simp [hp_ne]
      rw [hterm_eq, norm_mul]
      have h1 : ‖(x ^ (p ^ j)) ^ (p ^ (m + 1))‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hpow_le j)
      simpa using mul_le_mul_of_nonneg_right h1
        (norm_nonneg ((p : ℂ_[p]) * ((dworkGamma p) ^ (p ^ (m + 1)) / (p : ℂ_[p]) ^ (m + 1))))
    have hlt2 : ∀ j : ℕ,
        ‖∑' m : ℕ, ((dworkGamma p * x ^ (p ^ j)) ^ p) ^ (p ^ m) / (p : ℂ_[p]) ^ m‖ <
          ‖dworkGamma p‖ := by
      intro j
      have hxp : ‖(dworkGamma p * x ^ (p ^ j)) ^ p‖ ≤
          (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1)) := by
        rw [norm_pow, norm_mul]
        have h1 : ‖dworkGamma p‖ * ‖x ^ (p ^ j)‖ ≤ ‖dworkGamma p‖ := by
          simpa using mul_le_mul_of_nonneg_left (hpow_le j) (norm_nonneg _)
        calc
          (‖dworkGamma p‖ * ‖x ^ (p ^ j)‖) ^ p ≤ ‖dworkGamma p‖ ^ p :=
            pow_le_pow_left₀ (by positivity) h1 p
          _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1)) := by
            rw [norm_dworkGamma, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
            congr 1; ring
      have hbd : ∀ m : ℕ,
          ‖((dworkGamma p * x ^ (p ^ j)) ^ p) ^ (p ^ m) / (p : ℂ_[p]) ^ m‖ ≤
            (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1)) := by
        intro m
        rw [norm_div, norm_pow ((dworkGamma p * x ^ (p ^ j)) ^ p), norm_pow (p : ℂ_[p]),
          norm_p_padicComplex, inv_pow, div_inv_eq_mul]
        have h1 : ‖(dworkGamma p * x ^ (p ^ j)) ^ p‖ ^ (p ^ m) ≤
            (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) := by
          calc _ ≤ ((p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1))) ^ (p ^ m) :=
                pow_le_pow_left₀ (norm_nonneg _) hxp _
            _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; push_cast; rfl
        calc
          _ ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) * (p : ℝ) ^ (m : ℝ) := by
                rw [Real.rpow_natCast]
                exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ) + (m : ℝ)) :=
                (Real.rpow_add hp_pos _ _).symm
          _ ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1)) := by
                refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
                have hdiff :
                    -(p : ℝ) / ((p : ℝ) - 1) -
                      (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ) + (m : ℝ)) =
                    (p : ℝ) * (((p ^ m : ℝ) - 1) / ((p : ℝ) - 1)) - (m : ℝ) := by
                  field_simp [hsub_pos.ne']; ring
                have hgeom : (m : ℝ) ≤ ((p ^ m : ℝ) - 1) / ((p : ℝ) - 1) := by
                  rw [← geom_sum_eq hp1.ne' m]
                  have hle : (Finset.range m).sum (fun _ => (1 : ℝ)) ≤
                      (Finset.range m).sum (fun i => (p : ℝ) ^ i) :=
                    Finset.sum_le_sum fun i _ => one_le_pow₀ hp1.le
                  simpa using hle
                nlinarith
      refine lt_of_le_of_lt (norm_tsum_le_of_forall_le (by positivity) (hsumm_all j) hbd) ?_
      rw [norm_dworkGamma]
      exact Real.rpow_lt_rpow_of_exponent_lt hp1 (div_lt_div_of_pos_right (by linarith) hsub_pos)
    have hsum_lt_of : ∀ (t : Finset ℕ) (f : ℕ → ℂ_[p]),
        (∀ j ∈ t, ‖f j‖ < ‖dworkGamma p‖) → ‖t.sum f‖ < ‖dworkGamma p‖ := by
      intro t f hf
      classical
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, norm_zero, norm_dworkGamma]
        exact Real.rpow_pos_of_pos hp_pos _
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha]
        exact lt_of_le_of_lt (PadicComplex.isNonarchimedean p _ _)
          (max_lt (hf a (Finset.mem_insert_self a s))
            (ihs fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    have hprod_exp : ∀ (s : Finset ℕ) (f : ℕ → ℂ_[p]),
        (∀ j ∈ s, ‖f j‖ < ‖dworkGamma p‖) →
        s.prod (fun j => padicExp (f j)) = padicExp (s.sum f) := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          ihs (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
        exact (padicExp_add (hf a (Finset.mem_insert_self a s))
          (hsum_lt_of s f (fun j hj => hf j (Finset.mem_insert_of_mem hj)))).symm
    rw [hprod_exp _ _ (fun j _ => hlt1 j), hprod_exp _ _ (fun j _ => hlt2 j)]
    have hsum1_lt : ‖(Finset.range d).sum fun j => (p : ℂ_[p]) * dworkGamma p * x ^ (p ^ j)‖ <
        ‖dworkGamma p‖ := hsum_lt_of _ _ (fun j _ => hlt1 j)
    have hsum2_lt : ‖(Finset.range d).sum fun j =>
        ∑' m : ℕ, ((dworkGamma p * x ^ (p ^ j)) ^ p) ^ (p ^ m) / (p : ℂ_[p]) ^ m‖ <
        ‖dworkGamma p‖ := hsum_lt_of _ _ (fun j _ => hlt2 j)
    rw [← padicExp_add hsum1_lt hsum2_lt]
    have hcyc : ∀ k : ℕ,
        ((Finset.range d).sum fun j => x ^ (p ^ (j + k))) =
        (Finset.range d).sum fun j => x ^ (p ^ j) := by
      intro k
      have hpow_mod : ∀ n : ℕ, x ^ (p ^ n) = x ^ (p ^ (n % d)) := by
        intro n
        have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, pow_mul]
        have hq : ∀ q : ℕ, x ^ ((p ^ d) ^ q) = x := by
          intro q
          induction q with
          | zero => simp
          | succ q ihq => rw [pow_succ, pow_mul, ihq, hx]
        rw [hq]
      refine Finset.sum_nbij' (fun j => (j + k) % d) (fun j => (j + (d - k % d)) % d)
        ?_ ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro j hj
        rw [Finset.mem_range] at hj
        have h1 : ((j + k) % d + (d - k % d)) % d = j % d := by
          have hklt : k % d < d := Nat.mod_lt k (by omega)
          rw [Nat.mod_add_mod]
          have heq : j + k + (d - k % d) = j + d * (k / d + 1) := by
            have := Nat.div_add_mod k d
            rw [mul_add, mul_one]; omega
          rw [heq, Nat.add_mul_mod_self_left]
        rw [h1, Nat.mod_eq_of_lt hj]
      · intro j hj
        rw [Finset.mem_range] at hj
        have h1 : ((j + (d - k % d)) % d + k) % d = j % d := by
          have hklt : k % d < d := Nat.mod_lt k (by omega)
          rw [Nat.mod_add_mod]
          have heq : j + (d - k % d) + k = j + d * (k / d + 1) := by
            have := Nat.div_add_mod k d
            rw [mul_add, mul_one]; omega
          rw [heq, Nat.add_mul_mod_self_left]
        rw [h1, Nat.mod_eq_of_lt hj]
      · intro j _
        exact hpow_mod (j + k)
    have hexp_zero :
        ((Finset.range d).sum fun j => (p : ℂ_[p]) * dworkGamma p * x ^ (p ^ j)) +
          ((Finset.range d).sum fun j =>
            ∑' m : ℕ, ((dworkGamma p * x ^ (p ^ j)) ^ p) ^ (p ^ m) / (p : ℂ_[p]) ^ m) = 0 := by
      rw [← Summable.tsum_finsetSum (fun j _ => hsumm_all j)]
      have hswap_m :
          (∑' m : ℕ, (Finset.range d).sum fun j =>
            ((dworkGamma p * x ^ (p ^ j)) ^ p) ^ (p ^ m) / (p : ℂ_[p]) ^ m) =
          ((Finset.range d).sum fun j => x ^ (p ^ j)) *
            ((p : ℂ_[p]) * ∑' m : ℕ, (dworkGamma p) ^ (p ^ (m + 1)) / (p : ℂ_[p]) ^ (m + 1)) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun m => ?_
        have hinner :
            ((Finset.range d).sum fun j =>
              ((dworkGamma p * x ^ (p ^ j)) ^ p) ^ (p ^ m) / (p : ℂ_[p]) ^ m) =
            ((Finset.range d).sum fun j => x ^ (p ^ (j + (m + 1)))) *
              ((dworkGamma p) ^ (p ^ (m + 1)) / (p : ℂ_[p]) ^ m) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_mul, ← pow_add]
          ring
        rw [hinner, hcyc (m + 1), pow_succ' (p : ℂ_[p]) m]
        have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        field_simp [hp_ne]
      rw [hswap_m]
      have hfirst :
          ((Finset.range d).sum fun j => (p : ℂ_[p]) * dworkGamma p * x ^ (p ^ j)) =
          ((Finset.range d).sum fun j => x ^ (p ^ j)) * ((p : ℂ_[p]) * dworkGamma p) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfirst, ← mul_add, ← mul_add]
      have hzero := tsum_dworkGamma_eq_zero (p := p)
      rw [(summable_dworkGamma_series (p := p)).tsum_eq_zero_add] at hzero
      simp only [pow_zero, pow_one, div_one] at hzero
      rw [hzero, mul_zero, mul_zero]
    rw [hexp_zero, padicExp_zero]
  -- Step 2: Compare the two p-th roots of unity mod γ²
  let ζ1 : ℂ_[p] := (Finset.range d).prod fun j => dworkTheta p (x ^ (p ^ j))
  let ζ2 : ℂ_[p] := (dworkTheta p 1) ^ r
  have hζ2_pow : ζ2 ^ p = 1 := by
    simp only [ζ2]
    rw [← pow_mul, mul_comm, pow_mul, dworkTheta_one_pow_p, one_pow]
  have hζ2_ne : ζ2 ≠ 0 := by
    intro h0; rw [h0, zero_pow hp.ne_zero] at hζ2_pow; exact zero_ne_one hζ2_pow
  have hζ2_norm : ‖ζ2‖ = 1 := by
    have h := congr_arg norm hζ2_pow
    rw [norm_pow, norm_one] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.ne_zero).mp (by simpa using h)
  have happrox1 :
      ‖ζ1 - (1 + dworkGamma p * (Finset.range d).sum fun j => x ^ (p ^ j))‖ ≤
        ‖dworkGamma p‖ ^ 2 := by
    have h1 := norm_prod_one_add_sub_le (p := p) (Finset.range d)
      (fun j => dworkGamma p * x ^ (p ^ j))
      (fun j => dworkTheta p (x ^ (p ^ j)) - (1 + dworkGamma p * x ^ (p ^ j)))
      (fun j _ => by
        rw [norm_mul]
        simpa using mul_le_mul_of_nonneg_left (hpow_le j) (norm_nonneg _))
      (fun j _ => norm_dworkTheta_sub_one_add (hpow_le j))
    have hpeq :
        (Finset.range d).prod (fun j => 1 + dworkGamma p * x ^ (p ^ j) +
          (dworkTheta p (x ^ (p ^ j)) - (1 + dworkGamma p * x ^ (p ^ j)))) = ζ1 :=
      Finset.prod_congr rfl fun j _ => by ring
    have hseq :
        (Finset.range d).sum (fun j => dworkGamma p * x ^ (p ^ j)) =
        dworkGamma p * (Finset.range d).sum (fun j => x ^ (p ^ j)) :=
      (Finset.mul_sum _ _ _).symm
    rwa [hpeq, hseq] at h1
  have happrox2 : ‖ζ2 - (1 + dworkGamma p * (r : ℂ_[p]))‖ ≤ ‖dworkGamma p‖ ^ 2 := by
    have h2 := norm_prod_one_add_sub_le (p := p) (Finset.range r)
      (fun _ => dworkGamma p)
      (fun _ => dworkTheta p 1 - (1 + dworkGamma p))
      (fun _ _ => le_rfl)
      (fun _ _ => by simpa [mul_one] using norm_dworkTheta_sub_one_add (p := p) (y := 1) (by simp))
    have hpeq :
        (Finset.range r).prod (fun _ => 1 + dworkGamma p + (dworkTheta p 1 - (1 + dworkGamma p))) =
        ζ2 := by
      have : ∀ j ∈ Finset.range r,
          1 + dworkGamma p + (dworkTheta p 1 - (1 + dworkGamma p)) = dworkTheta p 1 :=
        fun _ _ => by ring
      rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]
    have hseq : (Finset.range r).sum (fun _ => dworkGamma p) = dworkGamma p * (r : ℂ_[p]) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    rwa [hpeq, hseq] at h2
  have hdiff : ‖ζ1 - ζ2‖ ≤ ‖dworkGamma p‖ ^ 2 := by
    have hsplit : ζ1 - ζ2 =
        (ζ1 - (1 + dworkGamma p * (Finset.range d).sum fun j => x ^ (p ^ j))) -
        (ζ2 - (1 + dworkGamma p * (r : ℂ_[p]))) +
        dworkGamma p * (((Finset.range d).sum fun j => x ^ (p ^ j)) - (r : ℂ_[p])) := by ring
    rw [hsplit]
    refine le_trans (PadicComplex.isNonarchimedean p _ _) (max_le ?_ ?_)
    · exact le_trans (norm_sub_le_max_padicComplex _ _) (max_le happrox1 happrox2)
    · rw [norm_mul]
      have hpinv_le : (p : ℝ)⁻¹ ≤ ‖dworkGamma p‖ := by
        rw [norm_dworkGamma, ← Real.rpow_neg_one]
        refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
        rw [le_div_iff₀ hsub_pos]
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (le_trans hr hpinv_le) (norm_nonneg _)
  have hratio_pow : (ζ1 / ζ2) ^ p = 1 := by
    rw [div_pow, hpow_p_lhs, hζ2_pow, div_one]
  have hratio_lt : ‖ζ1 / ζ2 - 1‖ < ‖dworkGamma p‖ := by
    rw [show ζ1 / ζ2 - 1 = (ζ1 - ζ2) / ζ2 by field_simp [hζ2_ne], norm_div, hζ2_norm, div_one]
    refine lt_of_le_of_lt hdiff ?_
    have hpos : 0 < ‖dworkGamma p‖ := by rw [norm_dworkGamma]; exact Real.rpow_pos_of_pos hp_pos _
    have hlt1 := norm_dworkGamma_lt_one (p := p)
    nlinarith
  have hratio_eq := eq_one_of_pow_p_eq_one_of_norm_sub_lt hratio_pow hratio_lt
  exact (div_eq_one_iff_eq hζ2_ne).mp hratio_eq

/-- Inverse Teichmüller splitting identity for $\theta^-(y) = E_p(\gamma y)^{-1}$. -/
theorem prod_dworkThetaInv_teichmuller {d : ℕ} (hd : 1 ≤ d) {x : ℂ_[p]} (hx : x ^ (p ^ d) = x)
    {r : ℕ} (hr : ‖((Finset.range d).sum fun j => x ^ (p ^ j)) - (r : ℂ_[p])‖ ≤ (p : ℝ)⁻¹) :
    (Finset.range d).prod (fun j => dworkThetaInv p (x ^ (p ^ j))) = (dworkThetaInv p 1) ^ r := by
  have hp : p.Prime := Fact.out
  have hx_le : ‖x‖ ≤ 1 := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hpow : ‖x‖ ^ (p ^ d) = ‖x‖ := by rw [← norm_pow, hx]
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hpow1 : ‖x‖ ^ (p ^ d - 1) = 1 :=
        mul_right_cancel₀ hpos.ne' (by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), hpow, one_mul])
      have hne : p ^ d - 1 ≠ 0 := by have := one_lt_pow₀ hp.one_lt (by omega : d ≠ 0); omega
      exact ((pow_left_inj₀ (norm_nonneg _) zero_le_one hne).mp (by simpa using hpow1)).le
  have hinv_eq : ∀ y : ℂ_[p], ‖y‖ ≤ 1 → dworkThetaInv p y = (dworkTheta p y)⁻¹ := by
    intro y hy
    have hgy : ‖dworkGamma p * y‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        norm_dworkGamma_lt_one
    have hmul := dworkTheta_mul_inv hgy
    exact eq_inv_of_mul_eq_one_right hmul
  have h1 :
      (Finset.range d).prod (fun j => dworkThetaInv p (x ^ (p ^ j))) =
      ((Finset.range d).prod (fun j => dworkTheta p (x ^ (p ^ j))))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ =>
      hinv_eq _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx_le)
  rw [h1, prod_dworkTheta_teichmuller hd hx hr, hinv_eq 1 (by simp), inv_pow]

end DworkThetaProperties

section DworkDifferentialDefs

/-- Partial sums $a_m = \sum_{j = 0}^{m} \gamma^{p^j} / p^j \in \mathbb{C}_p$. -/
def dworkACoeff (p : ℕ) [Fact p.Prime] (m : ℕ) : ℂ_[p] :=
  (Finset.range (m + 1)).sum fun j => (dworkGamma p) ^ (p ^ j) / (p : ℂ_[p]) ^ j

/-- Differential series coefficients $\eta_m = p^m a_m \in \mathbb{C}_p$ of
$\eta(y) = \sum_{m \ge 0} \eta_m y^{p^m}$. -/
def dworkEtaCoeff (p : ℕ) [Fact p.Prime] (m : ℕ) : ℂ_[p] :=
  (p : ℂ_[p]) ^ m * dworkACoeff p m

/-- Dwork Koszul weight exponent $b = \frac{1}{p - 1} + \frac{1}{4}$. -/
def dworkB (p : ℕ) : ℝ :=
  1 / ((p : ℝ) - 1) + 1 / 4

/-- Dwork Frobenius weight exponent $c = \frac{3}{4(p - 1)}$. -/
def dworkC (p : ℕ) : ℝ :=
  3 / (4 * ((p : ℝ) - 1))

end DworkDifferentialDefs

section DworkDifferential

variable {p : ℕ} [Fact p.Prime]

@[simp]
lemma dworkACoeff_zero : dworkACoeff p 0 = dworkGamma p := by
  simp [dworkACoeff]

@[simp]
lemma dworkEtaCoeff_zero : dworkEtaCoeff p 0 = dworkGamma p := by
  simp [dworkEtaCoeff]

/-- Telescoping identity $\eta_{m + 1} - p \eta_m = \gamma^{p^{m + 1}}$. -/
lemma dworkEtaCoeff_sub (m : ℕ) :
    dworkEtaCoeff p (m + 1) - (p : ℂ_[p]) * dworkEtaCoeff p m =
      (dworkGamma p) ^ (p ^ (m + 1)) := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp only [dworkEtaCoeff, dworkACoeff, Finset.sum_range_succ]
  have hpow : (p : ℂ_[p]) ^ (m + 1) = (p : ℂ_[p]) * (p : ℂ_[p]) ^ m := pow_succ' _ _
  rw [mul_add, hpow, mul_assoc, add_sub_cancel_left, ← hpow]
  exact mul_div_cancel₀ _ (pow_ne_zero _ hp_ne)

lemma dworkACoeff_eq_neg_tsum (m : ℕ) :
    dworkACoeff p m =
      -∑' j : ℕ, (dworkGamma p) ^ (p ^ (m + 1 + j)) / (p : ℂ_[p]) ^ (m + 1 + j) := by
  have hs := summable_dworkGamma_series (p := p)
  have h0 := tsum_dworkGamma_eq_zero (p := p)
  rw [← hs.sum_add_tsum_nat_add (m + 1)] at h0
  exact eq_neg_of_add_eq_zero_left (by simpa [dworkACoeff, add_comm] using h0)

lemma norm_dworkACoeff_le (m : ℕ) :
    ‖dworkACoeff p m‖ ≤ (p : ℝ) ^ (((m + 1 : ℕ) : ℝ) - (p ^ (m + 1) : ℝ) / ((p : ℝ) - 1)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [dworkACoeff_eq_neg_tsum, norm_neg]
  have hs := (summable_nat_add_iff (m + 1)).mpr (summable_dworkGamma_series (p := p))
  have hs' : Summable fun j : ℕ =>
      (dworkGamma p) ^ (p ^ (m + 1 + j)) / (p : ℂ_[p]) ^ (m + 1 + j) := by
    simpa [add_comm] using hs
  refine norm_tsum_le_of_forall_le (by positivity) hs' fun j => ?_
  rw [norm_div, norm_pow, norm_pow, norm_dworkGamma, norm_p_padicComplex, inv_pow, div_inv_eq_mul]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_natCast, ← Real.rpow_add hp_pos]
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  have hle : (j : ℝ) ≤ ((p ^ (m + 1 + j) : ℝ) - (p ^ (m + 1) : ℝ)) / ((p : ℝ) - 1) := by
    rw [pow_add]
    have hgeom : (j : ℝ) ≤ ((p ^ j : ℝ) - 1) / ((p : ℝ) - 1) := by
      rw [← geom_sum_eq hp1.ne' j]
      have h1 : (Finset.range j).sum (fun _ => (1 : ℝ)) ≤
          (Finset.range j).sum (fun i => (p : ℝ) ^ i) :=
        Finset.sum_le_sum fun i _ => one_le_pow₀ hp1.le
      simpa using h1
    have hpm : (1 : ℝ) ≤ (p : ℝ) ^ (m + 1) := one_le_pow₀ hp1.le
    have hfac : ((p : ℝ) ^ (m + 1) * (p : ℝ) ^ j - (p : ℝ) ^ (m + 1)) / ((p : ℝ) - 1) =
        (p : ℝ) ^ (m + 1) * (((p : ℝ) ^ j - 1) / ((p : ℝ) - 1)) := by ring
    rw [hfac]
    calc
      (j : ℝ) ≤ 1 * (((p : ℝ) ^ j - 1) / ((p : ℝ) - 1)) := by simpa using hgeom
      _ ≤ (p : ℝ) ^ (m + 1) * (((p : ℝ) ^ j - 1) / ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hpm (div_nonneg (by linarith [one_le_pow₀ hp1.le (n := j)])
              hsub_pos.le)
  push_cast
  have hrew : -(1 : ℝ) / ((p : ℝ) - 1) * ((p : ℝ) ^ (m + 1 + j)) + ((m : ℝ) + 1 + (j : ℝ)) -
      (((m : ℝ) + 1) - (p : ℝ) ^ (m + 1) / ((p : ℝ) - 1)) =
      (j : ℝ) - ((p : ℝ) ^ (m + 1 + j) - (p : ℝ) ^ (m + 1)) / ((p : ℝ) - 1) := by ring
  linarith

lemma dworkB_pos : 0 < dworkB p := by
  have hp : p.Prime := Fact.out
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  rw [dworkB]; positivity

lemma dworkC_pos : 0 < dworkC p := by
  have hp : p.Prime := Fact.out
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  rw [dworkC]; positivity

lemma dworkC_lt_inv_sub_one : dworkC p < 1 / ((p : ℝ) - 1) := by
  have hp : p.Prime := Fact.out
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  rw [dworkC]
  rw [div_lt_div_iff₀ (by positivity) h1]
  linarith

lemma dworkB_add_quarter_le_p_mul_dworkC : dworkB p + 1 / 4 ≤ (p : ℝ) * dworkC p := by
  have hp : p.Prime := Fact.out
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [dworkB, dworkC]
  have hdiff :
      (p : ℝ) * (3 / (4 * ((p : ℝ) - 1))) - (1 / ((p : ℝ) - 1) + 1 / 4 + 1 / 4) =
      ((p : ℝ) - 2) / (4 * ((p : ℝ) - 1)) := by
    field_simp [h1.ne']
    ring
  have hnn : 0 ≤ ((p : ℝ) - 2) / (4 * ((p : ℝ) - 1)) := div_nonneg (by linarith) (by positivity)
  linarith

/-- Exact weighted norm of the $m$-th coefficient of $\eta(y)$ on the Dwork radius $b$:
$\|\eta_m\|_p p^{b p^m} \le p^{1 - \frac{3}{4} p^m}$. -/
theorem norm_dworkEtaCoeff_mul_rpow_le (m : ℕ) :
    ‖dworkEtaCoeff p m‖ * (p : ℝ) ^ (dworkB p * (p ^ m : ℝ)) ≤
      (p : ℝ) ^ (1 - (3 : ℝ) / 4 * (p ^ m : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hpm : ((p : ℝ)⁻¹) ^ m = (p : ℝ) ^ (-(m : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg hp_pos.le]
  rw [dworkEtaCoeff, norm_mul, norm_pow, norm_p_padicComplex, hpm]
  calc
    (p : ℝ) ^ (-(m : ℝ)) * ‖dworkACoeff p m‖ * (p : ℝ) ^ (dworkB p * (p ^ m : ℝ))
        ≤ (p : ℝ) ^ (-(m : ℝ)) *
            (p : ℝ) ^ (((m + 1 : ℕ) : ℝ) - (p ^ (m + 1) : ℝ) / ((p : ℝ) - 1)) *
            (p : ℝ) ^ (dworkB p * (p ^ m : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_dworkACoeff_le m) (by positivity)) (by positivity)
    _ = (p : ℝ) ^ (-(m : ℝ) + (((m + 1 : ℕ) : ℝ) - (p ^ (m + 1) : ℝ) / ((p : ℝ) - 1)) +
          dworkB p * (p ^ m : ℝ)) := by
          rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
    _ = (p : ℝ) ^ (1 - (3 : ℝ) / 4 * (p ^ m : ℝ)) := by
          congr 1
          rw [dworkB, pow_succ]
          push_cast
          field_simp [hsub_pos.ne']
          ring

/-- Uniform tail bound $\|\eta_m\|_p p^{b p^m} \le p^{-1/2}$ for all $m \ge 1$ and all $p \ge 2$. -/
theorem norm_dworkEtaCoeff_tail {m : ℕ} (hm : 1 ≤ m) :
    ‖dworkEtaCoeff p m‖ * (p : ℝ) ^ (dworkB p * (p ^ m : ℝ)) ≤ (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  refine le_trans (norm_dworkEtaCoeff_mul_rpow_le m)
    (Real.rpow_le_rpow_of_exponent_le hp1.le ?_)
  have h2 : (2 : ℝ) ≤ (p : ℝ) ^ m := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    calc (2 : ℝ) ≤ (p : ℝ) := hp2
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ m := pow_le_pow_right₀ hp1.le hm
  linarith

/-- Norm of the leading term $\eta_0 y = \gamma y$ on radius $b$ equals $p^{1/4}$. -/
lemma norm_dworkEtaCoeff_zero_mul_rpow :
    ‖dworkEtaCoeff p 0‖ * (p : ℝ) ^ (dworkB p) = (p : ℝ) ^ ((1 : ℝ) / 4) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [dworkEtaCoeff_zero, norm_dworkGamma, dworkB, ← Real.rpow_add hp_pos]
  congr 1
  ring

end DworkDifferential

end Dwork

end
