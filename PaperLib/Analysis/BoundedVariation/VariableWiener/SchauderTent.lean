module

public import PaperLib.Analysis.BoundedVariation.VariableWiener.Basic
public import PaperLib.Analysis.BoundedVariation.VariableWiener.Regularity
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Dyadic Faber–Schauder Tent Series and Log-Hölder Increment Bounds in `WBV_{p(·)}`

Constructs scaled dyadic Faber–Schauder tent functions on subintervals `[c', d']` weighted by
`2^{-n / p(z_{n,r})}` and establishes harmonic-mean and oscillation estimates under local
log-Hölder continuity of the variable exponent `p`.

## Main declarations

- `VariableWiener.dyadicPt`: dyadic grid points `c' + k · 2^{-n} · len`.
- `VariableWiener.tentWeight`: dyadic tent weight `2^{-n / p(dyadicPt c' len n r)}`.
- `VariableWiener.psi`: scaled `n`-th level Faber–Schauder tent function on `[c', d')`.
- `VariableWiener.seriesVal`: convergent Faber–Schauder expansion `∑' n, u n * psi p c' d' n x`
  for `u : C₀(ℕ, ℝ)`.
- `VariableWiener.harmonicMeanExp_logHolder_bounds`: log-Hölder approximation of
  `harmonicMeanExp p u₁ u₂` by `p z`.
- `VariableWiener.abs_seriesVal_sub_le`: uniform oscillation bound for `seriesVal`.
- `VariableWiener.abs_seriesVal_sub_le_on_Icc`: Hölder-type increment bound
  `|seriesVal p c' d u u₂ - seriesVal p c' d u u₁| ≤ K₁ * ‖u‖ * ((u₂ - u₁) / (d - c)) ^ (1 / p̄)`.

## References

* Ani Ozbetelashvili, Shalva Zviadadze, *On the generalized Wiener bounded variation spaces with
  p-variable*, arXiv:2201.11537 (2022) (source licensed under CC0 1.0).
-/

namespace VariableWiener

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ZeroAtInfty

private noncomputable def tri (t : ℝ) : ℝ := 2 * |t - round t|

private lemma tri_nonneg (t : ℝ) : 0 ≤ tri t := by
  dsimp only [tri]; positivity

private lemma tri_le_one (t : ℝ) : tri t ≤ 1 := by
  have h := abs_sub_round t; dsimp only [tri]; linarith

private lemma abs_tri_sub_tri_le (s t : ℝ) : |tri s - tri t| ≤ 2 * |s - t| := by
  have h1 : |s - round s| - |t - round t| ≤ |s - t| := by
    have hrs : |s - round s| ≤ |s - round t| := round_le s (round t)
    have htri : |s - round t| ≤ |s - t| + |t - round t| := by
      simpa [sub_add_sub_cancel] using abs_add_le (s - t) (t - round t)
    linarith
  have h2 : |t - round t| - |s - round s| ≤ |s - t| := by
    have hrt : |t - round t| ≤ |t - round s| := round_le t (round s)
    have htri : |t - round s| ≤ |t - s| + |s - round s| := by
      simpa [sub_add_sub_cancel] using abs_add_le (t - s) (s - round s)
    rw [abs_sub_comm t s] at htri; linarith
  have habs : |(|s - round s| - |t - round t|)| ≤ |s - t| := abs_sub_le_iff.mpr ⟨h1, h2⟩
  dsimp only [tri]; rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two]; gcongr

@[simp]
private lemma tri_intCast (m : ℤ) : tri (m : ℝ) = 0 := by simp [tri]

@[simp]
private lemma tri_natCast (n : ℕ) : tri (n : ℝ) = 0 := by simp [tri]

private lemma tri_intCast_add_half (m : ℤ) : tri ((m : ℝ) + 1 / 2) = 1 := by
  dsimp only [tri]
  rw [add_comm (m : ℝ) (1 / 2 : ℝ), round_add_intCast (1 / 2 : ℝ) m, one_div, round_two_inv]
  push_cast
  rw [show ((2⁻¹ : ℝ) + m) - (1 + m) = -(2⁻¹ : ℝ) by ring, abs_neg, abs_of_pos (by norm_num)]
  norm_num

private lemma tri_of_mem_Icc_left {m : ℤ} {t : ℝ} (hm : (m : ℝ) ≤ t) (ht : t ≤ m + 1 / 2) :
    tri t = 2 * (t - m) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [tri_intCast_add_half]; ring
  · have hr : round t = m := round_eq_iff.mpr ⟨by linarith, hlt⟩
    rw [tri, hr, abs_of_nonneg (sub_nonneg.mpr hm)]

private lemma tri_of_mem_Icc_right {m : ℤ} {t : ℝ} (hm : (m : ℝ) + 1 / 2 ≤ t) (ht : t ≤ m + 1) :
    tri t = 2 * (m + 1 - t) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) by push_cast; ring, tri_intCast]; ring
  · have hr : round t = m + 1 :=
      round_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [tri, hr]; push_cast; rw [abs_of_nonpos (by linarith)]; ring

/-- Dyadic grid point `c' + k · 2^{-n} · len`. -/
noncomputable def dyadicPt (c' len : ℝ) (n k : ℕ) : ℝ :=
  c' + (k : ℝ) * (2⁻¹ : ℝ) ^ n * len

/-- Unfolding of `dyadicPt`. -/
theorem dyadicPt_def (c' len : ℝ) (n k : ℕ) :
    dyadicPt c' len n k = c' + (k : ℝ) * (2⁻¹ : ℝ) ^ n * len := rfl

/-- Left endpoint of the `n`-th dyadic grid. -/
theorem dyadicPt_zero (c' len : ℝ) (n : ℕ) : dyadicPt c' len n 0 = c' := by
  simp [dyadicPt]

/-- Right endpoint `k = 2^n` of the `n`-th dyadic grid on `[c', d']`. -/
theorem dyadicPt_two_pow_sub {c' d' : ℝ} (n : ℕ) :
    dyadicPt c' (d' - c') n (2 ^ n) = d' := by
  simp [dyadicPt]

/-- Monotonicity of `dyadicPt c' len n` in the grid index `k` when `0 ≤ len`. -/
theorem dyadicPt_mono {c' len : ℝ} (hlen : 0 ≤ len) (n : ℕ) :
    Monotone (dyadicPt c' len n) := fun i j hij ↦ by
  dsimp only [dyadicPt]; gcongr

/-- Strict monotonicity of `dyadicPt c' len n` in the grid index `k` when `0 < len`. -/
theorem dyadicPt_strictMono {c' len : ℝ} (hlen : 0 < len) (n : ℕ) :
    StrictMono (dyadicPt c' len n) := fun i j hij ↦ by
  dsimp only [dyadicPt]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (Nat.cast_lt.mpr hij) (by positivity)) hlen) c'

/-- Every dyadic grid point with `k ≤ 2^n` lies in `Set.Icc c' d'`. -/
theorem dyadicPt_mem_Icc {c' d' : ℝ} (hcd' : c' < d') (n k : ℕ) (hk : k ≤ 2 ^ n) :
    dyadicPt c' (d' - c') n k ∈ Icc c' d' := by
  refine ⟨?_, ?_⟩
  · simpa [dyadicPt_zero] using dyadicPt_mono (sub_pos.mpr hcd').le n (Nat.zero_le k)
  · calc dyadicPt c' (d' - c') n k
        ≤ dyadicPt c' (d' - c') n (2 ^ n) := dyadicPt_mono (sub_pos.mpr hcd').le n hk
      _ = d' := dyadicPt_two_pow_sub n

/-- Normalized coordinate of `dyadicPt c' len n k` equals `k`. -/
theorem dyadic_scale_coord (c' : ℝ) {len : ℝ} (hlen : len ≠ 0) (n k : ℕ) :
    (2 : ℝ) ^ n * (dyadicPt c' len n k - c') / len = k := by
  dsimp only [dyadicPt]
  calc (2 : ℝ) ^ n * (c' + (k : ℝ) * (2⁻¹ : ℝ) ^ n * len - c') / len
      = (k : ℝ) * ((2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n) * (len / len) := by ring
    _ = (k : ℝ) * 1 * 1 := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, div_self hlen]
    _ = k := by ring

/-- Dyadic tent weight `2^{-n / p(dyadicPt c' len n r)}`. -/
noncomputable def tentWeight (p : ℝ → ℝ) (c' len : ℝ) (n r : ℕ) : ℝ :=
  (2⁻¹ : ℝ) ^ ((n : ℝ) / p (dyadicPt c' len n r))

/-- Nonnegativity of `tentWeight`. -/
theorem tentWeight_nonneg (p : ℝ → ℝ) (c' len : ℝ) (n r : ℕ) :
    0 ≤ tentWeight p c' len n r :=
  Real.rpow_nonneg (by positivity) _

/-- Scaled `n`-th level Faber–Schauder tent function supported on `[c', d')`. -/
noncomputable def psi (p : ℝ → ℝ) (c' d' : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if _ : x ∈ Ico c' d' then
    let len := d' - c'
    let t := (2 : ℝ) ^ n * (x - c') / len
    tentWeight p c' len n ⌊t⌋₊ * (2 * |t - round t|)
  else 0

/-- Vanishing of `psi` for `x ≤ c'`. -/
theorem psi_eq_zero_of_le_left {p : ℝ → ℝ} {c' d' : ℝ} (n : ℕ) {x : ℝ} (hx : x ≤ c') :
    psi p c' d' n x = 0 := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · simp [psi, hlt.not_ge]
  · simp [psi]

/-- Vanishing of `psi` for `d' ≤ x`. -/
theorem psi_eq_zero_of_right_le {p : ℝ → ℝ} {c' d' : ℝ} (n : ℕ) {x : ℝ} (hx : d' ≤ x) :
    psi p c' d' n x = 0 := by
  simp [psi, hx]

/-- Nonnegativity of `psi`. -/
theorem psi_nonneg (p : ℝ → ℝ) (c' d' : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ psi p c' d' n x := by
  dsimp only [psi]; split_ifs
  · exact mul_nonneg (tentWeight_nonneg _ _ _ _ _) (tri_nonneg _)
  · exact le_rfl

private lemma psi_eq_on_cell {p : ℝ → ℝ} {c' d' : ℝ} (hcd' : c' < d') (n r : ℕ)
    (hr : r < 2 ^ n) {x : ℝ}
    (hx : x ∈ Icc (dyadicPt c' (d' - c') n r) (dyadicPt c' (d' - c') n (r + 1))) :
    psi p c' d' n x =
      tentWeight p c' (d' - c') n r * tri ((2 : ℝ) ^ n * (x - c') / (d' - c')) := by
  set len := d' - c'
  have hlen : 0 < len := sub_pos.mpr hcd'
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have ht_ge : (r : ℝ) ≤ (2 : ℝ) ^ n * (x - c') / len := by
    rw [← dyadic_scale_coord c' hlen.ne' n r]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.1 c') h2n.le) hlen.le
  have ht_le : (2 : ℝ) ^ n * (x - c') / len ≤ r + 1 := by
    have h1 := dyadic_scale_coord c' hlen.ne' n (r + 1)
    push_cast at h1; rw [← h1]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 c') h2n.le) hlen.le
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have htri0 : tri ((2 : ℝ) ^ n * (dyadicPt c' len n (r + 1) - c') / len) = 0 := by
      rw [dyadic_scale_coord c' hlen.ne' n (r + 1), tri_natCast]
    rw [htri0, mul_zero]
    have hr_succ : r + 1 ≤ 2 ^ n := hr
    rcases lt_or_eq_of_le hr_succ with hr1 | hr1
    · have hmem : dyadicPt c' len n (r + 1) ∈ Ico c' d' :=
        ⟨(dyadicPt_mem_Icc hcd' n (r + 1) hr1.le).1, by
          rw [← dyadicPt_two_pow_sub (c' := c') (d' := d') n]
          exact dyadicPt_strictMono hlen n hr1⟩
      rw [psi, dite_eq_left hmem]; dsimp only [tri] at htri0 ⊢; rw [htri0, mul_zero]
    · have hge : d' ≤ dyadicPt c' len n (r + 1) := by
        rw [hr1, dyadicPt_two_pow_sub]
      exact psi_eq_zero_of_right_le n hge
  · have ht_lt : (2 : ℝ) ^ n * (x - c') / len < r + 1 := by
      have h1 := dyadic_scale_coord c' hlen.ne' n (r + 1)
      push_cast at h1; rw [← h1]
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (sub_lt_sub_right hlt c') h2n) hlen
    have hmem : x ∈ Ico c' d' :=
      ⟨(dyadicPt_mem_Icc hcd' n r hr.le).1.trans hx.1,
        hlt.trans_le (dyadicPt_mem_Icc hcd' n (r + 1) hr).2⟩
    have hfloor : ⌊(2 : ℝ) ^ n * (x - c') / len⌋₊ = r :=
      Nat.floor_eq_iff (Nat.cast_nonneg r |>.trans ht_ge) |>.mpr ⟨ht_ge, ht_lt⟩
    rw [psi, dite_eq_left hmem]; dsimp only [tri]; rw [hfloor]

private lemma psi_le_rpow_inv {p : ℝ → ℝ} {c' d' p₀ M : ℝ} (hcd' : c' < d') (hp₀ : 0 < p₀)
    (hpM : ∀ x ∈ Icc c' d', p₀ ≤ p x ∧ p x ≤ M) (n : ℕ) (x : ℝ) :
    psi p c' d' n x ≤ ((2⁻¹ : ℝ) ^ (1 / M)) ^ n := by
  set len := d' - c'
  have hlen : 0 < len := sub_pos.mpr hcd'
  rw [← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (1 / M)) n, ← Real.rpow_mul (by positivity),
    one_div_mul_eq_div]
  dsimp only [psi]
  split_ifs with hx
  · have ht_nn : 0 ≤ (2 : ℝ) ^ n * (x - c') / len :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx.1)) hlen.le
    have ht_lt : (2 : ℝ) ^ n * (x - c') / len < ((2 ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, div_lt_iff₀ hlen]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hx.2 c') (by positivity)
    have hr_lt : ⌊(2 : ℝ) ^ n * (x - c') / len⌋₊ < 2 ^ n :=
      (Nat.floor_lt ht_nn).mpr ht_lt
    set r := ⌊(2 : ℝ) ^ n * (x - c') / len⌋₊
    have hz_mem : dyadicPt c' len n r ∈ Icc c' d' := dyadicPt_mem_Icc hcd' n r hr_lt.le
    have hpz_pos : 0 < p (dyadicPt c' len n r) := hp₀.trans_le (hpM _ hz_mem).1
    have hpz_le : p (dyadicPt c' len n r) ≤ M := (hpM _ hz_mem).2
    have hexp_le : (n : ℝ) / M ≤ (n : ℝ) / p (dyadicPt c' len n r) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hpz_pos hpz_le
    have hw_le : tentWeight p c' len n r ≤ (2⁻¹ : ℝ) ^ ((n : ℝ) / M) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hexp_le
    calc tentWeight p c' len n r * tri ((2 : ℝ) ^ n * (x - c') / len)
        ≤ (2⁻¹ : ℝ) ^ ((n : ℝ) / M) * 1 :=
          mul_le_mul hw_le (tri_le_one _) (tri_nonneg _) (by positivity)
      _ = (2⁻¹ : ℝ) ^ ((n : ℝ) / M) := mul_one _
  · exact Real.rpow_nonneg (by positivity) _

/-- Fine-level tents `psi p c' d' n` (`m < n`) vanish at coarse grid points of level `m + 1`. -/
theorem psi_at_dyadicPt_eq_zero_of_lt {p : ℝ → ℝ} {c' d' : ℝ} (hcd' : c' < d')
    {m n : ℕ} (hmn : m < n) (j : ℕ) :
    psi p c' d' n (dyadicPt c' (d' - c') (m + 1) j) = 0 := by
  set len := d' - c'
  have hlen : 0 < len := sub_pos.mpr hcd'
  rcases le_or_gt (2 ^ (m + 1)) j with hj | hj
  · have hge : d' ≤ dyadicPt c' len (m + 1) j := by
      rw [← dyadicPt_two_pow_sub (c' := c') (d' := d') (m + 1)]
      exact dyadicPt_mono hlen.le (m + 1) hj
    exact psi_eq_zero_of_right_le n hge
  · have hm1 : m + 1 ≤ n := hmn
    have hj' : j * 2 ^ (n - (m + 1)) < 2 ^ n := by
      calc j * 2 ^ (n - (m + 1))
          < 2 ^ (m + 1) * 2 ^ (n - (m + 1)) :=
            Nat.mul_lt_mul_of_pos_right hj (by positivity)
        _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hm1]
    have hpt : dyadicPt c' len (m + 1) j = dyadicPt c' len n (j * 2 ^ (n - (m + 1))) := by
      dsimp only [dyadicPt]
      have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (n - (m + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hm1]
      have h2 : (2 : ℝ) ^ (n - (m + 1)) * (2⁻¹ : ℝ) ^ n = (2⁻¹ : ℝ) ^ (m + 1) := by
        rw [inv_pow, inv_pow, hpow]; field_simp
      push_cast
      calc c' + (j : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) * len
          = c' + (j : ℝ) * ((2 : ℝ) ^ (n - (m + 1)) * (2⁻¹ : ℝ) ^ n) * len := by rw [h2]
        _ = c' + (j : ℝ) * (2 : ℝ) ^ (n - (m + 1)) * (2⁻¹ : ℝ) ^ n * len := by ring
    rw [hpt]
    have hmem : dyadicPt c' len n (j * 2 ^ (n - (m + 1))) ∈
        Icc (dyadicPt c' len n (j * 2 ^ (n - (m + 1))))
          (dyadicPt c' len n (j * 2 ^ (n - (m + 1)) + 1)) :=
      ⟨le_rfl, (dyadicPt_strictMono hlen n (Nat.lt_succ_self _)).le⟩
    rw [psi_eq_on_cell hcd' n _ hj' hmem, dyadic_scale_coord c' hlen.ne' n _, tri_natCast,
      mul_zero]

/-- Level-`m` tent `psi p c' d' m` vanishes at even grid points of level `m + 1`. -/
theorem psi_at_dyadicPt_even {p : ℝ → ℝ} {c' d' : ℝ} (hcd' : c' < d') (m r : ℕ) :
    psi p c' d' m (dyadicPt c' (d' - c') (m + 1) (2 * r)) = 0 := by
  set len := d' - c'
  have hlen : 0 < len := sub_pos.mpr hcd'
  have hpt : dyadicPt c' len (m + 1) (2 * r) = dyadicPt c' len m r := by
    dsimp only [dyadicPt]; push_cast
    rw [pow_succ]
    calc c' + 2 * (r : ℝ) * ((2⁻¹ : ℝ) ^ m * 2⁻¹) * len
        = c' + (r : ℝ) * (2⁻¹ : ℝ) ^ m * (2 * 2⁻¹) * len := by ring
      _ = c' + (r : ℝ) * (2⁻¹ : ℝ) ^ m * len := by rw [mul_inv_cancel₀ two_ne_zero, mul_one]
  rw [hpt]
  rcases le_or_gt (2 ^ m) r with hr | hr
  · have hge : d' ≤ dyadicPt c' len m r := by
      rw [← dyadicPt_two_pow_sub (c' := c') (d' := d') m]
      exact dyadicPt_mono hlen.le m hr
    exact psi_eq_zero_of_right_le m hge
  · have hmem : dyadicPt c' len m r ∈
        Icc (dyadicPt c' len m r) (dyadicPt c' len m (r + 1)) :=
      ⟨le_rfl, (dyadicPt_strictMono hlen m (Nat.lt_succ_self r)).le⟩
    rw [psi_eq_on_cell hcd' m r hr hmem, dyadic_scale_coord c' hlen.ne' m r, tri_natCast, mul_zero]

/-- Level-`m` tent `psi p c' d' m` equals `tentWeight p c' (d' - c') m r` at odd grid points
of level `m + 1`. -/
theorem psi_at_dyadicPt_odd {p : ℝ → ℝ} {c' d' : ℝ} (hcd' : c' < d') (m r : ℕ)
    (hr : r < 2 ^ m) :
    psi p c' d' m (dyadicPt c' (d' - c') (m + 1) (2 * r + 1)) =
      tentWeight p c' (d' - c') m r := by
  set len := d' - c'
  have hlen : 0 < len := sub_pos.mpr hcd'
  have hmem : dyadicPt c' len (m + 1) (2 * r + 1) ∈
      Icc (dyadicPt c' len m r) (dyadicPt c' len m (r + 1)) := by
    dsimp only [dyadicPt]
    have hpow : (2⁻¹ : ℝ) ^ (m + 1) = (2⁻¹ : ℝ) ^ m * 2⁻¹ := by rw [pow_succ]
    rw [hpow]
    have h1 : (r : ℝ) * (2⁻¹ : ℝ) ^ m ≤ ((2 * r + 1 : ℕ) : ℝ) * ((2⁻¹ : ℝ) ^ m * 2⁻¹) := by
      push_cast
      have hnn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ m := by positivity
      calc (r : ℝ) * (2⁻¹ : ℝ) ^ m
          ≤ (r : ℝ) * (2⁻¹ : ℝ) ^ m + 2⁻¹ * (2⁻¹ : ℝ) ^ m := le_add_of_nonneg_right (by positivity)
        _ = (2 * (r : ℝ) + 1) * ((2⁻¹ : ℝ) ^ m * 2⁻¹) := by ring
    have h2 : ((2 * r + 1 : ℕ) : ℝ) * ((2⁻¹ : ℝ) ^ m * 2⁻¹) ≤
        ((r + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ m := by
      push_cast
      have hle : (2 * (r : ℝ) + 1) * 2⁻¹ ≤ (r : ℝ) + 1 := by linarith
      calc (2 * (r : ℝ) + 1) * ((2⁻¹ : ℝ) ^ m * 2⁻¹)
          = ((2 * (r : ℝ) + 1) * 2⁻¹) * (2⁻¹ : ℝ) ^ m := by ring
        _ ≤ ((r + 1 : ℝ)) * (2⁻¹ : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hle (by positivity)
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_right h1 hlen.le) c',
      add_le_add_right (mul_le_mul_of_nonneg_right h2 hlen.le) c'⟩
  rw [psi_eq_on_cell hcd' m r hr hmem]
  have ht : (2 : ℝ) ^ m * (dyadicPt c' len (m + 1) (2 * r + 1) - c') / len = (r : ℤ) + 1 / 2 := by
    dsimp only [dyadicPt]; push_cast
    calc (2 : ℝ) ^ m * (c' + (2 * (r : ℝ) + 1) * (2⁻¹ : ℝ) ^ (m + 1) * len - c') / len
        = (2 * (r : ℝ) + 1) * ((2 : ℝ) ^ m * (2⁻¹ : ℝ) ^ m) * 2⁻¹ * (len / len) := by
          rw [pow_succ]; ring
      _ = (2 * (r : ℝ) + 1) * 1 * 2⁻¹ * 1 := by
          rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, div_self hlen.ne']
      _ = (r : ℝ) + 1 / 2 := by ring
  rw [ht, tri_intCast_add_half, mul_one]

/-- Coarse tent functions `psi p c' d' n` (`n < m`) are affine across consecutive pairs of
level-`(m + 1)` dyadic subintervals. -/
theorem psi_midpoint_of_gt {p : ℝ → ℝ} {c' d' : ℝ} (hcd' : c' < d')
    {m n : ℕ} (hnm : n < m) (r : ℕ) (hr : r < 2 ^ m) :
    psi p c' d' n (dyadicPt c' (d' - c') (m + 1) (2 * r + 1)) -
      psi p c' d' n (dyadicPt c' (d' - c') (m + 1) (2 * r)) =
    psi p c' d' n (dyadicPt c' (d' - c') (m + 1) (2 * r + 2)) -
      psi p c' d' n (dyadicPt c' (d' - c') (m + 1) (2 * r + 1)) := by
  set len := d' - c'
  have hlen : 0 < len := sub_pos.mpr hcd'
  set q : ℕ := 2 ^ (m - n)
  have hq_pos : 0 < q := by positivity
  have hpow_split : 2 ^ m = 2 ^ n * q := by
    rw [← pow_add, Nat.add_sub_cancel' hnm.le]
  set k : ℕ := r / q
  set rem : ℕ := r % q
  have hr_decomp : r = k * q + rem := by rw [mul_comm, Nat.div_add_mod]
  have hrem_lt : rem < q := Nat.mod_lt r hq_pos
  have hk_lt : k < 2 ^ n := by
    rw [hpow_split] at hr
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hq_even : q = 2 * 2 ^ (m - n - 1) := by
    have hmn1 : 1 ≤ m - n := Nat.sub_pos_of_lt hnm
    rw [← pow_succ', Nat.sub_add_cancel hmn1]
  let tOf : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ n * (dyadicPt c' len (m + 1) j - c') / len
  have htOf_eq : ∀ j : ℕ, tOf j = (j : ℝ) / (2 * (q : ℝ)) := fun j ↦ by
    dsimp only [tOf, dyadicPt]
    have hpow : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ n * (2 * (q : ℝ)) := by
      dsimp only [q]; push_cast
      rw [mul_comm (2 : ℝ), ← pow_succ, ← pow_add, ← add_assoc, Nat.add_sub_cancel' hnm.le]
    rw [add_sub_cancel_left, inv_pow, hpow]
    field_simp [hlen.ne']
  have ht_k_le : (k : ℝ) ≤ tOf (2 * r) := by
    rw [htOf_eq, le_div_iff₀ (by positivity)]
    have hle : k * (2 * q) ≤ 2 * r := by
      calc k * (2 * q) = 2 * (k * q) := by ring
        _ ≤ 2 * (k * q + rem) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
        _ = 2 * r := by rw [← hr_decomp]
    exact_mod_cast hle
  have ht_le_k1 : tOf (2 * r + 2) ≤ (k : ℝ) + 1 := by
    rw [htOf_eq, div_le_iff₀ (by positivity)]
    have hle : 2 * r + 2 ≤ (k + 1) * (2 * q) := by
      calc 2 * r + 2 = 2 * (k * q + rem) + 2 := by rw [hr_decomp]
        _ ≤ 2 * (k * q + (q - 1)) + 2 := by omega
        _ = (k + 1) * (2 * q) := by
          have : 1 ≤ q := hq_pos
          zify [this]; ring
    exact_mod_cast hle
  have ht_mono : Monotone tOf := fun a₁ a₂ ha ↦ by
    rw [htOf_eq, htOf_eq]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity)
  have hcell : ∀ j : ℕ, 2 * r ≤ j → j ≤ 2 * r + 2 →
      dyadicPt c' len (m + 1) j ∈
        Icc (dyadicPt c' len n k) (dyadicPt c' len n (k + 1)) := fun j hj1 hj2 ↦ by
    have htj1 : (k : ℝ) ≤ tOf j := ht_k_le.trans (ht_mono hj1)
    have htj2 : tOf j ≤ (k : ℝ) + 1 := (ht_mono hj2).trans ht_le_k1
    have h_mul_inv : (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    have h1 : (k : ℝ) * (2⁻¹ : ℝ) ^ n * len ≤ (j : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) * len := by
      have htj1' : (k : ℝ) * len ≤ (2 : ℝ) ^ n * (dyadicPt c' len (m + 1) j - c') :=
        (le_div_iff₀ hlen).mp htj1
      simp only [dyadicPt, add_sub_cancel_left] at htj1'
      calc (k : ℝ) * (2⁻¹ : ℝ) ^ n * len
          = ((k : ℝ) * len) * (2⁻¹ : ℝ) ^ n := by ring
        _ ≤ ((2 : ℝ) ^ n * ((j : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) * len)) * (2⁻¹ : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right htj1' (by positivity)
        _ = (j : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) * len * ((2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n) := by ring
        _ = (j : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) * len := by rw [h_mul_inv, mul_one]
    have h2 : (j : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) * len ≤ ((k + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ n * len := by
      have htj2' : (2 : ℝ) ^ n * (dyadicPt c' len (m + 1) j - c') ≤ ((k : ℝ) + 1) * len :=
        (div_le_iff₀ hlen).mp htj2
      simp only [dyadicPt, add_sub_cancel_left] at htj2'
      push_cast
      calc (j : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) * len
          = ((2 : ℝ) ^ n * ((j : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) * len)) * (2⁻¹ : ℝ) ^ n := by
            calc (j : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) * len
                = (j : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) * len * ((2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n) := by
                  rw [h_mul_inv, mul_one]
              _ = _ := by ring
        _ ≤ (((k : ℝ) + 1) * len) * (2⁻¹ : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right htj2' (by positivity)
        _ = ((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ n * len := by ring
    exact ⟨add_le_add_right h1 c', add_le_add_right h2 c'⟩
  rw [psi_eq_on_cell hcd' n k hk_lt (hcell (2 * r + 1) (by omega) (by omega)),
    psi_eq_on_cell hcd' n k hk_lt (hcell (2 * r) (by omega) (by omega)),
    psi_eq_on_cell hcd' n k hk_lt (hcell (2 * r + 2) (by omega) (by omega))]
  change tentWeight p c' len n k * tri (tOf (2 * r + 1)) -
      tentWeight p c' len n k * tri (tOf (2 * r)) =
    tentWeight p c' len n k * tri (tOf (2 * r + 2)) -
      tentWeight p c' len n k * tri (tOf (2 * r + 1))
  have hmid : tOf (2 * r + 1) = (tOf (2 * r) + tOf (2 * r + 2)) / 2 := by
    rw [htOf_eq, htOf_eq, htOf_eq]; push_cast; ring
  set halfQ : ℕ := 2 ^ (m - n - 1)
  have hq2 : q = 2 * halfQ := hq_even
  rcases le_or_gt (rem + 1) halfQ with hle | hgt
  · have h_le_half : tOf (2 * r + 2) ≤ (k : ℝ) + 1 / 2 := by
      rw [htOf_eq, div_le_iff₀ (by positivity)]
      have hnat : 2 * r + 2 ≤ (2 * k + 1) * q := by
        calc 2 * r + 2 = 2 * (k * q + rem + 1) := by rw [hr_decomp]; ring
          _ ≤ 2 * (k * q + halfQ) := by omega
          _ = (2 * k + 1) * q := by rw [hq2]; ring
      have hreal : ((2 * r + 2 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hnat
      push_cast at hreal ⊢; linarith
    rw [tri_of_mem_Icc_left ht_k_le ((ht_mono (by omega)).trans h_le_half),
      tri_of_mem_Icc_left (ht_k_le.trans (ht_mono (by omega)))
        ((ht_mono (by omega)).trans h_le_half),
      tri_of_mem_Icc_left (ht_k_le.trans (ht_mono (by omega))) h_le_half, hmid]
    ring
  · have h_half_le : (k : ℝ) + 1 / 2 ≤ tOf (2 * r) := by
      rw [htOf_eq, le_div_iff₀ (by positivity)]
      have hnat : (2 * k + 1) * q ≤ 2 * r := by
        calc (2 * k + 1) * q = 2 * (k * q + halfQ) := by rw [hq2]; ring
          _ ≤ 2 * (k * q + rem) := by omega
          _ = 2 * r := by rw [← hr_decomp]
      have hreal : ((2 * k + 1 : ℕ) : ℝ) * (q : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hreal ⊢; linarith
    rw [tri_of_mem_Icc_right h_half_le ((ht_mono (by omega)).trans ht_le_k1),
      tri_of_mem_Icc_right (h_half_le.trans (ht_mono (by omega)))
        ((ht_mono (by omega)).trans ht_le_k1),
      tri_of_mem_Icc_right (h_half_le.trans (ht_mono (by omega))) ht_le_k1, hmid]
    ring

/-! ### Log-Hölder harmonic-mean bounds and increment estimates -/

/-- Local log-Hölder continuity of `p` on `[c, d]` bounds the difference between
`harmonicMeanExp p u₁ u₂` and `p z` on subintervals `[u₁, u₂]` within radius `R` of `z`. -/
theorem harmonicMeanExp_logHolder_bounds {p : ℝ → ℝ} (hp : Measurable p)
    {c d p₀ M L : ℝ} (hp₀ : 1 < p₀) (hL : 0 ≤ L)
    (hp_bounds : ∀ x ∈ Icc c d, p₀ ≤ p x ∧ p x ≤ M)
    (hp_log : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      |p x - p y| * Real.log (Real.exp 1 * (d - c) / |x - y|) ≤ L)
    {u₁ u₂ z R : ℝ} (hcu₁ : c ≤ u₁) (hu₁₂ : u₁ < u₂) (hu₂d : u₂ ≤ d)
    (hz : z ∈ Icc c d) (hR_pos : 0 < R) (hR_le : R ≤ d - c)
    (hdist : ∀ y ∈ Icc u₁ u₂, |y - z| ≤ R) :
    let D := Real.log (Real.exp 1 * (d - c) / R)
    0 < D ∧ harmonicMeanExp p u₁ u₂ ≤ p z + L / D ∧
      |1 / p z - 1 / harmonicMeanExp p u₁ u₂| ≤ L / D := by
  intro D
  have hdc : 0 < d - c := hR_pos.trans_le hR_le
  have h1_le_div : 1 ≤ (d - c) / R := (one_le_div hR_pos).mpr hR_le
  have hexp_le : Real.exp 1 ≤ Real.exp 1 * (d - c) / R := by
    rw [mul_div_assoc]; exact le_mul_of_one_le_right (Real.exp_pos 1).le h1_le_div
  have h1_le_D : 1 ≤ D := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp_le
  have hD_pos : 0 < D := zero_lt_one.trans_le h1_le_D
  have hp_sub : ∀ y ∈ Icc u₁ u₂, |p y - p z| ≤ L / D := fun y hy ↦ by
    rw [le_div_iff₀ hD_pos]
    rcases eq_or_ne y z with rfl | hyz
    · simpa using hL
    · have hy_cd : y ∈ Icc c d := ⟨hcu₁.trans hy.1, hy.2.trans hu₂d⟩
      have hyz_pos : 0 < |y - z| := abs_pos.mpr (sub_ne_zero.mpr hyz)
      have hdiv_le : Real.exp 1 * (d - c) / R ≤ Real.exp 1 * (d - c) / |y - z| :=
        div_le_div_of_nonneg_left (by positivity) hyz_pos (hdist y hy)
      have hlog_le : D ≤ Real.log (Real.exp 1 * (d - c) / |y - z|) :=
        Real.log_le_log (by positivity) hdiv_le
      exact (mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)).trans (hp_log y hy_cd z hz)
  have hp₁_u : ∀ᵐ y ∂(volume.restrict (Icc u₁ u₂)), 1 ≤ p y :=
    ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦
      hp₀.le.trans (hp_bounds y ⟨hcu₁.trans hy.1, hy.2.trans hu₂d⟩).1
  have h_upper : harmonicMeanExp p u₁ u₂ ≤ p z + L / D := by
    refine harmonicMeanExp_le_of_ae_le_const (a := u₁) (b := u₂) le_rfl hu₁₂ le_rfl hp hp₁_u ?_
    exact ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ by
      linarith [(abs_sub_le_iff.mp (hp_sub y hy)).1]
  have hpz_ge : 1 ≤ p z := hp₀.le.trans (hp_bounds z hz).1
  have hint : IntervalIntegrable (fun y ↦ (p y)⁻¹) volume u₁ u₂ :=
    intervalIntegrable_inv_of_ae_one_le le_rfl hu₁₂.le le_rfl hp hp₁_u
  have hdiff_eq : 1 / p z - 1 / harmonicMeanExp p u₁ u₂ =
      (u₂ - u₁)⁻¹ * ∫ y in u₁..u₂, ((p z)⁻¹ - (p y)⁻¹) := by
    have hq_inv : 1 / harmonicMeanExp p u₁ u₂ = (u₂ - u₁)⁻¹ * ∫ y in u₁..u₂, (p y)⁻¹ := by
      rw [one_div, harmonicMeanExp_def, inv_inv]
    have hz_inv : 1 / p z = (u₂ - u₁)⁻¹ * ∫ _y in u₁..u₂, (p z)⁻¹ := by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        inv_mul_cancel_left₀ (sub_pos.mpr hu₁₂).ne', one_div]
    rw [hz_inv, hq_inv, ← mul_sub, intervalIntegral.integral_sub intervalIntegrable_const hint]
  have h_inv_diff : |1 / p z - 1 / harmonicMeanExp p u₁ u₂| ≤ L / D := by
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hu₁₂))]
    have hint_diff : IntervalIntegrable (fun y : ℝ ↦ (p z)⁻¹ - (p y)⁻¹) volume u₁ u₂ :=
      IntervalIntegrable.sub (intervalIntegrable_const (c := (p z)⁻¹)) hint
    have habs_int : |∫ y in u₁..u₂, ((p z)⁻¹ - (p y)⁻¹)| ≤
        ∫ y in u₁..u₂, |(p z)⁻¹ - (p y)⁻¹| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun y : ℝ ↦ (p z)⁻¹ - (p y)⁻¹) hu₁₂.le
    have hae_le : (fun y ↦ |(p z)⁻¹ - (p y)⁻¹|) ≤ᵐ[volume.restrict (Icc u₁ u₂)]
        fun _ ↦ L / D := by
      refine ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_
      have hpy_ge : 1 ≤ p y := hp₀.le.trans (hp_bounds y ⟨hcu₁.trans hy.1, hy.2.trans hu₂d⟩).1
      have hprod : 1 ≤ p z * p y := by
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ p z * p y := mul_le_mul hpz_ge hpy_ge zero_le_one (zero_le_one.trans hpz_ge)
      have heq : |(p z)⁻¹ - (p y)⁻¹| = |p y - p z| / (p z * p y) := by
        have hpz0 : p z ≠ 0 := (zero_lt_one.trans_le hpz_ge).ne'
        have hpy0 : p y ≠ 0 := (zero_lt_one.trans_le hpy_ge).ne'
        rw [inv_sub_inv hpz0 hpy0, abs_div, abs_of_pos (mul_pos (zero_lt_one.trans_le hpz_ge)
          (zero_lt_one.trans_le hpy_ge))]
      dsimp only; rw [heq]
      exact (div_le_self (abs_nonneg _) hprod).trans (hp_sub y hy)
    have hint_mono : (∫ y in u₁..u₂, |(p z)⁻¹ - (p y)⁻¹|) ≤ (u₂ - u₁) * (L / D) := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using
        intervalIntegral.integral_mono_ae_restrict hu₁₂.le hint_diff.abs
          (intervalIntegrable_const (c := L / D)) hae_le
    calc (u₂ - u₁)⁻¹ * |∫ y in u₁..u₂, ((p z)⁻¹ - (p y)⁻¹)|
        ≤ (u₂ - u₁)⁻¹ * ((u₂ - u₁) * (L / D)) :=
          mul_le_mul_of_nonneg_left (habs_int.trans hint_mono) (by positivity)
      _ = L / D := inv_mul_cancel_left₀ (sub_pos.mpr hu₁₂).ne' _
  exact ⟨hD_pos, h_upper, h_inv_diff⟩

/-- Dyadic weight comparison `(2⁻¹)^{k / p z} ≤ exp L * (2⁻¹)^{k / harmonicMeanExp p u₁ u₂}`
under local log-Hölder continuity. -/
theorem tentWeight_le_exp_mul_rpow_q {p : ℝ → ℝ} (hp : Measurable p)
    {c d p₀ M L : ℝ} (hp₀ : 1 < p₀) (hL : 0 ≤ L)
    (hp_bounds : ∀ x ∈ Icc c d, p₀ ≤ p x ∧ p x ≤ M)
    (hp_log : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      |p x - p y| * Real.log (Real.exp 1 * (d - c) / |x - y|) ≤ L)
    {u₁ u₂ z R : ℝ} (hcu₁ : c ≤ u₁) (hu₁₂ : u₁ < u₂) (hu₂d : u₂ ≤ d)
    (hz : z ∈ Icc c d) (hR_pos : 0 < R) (hR_le : R ≤ d - c)
    (hdist : ∀ y ∈ Icc u₁ u₂, |y - z| ≤ R)
    {k : ℕ} (hk_log : (k : ℝ) * Real.log 2 ≤ Real.log (Real.exp 1 * (d - c) / R)) :
    (2⁻¹ : ℝ) ^ ((k : ℝ) / p z) ≤
      Real.exp L * (2⁻¹ : ℝ) ^ ((k : ℝ) / harmonicMeanExp p u₁ u₂) := by
  set q := harmonicMeanExp p u₁ u₂
  obtain ⟨hD_pos, -, h_inv⟩ :=
    harmonicMeanExp_logHolder_bounds hp hp₀ hL hp_bounds hp_log hcu₁ hu₁₂ hu₂d hz hR_pos hR_le hdist
  have h2_pos : (0 : ℝ) < 2⁻¹ := by norm_num
  have hlog_inv : Real.log (2⁻¹ : ℝ) = -Real.log 2 := Real.log_inv 2
  have hk_nn : 0 ≤ (k : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg one_le_two)
  have hexp_diff : -((k : ℝ) * (1 / p z - 1 / q) * Real.log 2) ≤ L := by
    calc -((k : ℝ) * (1 / p z - 1 / q) * Real.log 2)
        ≤ |((k : ℝ) * (1 / p z - 1 / q) * Real.log 2)| := neg_le_abs _
      _ = ((k : ℝ) * Real.log 2) * |1 / p z - 1 / q| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
            abs_of_nonneg (Real.log_nonneg one_le_two)]; ring
      _ ≤ Real.log (Real.exp 1 * (d - c) / R) * (L / Real.log (Real.exp 1 * (d - c) / R)) :=
          mul_le_mul hk_log h_inv (abs_nonneg _) (hk_nn.trans hk_log)
      _ = L := mul_div_cancel₀ L hD_pos.ne'
  rw [Real.rpow_def_of_pos h2_pos, Real.rpow_def_of_pos h2_pos, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [hlog_inv]
  have hring : Real.log 2 * -((k : ℝ) / p z) =
      L + Real.log 2 * -((k : ℝ) / q) +
        (-((k : ℝ) * (1 / p z - 1 / q) * Real.log 2) - L) := by ring
  linarith

private lemma coarse_psi_sub_le {p : ℝ → ℝ} {c' d' : ℝ} (hcd' : c' < d')
    (n : ℕ) {u₁ u₂ : ℝ} (hu₁₂ : u₁ < u₂) (hδ_le : u₂ - u₁ ≤ (2⁻¹ : ℝ) ^ n * (d' - c')) :
    psi p c' d' n u₂ - psi p c' d' n u₁ = 0 ∨
      ∃ r < 2 ^ n,
        |psi p c' d' n u₂ - psi p c' d' n u₁| ≤
          2 * tentWeight p c' (d' - c') n r * (2 : ℝ) ^ n * ((u₂ - u₁) / (d' - c')) ∧
        |u₁ - dyadicPt c' (d' - c') n r| ≤ (2⁻¹ : ℝ) ^ n * (d' - c') := by
  set len := d' - c'
  have hlen : 0 < len := sub_pos.mpr hcd'
  have h2n_pos : 0 < 2 ^ n := by positivity
  have h_lip_cell : ∀ r < 2 ^ n, ∀ x y : ℝ,
      x ∈ Icc (dyadicPt c' len n r) (dyadicPt c' len n (r + 1)) →
      y ∈ Icc (dyadicPt c' len n r) (dyadicPt c' len n (r + 1)) →
      |psi p c' d' n y - psi p c' d' n x| ≤
        2 * tentWeight p c' len n r * (2 : ℝ) ^ n * (|y - x| / len) := fun r hr x y hx hy ↦ by
    rw [psi_eq_on_cell hcd' n r hr hx, psi_eq_on_cell hcd' n r hr hy, ← mul_sub, abs_mul,
      abs_of_nonneg (tentWeight_nonneg _ _ _ _ _)]
    have htri := abs_tri_sub_tri_le
      ((2 : ℝ) ^ n * (y - c') / len) ((2 : ℝ) ^ n * (x - c') / len)
    have hdiff : |(2 : ℝ) ^ n * (y - c') / len - (2 : ℝ) ^ n * (x - c') / len| =
        (2 : ℝ) ^ n * (|y - x| / len) := by
      rw [← sub_div, ← mul_sub, show (y - c') - (x - c') = y - x by ring, abs_div, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), abs_of_pos hlen]
      ring
    rw [hdiff] at htri
    calc tentWeight p c' len n r *
          |tri ((2 : ℝ) ^ n * (y - c') / len) - tri ((2 : ℝ) ^ n * (x - c') / len)|
        ≤ tentWeight p c' len n r * (2 * ((2 : ℝ) ^ n * (|y - x| / len))) :=
          mul_le_mul_of_nonneg_left htri (tentWeight_nonneg _ _ _ _ _)
      _ = 2 * tentWeight p c' len n r * (2 : ℝ) ^ n * (|y - x| / len) := by ring
  rcases le_or_gt u₂ c' with hu₂c' | hc'u₂
  · left; rw [psi_eq_zero_of_le_left n (hu₁₂.le.trans hu₂c'), psi_eq_zero_of_le_left n hu₂c',
      sub_self]
  rcases le_or_gt d' u₁ with hd'u₁ | hu₁d'
  · left; rw [psi_eq_zero_of_right_le n hd'u₁, psi_eq_zero_of_right_le n (hd'u₁.trans hu₁₂.le),
      sub_self]
  right
  rcases lt_or_ge u₁ c' with hu₁c' | hc'u₁
  · have hu₂_mem : u₂ ∈ Icc (dyadicPt c' len n 0) (dyadicPt c' len n 1) := by
      rw [dyadicPt_zero]
      refine ⟨hc'u₂.le, ?_⟩
      dsimp only [dyadicPt]; push_cast; rw [one_mul]; linarith
    have hc'_mem : c' ∈ Icc (dyadicPt c' len n 0) (dyadicPt c' len n 1) := by
      rw [dyadicPt_zero]
      exact ⟨le_rfl, by simpa [dyadicPt_zero] using
        (dyadicPt_strictMono hlen n zero_lt_one).le⟩
    refine ⟨0, h2n_pos, ?_, ?_⟩
    · rw [psi_eq_zero_of_le_left n hu₁c'.le,
        ← psi_eq_zero_of_le_left (p := p) (d' := d') n (le_rfl : c' ≤ c')]
      have hcell := h_lip_cell 0 h2n_pos c' u₂ hc'_mem hu₂_mem
      rw [abs_of_pos (sub_pos.mpr hc'u₂)] at hcell
      have hdiv : (u₂ - c') / len ≤ (u₂ - u₁) / len :=
        div_le_div_of_nonneg_right (by linarith) hlen.le
      exact hcell.trans (mul_le_mul_of_nonneg_left hdiv
        (mul_nonneg (mul_nonneg zero_le_two (tentWeight_nonneg _ _ _ _ _)) (by positivity)))
    · rw [dyadicPt_zero, abs_sub_comm, abs_of_pos (sub_pos.mpr hu₁c')]; linarith
  rcases lt_or_ge d' u₂ with hd'u₂ | hu₂d'
  · set r₀ : ℕ := 2 ^ n - 1
    have hr₀_lt : r₀ < 2 ^ n := Nat.sub_lt h2n_pos zero_lt_one
    have hr₀_succ : r₀ + 1 = 2 ^ n := Nat.sub_add_cancel h2n_pos
    have hd'_eq : dyadicPt c' len n (r₀ + 1) = d' := by
      rw [hr₀_succ, dyadicPt_two_pow_sub]
    have hr₀_eq : dyadicPt c' len n r₀ = d' - (2⁻¹ : ℝ) ^ n * len := by
      dsimp only [dyadicPt, r₀]
      rw [Nat.cast_sub h2n_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hmul : (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      calc c' + ((2 : ℝ) ^ n - 1) * (2⁻¹ : ℝ) ^ n * len
          = c' + ((2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n) * len - (2⁻¹ : ℝ) ^ n * len := by ring
        _ = c' + len - (2⁻¹ : ℝ) ^ n * len := by rw [hmul, one_mul]
        _ = d' - (2⁻¹ : ℝ) ^ n * len := by ring
    have hu₁_mem : u₁ ∈ Icc (dyadicPt c' len n r₀) (dyadicPt c' len n (r₀ + 1)) := by
      rw [hr₀_eq, hd'_eq]; exact ⟨by linarith, hu₁d'.le⟩
    have hd'_mem : d' ∈ Icc (dyadicPt c' len n r₀) (dyadicPt c' len n (r₀ + 1)) := by
      rw [hr₀_eq, hd'_eq]; exact ⟨by linarith, le_rfl⟩
    refine ⟨r₀, hr₀_lt, ?_, ?_⟩
    · rw [psi_eq_zero_of_right_le n hd'u₂.le,
        ← psi_eq_zero_of_right_le (p := p) (c' := c') n (le_rfl : d' ≤ d')]
      have hcell := h_lip_cell r₀ hr₀_lt u₁ d' hu₁_mem hd'_mem
      rw [abs_of_pos (sub_pos.mpr hu₁d')] at hcell
      have hdiv : (d' - u₁) / len ≤ (u₂ - u₁) / len :=
        div_le_div_of_nonneg_right (by linarith) hlen.le
      exact hcell.trans (mul_le_mul_of_nonneg_left hdiv
        (mul_nonneg (mul_nonneg zero_le_two (tentWeight_nonneg _ _ _ _ _)) (by positivity)))
    · rw [hr₀_eq, abs_of_nonneg (by linarith)]; linarith
  · have ht_nn : 0 ≤ (2 : ℝ) ^ n * (u₁ - c') / len :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hc'u₁)) hlen.le
    have ht_lt : (2 : ℝ) ^ n * (u₁ - c') / len < ((2 ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, div_lt_iff₀ hlen]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hu₁₂.trans_le hu₂d') c') (by positivity)
    set r : ℕ := ⌊(2 : ℝ) ^ n * (u₁ - c') / len⌋₊
    have hr_lt : r < 2 ^ n := (Nat.floor_lt ht_nn).mpr ht_lt
    have hr_le_u₁ : dyadicPt c' len n r ≤ u₁ := by
      have hfl : (r : ℝ) ≤ (2 : ℝ) ^ n * (u₁ - c') / len := Nat.floor_le ht_nn
      rw [← dyadic_scale_coord c' hlen.ne' n r, div_le_div_iff_of_pos_right hlen] at hfl
      linarith [le_of_mul_le_mul_left hfl (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    have hu₁_lt_r1 : u₁ < dyadicPt c' len n (r + 1) := by
      have hfl : (2 : ℝ) ^ n * (u₁ - c') / len < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 := dyadic_scale_coord c' hlen.ne' n (r + 1)
      push_cast at h1
      rw [← h1, div_lt_div_iff_of_pos_right hlen] at hfl
      linarith [lt_of_mul_lt_mul_left hfl (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
    have hstep_r : dyadicPt c' len n (r + 1) - dyadicPt c' len n r = (2⁻¹ : ℝ) ^ n * len := by
      dsimp only [dyadicPt]; push_cast; ring
    rcases le_or_gt u₂ (dyadicPt c' len n (r + 1)) with hu₂_le | hr1_lt_u₂
    · refine ⟨r, hr_lt, ?_, ?_⟩
      · have hcell := h_lip_cell r hr_lt u₁ u₂ ⟨hr_le_u₁, hu₁_lt_r1.le⟩
          ⟨hr_le_u₁.trans hu₁₂.le, hu₂_le⟩
        rwa [abs_of_pos (sub_pos.mpr hu₁₂)] at hcell
      · rw [abs_of_nonneg (sub_nonneg.mpr hr_le_u₁)]; linarith
    · have hr1_lt_2n : r + 1 < 2 ^ n := by
        by_contra hnot
        have hr1_eq : r + 1 = 2 ^ n := by omega
        have hd'_eq : dyadicPt c' len n (r + 1) = d' := by
          rw [hr1_eq, dyadicPt_two_pow_sub]
        linarith
      have hstep_r1 : dyadicPt c' len n (r + 2) - dyadicPt c' len n (r + 1) =
          (2⁻¹ : ℝ) ^ n * len := by
        dsimp only [dyadicPt]; push_cast; ring
      have hu₂_le_r2 : u₂ ≤ dyadicPt c' len n (r + 2) := by linarith
      have hmid0 : psi p c' d' n (dyadicPt c' len n (r + 1)) = 0 := by
        have hmem : dyadicPt c' len n (r + 1) ∈
            Icc (dyadicPt c' len n r) (dyadicPt c' len n (r + 1)) :=
          ⟨(dyadicPt_strictMono hlen n (Nat.lt_succ_self r)).le, le_rfl⟩
        rw [psi_eq_on_cell hcd' n r hr_lt hmem, dyadic_scale_coord c' hlen.ne' n (r + 1),
          tri_natCast, mul_zero]
      have h1 := h_lip_cell r hr_lt u₁ (dyadicPt c' len n (r + 1))
        ⟨hr_le_u₁, hu₁_lt_r1.le⟩
        ⟨(dyadicPt_strictMono hlen n (Nat.lt_succ_self r)).le, le_rfl⟩
      have h2 := h_lip_cell (r + 1) hr1_lt_2n (dyadicPt c' len n (r + 1)) u₂
        ⟨le_rfl, (dyadicPt_strictMono hlen n (Nat.lt_succ_self (r + 1))).le⟩
        ⟨hr1_lt_u₂.le, hu₂_le_r2⟩
      rw [hmid0, zero_sub, abs_neg, abs_of_pos (sub_pos.mpr hu₁_lt_r1)] at h1
      rw [hmid0, sub_zero, abs_of_pos (sub_pos.mpr hr1_lt_u₂)] at h2
      rcases le_total (tentWeight p c' len n r) (tentWeight p c' len n (r + 1)) with hw | hw
      · refine ⟨r + 1, hr1_lt_2n, ?_, ?_⟩
        · calc |psi p c' d' n u₂ - psi p c' d' n u₁|
              ≤ |psi p c' d' n u₂| + |psi p c' d' n u₁| := abs_sub _ _
            _ ≤ 2 * tentWeight p c' len n (r + 1) * (2 : ℝ) ^ n *
                  ((u₂ - dyadicPt c' len n (r + 1)) / len) +
                2 * tentWeight p c' len n r * (2 : ℝ) ^ n *
                  ((dyadicPt c' len n (r + 1) - u₁) / len) := add_le_add h2 h1
            _ ≤ 2 * tentWeight p c' len n (r + 1) * (2 : ℝ) ^ n *
                  ((u₂ - dyadicPt c' len n (r + 1)) / len) +
                2 * tentWeight p c' len n (r + 1) * (2 : ℝ) ^ n *
                  ((dyadicPt c' len n (r + 1) - u₁) / len) := by gcongr
            _ = 2 * tentWeight p c' len n (r + 1) * (2 : ℝ) ^ n * ((u₂ - u₁) / len) := by ring
        · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hu₁_lt_r1)]; linarith
      · refine ⟨r, hr_lt, ?_, ?_⟩
        · calc |psi p c' d' n u₂ - psi p c' d' n u₁|
              ≤ |psi p c' d' n u₂| + |psi p c' d' n u₁| := abs_sub _ _
            _ ≤ 2 * tentWeight p c' len n (r + 1) * (2 : ℝ) ^ n *
                  ((u₂ - dyadicPt c' len n (r + 1)) / len) +
                2 * tentWeight p c' len n r * (2 : ℝ) ^ n *
                  ((dyadicPt c' len n (r + 1) - u₁) / len) := add_le_add h2 h1
            _ ≤ 2 * tentWeight p c' len n r * (2 : ℝ) ^ n *
                  ((u₂ - dyadicPt c' len n (r + 1)) / len) +
                2 * tentWeight p c' len n r * (2 : ℝ) ^ n *
                  ((dyadicPt c' len n (r + 1) - u₁) / len) := by gcongr
            _ = 2 * tentWeight p c' len n r * (2 : ℝ) ^ n * ((u₂ - u₁) / len) := by ring
        · rw [abs_of_nonneg (sub_nonneg.mpr hr_le_u₁)]; linarith

/-- Convergent dyadic Faber–Schauder series `∑' n, u n * psi p c' d' n x` for `u : C₀(ℕ, ℝ)`. -/
noncomputable def seriesVal (p : ℝ → ℝ) (c' d' : ℝ) (u : C₀(ℕ, ℝ)) (x : ℝ) : ℝ :=
  ∑' n : ℕ, u n * psi p c' d' n x

/-- Unfolding of `seriesVal`. -/
theorem seriesVal_def (p : ℝ → ℝ) (c' d' : ℝ) (u : C₀(ℕ, ℝ)) (x : ℝ) :
    seriesVal p c' d' u x = ∑' n : ℕ, u n * psi p c' d' n x := rfl

/-- Summability of the Faber–Schauder series when `0 < p₀ ≤ p ≤ M` on `[c', d']`. -/
theorem summable_seriesVal {p : ℝ → ℝ} {c' d' p₀ M : ℝ} (hcd' : c' < d') (hp₀ : 0 < p₀)
    (hpM : ∀ x ∈ Icc c' d', p₀ ≤ p x ∧ p x ≤ M) (u : C₀(ℕ, ℝ)) (x : ℝ) :
    Summable (fun n : ℕ ↦ u n * psi p c' d' n x) := by
  have hc' : p₀ ≤ p c' ∧ p c' ≤ M := hpM c' (left_mem_Icc.mpr hcd'.le)
  have hM : 0 < M := hp₀.trans_le (hc'.1.trans hc'.2)
  set r : ℝ := (2⁻¹ : ℝ) ^ (1 / M)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one (by positivity) (by norm_num) (by positivity)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr_nn hr_lt1).mul_left ‖u‖)
    fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (psi_nonneg p c' d' n x)]
  exact mul_le_mul (by simpa [Real.norm_eq_abs] using u.toBCF.norm_coe_le_norm n)
    (psi_le_rpow_inv hcd' hp₀ hpM n x) (psi_nonneg _ _ _ _ _) (norm_nonneg u)

/-- Vanishing of `seriesVal` for `x ≤ c'`. -/
theorem seriesVal_eq_zero_of_le_left {p : ℝ → ℝ} {c' d' : ℝ} (u : C₀(ℕ, ℝ)) {x : ℝ}
    (hx : x ≤ c') : seriesVal p c' d' u x = 0 := by
  simp [seriesVal, psi_eq_zero_of_le_left _ hx]

/-- Vanishing of `seriesVal` for `d' ≤ x`. -/
theorem seriesVal_eq_zero_of_right_le {p : ℝ → ℝ} {c' d' : ℝ} (u : C₀(ℕ, ℝ)) {x : ℝ}
    (hx : d' ≤ x) : seriesVal p c' d' u x = 0 := by
  simp [seriesVal, psi_eq_zero_of_right_le _ hx]

/-- Global oscillation bound for `seriesVal p c' d' u` on `ℝ`. -/
theorem abs_seriesVal_sub_le {p : ℝ → ℝ} {c' d' p₀ M : ℝ} (hcd' : c' < d') (hp₀ : 0 < p₀)
    (hpM : ∀ x ∈ Icc c' d', p₀ ≤ p x ∧ p x ≤ M) (u : C₀(ℕ, ℝ)) (u₁ u₂ : ℝ) :
    |seriesVal p c' d' u u₂ - seriesVal p c' d' u u₁| ≤
      2 * ‖u‖ * ∑' n : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ n := by
  have hc' : p₀ ≤ p c' ∧ p c' ≤ M := hpM c' (left_mem_Icc.mpr hcd'.le)
  have hM : 0 < M := hp₀.trans_le (hc'.1.trans hc'.2)
  set r : ℝ := (2⁻¹ : ℝ) ^ (1 / M)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one (by positivity) (by norm_num) (by positivity)
  have hgeom : Summable (fun n : ℕ ↦ ‖u‖ * r ^ n) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left ‖u‖
  have hpt : ∀ x : ℝ, |seriesVal p c' d' u x| ≤ ‖u‖ * ∑' n : ℕ, r ^ n := fun x ↦ by
    calc |∑' n : ℕ, u n * psi p c' d' n x|
        ≤ ∑' n : ℕ, |u n * psi p c' d' n x| := by
          simpa only [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (summable_seriesVal hcd' hp₀ hpM u x).norm
      _ ≤ ∑' n : ℕ, ‖u‖ * r ^ n :=
          Summable.tsum_le_tsum (fun n ↦ by
            rw [abs_mul, abs_of_nonneg (psi_nonneg p c' d' n x)]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using u.toBCF.norm_coe_le_norm n)
              (psi_le_rpow_inv hcd' hp₀ hpM n x) (psi_nonneg _ _ _ _ _) (norm_nonneg u))
            (summable_seriesVal hcd' hp₀ hpM u x).abs hgeom
      _ = ‖u‖ * ∑' n : ℕ, r ^ n := tsum_mul_left
  calc |seriesVal p c' d' u u₂ - seriesVal p c' d' u u₁|
      ≤ |seriesVal p c' d' u u₂| + |seriesVal p c' d' u u₁| := abs_sub _ _
    _ ≤ ‖u‖ * ∑' n : ℕ, r ^ n + ‖u‖ * ∑' n : ℕ, r ^ n := add_le_add (hpt u₂) (hpt u₁)
    _ = 2 * ‖u‖ * ∑' n : ℕ, r ^ n := by ring

/-- Variable-exponent Hölder-type increment bound for `seriesVal p c' d u` on subintervals
`[u₁, u₂] ⊆ [c, d]` under local log-Hölder continuity of `p`. -/
theorem abs_seriesVal_sub_le_on_Icc {p : ℝ → ℝ} (hp : Measurable p)
    {c d p₀ M L : ℝ} (hcd : c < d) (hp₀ : 1 < p₀) (hp₀M : p₀ ≤ M) (hL : 0 ≤ L)
    (hp_bounds : ∀ x ∈ Icc c d, p₀ ≤ p x ∧ p x ≤ M)
    (hp_log : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      |p x - p y| * Real.log (Real.exp 1 * (d - c) / |x - y|) ≤ L)
    (u : C₀(ℕ, ℝ)) {u₁ u₂ : ℝ} (hcu₁ : c ≤ u₁) (hu₁₂ : u₁ < u₂) (hu₂d : u₂ ≤ d) :
    let c' := (c + d) / 2
    let r₀ := (2 : ℝ) ^ (1 - 1 / p₀)
    let K₁ := 4 * Real.exp L / (r₀ - 1) + 4 * Real.exp L * ∑' k : ℕ, ((2⁻¹ : ℝ) ^ (1 / M)) ^ k
    |seriesVal p c' d u u₂ - seriesVal p c' d u u₁| ≤
      K₁ * ‖u‖ * ((u₂ - u₁) / (d - c)) ^ (1 / harmonicMeanExp p u₁ u₂) := by
  classical
  intro c' r₀ K₁
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hcc' : c < c' := by dsimp only [c']; linarith
  have hcd' : c' < d := by dsimp only [c']; linarith
  set len := d - c'
  have hlen : 0 < len := sub_pos.mpr hcd'
  have hlen2 : d - c = 2 * len := by dsimp only [c', len]; ring
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  have hM_pos : 0 < M := hp₀_pos.trans_le hp₀M
  have hp_cd' : ∀ x ∈ Icc c' d, p₀ ≤ p x ∧ p x ≤ M :=
    fun x hx ↦ hp_bounds x ⟨hcc'.le.trans hx.1, hx.2⟩
  set δ := u₂ - u₁
  have hδ_pos : 0 < δ := sub_pos.mpr hu₁₂
  have hδ_le_dc : δ ≤ d - c := by linarith
  set q := harmonicMeanExp p u₁ u₂
  have hp₁_u : ∀ᵐ y ∂(volume.restrict (Icc u₁ u₂)), 1 ≤ p y :=
    ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦
      hp₀.le.trans (hp_bounds y ⟨hcu₁.trans hy.1, hy.2.trans hu₂d⟩).1
  have hq_ge : p₀ ≤ q := by
    refine le_harmonicMeanExp_of_ae_le le_rfl hu₁₂ le_rfl hp hp₁_u ?_
    exact ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦
      (hp_bounds y ⟨hcu₁.trans hy.1, hy.2.trans hu₂d⟩).1
  have hq_gt1 : 1 < q := hp₀.trans_le hq_ge
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  have hsum2 : Summable (fun n : ℕ ↦ u n * psi p c' d n u₂) :=
    summable_seriesVal hcd' hp₀_pos hp_cd' u u₂
  have hsum1 : Summable (fun n : ℕ ↦ u n * psi p c' d n u₁) :=
    summable_seriesVal hcd' hp₀_pos hp_cd' u u₁
  have hdiff_tsum : seriesVal p c' d u u₂ - seriesVal p c' d u u₁ =
      ∑' n : ℕ, u n * (psi p c' d n u₂ - psi p c' d n u₁) := by
    rw [seriesVal, seriesVal, ← hsum2.tsum_sub hsum1]
    refine tsum_congr fun n ↦ ?_; ring
  have hsum_diff : Summable (fun n : ℕ ↦ u n * (psi p c' d n u₂ - psi p c' d n u₁)) :=
    (hsum2.sub hsum1).congr fun n ↦ by ring
  have hex : ∃ n : ℕ, (2⁻¹ : ℝ) ^ n < δ / len :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).eventually
      (eventually_lt_nhds (div_pos hδ_pos hlen))).exists
  set N₀ := Nat.find hex
  have hN₀_lt : (2⁻¹ : ℝ) ^ N₀ < δ / len := Nat.find_spec hex
  have h_lt_N₀ : ∀ n < N₀, δ / len ≤ (2⁻¹ : ℝ) ^ n := fun n hn ↦ not_lt.mp (Nat.find_min hex hn)
  have hN₀_ge : δ / (d - c) ≤ (2⁻¹ : ℝ) ^ N₀ := by
    rcases Nat.eq_zero_or_pos N₀ with h0 | hpos
    · rw [h0, pow_zero]; exact (div_le_one hdc).mpr hδ_le_dc
    · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hk := h_lt_N₀ k (by rw [hk_eq]; exact Nat.lt_succ_self k)
      rw [hk_eq]
      calc δ / (d - c) = 2⁻¹ * (δ / len) := by rw [hlen2]; ring_nf
        _ ≤ 2⁻¹ * (2⁻¹ : ℝ) ^ k := mul_le_mul_of_nonneg_left hk (by positivity)
        _ = (2⁻¹ : ℝ) ^ (k + 1) := (pow_succ' _ _).symm
  have h2N₀_le : (2 : ℝ) ^ N₀ ≤ (d - c) / δ := by
    have hinv : ((2 : ℝ) ^ N₀)⁻¹ = (2⁻¹ : ℝ) ^ N₀ := (inv_pow 2 N₀).symm
    rw [← hinv] at hN₀_ge
    calc (2 : ℝ) ^ N₀ = ((2 : ℝ) ^ N₀)⁻¹⁻¹ := (inv_inv _).symm
      _ ≤ (δ / (d - c))⁻¹ := inv_anti₀ (div_pos hδ_pos hdc) hN₀_ge
      _ = (d - c) / δ := inv_div δ (d - c)
  have hN₀_log : (N₀ : ℝ) * Real.log 2 ≤ Real.log ((d - c) / δ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2N₀_le
  set α₀ := 1 - 1 / p₀
  have hα₀_pos : 0 < α₀ := sub_pos.mpr (div_lt_one hp₀_pos |>.mpr hp₀)
  have hr₀_gt1 : 1 < r₀ := Real.one_lt_rpow one_lt_two hα₀_pos
  have hα₀_le_q : α₀ ≤ 1 - 1 / q := by
    dsimp only [α₀]; gcongr
  have h_coarse : ∑ n ∈ Finset.range N₀, |u n * (psi p c' d n u₂ - psi p c' d n u₁)| ≤
      (4 * Real.exp L / (r₀ - 1)) * ‖u‖ * (δ / (d - c)) ^ (1 / q) := by
    have hterm : ∀ n ∈ Finset.range N₀,
        |u n * (psi p c' d n u₂ - psi p c' d n u₁)| ≤
          4 * Real.exp L * ‖u‖ * (δ / (d - c)) ^ (1 / q) * (δ / (d - c)) ^ α₀ * r₀ ^ n := by
      intro n hn
      have hn_lt : n < N₀ := Finset.mem_range.mp hn
      have hδ_le_n : δ ≤ (2⁻¹ : ℝ) ^ n * len := (div_le_iff₀ hlen).mp (h_lt_N₀ n hn_lt)
      rw [abs_mul]
      have hun : |u n| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using u.toBCF.norm_coe_le_norm n
      rcases coarse_psi_sub_le hcd' n hu₁₂ hδ_le_n with hzero | ⟨rn, hrn, hpsi_le, huz_le⟩
      · rw [hzero, abs_zero, mul_zero]; positivity
      · set z := dyadicPt c' len n rn
        have hz_mem : z ∈ Icc c d := by
          have hz' := dyadicPt_mem_Icc hcd' n rn hrn.le
          exact ⟨hcc'.le.trans hz'.1, hz'.2⟩
        set Rn := (2⁻¹ : ℝ) ^ n * (d - c)
        have hRn_pos : 0 < Rn := by positivity
        have hRn_le : Rn ≤ d - c :=
          mul_le_of_le_one_left hdc.le (pow_le_one₀ (by positivity) (by norm_num))
        have hdist_n : ∀ y ∈ Icc u₁ u₂, |y - z| ≤ Rn := fun y hy ↦ by
          have hyu₁ : |y - u₁| ≤ δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
          calc |y - z| = |(y - u₁) + (u₁ - z)| := by ring_nf
            _ ≤ |y - u₁| + |u₁ - z| := abs_add_le _ _
            _ ≤ δ + (2⁻¹ : ℝ) ^ n * len := add_le_add hyu₁ huz_le
            _ ≤ (2⁻¹ : ℝ) ^ n * len + (2⁻¹ : ℝ) ^ n * len := by linarith
            _ = Rn := by dsimp only [Rn]; rw [hlen2]; ring
        have hlog_n : (n : ℝ) * Real.log 2 ≤ Real.log (Real.exp 1 * (d - c) / Rn) := by
          have harg : Real.exp 1 * (d - c) / Rn = Real.exp 1 * (2 : ℝ) ^ n := by
            dsimp only [Rn]; rw [inv_pow]; field_simp [hdc.ne']
          rw [harg, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
          linarith
        have htw := tentWeight_le_exp_mul_rpow_q hp hp₀ hL hp_bounds hp_log hcu₁ hu₁₂ hu₂d
          hz_mem hRn_pos hRn_le hdist_n hlog_n
        change tentWeight p c' len n rn ≤ Real.exp L * (2⁻¹ : ℝ) ^ ((n : ℝ) / q) at htw
        have h_base_le1 : (2 : ℝ) ^ n * (δ / (d - c)) ≤ 1 := by
          rw [hlen2]
          calc (2 : ℝ) ^ n * (δ / (2 * len))
              = 2⁻¹ * ((2 : ℝ) ^ n * (δ / len)) := by ring_nf
            _ ≤ 2⁻¹ * ((2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n) := by gcongr; exact h_lt_N₀ n hn_lt
            _ = 2⁻¹ * 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
            _ ≤ 1 := by norm_num
        have hrpow_q_le : ((2 : ℝ) ^ n * (δ / (d - c))) ^ (1 - 1 / q) ≤
            ((2 : ℝ) ^ n * (δ / (d - c))) ^ α₀ :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) h_base_le1 hα₀_le_q
        have h_pow_id : (2⁻¹ : ℝ) ^ ((n : ℝ) / q) * (2 : ℝ) ^ n * (δ / len) =
            2 * ((δ / (d - c)) ^ (1 / q) * ((2 : ℝ) ^ n * (δ / (d - c))) ^ (1 - 1 / q)) := by
          have h2inv : (2⁻¹ : ℝ) ^ ((n : ℝ) / q) = ((2 : ℝ) ^ n) ^ (-(1 / q)) := by
            rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
            congr 1; ring
          have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
          have hδ_nn : 0 ≤ δ / (d - c) := (div_pos hδ_pos hdc).le
          rw [h2inv, Real.mul_rpow h2n_nn hδ_nn]
          calc ((2 : ℝ) ^ n) ^ (-(1 / q)) * (2 : ℝ) ^ n * (δ / len)
              = (((2 : ℝ) ^ n) ^ (-(1 / q)) * ((2 : ℝ) ^ n) ^ (1 : ℝ)) * (2 * (δ / (d - c))) := by
                rw [Real.rpow_one, hlen2]; ring_nf
            _ = 2 * ((δ / (d - c)) * ((2 : ℝ) ^ n) ^ (-(1 / q) + 1)) := by
                rw [← Real.rpow_add (by positivity)]; ring
            _ = 2 * ((δ / (d - c)) ^ (1 / q + (1 - 1 / q)) * ((2 : ℝ) ^ n) ^ (1 - 1 / q)) := by
                rw [add_sub_cancel, Real.rpow_one]; congr 3; ring
            _ = 2 * ((δ / (d - c)) ^ (1 / q) *
                  (((2 : ℝ) ^ n) ^ (1 - 1 / q) * (δ / (d - c)) ^ (1 - 1 / q))) := by
                rw [Real.rpow_add (div_pos hδ_pos hdc)]; ring
        have hr0_pow : ((2 : ℝ) ^ n * (δ / (d - c))) ^ α₀ = (δ / (d - c)) ^ α₀ * r₀ ^ n := by
          rw [Real.mul_rpow (by positivity) (div_pos hδ_pos hdc).le, mul_comm]
          congr 1
          dsimp only [r₀]
          rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast ((2 : ℝ) ^ α₀) n, ← Real.rpow_mul (by positivity), mul_comm]
        have hpsi_final : |psi p c' d n u₂ - psi p c' d n u₁| ≤
            4 * Real.exp L * (δ / (d - c)) ^ (1 / q) * (δ / (d - c)) ^ α₀ * r₀ ^ n := by
          calc |psi p c' d n u₂ - psi p c' d n u₁|
              ≤ 2 * tentWeight p c' len n rn * (2 : ℝ) ^ n * (δ / len) := hpsi_le
            _ ≤ 2 * (Real.exp L * (2⁻¹ : ℝ) ^ ((n : ℝ) / q)) * (2 : ℝ) ^ n * (δ / len) := by
                gcongr
            _ = 2 * Real.exp L * ((2⁻¹ : ℝ) ^ ((n : ℝ) / q) * (2 : ℝ) ^ n * (δ / len)) := by ring
            _ = 4 * Real.exp L *
                  ((δ / (d - c)) ^ (1 / q) * ((2 : ℝ) ^ n * (δ / (d - c))) ^ (1 - 1 / q)) := by
                rw [h_pow_id]; ring
            _ ≤ 4 * Real.exp L *
                  ((δ / (d - c)) ^ (1 / q) * ((2 : ℝ) ^ n * (δ / (d - c))) ^ α₀) := by
                gcongr
            _ = 4 * Real.exp L * (δ / (d - c)) ^ (1 / q) * (δ / (d - c)) ^ α₀ * r₀ ^ n := by
                rw [hr0_pow]; ring
        calc |u n| * |psi p c' d n u₂ - psi p c' d n u₁|
            ≤ ‖u‖ * (4 * Real.exp L * (δ / (d - c)) ^ (1 / q) * (δ / (d - c)) ^ α₀ * r₀ ^ n) :=
              mul_le_mul hun hpsi_final (abs_nonneg _) (norm_nonneg u)
          _ = 4 * Real.exp L * ‖u‖ * (δ / (d - c)) ^ (1 / q) * (δ / (d - c)) ^ α₀ * r₀ ^ n := by
              ring
    have hgeom_sum : (δ / (d - c)) ^ α₀ * ∑ n ∈ Finset.range N₀, r₀ ^ n ≤ 1 / (r₀ - 1) := by
      rw [geom_sum_eq hr₀_gt1.ne' N₀]
      have hr0_N₀ : r₀ ^ N₀ ≤ ((δ / (d - c)) ^ α₀)⁻¹ := by
        dsimp only [r₀]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ α₀) N₀, ← Real.rpow_mul (by positivity), mul_comm,
          Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.inv_rpow (div_pos hδ_pos hdc).le,
          inv_div]
        exact Real.rpow_le_rpow (by positivity) h2N₀_le hα₀_pos.le
      have hdiv_le : (r₀ ^ N₀ - 1) / (r₀ - 1) ≤ ((δ / (d - c)) ^ α₀)⁻¹ / (r₀ - 1) :=
        div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hr₀_gt1).le
      calc (δ / (d - c)) ^ α₀ * ((r₀ ^ N₀ - 1) / (r₀ - 1))
          ≤ (δ / (d - c)) ^ α₀ * (((δ / (d - c)) ^ α₀)⁻¹ / (r₀ - 1)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = ((δ / (d - c)) ^ α₀ * ((δ / (d - c)) ^ α₀)⁻¹) / (r₀ - 1) := by ring
        _ = 1 / (r₀ - 1) := by
            rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos (div_pos hδ_pos hdc) _).ne']
    calc ∑ n ∈ Finset.range N₀, |u n * (psi p c' d n u₂ - psi p c' d n u₁)|
        ≤ ∑ n ∈ Finset.range N₀,
            4 * Real.exp L * ‖u‖ * (δ / (d - c)) ^ (1 / q) * (δ / (d - c)) ^ α₀ * r₀ ^ n :=
          Finset.sum_le_sum hterm
      _ = 4 * Real.exp L * ‖u‖ * (δ / (d - c)) ^ (1 / q) *
            ((δ / (d - c)) ^ α₀ * ∑ n ∈ Finset.range N₀, r₀ ^ n) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * Real.exp L * ‖u‖ * (δ / (d - c)) ^ (1 / q) * (1 / (r₀ - 1)) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ = (4 * Real.exp L / (r₀ - 1)) * ‖u‖ * (δ / (d - c)) ^ (1 / q) := by ring
  set rM : ℝ := (2⁻¹ : ℝ) ^ (1 / M)
  have hrM_nn : 0 ≤ rM := Real.rpow_nonneg (by positivity) _
  have hrM_lt1 : rM < 1 := Real.rpow_lt_one (by positivity) (by norm_num) (by positivity)
  have h_fine_pt : ∀ (k : ℕ) (x : ℝ), x ∈ Icc u₁ u₂ →
      psi p c' d (k + N₀) x ≤ 2 * Real.exp L * (δ / (d - c)) ^ (1 / q) * rM ^ k := by
    intro k x hx
    dsimp only [psi]
    split_ifs with hx'
    · set n := k + N₀
      have ht_nn : 0 ≤ (2 : ℝ) ^ n * (x - c') / len :=
        div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx'.1)) hlen.le
      have ht_lt : (2 : ℝ) ^ n * (x - c') / len < ((2 ^ n : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, div_lt_iff₀ hlen]
        exact mul_lt_mul_of_pos_left (sub_lt_sub_right hx'.2 c') (by positivity)
      set rn := ⌊(2 : ℝ) ^ n * (x - c') / len⌋₊
      have hrn_lt : rn < 2 ^ n := (Nat.floor_lt ht_nn).mpr ht_lt
      set z := dyadicPt c' len n rn
      have hz_mem : z ∈ Icc c d := by
        have hz' := dyadicPt_mem_Icc hcd' n rn hrn_lt.le
        exact ⟨hcc'.le.trans hz'.1, hz'.2⟩
      have hxz : |x - z| ≤ (2⁻¹ : ℝ) ^ n * len := by
        have hfl1 : (rn : ℝ) ≤ (2 : ℝ) ^ n * (x - c') / len := Nat.floor_le ht_nn
        have hfl2 : (2 : ℝ) ^ n * (x - c') / len < (rn : ℝ) + 1 := Nat.lt_floor_add_one _
        have hz_le_x : z ≤ x := by
          rw [← dyadic_scale_coord c' hlen.ne' n rn, div_le_div_iff_of_pos_right hlen] at hfl1
          linarith [le_of_mul_le_mul_left hfl1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
        have hx_lt_z1 : x < z + (2⁻¹ : ℝ) ^ n * len := by
          have h1 := dyadic_scale_coord c' hlen.ne' n (rn + 1)
          push_cast at h1
          rw [← h1, div_lt_div_iff_of_pos_right hlen] at hfl2
          have hlt := lt_of_mul_lt_mul_left hfl2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
          dsimp only [z, dyadicPt] at hlt ⊢; push_cast at hlt ⊢; linarith
        rw [abs_of_nonneg (sub_nonneg.mpr hz_le_x)]; linarith
      have hn_ge_N₀ : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ N₀ :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left N₀ k)
      have hxz_lt_δ : |x - z| < δ := by
        calc |x - z| ≤ (2⁻¹ : ℝ) ^ n * len := hxz
          _ ≤ (2⁻¹ : ℝ) ^ N₀ * len := mul_le_mul_of_nonneg_right hn_ge_N₀ hlen.le
          _ < (δ / len) * len := mul_lt_mul_of_pos_right hN₀_lt hlen
          _ = δ := div_mul_cancel₀ δ hlen.ne'
      set R := min (2 * δ) (d - c)
      have hR_pos : 0 < R := lt_min (by positivity) hdc
      have hR_le : R ≤ d - c := min_le_right _ _
      have hdist_fine : ∀ y ∈ Icc u₁ u₂, |y - z| ≤ R := fun y hy ↦ by
        refine le_min ?_ ?_
        · have hyx : |y - x| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hy.2, hx.1],
            by linarith [hy.1, hx.2]⟩
          calc |y - z| = |(y - x) + (x - z)| := by ring_nf
            _ ≤ |y - x| + |x - z| := abs_add_le _ _
            _ ≤ δ + δ := add_le_add hyx hxz_lt_δ.le
            _ = 2 * δ := by ring
        · have hy_cd : y ∈ Icc c d := ⟨hcu₁.trans hy.1, hy.2.trans hu₂d⟩
          exact abs_sub_le_iff.mpr ⟨by linarith [hy_cd.2, hz_mem.1],
            by linarith [hy_cd.1, hz_mem.2]⟩
      have hlog_fine : (N₀ : ℝ) * Real.log 2 ≤ Real.log (Real.exp 1 * (d - c) / R) := by
        rcases Nat.eq_zero_or_pos N₀ with h0 | hpos
        · rw [h0, Nat.cast_zero, zero_mul]
          have h1 : 1 ≤ Real.exp 1 * ((d - c) / R) := by
            nlinarith [Real.one_le_exp zero_le_one, (one_le_div hR_pos).mpr hR_le]
          rw [mul_div_assoc]
          exact Real.log_nonneg h1
        · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          have hm := h_lt_N₀ m (by rw [hm_eq]; exact Nat.lt_succ_self m)
          have hm1 : (2⁻¹ : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          have h2δ_le : 2 * δ ≤ d - c := by
            have hδ_len : δ ≤ (2⁻¹ : ℝ) ^ m * len := (div_le_iff₀ hlen).mp hm
            have hδ_le_len : δ ≤ len := hδ_len.trans (mul_le_of_le_one_left hlen.le hm1)
            linarith [hlen2]
          have hR_eq : R = 2 * δ := min_eq_left h2δ_le
          have harg : Real.exp 1 * (d - c) / R = (Real.exp 1 / 2) * ((d - c) / δ) := by
            rw [hR_eq]; ring_nf
          rw [harg, Real.log_mul (by positivity) (div_pos hdc hδ_pos).ne',
            Real.log_div (Real.exp_pos 1).ne' two_ne_zero, Real.log_exp]
          have hlog2_lt1 : Real.log 2 < 1 :=
            (Real.log_lt_iff_lt_exp zero_lt_two).mpr Real.exp_one_gt_two
          linarith
      have htwN := tentWeight_le_exp_mul_rpow_q hp hp₀ hL hp_bounds hp_log hcu₁ hu₁₂ hu₂d
        hz_mem hR_pos hR_le hdist_fine hlog_fine
      have hN₀_rpow_q : (2⁻¹ : ℝ) ^ ((N₀ : ℝ) / q) ≤ 2 * (δ / (d - c)) ^ (1 / q) := by
        have hN₀_lt' : (2⁻¹ : ℝ) ^ N₀ ≤ 2 * (δ / (d - c)) := by
          calc (2⁻¹ : ℝ) ^ N₀ ≤ δ / len := hN₀_lt.le
            _ = 2 * (δ / (d - c)) := by rw [hlen2]; ring_nf
        have h_base : ((2⁻¹ : ℝ) ^ N₀) ^ (1 / q) ≤ (2 * (δ / (d - c))) ^ (1 / q) :=
          Real.rpow_le_rpow (by positivity) hN₀_lt' (by positivity)
        have hlhs : (2⁻¹ : ℝ) ^ ((N₀ : ℝ) / q) = ((2⁻¹ : ℝ) ^ N₀) ^ (1 / q) := by
          rw [← Real.rpow_natCast (2⁻¹ : ℝ) N₀, ← Real.rpow_mul (by positivity),
            mul_one_div]
        have hrhs : (2 * (δ / (d - c))) ^ (1 / q) =
            (2 : ℝ) ^ (1 / q) * (δ / (d - c)) ^ (1 / q) :=
          Real.mul_rpow zero_le_two (div_pos hδ_pos hdc).le
        have h2q : (2 : ℝ) ^ (1 / q) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / q) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one hq_pos |>.mpr hq_gt1.le)
            _ = 2 := Real.rpow_one 2
        calc (2⁻¹ : ℝ) ^ ((N₀ : ℝ) / q)
            = ((2⁻¹ : ℝ) ^ N₀) ^ (1 / q) := hlhs
          _ ≤ (2 * (δ / (d - c))) ^ (1 / q) := h_base
          _ = (2 : ℝ) ^ (1 / q) * (δ / (d - c)) ^ (1 / q) := hrhs
          _ ≤ 2 * (δ / (d - c)) ^ (1 / q) := mul_le_mul_of_nonneg_right h2q (by positivity)
      have hpz_pos : 0 < p z := hp₀_pos.trans_le (hp_bounds z hz_mem).1
      have hpz_le : p z ≤ M := (hp_bounds z hz_mem).2
      have hk_rpow : (2⁻¹ : ℝ) ^ ((k : ℝ) / p z) ≤ rM ^ k := by
        dsimp only [rM]
        rw [← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (1 / M)) k, ← Real.rpow_mul (by positivity),
          one_div_mul_eq_div]
        exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num)
          (div_le_div_of_nonneg_left (Nat.cast_nonneg k) hpz_pos hpz_le)
      have hsplit : tentWeight p c' len (k + N₀) rn =
          (2⁻¹ : ℝ) ^ ((N₀ : ℝ) / p z) * (2⁻¹ : ℝ) ^ ((k : ℝ) / p z) := by
        dsimp only [tentWeight, z]
        push_cast
        rw [add_comm (k : ℝ) (N₀ : ℝ), add_div, Real.rpow_add (by positivity)]
      calc tentWeight p c' len (k + N₀) rn * tri ((2 : ℝ) ^ (k + N₀) * (x - c') / len)
          ≤ tentWeight p c' len (k + N₀) rn * 1 :=
            mul_le_mul_of_nonneg_left (tri_le_one _) (tentWeight_nonneg _ _ _ _ _)
        _ = (2⁻¹ : ℝ) ^ ((N₀ : ℝ) / p z) * (2⁻¹ : ℝ) ^ ((k : ℝ) / p z) := by rw [mul_one, hsplit]
        _ ≤ (Real.exp L * (2⁻¹ : ℝ) ^ ((N₀ : ℝ) / q)) * rM ^ k :=
            mul_le_mul htwN hk_rpow (by positivity) (by positivity)
        _ ≤ (Real.exp L * (2 * (δ / (d - c)) ^ (1 / q))) * rM ^ k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN₀_rpow_q (Real.exp_pos L).le) (by positivity)
        _ = 2 * Real.exp L * (δ / (d - c)) ^ (1 / q) * rM ^ k := by ring
    · positivity
  have h_fine_sum : ∑' k : ℕ, |u (k + N₀) * (psi p c' d (k + N₀) u₂ - psi p c' d (k + N₀) u₁)| ≤
      (4 * Real.exp L * ∑' k : ℕ, rM ^ k) * ‖u‖ * (δ / (d - c)) ^ (1 / q) := by
    have hgeom : Summable (fun k : ℕ ↦
        4 * Real.exp L * ‖u‖ * (δ / (d - c)) ^ (1 / q) * rM ^ k) :=
      (summable_geometric_of_lt_one hrM_nn hrM_lt1).mul_left _
    have hsum_tail : Summable (fun k : ℕ ↦
        |u (k + N₀) * (psi p c' d (k + N₀) u₂ - psi p c' d (k + N₀) u₁)|) :=
      (summable_nat_add_iff N₀).mpr hsum_diff.abs
    have hpt_k : ∀ k : ℕ,
        |u (k + N₀) * (psi p c' d (k + N₀) u₂ - psi p c' d (k + N₀) u₁)| ≤
          4 * Real.exp L * ‖u‖ * (δ / (d - c)) ^ (1 / q) * rM ^ k := fun k ↦ by
      rw [abs_mul]
      have hun : |u (k + N₀)| ≤ ‖u‖ := by
        simpa [Real.norm_eq_abs] using u.toBCF.norm_coe_le_norm (k + N₀)
      have hpsi_diff : |psi p c' d (k + N₀) u₂ - psi p c' d (k + N₀) u₁| ≤
          4 * Real.exp L * (δ / (d - c)) ^ (1 / q) * rM ^ k := by
        calc |psi p c' d (k + N₀) u₂ - psi p c' d (k + N₀) u₁|
            ≤ |psi p c' d (k + N₀) u₂| + |psi p c' d (k + N₀) u₁| := abs_sub _ _
          _ = psi p c' d (k + N₀) u₂ + psi p c' d (k + N₀) u₁ := by
              rw [abs_of_nonneg (psi_nonneg _ _ _ _ _), abs_of_nonneg (psi_nonneg _ _ _ _ _)]
          _ ≤ 2 * Real.exp L * (δ / (d - c)) ^ (1 / q) * rM ^ k +
                2 * Real.exp L * (δ / (d - c)) ^ (1 / q) * rM ^ k :=
              add_le_add (h_fine_pt k u₂ (right_mem_Icc.mpr hu₁₂.le))
                (h_fine_pt k u₁ (left_mem_Icc.mpr hu₁₂.le))
          _ = 4 * Real.exp L * (δ / (d - c)) ^ (1 / q) * rM ^ k := by ring
      calc |u (k + N₀)| * |psi p c' d (k + N₀) u₂ - psi p c' d (k + N₀) u₁|
          ≤ ‖u‖ * (4 * Real.exp L * (δ / (d - c)) ^ (1 / q) * rM ^ k) :=
            mul_le_mul hun hpsi_diff (abs_nonneg _) (norm_nonneg u)
        _ = 4 * Real.exp L * ‖u‖ * (δ / (d - c)) ^ (1 / q) * rM ^ k := by ring
    calc ∑' k : ℕ, |u (k + N₀) * (psi p c' d (k + N₀) u₂ - psi p c' d (k + N₀) u₁)|
        ≤ ∑' k : ℕ, 4 * Real.exp L * ‖u‖ * (δ / (d - c)) ^ (1 / q) * rM ^ k :=
          Summable.tsum_le_tsum hpt_k hsum_tail hgeom
      _ = 4 * Real.exp L * ‖u‖ * (δ / (d - c)) ^ (1 / q) * ∑' k : ℕ, rM ^ k := tsum_mul_left
      _ = (4 * Real.exp L * ∑' k : ℕ, rM ^ k) * ‖u‖ * (δ / (d - c)) ^ (1 / q) := by ring
  calc |seriesVal p c' d u u₂ - seriesVal p c' d u u₁|
      = |(∑ n ∈ Finset.range N₀, u n * (psi p c' d n u₂ - psi p c' d n u₁)) +
          (∑' k : ℕ, u (k + N₀) * (psi p c' d (k + N₀) u₂ - psi p c' d (k + N₀) u₁))| := by
        rw [hdiff_tsum, ← hsum_diff.sum_add_tsum_nat_add N₀]
    _ ≤ |∑ n ∈ Finset.range N₀, u n * (psi p c' d n u₂ - psi p c' d n u₁)| +
          |∑' k : ℕ, u (k + N₀) * (psi p c' d (k + N₀) u₂ - psi p c' d (k + N₀) u₁)| :=
        abs_add_le _ _
    _ ≤ (∑ n ∈ Finset.range N₀, |u n * (psi p c' d n u₂ - psi p c' d n u₁)|) +
          (∑' k : ℕ, |u (k + N₀) * (psi p c' d (k + N₀) u₂ - psi p c' d (k + N₀) u₁)|) := by
        refine add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm ((summable_nat_add_iff N₀).mpr hsum_diff).norm
    _ ≤ (4 * Real.exp L / (r₀ - 1)) * ‖u‖ * (δ / (d - c)) ^ (1 / q) +
          (4 * Real.exp L * ∑' k : ℕ, rM ^ k) * ‖u‖ * (δ / (d - c)) ^ (1 / q) :=
        add_le_add h_coarse h_fine_sum
    _ = K₁ * ‖u‖ * (δ / (d - c)) ^ (1 / q) := by
        dsimp only [K₁]; ring

end

end VariableWiener
