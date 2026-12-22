module

public import PaperLib.NumberTheory.Zsqrtd.GaussianValuation
public import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder
public import PaperLib.RingTheory.EuclideanDomain.MinimalEuclideanFunction

/-!
# Gauss Nearest-Integer Division, Motzkin Bounds, and Norm-Euclidean Imaginary Orders

Building on `PaperLib.NumberTheory.Zsqrtd.GaussianValuation`,
`PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder`, and
`PaperLib.RingTheory.EuclideanDomain.MinimalEuclideanFunction`, this module develops:

1. **Gauss nearest-integer division and remainder bounds on `GaussianInt`**: rational rounding
   `GaussianInt.ratNint`, integer ratio rounding `GaussianInt.gaussRound`, the Gauss
   quotient `GaussianInt.gaussQuot` and remainder `GaussianInt.gaussRem`, left-scaling invariance,
   and sharp norm and $\ell_1$/$\ell_\infty$ remainder inequalities (including strict coordinate
   bounds when $(1 + i) \nmid b$).
2. **Euclidean function scaling and Motzkin bound on `GaussianInt`**: positive scalar and power
   stability of `EuclideanDomain.IsEuclideanFunction`, bridge from `EuclideanDomain`, and the
   Motzkin upper bound $\phi_{\mathbb{Z}[i]}(z) \le |\mathrm{Nm}(z)|$.
3. **Norm-Euclidean imaginary quadratic orders and `ℤ√d` UFD classification**: nearest-integer
   Euclidean division on `ℤ√d` ($-2 \le d < 0$, giving the exact characterization
   `UniqueFactorizationMonoid (ℤ√d) ↔ d = -1 ∨ d = -2` for $d < 0$), sequential nearest-integer
   division on `QuadraticAlgebra.OmegaOrder 1 d` ($-11 \le d < 0, d \equiv 1 \pmod 4$), and transfer
   to `QuadraticAlgebra.ImaginaryOrder 1 d` across $d \in \{-1, -2, -3, -7, -11\}$.

## Main declarations

- `GaussianInt.ratNint`, `GaussianInt.gaussRound`, `GaussianInt.gaussQuot`, `GaussianInt.gaussRem`,
  `GaussianInt.two_mul_norm_gaussRem_le`, `GaussianInt.norm_gaussRem_lt`,
  `GaussianInt.two_mul_linfNorm_gaussRem_le_l1Norm`, `GaussianInt.l1Norm_gaussRem_le_linfNorm`,
  `GaussianInt.two_mul_linfNorm_gaussRem_lt_l1Norm_of_not_one_add_i_dvd`,
  `GaussianInt.l1Norm_gaussRem_lt_linfNorm_of_not_one_add_i_dvd`.
- `EuclideanDomain.IsEuclideanFunction.smul_pos`, `EuclideanDomain.IsEuclideanFunction.pow_pos`,
  `EuclideanDomain.IsEuclideanFunction.of_euclideanDomain`,
  `GaussianInt.isEuclideanFunction_natAbs_norm`,
  `GaussianInt.minimalEuclideanFunction_le_natAbs_norm`.
- `Zsqrtd.nearestDiv`, `Zsqrtd.nearestMod`, `Zsqrtd.euclideanDomainOfGeNegTwo`,
  `Zsqrtd.uniqueFactorizationMonoid_of_ge_neg_two`, `Zsqrtd.uniqueFactorizationMonoid_iff_of_neg`,
  `QuadraticAlgebra.OmegaOrder.omegaDiv`, `QuadraticAlgebra.OmegaOrder.omegaMod`,
  `QuadraticAlgebra.OmegaOrder.euclideanDomainOfGeNegEleven`,
  `QuadraticAlgebra.ImaginaryOrder.euclideanDomainOfGeNegTwo`,
  `QuadraticAlgebra.ImaginaryOrder.euclideanDomainOfModFourEqOne`,
  `QuadraticAlgebra.ImaginaryOrder.uniqueFactorizationMonoid_of_mem_normEuclidean`.

## References

* Diego Munuera-Merayo, *On Mignotte Secret Sharing Schemes over Gaussian Integers*,
  arXiv:2104.06361 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GaussianInt

open Zsqrtd

/-! ### Gauss nearest-integer division and remainder bounds -/

/-- The nearest-integer rounding function $\lfloor x \rceil$ on $\mathbb{Q}$, breaking ties
$x - \lfloor x \rfloor = 1 / 2$ downward to $\lfloor x \rfloor$. -/
def ratNint (x : ℚ) : ℤ := if x - ⌊x⌋ ≤ 1 / 2 then ⌊x⌋ else ⌈x⌉

/-- Definitional formula for `GaussianInt.ratNint`. -/
theorem ratNint_def (x : ℚ) : ratNint x = if x - ⌊x⌋ ≤ 1 / 2 then ⌊x⌋ else ⌈x⌉ := rfl

/-- Nearest-integer rounding fixes every integer cast `(n : ℚ)`. -/
@[simp, grind =]
theorem ratNint_intCast (n : ℤ) : ratNint n = n := by
  rw [ratNint_def, Int.floor_intCast, sub_self]; norm_num

/-- Nearest-integer rounding of the rational ratio $m / n$ for integers $m, n \in \mathbb{Z}$
(breaking half-integer ties downward, and returning $0$ at $n = 0$). -/
def gaussRound (m n : ℤ) : ℤ :=
  if 0 ≤ n then (2 * m + n - 1) / (2 * n) else (-2 * m - n - 1) / (-2 * n)

/-- Definitional formula for `GaussianInt.gaussRound`. -/
theorem gaussRound_def (m n : ℤ) :
    gaussRound m n =
      if 0 ≤ n then (2 * m + n - 1) / (2 * n) else (-2 * m - n - 1) / (-2 * n) := rfl

/-- By totalized convention, `gaussRound m 0` equals $0$. -/
@[simp, grind =]
theorem gaussRound_zero_right (m : ℤ) : gaussRound m 0 = 0 := by simp [gaussRound_def]

/-- For $n > 0$, `gaussRound m n` equals $\lfloor m / n \rceil$ (`ratNint ((m : ℚ) / n)`). -/
private lemma gaussRound_eq_ratNint_div_of_pos (m : ℤ) {n : ℤ} (hn : 0 < n) :
    gaussRound m n = ratNint ((m : ℚ) / n) := by
  have h2n : (0 : ℤ) < 2 * n := by omega
  suffices hbounds :
      ratNint ((m : ℚ) / n) * (2 * n) ≤ 2 * m + n - 1 ∧
        2 * m + n - 1 < (ratNint ((m : ℚ) / n) + 1) * (2 * n) by
    have h1 := (Int.le_ediv_iff_mul_le h2n).mpr hbounds.1
    have h2 := (Int.ediv_lt_iff_lt_mul h2n).mpr hbounds.2
    rw [gaussRound_def, ite_eq_left hn.le]; omega
  rw [ratNint_def]
  have hn_q : (0 : ℚ) < n := by exact_mod_cast hn
  have hfl_le : ⌊(m : ℚ) / n⌋ * n ≤ m := by
    exact_mod_cast (le_div_iff₀ hn_q).mp (Int.floor_le ((m : ℚ) / n))
  have hlt_fl : m < (⌊(m : ℚ) / n⌋ + 1) * n := by
    exact_mod_cast (div_lt_iff₀ hn_q).mp (Int.lt_floor_add_one ((m : ℚ) / n))
  split_ifs with h
  · have h2 : 2 * m - 2 * (⌊(m : ℚ) / n⌋ * n) ≤ n := by
      have h' : (m : ℚ) ≤ (⌊(m : ℚ) / n⌋ + 1 / 2) * n :=
        (div_le_iff₀ hn_q).mp (by linarith [h])
      exact_mod_cast (by linarith : (2 : ℚ) * m - 2 * (⌊(m : ℚ) / n⌋ * n) ≤ n)
    exact ⟨by nlinarith, by nlinarith⟩
  · have h2 : n < 2 * m - 2 * (⌊(m : ℚ) / n⌋ * n) := by
      have h' : (⌊(m : ℚ) / n⌋ + 1 / 2) * n < (m : ℚ) :=
        (lt_div_iff₀ hn_q).mp (by linarith [h])
      exact_mod_cast (by linarith : (n : ℚ) < 2 * m - 2 * (⌊(m : ℚ) / n⌋ * n))
    have hceil : ⌈(m : ℚ) / n⌉ = ⌊(m : ℚ) / n⌋ + 1 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, by simpa using (Int.lt_floor_add_one ((m : ℚ) / n)).le⟩
      simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right]
      exact (lt_div_iff₀ hn_q).mpr (by exact_mod_cast (by omega : ⌊(m : ℚ) / n⌋ * n < m))
    rw [hceil]
    exact ⟨by nlinarith, by nlinarith⟩

/-- For every nonzero $n \in \mathbb{Z}$, `gaussRound m n` equals $\lfloor m / n \rceil$
(`ratNint ((m : ℚ) / n)`). -/
theorem gaussRound_eq_ratNint_div (m : ℤ) {n : ℤ} (hn : n ≠ 0) :
    gaussRound m n = ratNint ((m : ℚ) / n) := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have h1 : gaussRound m n = gaussRound (-m) (-n) := by
      rw [gaussRound_def, ite_eq_right (by omega), gaussRound_def, ite_eq_left (by omega)]; ring_nf
    rw [h1, gaussRound_eq_ratNint_div_of_pos (-m) (by omega)]
    congr 1; push_cast; rw [neg_div_neg_eq]
  · exact gaussRound_eq_ratNint_div_of_pos m hpos

/-- Scaling numerator and positive denominator by $c > 0$ leaves `gaussRound` unchanged. -/
theorem gaussRound_mul_right (m : ℤ) {n c : ℤ} (hn : 0 < n) (hc : 0 < c) :
    gaussRound (m * c) (n * c) = gaussRound m n := by
  rw [gaussRound_eq_ratNint_div (m * c) (mul_pos hn hc).ne', gaussRound_eq_ratNint_div m hn.ne']
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast; rw [mul_div_mul_right _ _ hc_ne]

/-- For $n > 0$, $2 |m - \mathrm{gaussRound}(m, n)\, n| \le n$. -/
theorem two_mul_abs_sub_gaussRound_mul_le (m : ℤ) {n : ℤ} (hn : 0 < n) :
    2 * |m - gaussRound m n * n| ≤ n := by
  have hgr : gaussRound m n = (2 * m + n - 1) / (2 * n) := by rw [gaussRound_def, ite_eq_left hn.le]
  have hle : gaussRound m n * (2 * n) ≤ 2 * m + n - 1 := by
    rw [hgr]; exact Int.ediv_mul_le (2 * m + n - 1) (by omega : 2 * n ≠ 0)
  have hlt : 2 * m + n - 1 < (gaussRound m n + 1) * (2 * n) := by
    rw [← Int.ediv_lt_iff_lt_mul (by omega : 0 < 2 * n), ← hgr]; exact lt_add_one _
  have hr1 : gaussRound m n * (2 * n) = 2 * (gaussRound m n * n) := by ring
  have hr2 : (gaussRound m n + 1) * (2 * n) = 2 * (gaussRound m n * n) + 2 * n := by ring
  rw [hr1] at hle; rw [hr2] at hlt
  simp only [abs_eq_max_neg]; omega

/-- For $n > 0$, $|m - \mathrm{gaussRound}(m, n)\, n| \le n / 2$. -/
theorem abs_sub_gaussRound_mul_le_ediv_two (m : ℤ) {n : ℤ} (hn : 0 < n) :
    |m - gaussRound m n * n| ≤ n / 2 := by
  have := two_mul_abs_sub_gaussRound_mul_le m hn; omega

/-- The Gauss quotient $q \in \mathbb{Z}[i]$ of $a, b \in \mathbb{Z}[i]$, obtained by rounding
$\mathrm{Re}(a \overline{b}) / \mathrm{Nm}(b)$ and $\mathrm{Im}(a \overline{b}) / \mathrm{Nm}(b)$
via `GaussianInt.gaussRound`. -/
def gaussQuot (a b : GaussianInt) : GaussianInt :=
  ⟨gaussRound (a * star b).re b.norm, gaussRound (a * star b).im b.norm⟩

/-- Definitional formula for `GaussianInt.gaussQuot`. -/
theorem gaussQuot_def (a b : GaussianInt) :
    gaussQuot a b = ⟨gaussRound (a * star b).re b.norm, gaussRound (a * star b).im b.norm⟩ := rfl

/-- The Gauss remainder $r = a - q b \in \mathbb{Z}[i]$ of $a, b \in \mathbb{Z}[i]$. -/
def gaussRem (a b : GaussianInt) : GaussianInt := a - gaussQuot a b * b

/-- Definitional formula for `GaussianInt.gaussRem`. -/
theorem gaussRem_def (a b : GaussianInt) : gaussRem a b = a - gaussQuot a b * b := rfl

/-- Dividing any Gaussian integer by $0$ yields Gauss quotient $0$. -/
@[simp, grind =]
theorem gaussQuot_zero_right (a : GaussianInt) : gaussQuot a 0 = 0 := by
  ext <;> simp [gaussQuot_def]

/-- Dividing any Gaussian integer $a$ by $0$ leaves Gauss remainder $a$. -/
@[simp, grind =]
theorem gaussRem_zero_right (a : GaussianInt) : gaussRem a 0 = a := by simp [gaussRem_def]

/-- Dividing $0$ by any Gaussian integer $b$ yields Gauss quotient $0$. -/
@[simp, grind =]
theorem gaussQuot_zero_left (b : GaussianInt) : gaussQuot 0 b = 0 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hbn : 0 < b.norm := norm_pos.mpr hb
    have h0 : gaussRound 0 b.norm = 0 := by
      rw [gaussRound_eq_ratNint_div 0 hbn.ne', Int.cast_zero, zero_div]; exact ratNint_intCast 0
    ext <;> simp [gaussQuot_def, h0]

/-- Dividing $0$ by any Gaussian integer $b$ leaves Gauss remainder $0$. -/
@[simp, grind =]
theorem gaussRem_zero_left (b : GaussianInt) : gaussRem 0 b = 0 := by simp [gaussRem_def]

/-- Multiplying the Gauss quotient by $b$ and adding the Gauss remainder recovers $a$. -/
@[simp, grind =]
theorem gaussQuot_mul_add_gaussRem (a b : GaussianInt) :
    gaussQuot a b * b + gaussRem a b = a := by simp [gaussRem_def]

private lemma two_mul_abs_gaussRem_mul_star_le_norm (a : GaussianInt) {b : GaussianInt}
    (hb : b ≠ 0) :
    2 * |(gaussRem a b * star b).re| ≤ b.norm ∧ 2 * |(gaussRem a b * star b).im| ≤ b.norm := by
  have hmul : gaussRem a b * star b = a * star b - gaussQuot a b * (b.norm : GaussianInt) := by
    rw [gaussRem_def, sub_mul, mul_assoc, ← Zsqrtd.norm_eq_mul_conj]
  have hre : (gaussRem a b * star b).re =
      (a * star b).re - gaussRound (a * star b).re b.norm * b.norm := by
    rw [hmul]; simp [gaussQuot_def]
  have him : (gaussRem a b * star b).im =
      (a * star b).im - gaussRound (a * star b).im b.norm * b.norm := by
    rw [hmul]; simp [gaussQuot_def]
  rw [hre, him]
  exact ⟨two_mul_abs_sub_gaussRound_mul_le _ (norm_pos.mpr hb),
    two_mul_abs_sub_gaussRound_mul_le _ (norm_pos.mpr hb)⟩

private lemma two_mul_abs_gaussRem_mul_star_le_norm_sub_one (a : GaussianInt) {b : GaussianInt}
    (hb : b ≠ 0) (hndvd : ¬ (⟨1, 1⟩ : GaussianInt) ∣ b) :
    2 * |(gaussRem a b * star b).re| ≤ b.norm - 1 ∧
      2 * |(gaussRem a b * star b).im| ≤ b.norm - 1 := by
  obtain ⟨hre, him⟩ := two_mul_abs_gaussRem_mul_star_le_norm a hb
  obtain ⟨k, hk⟩ := (not_one_add_i_dvd_iff_odd_norm b).mp hndvd
  omega

private lemma mul_gaussRem_mul_star_eq_norm_mul_gaussRem (a b : GaussianInt) :
    b * (gaussRem a b * star b) = (b.norm : GaussianInt) * gaussRem a b := by
  calc b * (gaussRem a b * star b) = (b * star b) * gaussRem a b := by ring
    _ = (b.norm : GaussianInt) * gaussRem a b := by rw [← Zsqrtd.norm_eq_mul_conj]

private lemma norm_mul_re_gaussRem (a b : GaussianInt) :
    b.norm * (gaussRem a b).re =
      b.re * (gaussRem a b * star b).re - b.im * (gaussRem a b * star b).im := by
  simpa [sub_eq_add_neg] using
    congrArg Zsqrtd.re (mul_gaussRem_mul_star_eq_norm_mul_gaussRem a b).symm

private lemma norm_mul_im_gaussRem (a b : GaussianInt) :
    b.norm * (gaussRem a b).im =
      b.re * (gaussRem a b * star b).im + b.im * (gaussRem a b * star b).re := by
  simpa [add_comm] using congrArg Zsqrtd.im (mul_gaussRem_mul_star_eq_norm_mul_gaussRem a b).symm

/-- For any $a, b \in \mathbb{Z}[i]$ with $b \ne 0$,
$2\,\mathrm{Nm}(\mathrm{gaussRem}(a, b)) \le \mathrm{Nm}(b)$. -/
theorem two_mul_norm_gaussRem_le (a : GaussianInt) {b : GaussianInt} (hb : b ≠ 0) :
    2 * (gaussRem a b).norm ≤ b.norm := by
  have hbn : 0 < b.norm := norm_pos.mpr hb
  obtain ⟨hre, him⟩ := two_mul_abs_gaussRem_mul_star_le_norm a hb
  set e₀ := (gaussRem a b * star b).re
  set e₁ := (gaussRem a b * star b).im
  have hsq : ∀ e : ℤ, 2 * |e| ≤ b.norm → 4 * (e * e) ≤ b.norm * b.norm := fun e he ↦ by
    nlinarith [sq_abs e, sq e, abs_nonneg e]
  have hsq₀ := hsq e₀ hre
  have hsq₁ := hsq e₁ him
  have hnorm_prod : (gaussRem a b * star b).norm = (gaussRem a b).norm * b.norm := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj]
  have hnorm_def : (gaussRem a b * star b).norm = e₀ * e₀ + e₁ * e₁ := by
    rw [Zsqrtd.norm_def]; ring
  nlinarith

/-- For any $a, b \in \mathbb{Z}[i]$ with $b \ne 0$,
$\mathrm{Nm}(\mathrm{gaussRem}(a, b)) < \mathrm{Nm}(b)$. -/
theorem norm_gaussRem_lt (a : GaussianInt) {b : GaussianInt} (hb : b ≠ 0) :
    (gaussRem a b).norm < b.norm := by
  have := norm_pos.mpr hb; have := two_mul_norm_gaussRem_le a hb
  have := norm_nonneg (gaussRem a b); omega

/-- Multiplying $a$ and $b$ on the left by $z \ne 0$ leaves `gaussQuot` unchanged. -/
theorem gaussQuot_mul_left {z : GaussianInt} (hz : z ≠ 0) (a b : GaussianInt) :
    gaussQuot (z * a) (z * b) = gaussQuot a b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hzn : 0 < z.norm := norm_pos.mpr hz
    have hbn : 0 < b.norm := norm_pos.mpr hb
    have hprod : z * a * star (z * b) = a * star b * (z.norm : GaussianInt) := by
      calc z * a * star (z * b) = a * star b * (z * star z) := by simp only [star_mul]; ring
        _ = a * star b * (z.norm : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj]
    have hre : (z * a * star (z * b)).re = (a * star b).re * z.norm := by rw [hprod]; simp
    have him : (z * a * star (z * b)).im = (a * star b).im * z.norm := by rw [hprod]; simp
    have hnorm : (z * b).norm = b.norm * z.norm := by rw [Zsqrtd.norm_mul, mul_comm]
    rw [gaussQuot_def, gaussQuot_def, hre, him, hnorm,
      gaussRound_mul_right _ hbn hzn, gaussRound_mul_right _ hbn hzn]

/-- Multiplying $a$ and $b$ on the left by $z \ne 0$ scales `gaussRem` by $z$. -/
theorem gaussRem_mul_left {z : GaussianInt} (hz : z ≠ 0) (a b : GaussianInt) :
    gaussRem (z * a) (z * b) = z * gaussRem a b := by
  rw [gaussRem_def, gaussQuot_mul_left hz, gaussRem_def]; ring

/-- Characterization of `(gaussQuot (z * a) (z * b), gaussRem (z * a) (z * b))` for $z \ne 0$. -/
theorem gaussQuot_and_gaussRem_mul_left_iff {z : GaussianInt} (hz : z ≠ 0)
    (a b q r : GaussianInt) :
    (gaussQuot (z * a) (z * b) = q ∧ gaussRem (z * a) (z * b) = z * r) ↔
      (gaussQuot a b = q ∧ gaussRem a b = r) := by
  rw [gaussQuot_mul_left hz, gaussRem_mul_left hz, mul_right_inj' hz]

private lemma abs_add_add_abs_sub_eq_two_mul_linfNorm (b : GaussianInt) :
    |b.re + b.im| + |b.re - b.im| = 2 * linfNorm b := by
  simp only [linfNorm_def, abs_eq_max_neg]; omega

private lemma two_mul_abs_mul_le_of_mul_eq {n w u v e₀ e₁ M : ℤ} (hn : 0 < n)
    (hid : n * w = u * e₀ + v * e₁) (he₀ : 2 * |e₀| ≤ M) (he₁ : 2 * |e₁| ≤ M) :
    2 * |w| * n ≤ (|u| + |v|) * M := by
  calc 2 * |w| * n = 2 * (|n| * |w|) := by rw [abs_of_pos hn]; ring
    _ = 2 * |n * w| := by rw [abs_mul]
    _ = 2 * |u * e₀ + v * e₁| := by rw [hid]
    _ ≤ 2 * (|u * e₀| + |v * e₁|) := by have := abs_add_le (u * e₀) (v * e₁); omega
    _ = |u| * (2 * |e₀|) + |v| * (2 * |e₁|) := by rw [abs_mul, abs_mul]; ring
    _ ≤ |u| * M + |v| * M := add_le_add (mul_le_mul_of_nonneg_left he₀ (abs_nonneg u))
        (mul_le_mul_of_nonneg_left he₁ (abs_nonneg v))
    _ = (|u| + |v|) * M := by ring

private lemma two_mul_linfNorm_gaussRem_mul_norm_le {a b : GaussianInt} {M : ℤ} (hb : b ≠ 0)
    (he : 2 * |(gaussRem a b * star b).re| ≤ M ∧ 2 * |(gaussRem a b * star b).im| ≤ M) :
    2 * linfNorm (gaussRem a b) * b.norm ≤ l1Norm b * M := by
  have hbn : 0 < b.norm := norm_pos.mpr hb
  have hre_id : b.norm * (gaussRem a b).re =
      b.re * (gaussRem a b * star b).re + (-b.im) * (gaussRem a b * star b).im := by
    rw [norm_mul_re_gaussRem]; ring
  have hre := two_mul_abs_mul_le_of_mul_eq hbn hre_id he.1 he.2
  have him := two_mul_abs_mul_le_of_mul_eq hbn (norm_mul_im_gaussRem a b) he.2 he.1
  rw [abs_neg, ← l1Norm_def] at hre
  rw [← l1Norm_def] at him
  rw [linfNorm_def]
  rcases max_cases |(gaussRem a b).re| |(gaussRem a b).im| with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] <;> assumption

private lemma l1Norm_gaussRem_mul_norm_le {a b : GaussianInt} {M : ℤ} (hb : b ≠ 0)
    (he : 2 * |(gaussRem a b * star b).re| ≤ M ∧ 2 * |(gaussRem a b * star b).im| ≤ M) :
    l1Norm (gaussRem a b) * b.norm ≤ linfNorm b * M := by
  have hbn : 0 < b.norm := norm_pos.mpr hb
  have hadd_id : b.norm * ((gaussRem a b).re + (gaussRem a b).im) =
      (b.re + b.im) * (gaussRem a b * star b).re +
        (b.re - b.im) * (gaussRem a b * star b).im := by
    rw [mul_add, norm_mul_re_gaussRem, norm_mul_im_gaussRem]; ring
  have hsub_id : b.norm * ((gaussRem a b).re - (gaussRem a b).im) =
      (b.re - b.im) * (gaussRem a b * star b).re +
        -(b.re + b.im) * (gaussRem a b * star b).im := by
    rw [mul_sub, norm_mul_re_gaussRem, norm_mul_im_gaussRem]; ring
  have hsum := two_mul_abs_mul_le_of_mul_eq hbn hadd_id he.1 he.2
  have hdiff := two_mul_abs_mul_le_of_mul_eq hbn hsub_id he.1 he.2
  rw [abs_add_add_abs_sub_eq_two_mul_linfNorm] at hsum
  rw [abs_neg, add_comm |b.re - b.im|, abs_add_add_abs_sub_eq_two_mul_linfNorm] at hdiff
  have hl1 : l1Norm (gaussRem a b) =
      max |(gaussRem a b).re + (gaussRem a b).im| |(gaussRem a b).re - (gaussRem a b).im| := by
    simp only [l1Norm_def, abs_eq_max_neg]; omega
  rw [hl1]
  rcases max_cases |(gaussRem a b).re + (gaussRem a b).im|
      |(gaussRem a b).re - (gaussRem a b).im| with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] <;> nlinarith

/-- For any $a, b \in \mathbb{Z}[i]$ with $b \ne 0$,
$2 \ell_\infty(\mathrm{gaussRem}(a, b)) \le \ell_1(b)$. -/
theorem two_mul_linfNorm_gaussRem_le_l1Norm (a : GaussianInt) {b : GaussianInt} (hb : b ≠ 0) :
    2 * linfNorm (gaussRem a b) ≤ l1Norm b :=
  le_of_mul_le_mul_right
    (two_mul_linfNorm_gaussRem_mul_norm_le hb (two_mul_abs_gaussRem_mul_star_le_norm a hb))
    (norm_pos.mpr hb)

/-- For any $a, b \in \mathbb{Z}[i]$ with $b \ne 0$,
$\ell_1(\mathrm{gaussRem}(a, b)) \le \ell_\infty(b)$. -/
theorem l1Norm_gaussRem_le_linfNorm (a : GaussianInt) {b : GaussianInt} (hb : b ≠ 0) :
    l1Norm (gaussRem a b) ≤ linfNorm b :=
  le_of_mul_le_mul_right
    (l1Norm_gaussRem_mul_norm_le hb (two_mul_abs_gaussRem_mul_star_le_norm a hb))
    (norm_pos.mpr hb)

/-- When $b \ne 0$ and $(1 + i) \nmid b$,
$2 \ell_\infty(\mathrm{gaussRem}(a, b)) < \ell_1(b)$. -/
theorem two_mul_linfNorm_gaussRem_lt_l1Norm_of_not_one_add_i_dvd (a : GaussianInt)
    {b : GaussianInt} (hb : b ≠ 0) (hndvd : ¬ (⟨1, 1⟩ : GaussianInt) ∣ b) :
    2 * linfNorm (gaussRem a b) < l1Norm b := by
  have hle := two_mul_linfNorm_gaussRem_mul_norm_le hb
    (two_mul_abs_gaussRem_mul_star_le_norm_sub_one a hb hndvd)
  have hbn : 0 < b.norm := norm_pos.mpr hb
  have hl1 : 0 < l1Norm b := l1Norm_pos.mpr hb
  nlinarith

/-- When $b \ne 0$ and $(1 + i) \nmid b$,
$\ell_1(\mathrm{gaussRem}(a, b)) < \ell_\infty(b)$. -/
theorem l1Norm_gaussRem_lt_linfNorm_of_not_one_add_i_dvd (a : GaussianInt)
    {b : GaussianInt} (hb : b ≠ 0) (hndvd : ¬ (⟨1, 1⟩ : GaussianInt) ∣ b) :
    l1Norm (gaussRem a b) < linfNorm b := by
  have hle := l1Norm_gaussRem_mul_norm_le hb
    (two_mul_abs_gaussRem_mul_star_le_norm_sub_one a hb hndvd)
  have hbn : 0 < b.norm := norm_pos.mpr hb
  have hlinf : 0 < linfNorm b := linfNorm_pos.mpr hb
  nlinarith

end GaussianInt

/-! ### Euclidean function scaling and Motzkin bound on `GaussianInt` -/

namespace EuclideanDomain

section Scaling

variable {R : Type*} [CommRing R]

/-- Scaling a Euclidean function $f : R \to \mathbb{N}$ by $k > 0$ yields a Euclidean function. -/
theorem IsEuclideanFunction.smul_pos {f : R → ℕ} (hf : IsEuclideanFunction f) {k : ℕ}
    (hk : 0 < k) : IsEuclideanFunction (fun x ↦ k * f x) :=
  hf.of_strictMono_comp fun _ _ hlt ↦ Nat.mul_lt_mul_of_pos_left hlt hk

/-- Raising a Euclidean function $f : R \to \mathbb{N}$ to a power $k > 0$ yields a Euclidean
function. -/
theorem IsEuclideanFunction.pow_pos {f : R → ℕ} (hf : IsEuclideanFunction f) {k : ℕ}
    (hk : 0 < k) : IsEuclideanFunction (fun x ↦ f x ^ k) :=
  hf.of_strictMono_comp (Nat.pow_left_strictMono hk.ne')

end Scaling

/-- In any `EuclideanDomain` $D$, a map $f : D \to \mathbb{N}$ satisfying $f(a \bmod b) < f(b)$ for
all $b \ne 0$ is a Euclidean function on $D$. -/
theorem IsEuclideanFunction.of_euclideanDomain {D : Type*} [EuclideanDomain D] {f : D → ℕ}
    (hf : ∀ a b : D, b ≠ 0 → f (a % b) < f b) : IsEuclideanFunction f := by
  rw [isEuclideanFunction_iff_forall]
  intro a b hb
  refine ⟨a / b, a % b, ?_, Or.inr (hf a b hb)⟩
  rw [mul_comm, EuclideanDomain.div_add_mod]

end EuclideanDomain

namespace GaussianInt

open EuclideanDomain

/-- The algebraic norm $z \mapsto |\mathrm{Nm}(z)|$ is a Euclidean function on $\mathbb{Z}[i]$. -/
theorem isEuclideanFunction_natAbs_norm :
    IsEuclideanFunction (fun z : GaussianInt ↦ z.norm.natAbs) :=
  IsEuclideanFunction.of_euclideanDomain fun a _ hb ↦ natAbs_norm_mod_lt a hb

/-- For $k > 0$, $z \mapsto k |\mathrm{Nm}(z)|$ is a Euclidean function on $\mathbb{Z}[i]$. -/
theorem isEuclideanFunction_mul_natAbs_norm {k : ℕ} (hk : 0 < k) :
    IsEuclideanFunction (fun z : GaussianInt ↦ k * z.norm.natAbs) :=
  isEuclideanFunction_natAbs_norm.smul_pos hk

/-- For $k > 0$, $z \mapsto |\mathrm{Nm}(z)|^k$ is a Euclidean function on $\mathbb{Z}[i]$. -/
theorem isEuclideanFunction_natAbs_norm_pow {k : ℕ} (hk : 0 < k) :
    IsEuclideanFunction (fun z : GaussianInt ↦ z.norm.natAbs ^ k) :=
  isEuclideanFunction_natAbs_norm.pow_pos hk

/-- Positive witness for `IsEuclideanFunction` on $\mathbb{Z}[i]$. -/
theorem exists_isEuclideanFunction : ∃ f : GaussianInt → ℕ, IsEuclideanFunction f :=
  ⟨fun z ↦ z.norm.natAbs, isEuclideanFunction_natAbs_norm⟩

/-- The constant-zero function on $\mathbb{Z}[i]$ is not a Euclidean function. -/
theorem not_isEuclideanFunction_const_zero : ¬ IsEuclideanFunction (fun _ : GaussianInt ↦ 0) := by
  rw [isEuclideanFunction_const_zero_iff]
  intro h
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide) 2).mpr (h 2 (by decide))
  revert hn; decide

/-- Negative witness for `IsEuclideanFunction` on $\mathbb{Z}[i]$. -/
theorem exists_not_isEuclideanFunction : ∃ f : GaussianInt → ℕ, ¬ IsEuclideanFunction f :=
  ⟨fun _ ↦ 0, not_isEuclideanFunction_const_zero⟩

/-- Motzkin bound $\phi_{\mathbb{Z}[i]}(z) \le |\mathrm{Nm}(z)|$ on $\mathbb{Z}[i]$. -/
theorem minimalEuclideanFunction_le_natAbs_norm (z : GaussianInt) :
    minimalEuclideanFunction GaussianInt z ≤ z.norm.natAbs :=
  minimalEuclideanFunction_le isEuclideanFunction_natAbs_norm z

end GaussianInt

/-! ### Norm-Euclidean imaginary quadratic orders and `ℤ√d` UFD classification -/

section NormEuclideanImaginaryOrders

private lemma int_sub_two_mul_ediv_sq_le {b n : ℤ} (hn : 0 < n) :
    (b - 2 * n * ((b + n) / (2 * n))) ^ 2 ≤ n ^ 2 := by
  have h1 := Int.emod_nonneg (b + n) (by omega : 2 * n ≠ 0)
  have h2 := Int.emod_lt_of_pos (b + n) (by omega : 0 < 2 * n)
  rw [Int.emod_def] at h1 h2; nlinarith

private lemma not_natAbs_mul_lt {a b : ℤ} (hb : 0 < b) : ¬ (a * b).natAbs < a.natAbs := by
  rw [not_lt, Int.natAbs_mul]; exact Nat.le_mul_of_pos_right _ (by omega)

namespace Zsqrtd

/-- Nearest-integer Euclidean quotient in $\mathbb{Z}[\sqrt{d}]$ for negative radicands $d < 0$,
obtained by rounding the coordinates of $x \overline{y} / N(y)$ to the nearest integer. -/
def nearestDiv {d : ℤ} (x y : ℤ√d) : ℤ√d :=
  if y = 0 then 0
  else
    let n := y.norm; let w := x * star y
    ⟨(2 * w.re + n) / (2 * n), (2 * w.im + n) / (2 * n)⟩

/-- Definitional formula for `Zsqrtd.nearestDiv`. -/
theorem nearestDiv_def {d : ℤ} (x y : ℤ√d) :
    nearestDiv x y =
      if y = 0 then 0
      else
        let n := y.norm; let w := x * star y
        ⟨(2 * w.re + n) / (2 * n), (2 * w.im + n) / (2 * n)⟩ := rfl

/-- Dividing any element of $\mathbb{Z}[\sqrt{d}]$ by $0$ yields nearest-integer quotient $0$. -/
@[simp, grind =]
theorem nearestDiv_zero {d : ℤ} (x : ℤ√d) : nearestDiv x 0 = 0 := by simp [nearestDiv_def]

/-- Coordinate formula for `Zsqrtd.nearestDiv x y` when $y \ne 0$. -/
@[simp]
theorem nearestDiv_of_ne_zero {d : ℤ} (x : ℤ√d) {y : ℤ√d} (hy : y ≠ 0) :
    nearestDiv x y =
      ⟨(2 * (x * star y).re + y.norm) / (2 * y.norm),
        (2 * (x * star y).im + y.norm) / (2 * y.norm)⟩ := by simp [nearestDiv_def, hy]

/-- Nearest-integer Euclidean remainder $x - y \cdot \mathrm{nearestDiv}(x, y)$ in
$\mathbb{Z}[\sqrt{d}]$ for negative radicands $d < 0$. -/
def nearestMod {d : ℤ} (x y : ℤ√d) : ℤ√d := x - y * nearestDiv x y

/-- Definitional formula for `Zsqrtd.nearestMod`. -/
theorem nearestMod_def {d : ℤ} (x y : ℤ√d) : nearestMod x y = x - y * nearestDiv x y := rfl

/-- Dividing $x \in \mathbb{Z}[\sqrt{d}]$ by $0$ leaves nearest-integer remainder $x$. -/
@[simp, grind =]
theorem nearestMod_zero {d : ℤ} (x : ℤ√d) : nearestMod x 0 = x := by simp [nearestMod_def]

/-- Euclidean division identity $y \cdot \mathrm{nearestDiv}(x, y) + \mathrm{nearestMod}(x, y) = x$
in $\mathbb{Z}[\sqrt{d}]$. -/
@[simp, grind =]
theorem mul_nearestDiv_add_nearestMod {d : ℤ} (x y : ℤ√d) :
    y * nearestDiv x y + nearestMod x y = x := by simp [nearestMod_def]

/-- Coordinate expansion of `nearestMod x y * star y` in $\mathbb{Z}[\sqrt{d}]$. -/
theorem nearestMod_mul_star_eq {d : ℤ} (x y : ℤ√d) :
    nearestMod x y * star y =
      ⟨(x * star y).re - y.norm * (nearestDiv x y).re,
        (x * star y).im - y.norm * (nearestDiv x y).im⟩ := by
  have hys : y * nearestDiv x y * star y = (y * star y) * nearestDiv x y := by ring
  rw [nearestMod_def, sub_mul, hys, ← Zsqrtd.norm_eq_mul_conj]; ext <;> simp

/-- For $-2 \le d < 0$, `nearestMod x y` has strictly smaller norm than any nonzero divisor $y$. -/
theorem norm_nearestMod_lt {d : ℤ} (hd2 : -2 ≤ d) (hd0 : d < 0) (x : ℤ√d) {y : ℤ√d} (hy : y ≠ 0) :
    (nearestMod x y).norm < y.norm := by
  have hn : 0 < y.norm := (PaperLib.Zsqrtd.norm_pos_iff_of_neg hd0 y).mpr hy
  let w := x * star y; let r := nearestMod x y * star y
  have hr : r = ⟨w.re - y.norm * (nearestDiv x y).re, w.im - y.norm * (nearestDiv x y).im⟩ :=
    nearestMod_mul_star_eq x y
  have hre_le : (2 * r.re) ^ 2 ≤ y.norm ^ 2 := by
    rw [hr, nearestDiv_of_ne_zero x hy]; simp only [mul_sub, ← mul_assoc]
    exact int_sub_two_mul_ediv_sq_le (b := 2 * w.re) hn
  have him_le : (2 * r.im) ^ 2 ≤ y.norm ^ 2 := by
    rw [hr, nearestDiv_of_ne_zero x hy]; simp only [mul_sub, ← mul_assoc]
    exact int_sub_two_mul_ediv_sq_le (b := 2 * w.im) hn
  have hnorm_r : r.norm = (nearestMod x y).norm * y.norm := by
    simp [r, Zsqrtd.norm_mul, Zsqrtd.norm_conj]
  have h4 : 4 * r.norm = (2 * r.re) ^ 2 + (-d) * (2 * r.im) ^ 2 := by rw [Zsqrtd.norm_def]; ring
  nlinarith

/-- For $-2 \le d < 0$ ($d \in \{-1, -2\}$), $\mathbb{Z}[\sqrt{d}]$ is a Euclidean domain with
respect to the algebraic norm. -/
@[instance_reducible]
def euclideanDomainOfGeNegTwo {d : ℤ} (hd2 : -2 ≤ d) (hd0 : d < 0) : EuclideanDomain (ℤ√d) where
  quotient := nearestDiv
  quotient_zero := nearestDiv_zero
  remainder := nearestMod
  quotient_mul_add_remainder_eq := mul_nearestDiv_add_nearestMod
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := InvImage.wf (fun a : ℤ√d ↦ a.norm.natAbs) WellFoundedRelation.wf
  remainder_lt a _ hb := Int.natAbs_lt_natAbs_of_nonneg_of_lt
    (Zsqrtd.norm_nonneg hd0.le _) (norm_nearestMod_lt hd2 hd0 a hb)
  mul_left_not_lt a b hb := by
    rw [Zsqrtd.norm_mul]
    exact not_natAbs_mul_lt ((PaperLib.Zsqrtd.norm_pos_iff_of_neg hd0 b).mpr hb)

/-- For $-2 \le d < 0$ ($d \in \{-1, -2\}$), $\mathbb{Z}[\sqrt{d}]$ is a UFD. -/
theorem uniqueFactorizationMonoid_of_ge_neg_two {d : ℤ} (hd2 : -2 ≤ d) (hd0 : d < 0) :
    UniqueFactorizationMonoid (ℤ√d) :=
  let _ : EuclideanDomain (ℤ√d) := euclideanDomainOfGeNegTwo hd2 hd0
  inferInstance

/-- Exact UFD classification for $\mathbb{Z}[\sqrt{d}]$ ($d < 0$): `UniqueFactorizationMonoid (ℤ√d)`
holds if and only if $d = -1$ or $d = -2$. -/
theorem uniqueFactorizationMonoid_iff_of_neg {d : ℤ} (hd : d < 0) :
    UniqueFactorizationMonoid (ℤ√d) ↔ d = -1 ∨ d = -2 :=
  ⟨fun h ↦ by
    by_contra! hne
    exact PaperLib.Zsqrtd.not_uniqueFactorizationMonoid_of_lt_neg_two (by omega) h,
    by rintro (rfl | rfl) <;> exact uniqueFactorizationMonoid_of_ge_neg_two (by omega) hd⟩

end Zsqrtd

namespace QuadraticAlgebra.OmegaOrder

open PaperLib.QuadraticAlgebra (OmegaOrder)

/-- Sequential nearest-integer Euclidean quotient in `OmegaOrder 1 d` for $-11 \le d < 0$ with
$d \equiv 1 \pmod 4$. -/
def omegaDiv {d : ℤ} (x y : OmegaOrder 1 d) : OmegaOrder 1 d :=
  if y = 0 then 0
  else
    let n := y.norm; let w := x * star y
    let qim := (2 * w.im + n) / (2 * n); let rim := w.im - n * qim
    ⟨(2 * w.re + rim + n) / (2 * n), qim⟩

/-- Definitional formula for `QuadraticAlgebra.OmegaOrder.omegaDiv`. -/
theorem omegaDiv_def {d : ℤ} (x y : OmegaOrder 1 d) :
    omegaDiv x y =
      if y = 0 then 0
      else
        let n := y.norm; let w := x * star y
        let qim := (2 * w.im + n) / (2 * n); let rim := w.im - n * qim
        ⟨(2 * w.re + rim + n) / (2 * n), qim⟩ := rfl

/-- Dividing any element of `OmegaOrder 1 d` by $0$ yields sequential quotient $0$. -/
@[simp, grind =]
theorem omegaDiv_zero {d : ℤ} (x : OmegaOrder 1 d) : omegaDiv x 0 = 0 := by simp [omegaDiv_def]

/-- Coordinate formula for `QuadraticAlgebra.OmegaOrder.omegaDiv x y` when $y \ne 0$. -/
@[simp]
theorem omegaDiv_of_ne_zero {d : ℤ} (x : OmegaOrder 1 d) {y : OmegaOrder 1 d} (hy : y ≠ 0) :
    omegaDiv x y =
      let n := y.norm; let w := x * star y
      ⟨(2 * w.re + (w.im - n * ((2 * w.im + n) / (2 * n))) + n) / (2 * n),
        (2 * w.im + n) / (2 * n)⟩ := by simp [omegaDiv_def, hy]

/-- Sequential nearest-integer Euclidean remainder $x - y \cdot \mathrm{omegaDiv}(x, y)$ in
`OmegaOrder 1 d`. -/
def omegaMod {d : ℤ} (x y : OmegaOrder 1 d) : OmegaOrder 1 d := x - y * omegaDiv x y

/-- Definitional formula for `QuadraticAlgebra.OmegaOrder.omegaMod`. -/
theorem omegaMod_def {d : ℤ} (x y : OmegaOrder 1 d) : omegaMod x y = x - y * omegaDiv x y := rfl

/-- Dividing $x \in \mathrm{OmegaOrder}\,1\,d$ by $0$ leaves sequential remainder $x$. -/
@[simp, grind =]
theorem omegaMod_zero {d : ℤ} (x : OmegaOrder 1 d) : omegaMod x 0 = x := by simp [omegaMod_def]

/-- Euclidean division identity $y \cdot \mathrm{omegaDiv}(x, y) + \mathrm{omegaMod}(x, y) = x$ in
`OmegaOrder 1 d`. -/
@[simp, grind =]
theorem mul_omegaDiv_add_omegaMod {d : ℤ} (x y : OmegaOrder 1 d) :
    y * omegaDiv x y + omegaMod x y = x := by simp [omegaMod_def]

/-- Coordinate expansion of `omegaMod x y * star y` in `OmegaOrder 1 d`. -/
theorem omegaMod_mul_star_eq {d : ℤ} (x y : OmegaOrder 1 d) :
    omegaMod x y * star y =
      ⟨(x * star y).re - y.norm * (omegaDiv x y).re,
        (x * star y).im - y.norm * (omegaDiv x y).im⟩ := by
  have hys : y * omegaDiv x y * star y = (y * star y) * omegaDiv x y := by ring
  rw [omegaMod_def, sub_mul, hys, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]; ext <;> simp

private lemma discr_one_neg {d : ℤ} (hd0 : d < 0) (hd : d % 4 = 1) :
    QuadraticAlgebra.discr (1 ^ 2 * ((d - 1) / 4)) 1 < 0 := by
  rw [PaperLib.QuadraticAlgebra.OmegaOrder.discr_eq hd]; omega

/-- For $-11 \le d < 0$ with $d \equiv 1 \pmod 4$, `omegaMod x y` has strictly smaller norm than
any nonzero divisor $y$. -/
theorem norm_omegaMod_lt {d : ℤ} (hd11 : -11 ≤ d) (hd0 : d < 0) (hd : d % 4 = 1)
    (x : OmegaOrder 1 d) {y : OmegaOrder 1 d} (hy : y ≠ 0) :
    (omegaMod x y).norm < y.norm := by
  have hdiscr := discr_one_neg hd0 hd
  have hn : 0 < y.norm := (PaperLib.QuadraticAlgebra.norm_pos_iff_of_discr_neg hdiscr y).mpr hy
  let w := x * star y; let r := omegaMod x y * star y
  have hr : r = ⟨w.re - y.norm * (omegaDiv x y).re, w.im - y.norm * (omegaDiv x y).im⟩ :=
    omegaMod_mul_star_eq x y
  have him_le : (2 * r.im) ^ 2 ≤ y.norm ^ 2 := by
    rw [hr, omegaDiv_of_ne_zero x hy]; simp only [mul_sub, ← mul_assoc]
    exact int_sub_two_mul_ediv_sq_le (b := 2 * w.im) hn
  have hre_le : (2 * r.re + r.im) ^ 2 ≤ y.norm ^ 2 := by
    have hEq : 2 * r.re + r.im =
        (2 * w.re + r.im) - 2 * y.norm * ((2 * w.re + r.im + y.norm) / (2 * y.norm)) := by
      rw [hr, omegaDiv_of_ne_zero x hy]; dsimp only; ring
    rw [hEq]; exact int_sub_two_mul_ediv_sq_le hn
  have hnorm_r : r.norm = (omegaMod x y).norm * y.norm := by simp [r, QuadraticAlgebra.norm_star]
  have h16 : 16 * r.norm = 4 * (2 * r.re + r.im) ^ 2 + (-d) * (2 * r.im) ^ 2 := by
    have h4 := PaperLib.QuadraticAlgebra.OmegaOrder.four_mul_norm hd r
    linarith [sq (2 * r.im)]
  nlinarith

/-- For $-11 \le d < 0$ with $d \equiv 1 \pmod 4$ ($d \in \{-3, -7, -11\}$), `OmegaOrder 1 d` is a
Euclidean domain with respect to the algebraic norm. -/
@[instance_reducible]
def euclideanDomainOfGeNegEleven {d : ℤ} (hd11 : -11 ≤ d) (hd0 : d < 0) (hd : d % 4 = 1) :
    EuclideanDomain (OmegaOrder 1 d) where
  quotient := omegaDiv
  quotient_zero := omegaDiv_zero
  remainder := omegaMod
  quotient_mul_add_remainder_eq := mul_omegaDiv_add_omegaMod
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := InvImage.wf (fun a : OmegaOrder 1 d ↦ a.norm.natAbs) WellFoundedRelation.wf
  remainder_lt a b hb := by
    have h4 := PaperLib.QuadraticAlgebra.OmegaOrder.four_mul_norm hd (omegaMod a b)
    have hnn : 0 ≤ (omegaMod a b).norm := by
      nlinarith [sq_nonneg (2 * (omegaMod a b).re + 1 * (omegaMod a b).im),
        sq_nonneg (omegaMod a b).im]
    exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hnn (norm_omegaMod_lt hd11 hd0 hd a hb)
  mul_left_not_lt a b hb := by
    rw [map_mul]
    exact not_natAbs_mul_lt
      ((PaperLib.QuadraticAlgebra.norm_pos_iff_of_discr_neg (discr_one_neg hd0 hd) b).mpr hb)

end QuadraticAlgebra.OmegaOrder

namespace QuadraticAlgebra.ImaginaryOrder

open PaperLib.QuadraticAlgebra (ImaginaryOrder)

/-- For $-2 \le d < 0$ ($d \in \{-1, -2\}$), `ImaginaryOrder 1 d` is a Euclidean domain. -/
@[instance_reducible]
def euclideanDomainOfGeNegTwo {d : ℤ} (hd2 : -2 ≤ d) (hd0 : d < 0) :
    EuclideanDomain (ImaginaryOrder 1 d) :=
  let _ : EuclideanDomain (ℤ√d) := Zsqrtd.euclideanDomainOfGeNegTwo hd2 hd0
  (PaperLib.QuadraticAlgebra.ImaginaryOrder.equivMaximalZsqrtd
    (by omega : d % 4 ≠ 1)).euclideanDomain

/-- For $-11 \le d < 0$ with $d \equiv 1 \pmod 4$ ($d \in \{-3, -7, -11\}$), `ImaginaryOrder 1 d`
is a Euclidean domain. -/
@[instance_reducible]
def euclideanDomainOfModFourEqOne {d : ℤ} (hd11 : -11 ≤ d) (hd0 : d < 0) (hd : d % 4 = 1) :
    EuclideanDomain (ImaginaryOrder 1 d) :=
  let _ : EuclideanDomain (PaperLib.QuadraticAlgebra.OmegaOrder 1 d) :=
    OmegaOrder.euclideanDomainOfGeNegEleven hd11 hd0 hd
  (PaperLib.QuadraticAlgebra.ImaginaryOrder.equivOmega 1 hd).toRingEquiv.euclideanDomain

/-- For $-2 \le d < 0$ ($d \in \{-1, -2\}$), `ImaginaryOrder 1 d` is a UFD. -/
theorem uniqueFactorizationMonoid_of_ge_neg_two {d : ℤ} (hd2 : -2 ≤ d) (hd0 : d < 0) :
    UniqueFactorizationMonoid (ImaginaryOrder 1 d) :=
  let _ : EuclideanDomain (ImaginaryOrder 1 d) := euclideanDomainOfGeNegTwo hd2 hd0
  inferInstance

/-- For $-11 \le d < 0$ with $d \equiv 1 \pmod 4$ ($d \in \{-3, -7, -11\}$), `ImaginaryOrder 1 d`
is a UFD. -/
theorem uniqueFactorizationMonoid_of_mod_four_eq_one_of_ge_neg_eleven {d : ℤ}
    (hd11 : -11 ≤ d) (hd0 : d < 0) (hd : d % 4 = 1) :
    UniqueFactorizationMonoid (ImaginaryOrder 1 d) :=
  let _ : EuclideanDomain (ImaginaryOrder 1 d) := euclideanDomainOfModFourEqOne hd11 hd0 hd
  inferInstance

/-- For every $d \in \{-1, -2, -3, -7, -11\}$, the maximal order `ImaginaryOrder 1 d` is a UFD. -/
theorem uniqueFactorizationMonoid_of_mem_normEuclidean {d : ℤ}
    (hd : d ∈ ({-1, -2, -3, -7, -11} : Finset ℤ)) :
    UniqueFactorizationMonoid (ImaginaryOrder 1 d) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact uniqueFactorizationMonoid_of_ge_neg_two (by decide) (by decide)
  · exact uniqueFactorizationMonoid_of_ge_neg_two (by decide) (by decide)
  all_goals
    exact uniqueFactorizationMonoid_of_mod_four_eq_one_of_ge_neg_eleven
      (by decide) (by decide) (by decide)

end QuadraticAlgebra.ImaginaryOrder

end NormEuclideanImaginaryOrders
