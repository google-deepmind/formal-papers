module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Box Sobolev Spaces via Multivariate Fourier Coefficients

This module develops periodic Sobolev Hilbert spaces `PeriodicBoxSobolev L s` on a
`d`-dimensional axis-aligned rectangular box `Ω = ∏ j, (a j, b j)` with side lengths
`L : Fin d → ℝ` and arbitrary real Sobolev regularity order `s : ℝ`.

An element `u : PeriodicBoxSobolev L s` is represented by its multivariate Fourier coefficient
sequence `u.coeff : (Fin d → ℤ) → ℂ` with finite weighted `ℓ²` norm
`‖u‖² = boxVol L * ∑' k, (1 + freqSq L k) ^ s * ‖u.coeff k‖²`,
where `freq L k j = 2 * π * k j / safeLen (L j)` and `freqSq L k = ∑ j, freq L k j ^ 2`.
Multiplying coefficients by `normWeight L s k = √(boxVol L) * (1 + freqSq L k) ^ (s / 2)`
identifies `PeriodicBoxSobolev L s` isometrically with `ℓ²(ℤᵈ, ℂ)` (`toℓ2ₗᵢ`), inducing the
Hilbert space structure. For `s = 0` and positive side lengths `b j - a j > 0`, the space
identifies isometrically with `L²(Ω)` (`toL2`).

## Main declarations

* Box geometry and Sobolev weights: `PeriodicBox.boxDomain`, `PeriodicBox.volume_boxDomain`,
  `PeriodicBox.safeLen`, `PeriodicBox.boxVol`, `PeriodicBox.freq`, `PeriodicBox.freqSq`,
  `PeriodicBox.sobolevWeight`, `PeriodicBox.one_add_freqSq_add_le`,
  `PeriodicBox.sobolevWeight_add_le`, `PeriodicBox.normWeight`.
* Sobolev Hilbert space: `PeriodicBox.PeriodicBoxSobolev`, `PeriodicBox.toℓ2`,
  `PeriodicBox.ofℓ2`, `PeriodicBox.toℓ2Equiv`, `PeriodicBox.toℓ2ₗᵢ`,
  `PeriodicBox.hasSum_norm_sq`, `PeriodicBox.norm_sq_eq_tsum`, `PeriodicBox.hasSum_inner`,
  `PeriodicBox.norm_coeff_le`, `PeriodicBox.tendsto_of_tendsto_coeff`, `PeriodicBox.coeffCLM`.
* Basis monomials, conjugation, inclusions, interpolation, and Laplacian:
  `PeriodicBox.single`, `PeriodicBox.hasSum_single`, `PeriodicBox.conj`, `PeriodicBox.inclusion`,
  `PeriodicBox.norm_interpolation`, `PeriodicBox.negLaplacian`, `PeriodicBox.ofNegLaplacian`,
  `PeriodicBox.norm_le_norm_inclusion_add_norm_negLaplacian`.
* Isometric `L²` identification: `PeriodicBox.boxChar`, `PeriodicBox.boxFourierCoeff`,
  `PeriodicBox.toL2`, `PeriodicBox.toL2_symm_coeff`, `PeriodicBox.boxFourierCoeff_toL2`,
  `PeriodicBox.toL2_single`, `PeriodicBox.toL2_conj`, `PeriodicBox.norm_toL2`,
  `PeriodicBox.inner_toL2`.

## References

* Alessandro Duca, Vahagn Nersesyan, *Bilinear control and growth of Sobolev norms for the
  nonlinear Schr\"odinger equation*, arXiv:2101.12103 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace PeriodicBox

/-! ### 1. Box Geometry and Fourier Weights -/

section GeometryAndWeights

variable {d : ℕ}

/-- The open axis-aligned rectangular box `∏ j, (a j, b j)` in `ℝᵈ`. -/
def boxDomain (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j ↦ Set.Ioo (a j) (b j)

theorem boxDomain_def (a b : Fin d → ℝ) :
    boxDomain a b = Set.univ.pi fun j ↦ Set.Ioo (a j) (b j) := by rfl

@[simp] theorem mem_boxDomain {a b x : Fin d → ℝ} :
    x ∈ boxDomain a b ↔ ∀ j, a j < x j ∧ x j < b j := by simp [boxDomain_def]

/-- The open box `boxDomain a b` is measurable. -/
theorem measurableSet_boxDomain (a b : Fin d → ℝ) : MeasurableSet (boxDomain a b) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- The open box `boxDomain a b` is open. -/
theorem isOpen_boxDomain (a b : Fin d → ℝ) : IsOpen (boxDomain a b) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- The Lebesgue measure of `boxDomain a b` is `∏ j, (b j - a j)` when `a j < b j` for all `j`. -/
theorem volume_boxDomain {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    volume (boxDomain a b) = ENNReal.ofReal (∏ j, (b j - a j)) := by
  rw [boxDomain_def, volume_pi_pi]
  simp_rw [Real.volume_Ioo]
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ sub_nonneg.2 (hab j).le]

/-- Positive safeguard for side lengths: equals `x` if `x > 0` and `1` otherwise. -/
def safeLen (x : ℝ) : ℝ := if 0 < x then x else 1

theorem safeLen_def (x : ℝ) : safeLen x = if 0 < x then x else 1 := by rfl

/-- `safeLen x` is strictly positive for every `x : ℝ`. -/
theorem safeLen_pos (x : ℝ) : 0 < safeLen x := by
  rw [safeLen_def]; split_ifs with h <;> [exact h; exact zero_lt_one]

/-- `safeLen x` equals `x` whenever `0 < x`. -/
theorem safeLen_of_pos {x : ℝ} (hx : 0 < x) : safeLen x = x := by simp [safeLen_def, hx]

/-- The safeguarded box volume `∏ j, safeLen (L j)`. -/
def boxVol (L : Fin d → ℝ) : ℝ := ∏ j, safeLen (L j)

theorem boxVol_def (L : Fin d → ℝ) : boxVol L = ∏ j, safeLen (L j) := by rfl

/-- `boxVol L` is strictly positive for every `L : Fin d → ℝ`. -/
theorem boxVol_pos (L : Fin d → ℝ) : 0 < boxVol L :=
  Finset.prod_pos fun j _ ↦ safeLen_pos (L j)

/-- When all side lengths are strictly positive, `boxVol L = ∏ j, L j`. -/
theorem boxVol_eq_prod {L : Fin d → ℝ} (hL : ∀ j, 0 < L j) : boxVol L = ∏ j, L j :=
  Finset.prod_congr rfl fun j _ ↦ safeLen_of_pos (hL j)

/-- The `j`-th angular frequency `2 π k j / safeLen (L j)` of Fourier mode `k : Fin d → ℤ`. -/
def freq (L : Fin d → ℝ) (k : Fin d → ℤ) (j : Fin d) : ℝ :=
  2 * Real.pi * (k j : ℝ) / safeLen (L j)

theorem freq_def (L : Fin d → ℝ) (k : Fin d → ℤ) (j : Fin d) :
    freq L k j = 2 * Real.pi * (k j : ℝ) / safeLen (L j) := by rfl

@[simp] theorem freq_zero (L : Fin d → ℝ) (j : Fin d) : freq L 0 j = 0 := by simp [freq_def]

@[simp] theorem freq_neg (L : Fin d → ℝ) (k : Fin d → ℤ) (j : Fin d) :
    freq L (-k) j = -freq L k j := by simp [freq_def, neg_div]

/-- Additivity of angular frequencies in the integer mode `k`. -/
theorem freq_add (L : Fin d → ℝ) (k m : Fin d → ℤ) (j : Fin d) :
    freq L (k + m) j = freq L k j + freq L m j := by
  simp only [freq_def, Pi.add_apply, Int.cast_add]; ring

/-- When `0 < L j`, `freq L k j = 2 π k j / L j`. -/
theorem freq_of_pos {L : Fin d → ℝ} {j : Fin d} (hL : 0 < L j) (k : Fin d → ℤ) :
    freq L k j = 2 * Real.pi * (k j : ℝ) / L j := by rw [freq_def, safeLen_of_pos hL]

/-- Squared Euclidean norm of the angular frequency vector: `∑ j, (freq L k j) ^ 2`. -/
def freqSq (L : Fin d → ℝ) (k : Fin d → ℤ) : ℝ := ∑ j : Fin d, freq L k j ^ 2

theorem freqSq_def (L : Fin d → ℝ) (k : Fin d → ℤ) :
    freqSq L k = ∑ j : Fin d, freq L k j ^ 2 := by rfl

/-- `freqSq L k` is nonnegative. -/
theorem freqSq_nonneg (L : Fin d → ℝ) (k : Fin d → ℤ) : 0 ≤ freqSq L k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem freqSq_zero (L : Fin d → ℝ) : freqSq L 0 = 0 := by simp [freqSq_def]

@[simp] theorem freqSq_neg (L : Fin d → ℝ) (k : Fin d → ℤ) : freqSq L (-k) = freqSq L k := by
  simp [freqSq_def]

/-- Elementary Peetre bound for `1 + freqSq`:
`1 + freqSq L (k + m) ≤ 2 * (1 + freqSq L k) * (1 + freqSq L m)`. -/
theorem one_add_freqSq_add_le (L : Fin d → ℝ) (k m : Fin d → ℤ) :
    1 + freqSq L (k + m) ≤ 2 * (1 + freqSq L k) * (1 + freqSq L m) := by
  have hsum : freqSq L (k + m) ≤ 2 * freqSq L k + 2 * freqSq L m := by
    rw [freqSq_def, freqSq_def, freqSq_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [freq_add]
    nlinarith [sq_nonneg (freq L k j - freq L m j)]
  nlinarith [freqSq_nonneg L k, freqSq_nonneg L m]

/-- The Sobolev Fourier weight `(1 + freqSq L k) ^ (s / 2)` of order `s` at mode `k`. -/
def sobolevWeight (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) : ℝ :=
  (1 + freqSq L k) ^ (s / 2)

theorem sobolevWeight_def (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    sobolevWeight L s k = (1 + freqSq L k) ^ (s / 2) := by rfl

private theorem one_le_one_add_freqSq (L : Fin d → ℝ) (k : Fin d → ℤ) : 1 ≤ 1 + freqSq L k :=
  le_add_of_nonneg_right (freqSq_nonneg L k)

/-- `sobolevWeight L s k` is strictly positive. -/
theorem sobolevWeight_pos (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) : 0 < sobolevWeight L s k :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_freqSq L k)) (s / 2)

/-- `sobolevWeight L s k` is nonnegative. -/
theorem sobolevWeight_nonneg (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) : 0 ≤ sobolevWeight L s k :=
  (sobolevWeight_pos L s k).le

@[simp] theorem sobolevWeight_zero_left (L : Fin d → ℝ) (k : Fin d → ℤ) :
    sobolevWeight L 0 k = 1 := by simp [sobolevWeight_def]

@[simp] theorem sobolevWeight_zero_right (L : Fin d → ℝ) (s : ℝ) :
    sobolevWeight L s 0 = 1 := by simp [sobolevWeight_def]

@[simp] theorem sobolevWeight_neg_right (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    sobolevWeight L s (-k) = sobolevWeight L s k := by simp [sobolevWeight_def]

/-- Multiplicativity of `sobolevWeight` in the regularity order `s`. -/
theorem sobolevWeight_add (L : Fin d → ℝ) (s t : ℝ) (k : Fin d → ℤ) :
    sobolevWeight L (s + t) k = sobolevWeight L s k * sobolevWeight L t k := by
  rw [sobolevWeight_def, sobolevWeight_def, sobolevWeight_def, add_div,
    Real.rpow_add (zero_lt_one.trans_le (one_le_one_add_freqSq L k))]

/-- Monotonicity of `sobolevWeight` in the regularity order. -/
theorem sobolevWeight_le_of_le (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s) (k : Fin d → ℤ) :
    sobolevWeight L t k ≤ sobolevWeight L s k :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_freqSq L k) (by linarith)

/-- For `0 ≤ s`, `sobolevWeight L s k ≥ 1`. -/
theorem one_le_sobolevWeight (L : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    1 ≤ sobolevWeight L s k :=
  Real.one_le_rpow (one_le_one_add_freqSq L k) (by linarith)

/-- The square of `sobolevWeight L s k` equals `(1 + freqSq L k) ^ s`. -/
theorem sobolevWeight_sq (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    sobolevWeight L s k ^ 2 = (1 + freqSq L k) ^ s := by
  rw [sobolevWeight_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (zero_le_one.trans (one_le_one_add_freqSq L k))]
  norm_num

/-- Peetre-type submultiplicative inequality for `sobolevWeight` when `0 ≤ s`. -/
theorem sobolevWeight_add_le (L : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) (k m : Fin d → ℤ) :
    sobolevWeight L s (k + m) ≤ (2 : ℝ) ^ (s / 2) * sobolevWeight L s k * sobolevWeight L s m := by
  have hk : 0 ≤ 1 + freqSq L k := zero_le_one.trans (one_le_one_add_freqSq L k)
  have hm : 0 ≤ 1 + freqSq L m := zero_le_one.trans (one_le_one_add_freqSq L m)
  rw [sobolevWeight_def, sobolevWeight_def, sobolevWeight_def,
    ← Real.mul_rpow (by positivity) hk, ← Real.mul_rpow (by positivity) hm]
  exact Real.rpow_le_rpow (zero_le_one.trans (one_le_one_add_freqSq L (k + m)))
    (one_add_freqSq_add_le L k m) (by linarith)

/-- The combined box-volume and Sobolev weight `√(boxVol L) * sobolevWeight L s k`. -/
def normWeight (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) : ℝ :=
  Real.sqrt (boxVol L) * sobolevWeight L s k

theorem normWeight_def (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    normWeight L s k = Real.sqrt (boxVol L) * sobolevWeight L s k := by rfl

/-- `normWeight L s k` is strictly positive. -/
theorem normWeight_pos (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) : 0 < normWeight L s k :=
  mul_pos (Real.sqrt_pos.2 (boxVol_pos L)) (sobolevWeight_pos L s k)

/-- `normWeight L s k` is nonnegative. -/
theorem normWeight_nonneg (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) : 0 ≤ normWeight L s k :=
  (normWeight_pos L s k).le

/-- The square of `normWeight L s k` equals `boxVol L * (1 + freqSq L k) ^ s`. -/
theorem normWeight_sq (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    normWeight L s k ^ 2 = boxVol L * (1 + freqSq L k) ^ s := by
  rw [normWeight_def, mul_pow, Real.sq_sqrt (boxVol_pos L).le, sobolevWeight_sq]

@[simp] theorem normWeight_neg_right (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    normWeight L s (-k) = normWeight L s k := by simp [normWeight_def]

/-- Monotonicity of `normWeight` in the regularity order. -/
theorem normWeight_le_of_le (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s) (k : Fin d → ℤ) :
    normWeight L t k ≤ normWeight L s k :=
  mul_le_mul_of_nonneg_left (sobolevWeight_le_of_le L h k) (Real.sqrt_nonneg _)

private theorem norm_normWeight (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    ‖normWeight L s k‖ = normWeight L s k :=
  Real.norm_of_nonneg (normWeight_nonneg L s k)

end GeometryAndWeights

/-! ### 2. The Periodic Box Sobolev Hilbert Space `PeriodicBoxSobolev L s` -/

/-- The periodic Sobolev space `Hˢ` on a `d`-dimensional box with side lengths `L : Fin d → ℝ`,
represented by Fourier coefficient sequences `coeff : (Fin d → ℤ) → ℂ` with finite weighted `ℓ²`
norm `∑' k, boxVol L * (1 + freqSq L k) ^ s * ‖coeff k‖² < ∞`. -/
@[ext]
structure PeriodicBoxSobolev {d : ℕ} (L : Fin d → ℝ) (s : ℝ) where
  /-- The `k`-th Fourier coefficient. -/
  coeff : (Fin d → ℤ) → ℂ
  /-- The weighted Fourier coefficients are square-summable. -/
  memℓp : Memℓp (fun k ↦ normWeight L s k • coeff k) 2

section SobolevSpace

variable {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}

/-- The Fourier coefficient map `PeriodicBoxSobolev L s → (Fin d → ℤ) → ℂ` is injective. -/
theorem coeff_injective : Function.Injective (PeriodicBoxSobolev.coeff (L := L) (s := s)) :=
  fun _ _ ↦ PeriodicBoxSobolev.ext

instance : Zero (PeriodicBoxSobolev L s) :=
  ⟨⟨0, by simp only [Pi.zero_apply, smul_zero]; exact zero_memℓp⟩⟩

instance : Add (PeriodicBoxSobolev L s) :=
  ⟨fun u v ↦ ⟨u.coeff + v.coeff, by
    convert u.memℓp.add v.memℓp using 1; ext k; simp [smul_add]⟩⟩

instance : Neg (PeriodicBoxSobolev L s) :=
  ⟨fun u ↦ ⟨-u.coeff, by convert u.memℓp.neg using 1; ext k; simp⟩⟩

instance : Sub (PeriodicBoxSobolev L s) :=
  ⟨fun u v ↦ ⟨u.coeff - v.coeff, by
    convert u.memℓp.sub v.memℓp using 1; ext k; simp [smul_sub]⟩⟩

instance : SMul ℂ (PeriodicBoxSobolev L s) :=
  ⟨fun c u ↦ ⟨c • u.coeff, by
    convert u.memℓp.const_smul c using 1
    ext k; simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]; ring⟩⟩

instance : SMul ℕ (PeriodicBoxSobolev L s) := ⟨fun n u ↦ (n : ℂ) • u⟩

instance : SMul ℤ (PeriodicBoxSobolev L s) := ⟨fun n u ↦ (n : ℂ) • u⟩

@[simp] theorem zero_coeff (k : Fin d → ℤ) : (0 : PeriodicBoxSobolev L s).coeff k = 0 := by rfl

@[simp] theorem add_coeff (u v : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (u + v).coeff k = u.coeff k + v.coeff k := by rfl

@[simp] theorem neg_coeff (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (-u).coeff k = -u.coeff k := by rfl

@[simp] theorem sub_coeff (u v : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (u - v).coeff k = u.coeff k - v.coeff k := by rfl

@[simp] theorem smul_coeff (c : ℂ) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (c • u).coeff k = c * u.coeff k := by rfl

instance : AddCommGroup (PeriodicBoxSobolev L s) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)

instance : Module ℂ (PeriodicBoxSobolev L s) :=
  coeff_injective.module ℂ ⟨⟨PeriodicBoxSobolev.coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp] theorem real_smul_coeff (r : ℝ) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (r • u).coeff k = (r : ℂ) * u.coeff k := by rw [← Complex.coe_smul, smul_coeff]

private def coeffLinearMap : PeriodicBoxSobolev L s →ₗ[ℂ] (Fin d → ℤ) → ℂ where
  toFun := PeriodicBoxSobolev.coeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sum_coeff {ι : Type*} (S : Finset ι) (u : ι → PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) : (∑ i ∈ S, u i).coeff k = ∑ i ∈ S, (u i).coeff k := by
  have h := congrFun (map_sum (coeffLinearMap (L := L) (s := s)) u S) k
  simpa only [coeffLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply] using h

/-! ### Identification with `ℓ²(ℤᵈ, ℂ)` and Hilbert Structure -/

/-- Weighted Fourier sequence map `PeriodicBoxSobolev L s → ℓ²(ℤᵈ, ℂ)`. -/
def toℓ2 (u : PeriodicBoxSobolev L s) : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  ⟨fun k ↦ normWeight L s k • u.coeff k, u.memℓp⟩

theorem toℓ2_def (u : PeriodicBoxSobolev L s) :
    toℓ2 u = ⟨fun k ↦ normWeight L s k • u.coeff k, u.memℓp⟩ := by rfl

@[simp] theorem toℓ2_apply (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    toℓ2 u k = (normWeight L s k : ℂ) * u.coeff k := by simp [toℓ2_def, Complex.real_smul]

/-- Inverse of `toℓ2`, dividing each `ℓ²` entry by `normWeight L s k`. -/
def ofℓ2 (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) : PeriodicBoxSobolev L s where
  coeff k := (normWeight L s k)⁻¹ • x k
  memℓp := by
    convert lp.memℓp x using 1
    ext k
    simp only [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (normWeight_pos L s k).ne'), one_mul]

theorem ofℓ2_def (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    (ofℓ2 (L := L) (s := s) x).coeff = fun k ↦ (normWeight L s k)⁻¹ • x k := by rfl

@[simp] theorem ofℓ2_coeff (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (k : Fin d → ℤ) :
    (ofℓ2 (L := L) (s := s) x).coeff k = ((normWeight L s k)⁻¹ : ℂ) * x k := by
  simp [ofℓ2_def, Complex.real_smul]

/-- Linear equivalence between `PeriodicBoxSobolev L s` and `ℓ²(ℤᵈ, ℂ)`. -/
def toℓ2Equiv : PeriodicBoxSobolev L s ≃ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun := toℓ2
  map_add' u v := by ext k; simp [mul_add]
  map_smul' c u := by ext k; simp [mul_left_comm]
  invFun := ofℓ2
  left_inv u := by
    ext k; simp only [ofℓ2_coeff, toℓ2_apply, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (normWeight_pos L s k).ne'), one_mul]
  right_inv x := by
    ext k; simp only [toℓ2_apply, ofℓ2_coeff, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (normWeight_pos L s k).ne'), one_mul]

@[simp] theorem toℓ2Equiv_apply (u : PeriodicBoxSobolev L s) : toℓ2Equiv u = toℓ2 u := by rfl

@[simp] theorem toℓ2Equiv_symm_apply (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    (toℓ2Equiv (L := L) (s := s)).symm x = ofℓ2 x := by rfl

instance : NormedAddCommGroup (PeriodicBoxSobolev L s) :=
  NormedAddCommGroup.induced _ _ (toℓ2Equiv : PeriodicBoxSobolev L s ≃ₗ[ℂ] _) toℓ2Equiv.injective

instance : NormedSpace ℂ (PeriodicBoxSobolev L s) :=
  NormedSpace.induced ℂ _ _ (toℓ2Equiv : PeriodicBoxSobolev L s ≃ₗ[ℂ] _)

instance : InnerProductSpace ℂ (PeriodicBoxSobolev L s) :=
  InnerProductSpace.induced (toℓ2Equiv : PeriodicBoxSobolev L s ≃ₗ[ℂ] _)

@[simp] theorem norm_toℓ2 (u : PeriodicBoxSobolev L s) : ‖toℓ2 u‖ = ‖u‖ := by rfl

@[simp] theorem inner_toℓ2 (u v : PeriodicBoxSobolev L s) : ⟪toℓ2 u, toℓ2 v⟫_ℂ = ⟪u, v⟫_ℂ := by rfl

/-- Isometric linear equivalence between `PeriodicBoxSobolev L s` and `ℓ²(ℤᵈ, ℂ)`. -/
def toℓ2ₗᵢ : PeriodicBoxSobolev L s ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  { toℓ2Equiv with norm_map' := norm_toℓ2 }

@[simp] theorem toℓ2ₗᵢ_apply (u : PeriodicBoxSobolev L s) : toℓ2ₗᵢ u = toℓ2 u := by rfl

@[simp] theorem toℓ2ₗᵢ_symm_apply (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    (toℓ2ₗᵢ (L := L) (s := s)).symm x = ofℓ2 x := by rfl

instance : CompleteSpace (PeriodicBoxSobolev L s) :=
  (toℓ2ₗᵢ (L := L) (s := s)).toIsometryEquiv.completeSpace_iff.2 inferInstance

private theorem hasSum_sq_normWeight_mul_norm_coeff (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2 u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, toℓ2_apply, norm_mul, Complex.norm_real,
    norm_normWeight, norm_toℓ2] using h

/-- Parseval's norm identity for `PeriodicBoxSobolev L s`:
`HasSum (fun k ↦ boxVol L * (1 + freqSq L k) ^ s * ‖u.coeff k‖ ^ 2) (‖u‖ ^ 2)`. -/
theorem hasSum_norm_sq (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ boxVol L * (1 + freqSq L k) ^ s * ‖u.coeff k‖ ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_sq_normWeight_mul_norm_coeff u using 2 with k
  rw [mul_pow, normWeight_sq]

/-- Parseval's norm formula as a `tsum`:
`‖u‖ ^ 2 = boxVol L * ∑' k, (1 + freqSq L k) ^ s * ‖u.coeff k‖ ^ 2`. -/
theorem norm_sq_eq_tsum (u : PeriodicBoxSobolev L s) :
    ‖u‖ ^ 2 = boxVol L * ∑' k, (1 + freqSq L k) ^ s * ‖u.coeff k‖ ^ 2 := by
  rw [← (hasSum_norm_sq u).tsum_eq, ← tsum_mul_left]; congr 1; ext k; ring

/-- Parseval's inner product identity for `PeriodicBoxSobolev L s`. -/
theorem hasSum_inner (u v : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ ((boxVol L * (1 + freqSq L k) ^ s : ℝ) : ℂ) *
      starRingEnd ℂ (u.coeff k) * v.coeff k) ⟪u, v⟫_ℂ := by
  rw [← inner_toℓ2 u v]
  convert lp.hasSum_inner (toℓ2 u) (toℓ2 v) using 1
  ext k
  rw [toℓ2_apply, toℓ2_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← normWeight_sq,
    Complex.ofReal_pow]
  ring

/-- Each weighted Fourier coefficient is bounded by the Sobolev norm:
`normWeight L s k * ‖u.coeff k‖ ≤ ‖u‖`. -/
theorem norm_coeff_le (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    normWeight L s k * ‖u.coeff k‖ ≤ ‖u‖ := by
  have h := lp.norm_apply_le_norm (by norm_num) (toℓ2 u) k
  simpa only [toℓ2_apply, norm_mul, Complex.norm_real, norm_normWeight, norm_toℓ2] using h

/-- Dominated convergence in `PeriodicBoxSobolev L s`: coefficientwise convergence with a
uniform summable bound on `(normWeight L s k * ‖(u x).coeff k - v.coeff k‖) ^ 2` implies norm
convergence. -/
theorem tendsto_of_tendsto_coeff {α : Type*} {l : Filter α} {u : α → PeriodicBoxSobolev L s}
    {v : PeriodicBoxSobolev L s} {bound : (Fin d → ℤ) → ℝ} (hbound : Summable bound)
    (hcoeff : ∀ k, Tendsto (fun x ↦ (u x).coeff k) l (𝓝 (v.coeff k)))
    (hle : ∀ᶠ x in l, ∀ k, (normWeight L s k * ‖(u x).coeff k - v.coeff k‖) ^ 2 ≤ bound k) :
    Tendsto u l (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun x ↦ ‖u x - v‖ ^ 2) l (𝓝 0) := by
    have hlim (k : Fin d → ℤ) :
        Tendsto (fun x ↦ (normWeight L s k * ‖(u x).coeff k - v.coeff k‖) ^ 2) l (𝓝 0) := by
      have h := ((hcoeff k).sub_const (v.coeff k)).norm
      rw [sub_self, norm_zero] at h
      simpa using (h.const_mul (normWeight L s k)).pow 2
    have h := tendsto_tsum_of_dominated_convergence hbound hlim
      (hle.mono fun x hx k ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hx k)
    simp only [tsum_zero] at h
    refine h.congr fun x ↦ ?_
    rw [← (hasSum_sq_normWeight_mul_norm_coeff (u x - v)).tsum_eq]; simp
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h

/-- Continuous evaluation of the `k`-th Fourier coefficient on `PeriodicBoxSobolev L s`. -/
def coeffCLM (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) : PeriodicBoxSobolev L s →L[ℂ] ℂ :=
  (LinearMap.proj k ∘ₗ coeffLinearMap).mkContinuous (normWeight L s k)⁻¹ fun u ↦ by
    change ‖u.coeff k‖ ≤ (normWeight L s k)⁻¹ * ‖u‖
    rw [le_inv_mul_iff₀ (normWeight_pos L s k)]
    exact norm_coeff_le u k

theorem coeffCLM_def (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) (u : PeriodicBoxSobolev L s) :
    coeffCLM L s k u = u.coeff k := by rfl

@[simp] theorem coeffCLM_apply (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ)
    (u : PeriodicBoxSobolev L s) : coeffCLM L s k u = u.coeff k := by rfl

private theorem norm_le_of_forall_le {u : PeriodicBoxSobolev L s} {v : PeriodicBoxSobolev L t}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L t k * ‖v.coeff k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hle : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_sq_normWeight_mul_norm_coeff v)
      ((hasSum_sq_normWeight_mul_norm_coeff u).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L t k) (norm_nonneg _)) (h k) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

private theorem memℓp_of_forall_le {u : PeriodicBoxSobolev L s} {c : (Fin d → ℤ) → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ k, normWeight L t k * ‖c k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)) :
    Memℓp (fun k ↦ normWeight L t k • c k) 2 := by
  refine (u.memℓp.const_smul C).mono' fun k ↦ ?_
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_normWeight, norm_normWeight,
    Real.norm_of_nonneg hC]
  exact h k

/-! ### 3. Basis Monomials, Conjugation, Inclusions, Interpolation, and Laplacian -/

private theorem normWeight_smul_piSingle (L : Fin d → ℝ) (s : ℝ) (k m : Fin d → ℤ) (c : ℂ) :
    normWeight L s m • Pi.single (M := fun _ : Fin d → ℤ ↦ ℂ) k c m =
      lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (normWeight L s k • c) m := by
  rcases eq_or_ne m k with rfl | hm
  · simp
  · simp [hm]

/-- The single-mode Fourier monomial with coefficient `c` at mode `k` in
`PeriodicBoxSobolev L s`. -/
def single (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) (c : ℂ) : PeriodicBoxSobolev L s where
  coeff := Pi.single k c
  memℓp := by
    convert lp.memℓp (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (normWeight L s k • c)) using 1
    exact funext fun m ↦ normWeight_smul_piSingle L s k m c

theorem single_def (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) (c : ℂ) :
    (single L s k c).coeff = Pi.single k c := by rfl

@[simp] theorem single_coeff (L : Fin d → ℝ) (s : ℝ) (k m : Fin d → ℤ) (c : ℂ) :
    (single L s k c).coeff m = if m = k then c else 0 := by simp [single_def, Pi.single_apply]

@[simp] theorem toℓ2_single (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) (c : ℂ) :
    toℓ2 (single L s k c) = lp.single 2 k (normWeight L s k • c) :=
  lp.ext (funext fun m ↦ normWeight_smul_piSingle L s k m c)

/-- The Sobolev norm of the Fourier monomial `single L s k c` is `normWeight L s k * ‖c‖`. -/
@[simp] theorem norm_single (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) (c : ℂ) :
    ‖single L s k c‖ = normWeight L s k * ‖c‖ := by
  rw [← norm_toℓ2, toℓ2_single, lp.norm_single (by norm_num), norm_smul, norm_normWeight]

@[simp] theorem single_zero (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    single L s k 0 = 0 := by ext m; simp

/-- The Fourier series of an element of `PeriodicBoxSobolev L s` converges to it in norm. -/
theorem hasSum_single (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ single L s k (u.coeff k)) u := by
  have h := (lp.hasSum_single (p := 2) (by norm_num) (toℓ2 u)).mapL
    ((toℓ2ₗᵢ (L := L) (s := s)).symm.toContinuousLinearEquiv : _ →L[ℂ] PeriodicBoxSobolev L s)
  convert h using 1
  · funext k
    apply toℓ2Equiv.injective
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      toℓ2ₗᵢ_symm_apply, toℓ2Equiv_apply, toℓ2_single]
    rw [← toℓ2Equiv_apply, ← toℓ2Equiv_symm_apply, LinearEquiv.apply_symm_apply]
    simp [Complex.real_smul]
  · simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      toℓ2ₗᵢ_symm_apply]
    exact (toℓ2Equiv.symm_apply_apply u).symm

/-- Concrete nontriviality witness: `PeriodicBoxSobolev L s` is nontrivial for every `L` and `s`,
witnessed by `single L s 0 1 ≠ 0`. -/
instance : Nontrivial (PeriodicBoxSobolev L s) :=
  ⟨⟨single L s 0 1, 0, fun h ↦ by
    have h0 := congrArg (fun u : PeriodicBoxSobolev L s ↦ u.coeff 0) h; simp at h0⟩⟩

private theorem hasSum_sq_normWeight_conj (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ (normWeight L s k * ‖starRingEnd ℂ (u.coeff (-k))‖) ^ 2) (‖u‖ ^ 2) := by
  have h := (Equiv.neg (Fin d → ℤ)).hasSum_iff.2 (hasSum_sq_normWeight_mul_norm_coeff u)
  simpa only [Function.comp_def, Equiv.neg_apply, normWeight_neg_right, Complex.norm_conj] using h

/-- Pointwise complex conjugation in Fourier space:
`(conj u).coeff k = starRingEnd ℂ (u.coeff (-k))`. -/
def conj (u : PeriodicBoxSobolev L s) : PeriodicBoxSobolev L s where
  coeff k := starRingEnd ℂ (u.coeff (-k))
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    convert (hasSum_sq_normWeight_conj u).summable using 1
    ext k; simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_normWeight]

theorem conj_def (u : PeriodicBoxSobolev L s) :
    (conj u).coeff = fun k ↦ starRingEnd ℂ (u.coeff (-k)) := by rfl

@[simp] theorem conj_coeff (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (conj u).coeff k = starRingEnd ℂ (u.coeff (-k)) := by rfl

@[simp] theorem conj_conj (u : PeriodicBoxSobolev L s) : conj (conj u) = u := by ext k; simp

/-- Conjugation on `PeriodicBoxSobolev L s` preserves the Sobolev norm. -/
@[simp] theorem norm_conj (u : PeriodicBoxSobolev L s) : ‖conj u‖ = ‖u‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    ((hasSum_sq_normWeight_mul_norm_coeff (conj u)).unique (hasSum_sq_normWeight_conj u))

@[simp] theorem conj_add (u v : PeriodicBoxSobolev L s) : conj (u + v) = conj u + conj v := by
  ext k; simp

@[simp] theorem conj_smul (c : ℂ) (u : PeriodicBoxSobolev L s) :
    conj (c • u) = starRingEnd ℂ c • conj u := by ext k; simp

private theorem normWeight_mul_norm_le_of_le (h : t ≤ s) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    normWeight L t k * ‖u.coeff k‖ ≤ 1 * (normWeight L s k * ‖u.coeff k‖) := by
  rw [one_mul]; exact mul_le_mul_of_nonneg_right (normWeight_le_of_le L h k) (norm_nonneg _)

/-- Continuous inclusion `PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L t` for `t ≤ s`,
preserving Fourier coefficients. -/
def inclusion (h : t ≤ s) : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.coeff, memℓp_of_forall_le zero_le_one (normWeight_mul_norm_le_of_le h u)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (normWeight_mul_norm_le_of_le h u)

theorem inclusion_def (h : t ≤ s) (u : PeriodicBoxSobolev L s) :
    (inclusion h u).coeff = u.coeff := by rfl

@[simp] theorem inclusion_coeff (h : t ≤ s) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (inclusion h u).coeff k = u.coeff k := by rfl

/-- The Sobolev inclusion `Hˢ → Hᵗ` (`t ≤ s`) is a contraction. -/
theorem norm_inclusion_le (h : t ≤ s) (u : PeriodicBoxSobolev L s) : ‖inclusion h u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_forall_le (u := u) (v := inclusion h u) zero_le_one
    (normWeight_mul_norm_le_of_le h u)

/-- The Sobolev inclusion `Hˢ → Hᵗ` (`t ≤ s`) is injective. -/
theorem inclusion_injective (h : t ≤ s) : Function.Injective (inclusion (L := L) h) :=
  fun _ _ huv ↦ PeriodicBoxSobolev.ext <| funext fun k ↦ by
    simpa only [inclusion_coeff] using congrArg (fun w : PeriodicBoxSobolev L t ↦ w.coeff k) huv

@[simp] theorem inclusion_comp {r : ℝ} (h₁ : r ≤ t) (h₂ : t ≤ s) (u : PeriodicBoxSobolev L s) :
    inclusion h₁ (inclusion h₂ u) = inclusion (h₁.trans h₂) u := by ext k; simp

@[simp] theorem inclusion_refl (u : PeriodicBoxSobolev L s) : inclusion le_rfl u = u := by
  ext k; simp

/-- **Sobolev interpolation inequality**: for `t = (1 - θ) r + θ s` with `θ ∈ [0, 1]`,
`‖u‖_{Hᵗ} ≤ ‖u‖_{Hʳ} ^ (1 - θ) * ‖u‖_{Hˢ} ^ θ`. -/
theorem norm_interpolation {r t s θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ht : t = (1 - θ) * r + θ * s) (u : PeriodicBoxSobolev L s) (hr : r ≤ s) (hts : t ≤ s) :
    ‖inclusion hts u‖ ≤ ‖inclusion hr u‖ ^ (1 - θ) * ‖u‖ ^ θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
  · have htr : t = r := by linarith
    subst htr; simp
  rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
  · have hts_eq : t = s := by linarith
    subst hts_eq; simp
  have hpq : (1 - θ)⁻¹.HolderConjugate θ⁻¹ :=
    Real.holderConjugate_iff.2 ⟨one_lt_inv_iff₀.2 ⟨by linarith, by linarith⟩, by
      rw [inv_inv, inv_inv]; ring⟩
  let w (q : ℝ) (k : Fin d → ℤ) : ℝ := boxVol L * (1 + freqSq L k) ^ q * ‖u.coeff k‖ ^ 2
  have hw_nn (q : ℝ) (k : Fin d → ℤ) : 0 ≤ w q k :=
    mul_nonneg (mul_nonneg (boxVol_pos L).le
      (Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_freqSq L k)) q)) (sq_nonneg _)
  have hf_pow (k : Fin d → ℤ) : (w r k ^ (1 - θ)) ^ (1 - θ)⁻¹ = w r k := by
    rw [← Real.rpow_mul (hw_nn r k), mul_inv_cancel₀ (by linarith), Real.rpow_one]
  have hg_pow (k : Fin d → ℤ) : (w s k ^ θ) ^ θ⁻¹ = w s k := by
    rw [← Real.rpow_mul (hw_nn s k), mul_inv_cancel₀ hθ0'.ne', Real.rpow_one]
  have hfg (k : Fin d → ℤ) : w r k ^ (1 - θ) * w s k ^ θ = w t k := by
    have hV := (boxVol_pos L).le
    have hF : 0 < 1 + freqSq L k := zero_lt_one.trans_le (one_le_one_add_freqSq L k)
    have hVC : 0 ≤ boxVol L * ‖u.coeff k‖ ^ 2 := mul_nonneg hV (sq_nonneg _)
    have hvc : (boxVol L * ‖u.coeff k‖ ^ 2) ^ (1 - θ) * (boxVol L * ‖u.coeff k‖ ^ 2) ^ θ =
        boxVol L * ‖u.coeff k‖ ^ 2 := by
      rcases eq_or_lt_of_le hVC with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    dsimp only [w]
    rw [mul_right_comm (boxVol L) ((1 + freqSq L k) ^ r),
      mul_right_comm (boxVol L) ((1 + freqSq L k) ^ s),
      Real.mul_rpow hVC (Real.rpow_nonneg hF.le r),
      Real.mul_rpow hVC (Real.rpow_nonneg hF.le s),
      ← Real.rpow_mul hF.le, ← Real.rpow_mul hF.le]
    calc
      _ = ((boxVol L * ‖u.coeff k‖ ^ 2) ^ (1 - θ) * (boxVol L * ‖u.coeff k‖ ^ 2) ^ θ) *
          ((1 + freqSq L k) ^ (r * (1 - θ)) * (1 + freqSq L k) ^ (s * θ)) := by ring
      _ = (boxVol L * ‖u.coeff k‖ ^ 2) * (1 + freqSq L k) ^ t := by
            rw [hvc, ← Real.rpow_add hF, ht]; congr 2; ring
      _ = boxVol L * (1 + freqSq L k) ^ t * ‖u.coeff k‖ ^ 2 := by ring
  have hsum_r : HasSum (fun k ↦ (w r k ^ (1 - θ)) ^ (1 - θ)⁻¹) (‖inclusion hr u‖ ^ 2) := by
    simpa only [hf_pow, w, inclusion_coeff] using hasSum_norm_sq (inclusion hr u)
  have hsum_s : HasSum (fun k ↦ (w s k ^ θ) ^ θ⁻¹) (‖u‖ ^ 2) := by
    simpa only [hg_pow, w] using hasSum_norm_sq u
  have hsum_t : HasSum (fun k ↦ w r k ^ (1 - θ) * w s k ^ θ) (‖inclusion hts u‖ ^ 2) := by
    simpa only [hfg, w, inclusion_coeff] using hasSum_norm_sq (inclusion hts u)
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (fun k ↦ Real.rpow_nonneg (hw_nn r k) _) (fun k ↦ Real.rpow_nonneg (hw_nn s k) _)
    hsum_r.summable hsum_s.summable
  rw [hsum_t.tsum_eq, hsum_r.tsum_eq, hsum_s.tsum_eq, one_div, inv_inv, one_div, inv_inv]
    at hholder
  have hsq : ‖inclusion hts u‖ ^ 2 ≤ (‖inclusion hr u‖ ^ (1 - θ) * ‖u‖ ^ θ) ^ 2 := by
    refine hholder.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ‖inclusion hr u‖ 2, ← Real.rpow_natCast ‖u‖ 2,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast (‖inclusion hr u‖ ^ (1 - θ)) 2, ← Real.rpow_natCast (‖u‖ ^ θ) 2,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
    simp [mul_comm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

private theorem normWeight_add_two (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    normWeight L (s + 2) k = normWeight L s k * (1 + freqSq L k) := by
  rw [normWeight_def, normWeight_def, sobolevWeight_add, ← mul_assoc]
  congr 1
  rw [sobolevWeight_def, div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one]

private theorem normWeight_negLaplacian_le (L : Fin d → ℝ) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 2)) (k : Fin d → ℤ) :
    normWeight L s k * ‖(freqSq L k : ℂ) * u.coeff k‖ ≤
      1 * (normWeight L (s + 2) k * ‖u.coeff k‖) := by
  rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (freqSq_nonneg L k),
    normWeight_add_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (normWeight_nonneg L s k))
    (norm_nonneg _)

/-- The negative periodic Laplacian
`-Δ : PeriodicBoxSobolev L (s + 2) →L[ℂ] PeriodicBoxSobolev L s`,
multiplying the `k`-th Fourier coefficient by `freqSq L k`. -/
def negLaplacian (L : Fin d → ℝ) (s : ℝ) :
    PeriodicBoxSobolev L (s + 2) →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ (freqSq L k : ℂ) * u.coeff k,
        memℓp_of_forall_le zero_le_one (normWeight_negLaplacian_le L s u)⟩
      map_add' := fun u v ↦ by ext k; simp [mul_add]
      map_smul' := fun c u ↦ by ext k; simp [mul_left_comm] }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (normWeight_negLaplacian_le L s u)

theorem negLaplacian_def (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 2)) :
    (negLaplacian L s u).coeff = fun k ↦ (freqSq L k : ℂ) * u.coeff k := by rfl

@[simp] theorem negLaplacian_coeff (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 2))
    (k : Fin d → ℤ) : (negLaplacian L s u).coeff k = (freqSq L k : ℂ) * u.coeff k := by rfl

/-- The negative Laplacian `Hˢ⁺² → Hˢ` is a contraction. -/
theorem norm_negLaplacian_le (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L (s + 2)) :
    ‖negLaplacian L s u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_forall_le (u := u) (v := negLaplacian L s u) zero_le_one
    (normWeight_negLaplacian_le L s u)

/-- Elliptic recovery: if `u, w ∈ Hˢ` satisfy `w.coeff k = freqSq L k * u.coeff k` for all `k`,
then `u` upgrades to an element of `PeriodicBoxSobolev L (s + 2)`. -/
def ofNegLaplacian (u w : PeriodicBoxSobolev L s)
    (h : ∀ k, w.coeff k = (freqSq L k : ℂ) * u.coeff k) : PeriodicBoxSobolev L (s + 2) where
  coeff := u.coeff
  memℓp := by
    convert u.memℓp.add w.memℓp using 1
    ext k
    simp only [Pi.add_apply, Complex.real_smul, normWeight_add_two, h k, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_one]
    ring

theorem ofNegLaplacian_def (u w : PeriodicBoxSobolev L s)
    (h : ∀ k, w.coeff k = (freqSq L k : ℂ) * u.coeff k) :
    (ofNegLaplacian u w h).coeff = u.coeff := by rfl

@[simp] theorem ofNegLaplacian_coeff (u w : PeriodicBoxSobolev L s)
    (h : ∀ k, w.coeff k = (freqSq L k : ℂ) * u.coeff k) (k : Fin d → ℤ) :
    (ofNegLaplacian u w h).coeff k = u.coeff k := by rfl

@[simp] theorem inclusion_ofNegLaplacian (u w : PeriodicBoxSobolev L s)
    (h : ∀ k, w.coeff k = (freqSq L k : ℂ) * u.coeff k) :
    inclusion (by linarith : s ≤ s + 2) (ofNegLaplacian u w h) = u := by ext k; simp

@[simp] theorem negLaplacian_ofNegLaplacian (u w : PeriodicBoxSobolev L s)
    (h : ∀ k, w.coeff k = (freqSq L k : ℂ) * u.coeff k) :
    negLaplacian L s (ofNegLaplacian u w h) = w := by ext k; simp [h k]

/-- Elliptic norm estimate: `‖ofNegLaplacian u w h‖ ≤ ‖u‖ + ‖w‖`. -/
theorem norm_ofNegLaplacian_le (u w : PeriodicBoxSobolev L s)
    (h : ∀ k, w.coeff k = (freqSq L k : ℂ) * u.coeff k) :
    ‖ofNegLaplacian u w h‖ ≤ ‖u‖ + ‖w‖ := by
  have hℓ2 : toℓ2 (ofNegLaplacian u w h) = toℓ2 u + toℓ2 w := by
    ext k
    simp only [toℓ2_apply, ofNegLaplacian_coeff, FunLike.coe_add, Pi.add_apply, normWeight_add_two,
      h k, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
    ring
  calc
    ‖ofNegLaplacian u w h‖ = ‖toℓ2 u + toℓ2 w‖ := by rw [← norm_toℓ2, hℓ2]
    _ ≤ ‖u‖ + ‖w‖ := by simpa only [norm_toℓ2] using norm_add_le (toℓ2 u) (toℓ2 w)

/-- Elliptic regularity norm estimate on `Hˢ⁺²`:
`‖u‖ ≤ ‖inclusion _ u‖ + ‖negLaplacian L s u‖`. -/
theorem norm_le_norm_inclusion_add_norm_negLaplacian (u : PeriodicBoxSobolev L (s + 2)) :
    ‖u‖ ≤ ‖inclusion (by linarith : s ≤ s + 2) u‖ + ‖negLaplacian L s u‖ := by
  have hu : u = ofNegLaplacian (inclusion (by linarith : s ≤ s + 2) u) (negLaplacian L s u)
      (fun _ ↦ by simp) := by ext k; simp
  conv_lhs => rw [hu]
  exact norm_ofNegLaplacian_le _ _ _

end SobolevSpace

/-! ### 4. Isometric Identification with `L²(Ω)` (`toL2`) -/

section L2Identification

variable {d : ℕ}

/-- The Fourier character `x ↦ exp(i ∑ j, freq (b - a) k j * (x j - a j))` on `boxDomain a b`. -/
def boxChar (a b : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((∑ j, freq (fun i ↦ b i - a i) k j * (x j - a j) : ℝ) : ℂ))

theorem boxChar_def (a b : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    boxChar a b k x =
      Complex.exp (Complex.I * ((∑ j, freq (fun i ↦ b i - a i) k j * (x j - a j) : ℝ) : ℂ)) :=
  by rfl

@[simp] theorem starRingEnd_boxChar (a b : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    starRingEnd ℂ (boxChar a b k x) = boxChar a b (-k) x := by
  rw [boxChar_def, boxChar_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, freq_neg, neg_mul,
    Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg]

/-- The `k`-th Fourier coefficient of `f : (Fin d → ℝ) → ℂ` on the box `boxDomain a b`. -/
def boxFourierCoeff (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ) (k : Fin d → ℤ) : ℂ :=
  ((boxVol (fun i ↦ b i - a i) : ℝ) : ℂ)⁻¹ *
    ∫ x in boxDomain a b, f x * starRingEnd ℂ (boxChar a b k x)

theorem boxFourierCoeff_def (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ) (k : Fin d → ℤ) :
    boxFourierCoeff a b f k =
      ((boxVol (fun i ↦ b i - a i) : ℝ) : ℂ)⁻¹ *
        ∫ x in boxDomain a b, f x * starRingEnd ℂ (boxChar a b k x) := by rfl

private def boxToTorus (a b : Fin d → ℝ) (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun j ↦ (((x j - a j) / (b j - a j) : ℝ) : UnitAddCircle)

private def torusToBox (a b : Fin d → ℝ) (z : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun j ↦ a j + (b j - a j) * (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ)

private theorem mFourier_boxToTorus {a b : Fin d → ℝ} (hab : ∀ j, a j < b j)
    (k : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier k (boxToTorus a b x) = boxChar a b k x := by
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, boxChar_def]
  simp_rw [boxToTorus, AddCircle.fourier_coe_apply, Complex.ofReal_sum, Finset.mul_sum,
    Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1; rw [freq_of_pos (sub_pos.2 (hab j))]; push_cast; ring

private theorem measurable_boxToTorus (a b : Fin d → ℝ) : Measurable (boxToTorus a b) :=
  Measurable.of_eval fun j ↦
    AddCircle.measurable_mk'.comp (((measurable_pi_apply j).sub measurable_const).div_const _)

private theorem measurable_torusToBox (a b : Fin d → ℝ) : Measurable (torusToBox a b) :=
  Measurable.of_eval fun j ↦
    measurable_const.add <| measurable_const.mul <| measurable_subtypeVal.comp <|
      (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable.comp (measurable_pi_apply j)

private theorem boxToTorus_torusToBox {a b : Fin d → ℝ} (hab : ∀ j, a j < b j)
    (z : UnitAddTorus (Fin d)) : boxToTorus a b (torusToBox a b z) = z := by
  ext j
  simp only [boxToTorus, torusToBox, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (sub_pos.2 (hab j)).ne']
  exact AddCircle.coe_equivIoc

private theorem torusToBox_boxToTorus_of_mem {a b x : Fin d → ℝ} (hab : ∀ j, a j < b j)
    (hx : x ∈ boxDomain a b) : torusToBox a b (boxToTorus a b x) = x := by
  ext j
  have hj : 0 < b j - a j := sub_pos.2 (hab j)
  have hx' := mem_boxDomain.1 hx j
  have ht : (x j - a j) / (b j - a j) ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
    rw [zero_add]; exact ⟨div_pos (sub_pos.2 hx'.1) hj, ((div_lt_one hj).2 (by linarith)).le⟩
  simp only [torusToBox, boxToTorus]
  rw [AddCircle.equivIoc_coe_of_mem ht, mul_div_cancel₀ _ hj.ne', add_sub_cancel]

private theorem isFiniteMeasure_coord {a b : ℝ} (hab : a < b) :
    IsFiniteMeasure
      ((ENNReal.ofReal (b - a))⁻¹ • (volume.restrict (Set.Ioo a b) : Measure ℝ)) := by
  refine ⟨?_⟩
  simp only [smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul]
  rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne' ENNReal.ofReal_ne_top]
  exact ENNReal.one_lt_top

private theorem measurePreserving_coord {a b : ℝ} (hab : a < b) :
    MeasurePreserving (fun t : ℝ ↦ (((t - a) / (b - a) : ℝ) : UnitAddCircle))
      ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Ioo a b))
      (volume : Measure UnitAddCircle) := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hm1 : Measurable (fun t : ℝ ↦ t - a) := measurable_id.sub_const a
  have h1 : MeasurePreserving (fun t : ℝ ↦ t - a)
      ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Ioo a b))
      ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Ioc 0 (b - a))) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine MeasurePreserving.smul_measure ⟨hm1, ?_⟩ _
    have hpre : (fun t : ℝ ↦ t - a) ⁻¹' Set.Ioc 0 (b - a) = Set.Ioc a b := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith
    rw [← hpre, ← Measure.restrict_map hm1 measurableSet_Ioc,
      (measurePreserving_sub_right (volume : Measure ℝ) a).map_eq]
  have hm2 : Measurable (fun t : ℝ ↦ (b - a)⁻¹ * t) := measurable_const.mul measurable_id
  have h2 : MeasurePreserving (fun t : ℝ ↦ (b - a)⁻¹ * t)
      ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Ioc 0 (b - a)))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨hm2, ?_⟩
    have hpre : (fun t : ℝ ↦ (b - a)⁻¹ * t) ⁻¹' Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (b - a) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor
      · rintro ⟨ht0, ht1⟩
        refine ⟨by nlinarith [inv_pos.2 hL], ?_⟩
        have hmul := mul_le_mul_of_nonneg_left ht1 hL.le
        rwa [mul_inv_cancel_left₀ hL.ne', mul_one] at hmul
      · rintro ⟨ht0, ht1⟩
        refine ⟨mul_pos (inv_pos.2 hL) ht0, (inv_mul_le_iff₀ hL).2 ?_⟩
        simpa only [mul_one] using ht1
    rw [Measure.map_smul (hf := hm2.aemeasurable), ← hpre,
      ← Measure.restrict_map hm2 measurableSet_Ioc,
      Real.map_volume_mul_left (inv_ne_zero hL.ne'), inv_inv, abs_of_pos hL,
      Measure.restrict_smul, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top, one_smul]
  have h3 := UnitAddCircle.measurePreserving_mk (0 : ℝ); rw [zero_add] at h3
  convert (h3.comp h2).comp h1 using 1; ext t; simp [div_eq_inv_mul]

private theorem normBoxMeasure_eq_pi {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    (ENNReal.ofReal (boxVol fun i ↦ b i - a i))⁻¹ • volume.restrict (boxDomain a b) =
      Measure.pi fun j ↦
        (ENNReal.ofReal (b j - a j))⁻¹ • volume.restrict (Set.Ioo (a j) (b j)) := by
  have := fun j ↦ isFiniteMeasure_coord (hab j)
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), boxDomain_def,
    ← Set.pi_inter_distrib, volume_pi_pi, boxVol_eq_prod fun j ↦ sub_pos.2 (hab j),
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (sub_pos.2 (hab j)).le,
    ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr ENNReal.ofReal_ne_top, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [smul_apply, Measure.restrict_apply (hs j), smul_eq_mul]

private theorem measurePreserving_boxToTorus {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    MeasurePreserving (boxToTorus a b)
      ((ENNReal.ofReal (boxVol fun i ↦ b i - a i))⁻¹ • volume.restrict (boxDomain a b))
      (volume : Measure (UnitAddTorus (Fin d))) := by
  have := fun j ↦ isFiniteMeasure_coord (hab j)
  rw [normBoxMeasure_eq_pi hab, volume_pi]
  exact measurePreserving_pi
    (fun j ↦ (ENNReal.ofReal (b j - a j))⁻¹ • (volume.restrict (Set.Ioo (a j) (b j)) : Measure ℝ))
    (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
    (fun j ↦ measurePreserving_coord (hab j))

private theorem measurePreserving_torusToBox {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    MeasurePreserving (torusToBox a b)
      (volume : Measure (UnitAddTorus (Fin d)))
      ((ENNReal.ofReal (boxVol fun i ↦ b i - a i))⁻¹ • volume.restrict (boxDomain a b)) := by
  let μ₀ := (ENNReal.ofReal (boxVol fun i ↦ b i - a i))⁻¹ • volume.restrict (boxDomain a b)
  refine ⟨measurable_torusToBox a b, ?_⟩
  rw [← (measurePreserving_boxToTorus hab).map_eq,
    Measure.map_map (measurable_torusToBox a b) (measurable_boxToTorus a b)]
  have hmem : ∀ᵐ x ∂μ₀, x ∈ boxDomain a b := by
    rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)]
    exact ae_restrict_mem (measurableSet_boxDomain a b)
  have hae : (torusToBox a b ∘ boxToTorus a b) =ᵐ[μ₀] id :=
    hmem.mono fun x hx ↦ torusToBox_boxToTorus_of_mem hab hx
  rw [Measure.map_congr hae, Measure.map_id]

private def lpCastMeasure {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂)
    (f : Lp ℂ 2 μ₁) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastMeasure h f) k = UnitAddTorus.mFourierCoeff f k := by
  subst h; rfl

private theorem coeFn_lpCastMeasure_symm {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₂) :
    ((lpCastMeasure h).symm f : α → ℂ) =ᵐ[μ₁] f := by subst h; rfl

private def mFourierReprVol :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))).trans
    UnitAddTorus.mFourierBasis.repr

private theorem mFourierReprVol_apply (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (k : Fin d → ℤ) : mFourierReprVol f k = UnitAddTorus.mFourierCoeff f k :=
  (UnitAddTorus.mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastMeasure _ f k)

private theorem mFourierReprVol_symm_single (k : Fin d → ℤ) (c : ℂ) :
    (mFourierReprVol.symm (lp.single 2 k c) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      fun z ↦ c * UnitAddTorus.mFourier k z := by
  let f : Lp ℂ 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) :=
    c • UnitAddTorus.mFourierLp (d := Fin d) 2 k
  have h1 : UnitAddTorus.mFourierBasis.repr.symm (lp.single 2 k c) = f := by
    apply UnitAddTorus.mFourierBasis.repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, ← UnitAddTorus.coe_mFourierBasis,
      HilbertBasis.repr_self]
    ext m
    simp [lp.single_apply, Pi.single_apply]
  have h2 : (mFourierReprVol.symm (lp.single 2 k c) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      (f : UnitAddTorus (Fin d) → ℂ) := by
    change ((lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))).symm
      (UnitAddTorus.mFourierBasis.repr.symm (lp.single 2 k c)) : UnitAddTorus (Fin d) → ℂ) =ᵐ[_] _
    rw [h1]
    exact coeFn_lpCastMeasure_symm _ f
  have h3 : (f : UnitAddTorus (Fin d) → ℂ) =ᵐ[
      Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle]
      fun z ↦ c * UnitAddTorus.mFourier k z := by
    filter_upwards [Lp.coeFn_smul c (UnitAddTorus.mFourierLp (d := Fin d) 2 k),
      UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 k] with z h1z h2z
    rw [h1z, Pi.smul_apply, smul_eq_mul, h2z]
  exact h2.trans (h3.filter_mono
    (le_of_eq (congrArg ae (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)))))

private def torusLpEquivNorm {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((ENNReal.ofReal (boxVol fun i ↦ b i - a i))⁻¹ • volume.restrict (boxDomain a b)) :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ (boxToTorus a b) (measurePreserving_boxToTorus hab))
    (Lp.compMeasurePreservingₗ ℂ (torusToBox a b) (measurePreserving_torusToBox hab))
    (by
      ext f : 1; apply Lp.ext
      have hmem : ∀ᵐ x ∂((ENNReal.ofReal (boxVol fun i ↦ b i - a i))⁻¹ •
          volume.restrict (boxDomain a b)), x ∈ boxDomain a b := by
        rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)]
        exact ae_restrict_mem (measurableSet_boxDomain a b)
      exact (Lp.coeFn_compMeasurePreserving _ (measurePreserving_boxToTorus hab)).trans <|
        ((measurePreserving_boxToTorus hab).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving f (measurePreserving_torusToBox hab))).trans <|
          hmem.mono fun x hx ↦ by simp [Function.comp_def, torusToBox_boxToTorus_of_mem hab hx])
    (by
      ext g : 1; apply Lp.ext
      exact (Lp.coeFn_compMeasurePreserving _ (measurePreserving_torusToBox hab)).trans <|
        ((measurePreserving_torusToBox hab).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving g (measurePreserving_boxToTorus hab))).trans <|
          Eventually.of_forall fun z ↦ by simp [Function.comp_def, boxToTorus_torusToBox hab])

private theorem coeFn_torusLpEquivNorm {a b : Fin d → ℝ} (hab : ∀ j, a j < b j)
    (g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (torusLpEquivNorm hab g : (Fin d → ℝ) → ℂ) =ᵐ[
      (ENNReal.ofReal (boxVol fun i ↦ b i - a i))⁻¹ • volume.restrict (boxDomain a b)]
      fun x ↦ g (boxToTorus a b x) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_boxToTorus hab)

private theorem eLpNorm_smul_two {α : Type*} [MeasurableSpace α] (μ : Measure α) {c : ℝ}
    (hc : 0 < c) (f : α → ℂ) :
    eLpNorm f 2 ((ENNReal.ofReal c)⁻¹ • μ) = (ENNReal.ofReal (Real.sqrt c))⁻¹ * eLpNorm f 2 μ := by
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.inv_rpow,
    Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos hc, one_div]

private theorem memLp_of_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℝ}
    (hc : 0 < c) {f : α → ℂ} (hf : MemLp f 2 ((ENNReal.ofReal c)⁻¹ • μ)) : MemLp f 2 μ := by
  have h := hf.smul_measure (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
  rwa [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top,
    one_smul] at h

private theorem memLp_to_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℝ}
    (hc : 0 < c) {f : α → ℂ} (hf : MemLp f 2 μ) : MemLp f 2 ((ENNReal.ofReal c)⁻¹ • μ) :=
  hf.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')

private def lpRescale {α : Type*} [MeasurableSpace α] (μ : Measure α) {c : ℝ} (hc : 0 < c) :
    Lp ℂ 2 ((ENNReal.ofReal c)⁻¹ • μ) ≃ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (memLp_of_smul hc (Lp.memLp f)).toLp f
  invFun f := (memLp_to_smul hc (Lp.memLp f)).toLp f
  map_add' f g := by
    apply Lp.ext
    have hadd := (Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)).1 (Lp.coeFn_add f g)
    filter_upwards [(memLp_of_smul hc (Lp.memLp (f + g))).coeFn_toLp,
      (memLp_of_smul hc (Lp.memLp f)).coeFn_toLp, (memLp_of_smul hc (Lp.memLp g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_of_smul hc (Lp.memLp f)).toLp f)
        ((memLp_of_smul hc (Lp.memLp g)).toLp g), hadd] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
  map_smul' a f := by
    apply Lp.ext
    have hsmul := (Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)).1 (Lp.coeFn_smul a f)
    filter_upwards [(memLp_of_smul hc (Lp.memLp (a • f))).coeFn_toLp,
      (memLp_of_smul hc (Lp.memLp f)).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_of_smul hc (Lp.memLp f)).toLp f), hsmul] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply]
  left_inv f := Lp.ext <| (memLp_to_smul hc (Lp.memLp _)).coeFn_toLp.trans <|
    (Measure.ae_ennreal_smul_measure_iff (c := (ENNReal.ofReal c)⁻¹)
      (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)).2 (memLp_of_smul hc (Lp.memLp f)).coeFn_toLp
  right_inv f := Lp.ext <| (memLp_of_smul hc (Lp.memLp _)).coeFn_toLp.trans <|
    (Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)).1 (memLp_to_smul hc (Lp.memLp f)).coeFn_toLp

private theorem coeFn_lpRescale {α : Type*} [MeasurableSpace α] (μ : Measure α) {c : ℝ}
    (hc : 0 < c) (f : Lp ℂ 2 ((ENNReal.ofReal c)⁻¹ • μ)) : (lpRescale μ hc f : α → ℂ) =ᵐ[μ] f :=
  (memLp_of_smul hc (Lp.memLp f)).coeFn_toLp

private theorem coeFn_lpRescale_symm {α : Type*} [MeasurableSpace α] (μ : Measure α) {c : ℝ}
    (hc : 0 < c) (f : Lp ℂ 2 μ) :
    ((lpRescale μ hc).symm f : α → ℂ) =ᵐ[(ENNReal.ofReal c)⁻¹ • μ] f :=
  (memLp_to_smul hc (Lp.memLp f)).coeFn_toLp

private theorem norm_lpRescale {α : Type*} [MeasurableSpace α] (μ : Measure α) {c : ℝ}
    (hc : 0 < c) (f : Lp ℂ 2 ((ENNReal.ofReal c)⁻¹ • μ)) :
    ‖lpRescale μ hc f‖ = Real.sqrt c * ‖f‖ := by
  have h1 : ‖lpRescale μ hc f‖ = (eLpNorm (f : α → ℂ) 2 μ).toReal := by
    rw [Lp.norm_def]; congr 1; exact eLpNorm_congr_ae (coeFn_lpRescale μ hc f)
  rw [h1, Lp.norm_def, eLpNorm_smul_two μ hc, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg c), ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hc).ne', one_mul]

private def lpScaleEquiv {ι : Type*} (c : ℝ) (hc : c ≠ 0) :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun x := (c⁻¹ : ℂ) • x
  invFun x := (c : ℂ) • x
  map_add' x y := smul_add _ x y
  map_smul' a x := by simp only [RingHom.id_apply]; exact smul_comm _ _ _
  left_inv x := by
    dsimp only; rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hc), one_smul]
  right_inv x := by
    dsimp only; rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hc), one_smul]

/-- Isometric linear equivalence between `PeriodicBoxSobolev (b - a) 0` and
`L²(boxDomain a b, volume)` when `a j < b j` for all `j`. -/
def toL2 (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) :
    PeriodicBoxSobolev (fun j ↦ b j - a j) 0 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (boxDomain a b)) :=
  let V := boxVol fun j ↦ b j - a j
  have hV : 0 < V := boxVol_pos _
  have hsq : Real.sqrt V ≠ 0 := (Real.sqrt_pos.2 hV).ne'
  { ((toℓ2Equiv.trans (lpScaleEquiv (Real.sqrt V) hsq)).trans
      mFourierReprVol.symm.toLinearEquiv).trans
      ((torusLpEquivNorm hab).toLinearEquiv.trans (lpRescale (volume.restrict (boxDomain a b)) hV))
    with
    norm_map' := fun u ↦ by
      change ‖lpRescale (volume.restrict (boxDomain a b)) hV
        (torusLpEquivNorm hab (mFourierReprVol.symm ((Real.sqrt V : ℂ)⁻¹ • toℓ2 u)))‖ = ‖u‖
      rw [norm_lpRescale, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, norm_smul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg V), norm_toℓ2,
        ← mul_assoc, mul_inv_cancel₀ hsq, one_mul] }

private theorem toL2_apply_eq (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    toL2 a b hab u =
      lpRescale (volume.restrict (boxDomain a b)) (boxVol_pos fun j ↦ b j - a j)
        (torusLpEquivNorm hab (mFourierReprVol.symm
          (((Real.sqrt (boxVol fun j ↦ b j - a j) : ℝ) : ℂ)⁻¹ • toℓ2 u))) := rfl

private theorem toL2_symm_eq (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (f : Lp ℂ 2 (volume.restrict (boxDomain a b))) :
    (toL2 a b hab).symm f =
      ofℓ2 (((Real.sqrt (boxVol fun j ↦ b j - a j) : ℝ) : ℂ) •
        mFourierReprVol ((torusLpEquivNorm hab).symm
          ((lpRescale (volume.restrict (boxDomain a b)) (boxVol_pos fun j ↦ b j - a j)).symm f))) :=
  rfl

/-- `toL2` preserves the `L²` norm. -/
theorem norm_toL2 (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    ‖toL2 a b hab u‖ = ‖u‖ := (toL2 a b hab).norm_map u

/-- `toL2` preserves the Hilbert inner product. -/
theorem inner_toL2 (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    ⟪toL2 a b hab u, toL2 a b hab v⟫_ℂ = ⟪u, v⟫_ℂ := (toL2 a b hab).inner_map_map u v

/-- The Fourier coefficients of `(toL2 a b hab).symm f` are the box Fourier coefficients
`boxFourierCoeff a b f`. -/
theorem toL2_symm_coeff (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (f : Lp ℂ 2 (volume.restrict (boxDomain a b))) (k : Fin d → ℤ) :
    ((toL2 a b hab).symm f).coeff k = boxFourierCoeff a b f k := by
  let V := boxVol fun j ↦ b j - a j
  have hV : 0 < V := boxVol_pos _
  have hsq : Real.sqrt V ≠ 0 := (Real.sqrt_pos.2 hV).ne'
  let μ₀ := (ENNReal.ofReal V)⁻¹ • volume.restrict (boxDomain a b)
  let h : Lp ℂ 2 μ₀ := (lpRescale (volume.restrict (boxDomain a b)) hV).symm f
  let g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := (torusLpEquivNorm hab).symm h
  have hcoeff : ((toL2 a b hab).symm f).coeff k = UnitAddTorus.mFourierCoeff g k := by
    rw [toL2_symm_eq, ofℓ2_coeff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      mFourierReprVol_apply, normWeight_def, sobolevWeight_zero_left, mul_one, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hsq), one_mul]
  rw [hcoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, boxFourierCoeff_def]
  have hmp := measurePreserving_boxToTorus hab
  have hg_comp : (fun x ↦ g (boxToTorus a b x)) =ᵐ[μ₀] (f : (Fin d → ℝ) → ℂ) := by
    have h1 := coeFn_torusLpEquivNorm hab g
    rw [(torusLpEquivNorm hab).apply_symm_apply] at h1
    exact h1.symm.trans (coeFn_lpRescale_symm (volume.restrict (boxDomain a b)) hV f)
  have hmeas : AEStronglyMeasurable (fun z : UnitAddTorus (Fin d) ↦
      UnitAddTorus.mFourier (-k) z • g z) volume :=
    (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)
  have hint_eq := integral_map (φ := boxToTorus a b) (μ := μ₀)
    (f := fun z ↦ UnitAddTorus.mFourier (-k) z • g z)
    hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hmeas)
  rw [hmp.map_eq] at hint_eq; rw [hint_eq]
  have hcongr : (∫ x, UnitAddTorus.mFourier (-k) (boxToTorus a b x) • g (boxToTorus a b x) ∂μ₀) =
      ∫ x, f x * starRingEnd ℂ (boxChar a b k x) ∂μ₀ :=
    integral_congr_ae (hg_comp.mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [mFourier_boxToTorus hab (-k) x, ← starRingEnd_boxChar, smul_eq_mul, hx, mul_comm])
  rw [hcongr]
  simp only [μ₀, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hV.le,
    Complex.real_smul, Complex.ofReal_inv]
  rfl

/-- The box Fourier coefficients of `toL2 a b hab u` recover `u.coeff`. -/
@[simp] theorem boxFourierCoeff_toL2 (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) (k : Fin d → ℤ) :
    boxFourierCoeff a b (toL2 a b hab u) k = u.coeff k := by
  rw [← toL2_symm_coeff a b hab (toL2 a b hab u) k, LinearIsometryEquiv.symm_apply_apply]

/-- `toL2` maps the single-mode monomial `single (b - a) 0 k c` to `x ↦ c * boxChar a b k x`
almost everywhere on `boxDomain a b`. -/
theorem toL2_single (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (k : Fin d → ℤ) (c : ℂ) :
    (toL2 a b hab (single (fun j ↦ b j - a j) 0 k c) : (Fin d → ℝ) → ℂ) =ᵐ[
      volume.restrict (boxDomain a b)] fun x ↦ c * boxChar a b k x := by
  let L := fun j ↦ b j - a j
  let V := boxVol L
  have hV : 0 < V := boxVol_pos L
  have hsq : Real.sqrt V ≠ 0 := (Real.sqrt_pos.2 hV).ne'
  have hscale : ((Real.sqrt V : ℂ)⁻¹ • toℓ2 (single L 0 k c)) = lp.single 2 k c := by
    ext m
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, toℓ2_single, lp.single_apply, lp.single_apply,
      Pi.single_apply, Pi.single_apply]
    split_ifs with hm
    · rw [normWeight_def, sobolevWeight_zero_left, mul_one, Complex.real_smul, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hsq), one_mul]
    · simp
  have hstep1 :
      (toL2 a b hab (single L 0 k c) : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (boxDomain a b)]
        (torusLpEquivNorm hab (mFourierReprVol.symm (lp.single 2 k c)) : (Fin d → ℝ) → ℂ) := by
    rw [toL2_apply_eq, hscale]
    exact coeFn_lpRescale (volume.restrict (boxDomain a b)) hV _
  have hstep2 : (torusLpEquivNorm hab (mFourierReprVol.symm (lp.single 2 k c)) :
      (Fin d → ℝ) → ℂ) =ᵐ[(ENNReal.ofReal V)⁻¹ • volume.restrict (boxDomain a b)]
      fun x ↦ c * boxChar a b k x :=
    (coeFn_torusLpEquivNorm hab (mFourierReprVol.symm (lp.single 2 k c))).trans <|
      ((measurePreserving_boxToTorus hab).quasiMeasurePreserving.ae_eq_comp
        (mFourierReprVol_symm_single k c)).trans <|
        Eventually.of_forall fun x ↦ by simp [mFourier_boxToTorus hab]
  exact hstep1.trans
    ((Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)).1 hstep2)

/-- `toL2` intertwines Fourier-space conjugation `conj` with pointwise complex conjugation on
`L²(boxDomain a b)`. -/
theorem toL2_conj (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    (toL2 a b hab (conj u) : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (boxDomain a b)]
      fun x ↦ starRingEnd ℂ ((toL2 a b hab u) x) := by
  let μ := volume.restrict (boxDomain a b)
  let g : Lp ℂ 2 μ := Complex.conjLIE.toContinuousLinearMap.compLpL 2 μ (toL2 a b hab u)
  have hg : (g : (Fin d → ℝ) → ℂ) =ᵐ[μ] fun x ↦ starRingEnd ℂ ((toL2 a b hab u) x) :=
    Complex.conjLIE.toContinuousLinearMap.coeFn_compLpL (toL2 a b hab u)
  have heq : toL2 a b hab (conj u) = g := by
    apply (toL2 a b hab).symm.injective
    ext k
    rw [LinearIsometryEquiv.symm_apply_apply, conj_coeff, toL2_symm_coeff, boxFourierCoeff_def]
    have h1 : (∫ x in boxDomain a b, g x * starRingEnd ℂ (boxChar a b k x)) =
        ∫ x in boxDomain a b,
          starRingEnd ℂ ((toL2 a b hab u) x * starRingEnd ℂ (boxChar a b (-k) x)) :=
      integral_congr_ae (hg.mono fun x hx ↦ by
        simp only [hx, map_mul, starRingEnd_boxChar, neg_neg])
    rw [h1, integral_conj, ← Complex.conj_ofReal, ← map_inv₀, ← map_mul]
    congr 1
    exact (boxFourierCoeff_toL2 a b hab u (-k)).symm
  rw [heq]; exact hg

end L2Identification

end PeriodicBox
