module

public import PaperLib.Analysis.Fourier.ProductTorus
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Radix-2 Cooley–Tukey FFT, Separable Product-Torus Factorization, and Arithmetic Complexity

On power-of-two cyclic groups $\mathbb{Z}/2^k\mathbb{Z}$ (`ZMod (2 ^ k)`) and $d$-dimensional
power-of-two product tori $\prod_{i=0}^{d-1} \mathbb{Z}/2^{K_i}\mathbb{Z}$, the radix-2
decimation-in-time Cooley–Tukey algorithm recursively splits a length-$2^{k+1}$ signal into its
even- and odd-indexed half-length subsequences, evaluates the length-$2^k$ transforms, and combines
them by half-period twiddle-factor butterflies. Building on
`PaperLib.Analysis.Fourier.ProductTorus` and `PaperLib.Analysis.Fourier.CyclicPlancherel`,
this module develops:

1. **1D radix-2 decimation-in-time FFT and IFFT on `ZMod (2 ^ k)`**: `ZMod.evenHalf`,
   `ZMod.oddHalf`, twiddle factors `ZMod.cooleyTukeyTwiddle` / `ZMod.cooleyTukeyInvTwiddle`,
   butterflies `ZMod.cooleyTukeyButterfly` / `ZMod.cooleyTukeyInvButterfly`, recursive
   `ZMod.cooleyTukeyFFT` / `ZMod.cooleyTukeyIFFTSum` / `ZMod.cooleyTukeyIFFT`, exact equality with
   `ZMod.dft` (`𝓕`) and `ZMod.dft.symm` (`𝓕⁻`), inversion, linearity, and Plancherel identity.
2. **Separable $d$-dimensional radix-2 FFT and IFFT**: `ZMod.piVarRadix2FFT` and
   `ZMod.piVarRadix2IFFT` via sequential `List.finRange d` folds of `ZMod.axisTransform`, exact
   agreement with `ZMod.piVarDFT` / `ZMod.piVarIDFT`, and mutual inversion.
3. **Exact butterfly arithmetic counts and speedup**: `ZMod.radix2ButterflyCount`,
   `ZMod.radix2FFTAddCount`, `ZMod.radix2FFTMulCount`, `ZMod.radix2FFTOpCount`,
   `ZMod.piVarRadix2Size`, `ZMod.piVarRadix2AddCount`, `ZMod.piVarRadix2OpCount`, subtraction-free
   closed forms ($2 M(k) = k 2^k$, $A(k) = k 2^k$, $2 O(k) = 3 k 2^k$, $2 O(K) = 3 N(K) \log_2
   N(K)$), and strict savings over naive $N^2$ matvec.
4. **Zero-stage boundary and concrete witnesses**: $k = 0$ checks (`ZMod.radix2FFTOpCount_zero`,
   `ZMod.cooleyTukeyFFT_zero_stage`), 4-point `ZMod.fin4Radix2WitnessSignal` (`![1, 2, -1, 0]`,
   cost $12 < 16$), and $2 \times 4$ `ZMod.twoFourRadix2WitnessSignal` (`K = ![1, 2]`, size $8$,
   $24$ additions, cost $36 < 64$).

## Main declarations

* `ZMod.evenHalf`, `ZMod.oddHalf`, `ZMod.cooleyTukeyTwiddle`, `ZMod.cooleyTukeyInvTwiddle`,
  `ZMod.cooleyTukeyButterfly`, `ZMod.cooleyTukeyInvButterfly`, `ZMod.cooleyTukeyFFT`,
  `ZMod.cooleyTukeyIFFTSum`, `ZMod.cooleyTukeyIFFT`, `ZMod.cooleyTukeyFFT_eq_dft`,
  `ZMod.cooleyTukeyIFFT_eq_invDFT`, `ZMod.cooleyTukeyIFFT_cooleyTukeyFFT`,
  `ZMod.cooleyTukeyFFT_cooleyTukeyIFFT`, `ZMod.cooleyTukeyFFT_zero`, `ZMod.cooleyTukeyFFT_add`,
  `ZMod.cooleyTukeyFFT_smul`, `ZMod.sum_norm_cooleyTukeyFFT_sq_eq`.
* `ZMod.piVarRadix2FFT`, `ZMod.piVarRadix2IFFT`, `ZMod.piVarRadix2FFT_eq_piVarDFT`,
  `ZMod.piVarRadix2IFFT_eq_piVarIDFT`, `ZMod.piVarRadix2IFFT_piVarRadix2FFT`,
  `ZMod.piVarRadix2FFT_piVarRadix2IFFT`.
* `ZMod.radix2ButterflyCount`, `ZMod.radix2FFTAddCount`, `ZMod.radix2FFTMulCount`,
  `ZMod.radix2FFTOpCount`, `ZMod.piVarRadix2Size`, `ZMod.piVarRadix2AddCount`,
  `ZMod.piVarRadix2OpCount`, `ZMod.two_mul_radix2ButterflyCount`, `ZMod.radix2FFTAddCount_eq`,
  `ZMod.two_mul_radix2FFTOpCount`, `ZMod.piVarRadix2Size_eq_two_pow`, `ZMod.piVarRadix2AddCount_eq`,
  `ZMod.two_mul_piVarRadix2OpCount`, `ZMod.two_mul_piVarRadix2OpCount_eq_real_logb`,
  `ZMod.radix2FFTOpCount_lt_sq`, `ZMod.piVarRadix2OpCount_lt_sq`.
* `ZMod.fin4Radix2WitnessSignal`, `ZMod.twoFourMod`, `ZMod.twoFourRadix2WitnessSignal`.

## References

* Nils Wildt, Wolfgang Nowak, *Fast Karhunen-Loève Expansions via FFT-Accelerated Toeplitz
  Operators*, arXiv:2609.26459 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ZMod

namespace ZMod

/-! ### 1D Radix-2 Decimation-in-Time FFT and IFFT on `ZMod (2 ^ k)` -/

section Radix2OneD

/-- Even-indexed half-length subsequence of `f : ZMod (2 ^ (k + 1)) → ℂ`. -/
def evenHalf (k : ℕ) (f : ZMod (2 ^ (k + 1)) → ℂ) : ZMod (2 ^ k) → ℂ :=
  fun r ↦ f ((2 * r.val : ℕ) : ZMod (2 ^ (k + 1)))

theorem evenHalf_def (k : ℕ) (f : ZMod (2 ^ (k + 1)) → ℂ) :
    evenHalf k f = fun r ↦ f ((2 * r.val : ℕ) : ZMod (2 ^ (k + 1))) := by rfl

@[simp, grind =] theorem evenHalf_apply (k : ℕ) (f : ZMod (2 ^ (k + 1)) → ℂ)
    (r : ZMod (2 ^ k)) : evenHalf k f r = f ((2 * r.val : ℕ) : ZMod (2 ^ (k + 1))) := by rfl

/-- Odd-indexed half-length subsequence of `f : ZMod (2 ^ (k + 1)) → ℂ`. -/
def oddHalf (k : ℕ) (f : ZMod (2 ^ (k + 1)) → ℂ) : ZMod (2 ^ k) → ℂ :=
  fun r ↦ f ((2 * r.val + 1 : ℕ) : ZMod (2 ^ (k + 1)))

theorem oddHalf_def (k : ℕ) (f : ZMod (2 ^ (k + 1)) → ℂ) :
    oddHalf k f = fun r ↦ f ((2 * r.val + 1 : ℕ) : ZMod (2 ^ (k + 1))) := by rfl

@[simp, grind =] theorem oddHalf_apply (k : ℕ) (f : ZMod (2 ^ (k + 1)) → ℂ)
    (r : ZMod (2 ^ k)) : oddHalf k f r = f ((2 * r.val + 1 : ℕ) : ZMod (2 ^ (k + 1))) := by rfl

/-- Forward radix-2 Cooley–Tukey twiddle factor $e^{-2\pi i r / 2^{k+1}}$ on `ZMod (2 ^ k)`. -/
noncomputable def cooleyTukeyTwiddle (k : ℕ) (r : ZMod (2 ^ k)) : ℂ :=
  stdAddChar (-((r.val : ℕ) : ZMod (2 ^ (k + 1))))

theorem cooleyTukeyTwiddle_def (k : ℕ) :
    cooleyTukeyTwiddle k =
      fun r : ZMod (2 ^ k) ↦ stdAddChar (-((r.val : ℕ) : ZMod (2 ^ (k + 1)))) := by rfl

@[simp, grind =] theorem cooleyTukeyTwiddle_apply (k : ℕ) (r : ZMod (2 ^ k)) :
    cooleyTukeyTwiddle k r = stdAddChar (-((r.val : ℕ) : ZMod (2 ^ (k + 1)))) := by rfl

/-- Inverse radix-2 Cooley–Tukey twiddle factor $e^{+2\pi i r / 2^{k+1}}$ on `ZMod (2 ^ k)`. -/
noncomputable def cooleyTukeyInvTwiddle (k : ℕ) (r : ZMod (2 ^ k)) : ℂ :=
  stdAddChar ((r.val : ℕ) : ZMod (2 ^ (k + 1)))

theorem cooleyTukeyInvTwiddle_def (k : ℕ) :
    cooleyTukeyInvTwiddle k =
      fun r : ZMod (2 ^ k) ↦ stdAddChar ((r.val : ℕ) : ZMod (2 ^ (k + 1))) := by rfl

@[simp, grind =] theorem cooleyTukeyInvTwiddle_apply (k : ℕ) (r : ZMod (2 ^ k)) :
    cooleyTukeyInvTwiddle k r = stdAddChar ((r.val : ℕ) : ZMod (2 ^ (k + 1))) := by rfl

/-- Forward radix-2 Cooley–Tukey butterfly combining half-length transforms `E` and `O`. -/
noncomputable def cooleyTukeyButterfly (k : ℕ) (E O : ZMod (2 ^ k) → ℂ)
    (m : ZMod (2 ^ (k + 1))) : ℂ :=
  let r : ZMod (2 ^ k) := (m.val : ZMod (2 ^ k))
  let w : ℂ := cooleyTukeyTwiddle k r
  if m.val < 2 ^ k then E r + w * O r else E r - w * O r

theorem cooleyTukeyButterfly_def (k : ℕ) (E O : ZMod (2 ^ k) → ℂ) :
    cooleyTukeyButterfly k E O = fun m : ZMod (2 ^ (k + 1)) ↦
      if m.val < 2 ^ k then
        E (m.val : ZMod (2 ^ k)) +
          cooleyTukeyTwiddle k (m.val : ZMod (2 ^ k)) * O (m.val : ZMod (2 ^ k))
      else
        E (m.val : ZMod (2 ^ k)) -
          cooleyTukeyTwiddle k (m.val : ZMod (2 ^ k)) * O (m.val : ZMod (2 ^ k)) := by rfl

@[simp, grind =] theorem cooleyTukeyButterfly_apply (k : ℕ) (E O : ZMod (2 ^ k) → ℂ)
    (m : ZMod (2 ^ (k + 1))) :
    cooleyTukeyButterfly k E O m =
      if m.val < 2 ^ k then
        E (m.val : ZMod (2 ^ k)) +
          cooleyTukeyTwiddle k (m.val : ZMod (2 ^ k)) * O (m.val : ZMod (2 ^ k))
      else
        E (m.val : ZMod (2 ^ k)) -
          cooleyTukeyTwiddle k (m.val : ZMod (2 ^ k)) * O (m.val : ZMod (2 ^ k)) := by rfl

/-- Inverse radix-2 Cooley–Tukey butterfly combining half-length inverse sums `E` and `O`. -/
noncomputable def cooleyTukeyInvButterfly (k : ℕ) (E O : ZMod (2 ^ k) → ℂ)
    (m : ZMod (2 ^ (k + 1))) : ℂ :=
  let r : ZMod (2 ^ k) := (m.val : ZMod (2 ^ k))
  let w : ℂ := cooleyTukeyInvTwiddle k r
  if m.val < 2 ^ k then E r + w * O r else E r - w * O r

theorem cooleyTukeyInvButterfly_def (k : ℕ) (E O : ZMod (2 ^ k) → ℂ) :
    cooleyTukeyInvButterfly k E O = fun m : ZMod (2 ^ (k + 1)) ↦
      if m.val < 2 ^ k then
        E (m.val : ZMod (2 ^ k)) +
          cooleyTukeyInvTwiddle k (m.val : ZMod (2 ^ k)) * O (m.val : ZMod (2 ^ k))
      else
        E (m.val : ZMod (2 ^ k)) -
          cooleyTukeyInvTwiddle k (m.val : ZMod (2 ^ k)) * O (m.val : ZMod (2 ^ k)) := by rfl

@[simp, grind =] theorem cooleyTukeyInvButterfly_apply (k : ℕ) (E O : ZMod (2 ^ k) → ℂ)
    (m : ZMod (2 ^ (k + 1))) :
    cooleyTukeyInvButterfly k E O m =
      if m.val < 2 ^ k then
        E (m.val : ZMod (2 ^ k)) +
          cooleyTukeyInvTwiddle k (m.val : ZMod (2 ^ k)) * O (m.val : ZMod (2 ^ k))
      else
        E (m.val : ZMod (2 ^ k)) -
          cooleyTukeyInvTwiddle k (m.val : ZMod (2 ^ k)) * O (m.val : ZMod (2 ^ k)) := by rfl

/-- Recursive 1D radix-2 decimation-in-time Cooley–Tukey FFT on `ZMod (2 ^ k)`. -/
noncomputable def cooleyTukeyFFT : ∀ k : ℕ, (ZMod (2 ^ k) → ℂ) → (ZMod (2 ^ k) → ℂ)
  | 0, f => fun _ ↦ f 0
  | k + 1, f =>
      cooleyTukeyButterfly k (cooleyTukeyFFT k (evenHalf k f)) (cooleyTukeyFFT k (oddHalf k f))

/-- Base-stage (`k = 0`) function-level formula for `ZMod.cooleyTukeyFFT`. -/
theorem cooleyTukeyFFT_zero_stage (f : ZMod (2 ^ 0) → ℂ) :
    cooleyTukeyFFT 0 f = fun _ ↦ f 0 := by rfl

@[simp, grind =] theorem cooleyTukeyFFT_zero_stage_apply (f : ZMod (2 ^ 0) → ℂ)
    (m : ZMod (2 ^ 0)) : cooleyTukeyFFT 0 f m = f 0 := by rfl

theorem cooleyTukeyFFT_succ (k : ℕ) (f : ZMod (2 ^ (k + 1)) → ℂ) :
    cooleyTukeyFFT (k + 1) f = cooleyTukeyButterfly k
      (cooleyTukeyFFT k (evenHalf k f)) (cooleyTukeyFFT k (oddHalf k f)) := by rfl

@[simp, grind =] theorem cooleyTukeyFFT_succ_apply (k : ℕ) (f : ZMod (2 ^ (k + 1)) → ℂ)
    (m : ZMod (2 ^ (k + 1))) : cooleyTukeyFFT (k + 1) f m = cooleyTukeyButterfly k
      (cooleyTukeyFFT k (evenHalf k f)) (cooleyTukeyFFT k (oddHalf k f)) m := by rfl

/-- Unnormalized recursive 1D radix-2 inverse Cooley–Tukey sum on `ZMod (2 ^ k)`. -/
noncomputable def cooleyTukeyIFFTSum : ∀ k : ℕ, (ZMod (2 ^ k) → ℂ) → (ZMod (2 ^ k) → ℂ)
  | 0, g => fun _ ↦ g 0
  | k + 1, g =>
      cooleyTukeyInvButterfly k (cooleyTukeyIFFTSum k (evenHalf k g))
        (cooleyTukeyIFFTSum k (oddHalf k g))

theorem cooleyTukeyIFFTSum_zero_stage (g : ZMod (2 ^ 0) → ℂ) :
    cooleyTukeyIFFTSum 0 g = fun _ ↦ g 0 := by rfl

@[simp, grind =] theorem cooleyTukeyIFFTSum_zero_stage_apply (g : ZMod (2 ^ 0) → ℂ)
    (x : ZMod (2 ^ 0)) : cooleyTukeyIFFTSum 0 g x = g 0 := by rfl

theorem cooleyTukeyIFFTSum_succ (k : ℕ) (g : ZMod (2 ^ (k + 1)) → ℂ) :
    cooleyTukeyIFFTSum (k + 1) g = cooleyTukeyInvButterfly k
      (cooleyTukeyIFFTSum k (evenHalf k g)) (cooleyTukeyIFFTSum k (oddHalf k g)) := by rfl

@[simp, grind =] theorem cooleyTukeyIFFTSum_succ_apply (k : ℕ) (g : ZMod (2 ^ (k + 1)) → ℂ)
    (x : ZMod (2 ^ (k + 1))) : cooleyTukeyIFFTSum (k + 1) g x = cooleyTukeyInvButterfly k
      (cooleyTukeyIFFTSum k (evenHalf k g)) (cooleyTukeyIFFTSum k (oddHalf k g)) x := by rfl

/-- Normalized 1D radix-2 Cooley–Tukey IFFT on `ZMod (2 ^ k)`. -/
noncomputable def cooleyTukeyIFFT (k : ℕ) (g : ZMod (2 ^ k) → ℂ) : ZMod (2 ^ k) → ℂ :=
  ((2 ^ k : ℂ)⁻¹) • cooleyTukeyIFFTSum k g

theorem cooleyTukeyIFFT_def (k : ℕ) (g : ZMod (2 ^ k) → ℂ) :
    cooleyTukeyIFFT k g = ((2 ^ k : ℂ)⁻¹) • cooleyTukeyIFFTSum k g := by rfl

@[simp, grind =] theorem cooleyTukeyIFFT_apply (k : ℕ) (g : ZMod (2 ^ k) → ℂ)
    (x : ZMod (2 ^ k)) : cooleyTukeyIFFT k g x = ((2 ^ k : ℂ)⁻¹) * cooleyTukeyIFFTSum k g x := by
  rfl

private lemma eq_zero_zmod_pow_zero (x : ZMod (2 ^ 0)) : x = 0 := by
  have hx : x.val < 1 := by simpa [pow_zero] using x.val_lt
  rw [← natCast_zmod_val x, Nat.lt_one_iff.mp hx, Nat.cast_zero]

private def sumModTwoPowEquiv (k : ℕ) : ZMod (2 ^ k) ⊕ ZMod (2 ^ k) ≃ ZMod (2 ^ (k + 1)) where
  toFun s := match s with
    | Sum.inl r => ((2 * r.val : ℕ) : ZMod (2 ^ (k + 1)))
    | Sum.inr r => ((2 * r.val + 1 : ℕ) : ZMod (2 ^ (k + 1)))
  invFun j := if j.val % 2 = 0 then Sum.inl ((j.val / 2 : ℕ) : ZMod (2 ^ k))
    else Sum.inr ((j.val / 2 : ℕ) : ZMod (2 ^ k))
  left_inv s := by
    dsimp only; cases s with
    | inl r =>
      have hlt : 2 * r.val < 2 ^ (k + 1) := by have hr := r.val_lt; rw [pow_succ']; omega
      rw [val_natCast_of_lt hlt]
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
        natCast_zmod_val]
    | inr r =>
      have hlt : 2 * r.val + 1 < 2 ^ (k + 1) := by have hr := r.val_lt; rw [pow_succ']; omega
      rw [val_natCast_of_lt hlt]
      have hmod : (2 * r.val + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte, show (2 * r.val + 1) / 2 = r.val by omega, natCast_zmod_val]
  right_inv j := by
    dsimp only
    have hj : j.val < 2 * 2 ^ k := by simpa [pow_succ'] using j.val_lt
    have hlt : j.val / 2 < 2 ^ k := by omega
    split_ifs with hmod <;> dsimp only
    · rw [val_natCast_of_lt hlt, show 2 * (j.val / 2) = j.val by omega, natCast_zmod_val]
    · rw [val_natCast_of_lt hlt, show 2 * (j.val / 2) + 1 = j.val by omega, natCast_zmod_val]

private lemma sum_zmod_two_pow_succ {M : Type*} [AddCommMonoid M] (k : ℕ)
    (g : ZMod (2 ^ (k + 1)) → M) :
    ∑ j : ZMod (2 ^ (k + 1)), g j =
      (∑ r : ZMod (2 ^ k), g ((2 * r.val : ℕ) : ZMod (2 ^ (k + 1)))) +
        ∑ r : ZMod (2 ^ k), g ((2 * r.val + 1 : ℕ) : ZMod (2 ^ (k + 1))) := by
  rw [← (sumModTwoPowEquiv k).sum_comp, Fintype.sum_sum_type]; rfl

private lemma stdAddChar_two_mul_val_pos (k : ℕ) (r : ZMod (2 ^ k)) (m : ZMod (2 ^ (k + 1))) :
    stdAddChar (((2 * r.val : ℕ) : ZMod (2 ^ (k + 1))) * m) =
      stdAddChar (r * (m.val : ZMod (2 ^ k))) := by
  have hL : ((2 * r.val : ℕ) : ZMod (2 ^ (k + 1))) * m =
      ((2 * (r.val : ℤ) * (m.val : ℤ) : ℤ) : ZMod (2 ^ (k + 1))) := by
    push_cast; rw [natCast_zmod_val]
  have hR : r * (m.val : ZMod (2 ^ k)) =
      (((r.val : ℤ) * (m.val : ℤ) : ℤ) : ZMod (2 ^ k)) := by
    push_cast; rw [natCast_zmod_val]
  rw [hL, hR, stdAddChar_coe, stdAddChar_coe]; congr 1
  have h2k : ((2 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by decide))
  rw [show ((2 ^ (k + 1) : ℕ) : ℂ) = 2 * ((2 ^ k : ℕ) : ℂ) by push_cast; ring]
  push_cast; field_simp

private lemma stdAddChar_two_mul_val_neg (k : ℕ) (r : ZMod (2 ^ k)) (m : ZMod (2 ^ (k + 1))) :
    stdAddChar (-(((2 * r.val : ℕ) : ZMod (2 ^ (k + 1))) * m)) =
      stdAddChar (-(r * (m.val : ZMod (2 ^ k)))) := by
  rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, stdAddChar_two_mul_val_pos]

private lemma zmod_eq_half_add_val {k : ℕ} {m : ZMod (2 ^ (k + 1))} (hm : ¬m.val < 2 ^ k) :
    m = ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) +
      ((m.val : ZMod (2 ^ k)).val : ZMod (2 ^ (k + 1))) := by
  have hm_lt : m.val < 2 * 2 ^ k := by simpa [pow_succ'] using m.val_lt
  have hsub_lt : m.val - 2 ^ k < 2 ^ k := by omega
  have hcast : (m.val : ZMod (2 ^ k)) = ((m.val - 2 ^ k : ℕ) : ZMod (2 ^ k)) := by
    calc (m.val : ZMod (2 ^ k))
        = ((2 ^ k + (m.val - 2 ^ k) : ℕ) : ZMod (2 ^ k)) := by
          rw [show 2 ^ k + (m.val - 2 ^ k) = m.val by omega]
      _ = ((2 ^ k : ℕ) : ZMod (2 ^ k)) + ((m.val - 2 ^ k : ℕ) : ZMod (2 ^ k)) := Nat.cast_add _ _
      _ = ((m.val - 2 ^ k : ℕ) : ZMod (2 ^ k)) := by rw [natCast_self, zero_add]
  rw [hcast, val_natCast_of_lt hsub_lt, ← Nat.cast_add,
    show 2 ^ k + (m.val - 2 ^ k) = m.val by omega, natCast_zmod_val]

private lemma stdAddChar_pos_eq_invTwiddle (k : ℕ) (m : ZMod (2 ^ (k + 1))) :
    stdAddChar m =
      if m.val < 2 ^ k then cooleyTukeyInvTwiddle k (m.val : ZMod (2 ^ k))
      else -cooleyTukeyInvTwiddle k (m.val : ZMod (2 ^ k)) := by
  rw [cooleyTukeyInvTwiddle_apply]; split_ifs with hm
  · rw [val_natCast_of_lt hm, natCast_zmod_val]
  · have hhalf : stdAddChar ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = -1 :=
      stdAddChar_half_period (by ring)
    nth_rw 1 [zmod_eq_half_add_val hm]; rw [AddChar.map_add_eq_mul, hhalf, neg_one_mul]

private lemma stdAddChar_neg_eq_twiddle (k : ℕ) (m : ZMod (2 ^ (k + 1))) :
    stdAddChar (-m) =
      if m.val < 2 ^ k then cooleyTukeyTwiddle k (m.val : ZMod (2 ^ k))
      else -cooleyTukeyTwiddle k (m.val : ZMod (2 ^ k)) := by
  rw [cooleyTukeyTwiddle_apply]; split_ifs with hm
  · rw [val_natCast_of_lt hm, natCast_zmod_val]
  · have hhalf_neg : -((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) =
        ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by
      rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, ← two_mul, ← pow_succ', natCast_self]
    have hhalf_char : stdAddChar (-((2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))) = -1 := by
      rw [hhalf_neg]; exact stdAddChar_half_period (by ring)
    nth_rw 1 [zmod_eq_half_add_val hm]
    rw [neg_add, AddChar.map_add_eq_mul, hhalf_char, neg_one_mul]

/-- Correctness of the 1D radix-2 Cooley–Tukey FFT: `cooleyTukeyFFT k f = 𝓕 f`. -/
theorem cooleyTukeyFFT_eq_dft :
    ∀ (k : ℕ) (f : ZMod (2 ^ k) → ℂ), cooleyTukeyFFT k f = 𝓕 f
  | 0, f => by
    ext m
    rw [eq_zero_zmod_pow_zero m, cooleyTukeyFFT_zero_stage_apply, dft_apply_zero,
      Finset.sum_eq_single 0 (fun b _ hb ↦ absurd (eq_zero_zmod_pow_zero b) hb)
        (fun h ↦ absurd (Finset.mem_univ 0) h)]
  | k + 1, f => by
    ext m
    have ihE := congrFun (cooleyTukeyFFT_eq_dft k (evenHalf k f)) (m.val : ZMod (2 ^ k))
    have ihO := congrFun (cooleyTukeyFFT_eq_dft k (oddHalf k f)) (m.val : ZMod (2 ^ k))
    have hE :
        ∑ r : ZMod (2 ^ k),
            stdAddChar (-(((2 * r.val : ℕ) : ZMod (2 ^ (k + 1))) * m)) •
              f ((2 * r.val : ℕ) : ZMod (2 ^ (k + 1))) =
          𝓕 (evenHalf k f) (m.val : ZMod (2 ^ k)) := by
      rw [dft_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [stdAddChar_two_mul_val_neg, evenHalf_apply]
    have hO :
        ∑ r : ZMod (2 ^ k),
            stdAddChar (-(((2 * r.val + 1 : ℕ) : ZMod (2 ^ (k + 1))) * m)) •
              f ((2 * r.val + 1 : ℕ) : ZMod (2 ^ (k + 1))) =
          stdAddChar (-m) * 𝓕 (oddHalf k f) (m.val : ZMod (2 ^ k)) := by
      rw [dft_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hexp : -(((2 * r.val + 1 : ℕ) : ZMod (2 ^ (k + 1))) * m) =
          -m + -(((2 * r.val : ℕ) : ZMod (2 ^ (k + 1))) * m) := by push_cast; ring
      rw [hexp, AddChar.map_add_eq_mul, stdAddChar_two_mul_val_neg, oddHalf_apply, smul_eq_mul,
        smul_eq_mul, mul_assoc]
    rw [cooleyTukeyFFT_succ_apply, cooleyTukeyButterfly_apply, ihE, ihO]
    conv_rhs => rw [dft_apply, sum_zmod_two_pow_succ, hE, hO, stdAddChar_neg_eq_twiddle]
    split_ifs with hm
    · rfl
    · ring

private lemma cooleyTukeyIFFTSum_eq_sum :
    ∀ (k : ℕ) (g : ZMod (2 ^ k) → ℂ) (x : ZMod (2 ^ k)),
      cooleyTukeyIFFTSum k g x = ∑ j : ZMod (2 ^ k), stdAddChar (j * x) * g j
  | 0, g, x => by
    rw [eq_zero_zmod_pow_zero x, cooleyTukeyIFFTSum_zero_stage_apply,
      Finset.sum_eq_single 0 (fun b _ hb ↦ absurd (eq_zero_zmod_pow_zero b) hb)
        (fun h ↦ absurd (Finset.mem_univ 0) h)]
    simp
  | k + 1, g, x => by
    have ihE := cooleyTukeyIFFTSum_eq_sum k (evenHalf k g) (x.val : ZMod (2 ^ k))
    have ihO := cooleyTukeyIFFTSum_eq_sum k (oddHalf k g) (x.val : ZMod (2 ^ k))
    rw [cooleyTukeyIFFTSum_succ_apply, cooleyTukeyInvButterfly_apply, ihE, ihO,
      sum_zmod_two_pow_succ]
    have hE :
        ∑ r : ZMod (2 ^ k),
            stdAddChar (((2 * r.val : ℕ) : ZMod (2 ^ (k + 1))) * x) *
              g ((2 * r.val : ℕ) : ZMod (2 ^ (k + 1))) =
          ∑ r : ZMod (2 ^ k), stdAddChar (r * (x.val : ZMod (2 ^ k))) * evenHalf k g r :=
      Finset.sum_congr rfl fun r _ ↦ by rw [stdAddChar_two_mul_val_pos, evenHalf_apply]
    have hO :
        ∑ r : ZMod (2 ^ k),
            stdAddChar (((2 * r.val + 1 : ℕ) : ZMod (2 ^ (k + 1))) * x) *
              g ((2 * r.val + 1 : ℕ) : ZMod (2 ^ (k + 1))) =
          stdAddChar x *
            ∑ r : ZMod (2 ^ k), stdAddChar (r * (x.val : ZMod (2 ^ k))) * oddHalf k g r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hexp : ((2 * r.val + 1 : ℕ) : ZMod (2 ^ (k + 1))) * x =
          x + ((2 * r.val : ℕ) : ZMod (2 ^ (k + 1))) * x := by push_cast; ring
      rw [hexp, AddChar.map_add_eq_mul, stdAddChar_two_mul_val_pos, oddHalf_apply, mul_assoc]
    rw [hE, hO, stdAddChar_pos_eq_invTwiddle]
    split_ifs with hx
    · rfl
    · ring

/-- Correctness of the 1D radix-2 Cooley–Tukey IFFT: `cooleyTukeyIFFT k g = 𝓕⁻ g`. -/
theorem cooleyTukeyIFFT_eq_invDFT (k : ℕ) (g : ZMod (2 ^ k) → ℂ) :
    cooleyTukeyIFFT k g = 𝓕⁻ g := by
  ext x
  rw [cooleyTukeyIFFT_apply, cooleyTukeyIFFTSum_eq_sum, invDFT_apply, smul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [smul_eq_mul]

/-- Exact left inversion for 1D radix-2 Cooley–Tukey FFT and IFFT. -/
@[simp] theorem cooleyTukeyIFFT_cooleyTukeyFFT (k : ℕ) (f : ZMod (2 ^ k) → ℂ) :
    cooleyTukeyIFFT k (cooleyTukeyFFT k f) = f := by
  rw [cooleyTukeyIFFT_eq_invDFT, cooleyTukeyFFT_eq_dft, dft.symm_apply_apply]

/-- Exact right inversion for 1D radix-2 Cooley–Tukey FFT and IFFT. -/
@[simp] theorem cooleyTukeyFFT_cooleyTukeyIFFT (k : ℕ) (g : ZMod (2 ^ k) → ℂ) :
    cooleyTukeyFFT k (cooleyTukeyIFFT k g) = g := by
  rw [cooleyTukeyFFT_eq_dft, cooleyTukeyIFFT_eq_invDFT, dft.apply_symm_apply]

/-- The 1D radix-2 Cooley–Tukey FFT maps `0` to `0`. -/
@[simp] theorem cooleyTukeyFFT_zero (k : ℕ) : cooleyTukeyFFT k 0 = 0 := by
  rw [cooleyTukeyFFT_eq_dft, dft.map_zero]

/-- Additivity of the 1D radix-2 Cooley–Tukey FFT. -/
theorem cooleyTukeyFFT_add (k : ℕ) (f g : ZMod (2 ^ k) → ℂ) :
    cooleyTukeyFFT k (f + g) = cooleyTukeyFFT k f + cooleyTukeyFFT k g := by
  rw [cooleyTukeyFFT_eq_dft, cooleyTukeyFFT_eq_dft, cooleyTukeyFFT_eq_dft, dft.map_add]

/-- Complex scalar homogeneity of the 1D radix-2 Cooley–Tukey FFT. -/
theorem cooleyTukeyFFT_smul (k : ℕ) (c : ℂ) (f : ZMod (2 ^ k) → ℂ) :
    cooleyTukeyFFT k (c • f) = c • cooleyTukeyFFT k f := by
  rw [cooleyTukeyFFT_eq_dft, cooleyTukeyFFT_eq_dft, dft.map_smul]

/-- Norm-square Plancherel identity for the 1D radix-2 Cooley–Tukey FFT. -/
theorem sum_norm_cooleyTukeyFFT_sq_eq (k : ℕ) (f : ZMod (2 ^ k) → ℂ) :
    ∑ m : ZMod (2 ^ k), ‖cooleyTukeyFFT k f m‖ ^ 2 =
      (2 ^ k : ℝ) * ∑ j : ZMod (2 ^ k), ‖f j‖ ^ 2 := by
  rw [cooleyTukeyFFT_eq_dft, sum_norm_dft_sq_eq, Nat.cast_pow, Nat.cast_ofNat]

end Radix2OneD

/-! ### Separable $d$-Dimensional Radix-2 FFT on Product Tori -/

section Radix2MultiAxis

/-- Separable $d$-dimensional radix-2 Cooley–Tukey FFT on `(i : Fin d) → ZMod (2 ^ K i)`. -/
noncomputable def piVarRadix2FFT {d : ℕ} (K : Fin d → ℕ)
    (f : ((i : Fin d) → ZMod (2 ^ K i)) → ℂ) : ((i : Fin d) → ZMod (2 ^ K i)) → ℂ :=
  (List.finRange d).foldl
    (fun acc i ↦ axisTransform (fun j ↦ 2 ^ K j) i (cooleyTukeyFFT (K i)) acc) f

theorem piVarRadix2FFT_def {d : ℕ} (K : Fin d → ℕ) (f : ((i : Fin d) → ZMod (2 ^ K i)) → ℂ) :
    piVarRadix2FFT K f = (List.finRange d).foldl
      (fun acc i ↦ axisTransform (fun j ↦ 2 ^ K j) i (cooleyTukeyFFT (K i)) acc) f := by rfl

@[simp, grind =] theorem piVarRadix2FFT_apply {d : ℕ} (K : Fin d → ℕ)
    (f : ((i : Fin d) → ZMod (2 ^ K i)) → ℂ) (x : (i : Fin d) → ZMod (2 ^ K i)) :
    piVarRadix2FFT K f x = (List.finRange d).foldl
      (fun acc i ↦ axisTransform (fun j ↦ 2 ^ K j) i (cooleyTukeyFFT (K i)) acc) f x := by rfl

/-- Separable $d$-dimensional radix-2 Cooley–Tukey IFFT on `(i : Fin d) → ZMod (2 ^ K i)`. -/
noncomputable def piVarRadix2IFFT {d : ℕ} (K : Fin d → ℕ)
    (g : ((i : Fin d) → ZMod (2 ^ K i)) → ℂ) : ((i : Fin d) → ZMod (2 ^ K i)) → ℂ :=
  (List.finRange d).foldl
    (fun acc i ↦ axisTransform (fun j ↦ 2 ^ K j) i (cooleyTukeyIFFT (K i)) acc) g

theorem piVarRadix2IFFT_def {d : ℕ} (K : Fin d → ℕ) (g : ((i : Fin d) → ZMod (2 ^ K i)) → ℂ) :
    piVarRadix2IFFT K g = (List.finRange d).foldl
      (fun acc i ↦ axisTransform (fun j ↦ 2 ^ K j) i (cooleyTukeyIFFT (K i)) acc) g := by rfl

@[simp, grind =] theorem piVarRadix2IFFT_apply {d : ℕ} (K : Fin d → ℕ)
    (g : ((i : Fin d) → ZMod (2 ^ K i)) → ℂ) (x : (i : Fin d) → ZMod (2 ^ K i)) :
    piVarRadix2IFFT K g x = (List.finRange d).foldl
      (fun acc i ↦ axisTransform (fun j ↦ 2 ^ K j) i (cooleyTukeyIFFT (K i)) acc) g x := by rfl

/-- Correctness of the separable $d$-dimensional radix-2 FFT: it equals `ZMod.piVarDFT`. -/
theorem piVarRadix2FFT_eq_piVarDFT {d : ℕ} (K : Fin d → ℕ)
    (f : ((i : Fin d) → ZMod (2 ^ K i)) → ℂ) :
    piVarRadix2FFT K f = piVarDFT (fun j ↦ 2 ^ K j) f :=
  foldl_axisTransform_eq_piVarDFT (fun j ↦ 2 ^ K j) (fun k ↦ cooleyTukeyFFT (K k))
    (fun k g ↦ cooleyTukeyFFT_eq_dft (K k) g) f

/-- Correctness of the separable $d$-dimensional radix-2 IFFT: it equals `ZMod.piVarIDFT`. -/
theorem piVarRadix2IFFT_eq_piVarIDFT {d : ℕ} (K : Fin d → ℕ)
    (g : ((i : Fin d) → ZMod (2 ^ K i)) → ℂ) :
    piVarRadix2IFFT K g = piVarIDFT (fun j ↦ 2 ^ K j) g :=
  foldl_axisTransform_eq_piVarIDFT (fun j ↦ 2 ^ K j) (fun k ↦ cooleyTukeyIFFT (K k))
    (fun k h ↦ cooleyTukeyIFFT_eq_invDFT (K k) h) g

/-- Exact left inversion for the separable $d$-dimensional radix-2 FFT and IFFT. -/
@[simp] theorem piVarRadix2IFFT_piVarRadix2FFT {d : ℕ} (K : Fin d → ℕ)
    (f : ((i : Fin d) → ZMod (2 ^ K i)) → ℂ) :
    piVarRadix2IFFT K (piVarRadix2FFT K f) = f := by
  rw [piVarRadix2IFFT_eq_piVarIDFT, piVarRadix2FFT_eq_piVarDFT, piVarIDFT_piVarDFT]

/-- Exact right inversion for the separable $d$-dimensional radix-2 FFT and IFFT. -/
@[simp] theorem piVarRadix2FFT_piVarRadix2IFFT {d : ℕ} (K : Fin d → ℕ)
    (g : ((i : Fin d) → ZMod (2 ^ K i)) → ℂ) :
    piVarRadix2FFT K (piVarRadix2IFFT K g) = g := by
  rw [piVarRadix2FFT_eq_piVarDFT, piVarRadix2IFFT_eq_piVarIDFT, piVarDFT_piVarIDFT]

end Radix2MultiAxis

/-! ### Exact Butterfly Arithmetic Complexity and Logarithmic Speedup -/

section Complexity

/-- Number of radix-2 butterfly pairs executed by `ZMod.cooleyTukeyFFT k`. -/
def radix2ButterflyCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * radix2ButterflyCount k + 2 ^ k

@[simp] theorem radix2ButterflyCount_zero : radix2ButterflyCount 0 = 0 := by rfl

@[simp] theorem radix2ButterflyCount_succ (k : ℕ) :
    radix2ButterflyCount (k + 1) = 2 * radix2ButterflyCount k + 2 ^ k := by rfl

/-- Exact number of complex additions/subtractions executed by `ZMod.cooleyTukeyFFT k`. -/
def radix2FFTAddCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * radix2FFTAddCount k + 2 * 2 ^ k

@[simp] theorem radix2FFTAddCount_zero : radix2FFTAddCount 0 = 0 := by rfl

@[simp] theorem radix2FFTAddCount_succ (k : ℕ) :
    radix2FFTAddCount (k + 1) = 2 * radix2FFTAddCount k + 2 * 2 ^ k := by rfl

/-- Exact number of complex multiplications executed by `ZMod.cooleyTukeyFFT k`. -/
def radix2FFTMulCount (k : ℕ) : ℕ := radix2ButterflyCount k

theorem radix2FFTMulCount_def : radix2FFTMulCount = radix2ButterflyCount := by rfl

@[simp, grind =] theorem radix2FFTMulCount_apply (k : ℕ) :
    radix2FFTMulCount k = radix2ButterflyCount k := by rfl

/-- Total complex arithmetic operation count executed by `ZMod.cooleyTukeyFFT k`. -/
def radix2FFTOpCount (k : ℕ) : ℕ := radix2FFTAddCount k + radix2FFTMulCount k

theorem radix2FFTOpCount_def :
    radix2FFTOpCount = fun k ↦ radix2FFTAddCount k + radix2FFTMulCount k := by rfl

@[simp, grind =] theorem radix2FFTOpCount_apply (k : ℕ) :
    radix2FFTOpCount k = radix2FFTAddCount k + radix2FFTMulCount k := by rfl

/-- Total grid cardinality $\prod_{i=0}^{d-1} 2^{K_i}$ of the dyadic product torus. -/
def piVarRadix2Size {d : ℕ} (K : Fin d → ℕ) : ℕ := ∏ i : Fin d, 2 ^ K i

theorem piVarRadix2Size_def (d : ℕ) : piVarRadix2Size (d := d) = fun K ↦ ∏ i : Fin d, 2 ^ K i := by
  rfl

@[simp, grind =] theorem piVarRadix2Size_apply {d : ℕ} (K : Fin d → ℕ) :
    piVarRadix2Size K = ∏ i : Fin d, 2 ^ K i := by rfl

/-- Total complex addition count of `ZMod.piVarRadix2FFT K`. -/
def piVarRadix2AddCount {d : ℕ} (K : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, 2 ^ K j) * radix2FFTAddCount (K i)

theorem piVarRadix2AddCount_def (d : ℕ) :
    piVarRadix2AddCount (d := d) =
      fun K ↦ ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, 2 ^ K j) * radix2FFTAddCount (K i) := by
  rfl

@[simp, grind =] theorem piVarRadix2AddCount_apply {d : ℕ} (K : Fin d → ℕ) :
    piVarRadix2AddCount K =
      ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, 2 ^ K j) * radix2FFTAddCount (K i) := by rfl

/-- Total complex arithmetic operation count of `ZMod.piVarRadix2FFT K`. -/
def piVarRadix2OpCount {d : ℕ} (K : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, 2 ^ K j) * radix2FFTOpCount (K i)

theorem piVarRadix2OpCount_def (d : ℕ) :
    piVarRadix2OpCount (d := d) =
      fun K ↦ ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, 2 ^ K j) * radix2FFTOpCount (K i) := by
  rfl

@[simp, grind =] theorem piVarRadix2OpCount_apply {d : ℕ} (K : Fin d → ℕ) :
    piVarRadix2OpCount K =
      ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, 2 ^ K j) * radix2FFTOpCount (K i) := by rfl

/-- Exact subtraction-free closed form $2 \cdot \mathrm{radix2ButterflyCount}(k) = k \cdot 2^k$. -/
theorem two_mul_radix2ButterflyCount (k : ℕ) : 2 * radix2ButterflyCount k = k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [radix2ButterflyCount_succ, mul_add, ← mul_assoc, mul_comm 2 2, mul_assoc, ih, pow_succ']
    ring

/-- Exact closed form $\mathrm{radix2FFTAddCount}(k) = k \cdot 2^k$. -/
theorem radix2FFTAddCount_eq (k : ℕ) : radix2FFTAddCount k = k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [radix2FFTAddCount_succ, ih, pow_succ']; ring

/-- Exact subtraction-free closed form $2 \cdot \mathrm{radix2FFTOpCount}(k) = 3 k \cdot 2^k$. -/
theorem two_mul_radix2FFTOpCount (k : ℕ) : 2 * radix2FFTOpCount k = 3 * k * 2 ^ k := by
  rw [radix2FFTOpCount_apply, radix2FFTMulCount_apply, mul_add, radix2FFTAddCount_eq,
    two_mul_radix2ButterflyCount]; ring

/-- Product-torus cardinality as a power of two: $\mathrm{piVarRadix2Size}(K) = 2^{\sum_i K_i}$. -/
theorem piVarRadix2Size_eq_two_pow {d : ℕ} (K : Fin d → ℕ) :
    piVarRadix2Size K = 2 ^ ∑ i : Fin d, K i := by
  rw [piVarRadix2Size_apply, Finset.prod_pow_eq_pow_sum]

/-- Exact multi-axis addition count:
$\mathrm{piVarRadix2AddCount}(K) = (\sum_i K_i) \cdot \mathrm{piVarRadix2Size}(K)$. -/
theorem piVarRadix2AddCount_eq {d : ℕ} (K : Fin d → ℕ) :
    piVarRadix2AddCount K = (∑ i : Fin d, K i) * piVarRadix2Size K := by
  rw [piVarRadix2AddCount_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [radix2FFTAddCount_eq, piVarRadix2Size_apply]
  calc (∏ j ∈ Finset.univ.erase i, 2 ^ K j) * (K i * 2 ^ K i)
      = K i * ((∏ j ∈ Finset.univ.erase i, 2 ^ K j) * 2 ^ K i) := by ring
    _ = K i * ∏ j : Fin d, 2 ^ K j := by
        rw [Finset.prod_erase_mul Finset.univ (fun j ↦ 2 ^ K j) (Finset.mem_univ i)]

/-- Exact subtraction-free multi-axis operation count:
$2 \cdot \mathrm{piVarRadix2OpCount}(K) = 3 (\sum_i K_i) \cdot \mathrm{piVarRadix2Size}(K)$. -/
theorem two_mul_piVarRadix2OpCount {d : ℕ} (K : Fin d → ℕ) :
    2 * piVarRadix2OpCount K = 3 * (∑ i : Fin d, K i) * piVarRadix2Size K := by
  rw [piVarRadix2OpCount_apply, Finset.mul_sum, mul_assoc 3, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, mul_comm 2 _, mul_assoc, two_mul_radix2FFTOpCount, piVarRadix2Size_apply]
  calc (∏ j ∈ Finset.univ.erase i, 2 ^ K j) * (3 * K i * 2 ^ K i)
      = 3 * K i * ((∏ j ∈ Finset.univ.erase i, 2 ^ K j) * 2 ^ K i) := by ring
    _ = 3 * K i * ∏ j : Fin d, 2 ^ K j := by
        rw [Finset.prod_erase_mul Finset.univ (fun j ↦ 2 ^ K j) (Finset.mem_univ i)]
    _ = 3 * (K i * ∏ j : Fin d, 2 ^ K j) := by ring

/-- Logarithmic scaling law on $\mathbb{R}$:
$2 \cdot \mathrm{piVarRadix2OpCount}(K) = 3 N(K) \log_2 N(K)$,
where $N(K) = \mathrm{piVarRadix2Size}(K)$. -/
theorem two_mul_piVarRadix2OpCount_eq_real_logb {d : ℕ} (K : Fin d → ℕ) :
    2 * (piVarRadix2OpCount K : ℝ) =
      3 * (piVarRadix2Size K : ℝ) * Real.logb 2 (piVarRadix2Size K) := by
  have hcast := congrArg (Nat.cast : ℕ → ℝ) (two_mul_piVarRadix2OpCount K)
  push_cast at hcast
  have hlog : Real.logb 2 (piVarRadix2Size K : ℝ) = ((∑ i : Fin d, K i : ℕ) : ℝ) := by
    rw [piVarRadix2Size_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hcast, hlog, Nat.cast_sum]; ring

private lemma three_mul_lt_two_mul_two_pow_of_le {k : ℕ} (hk : 3 ≤ k) :
    3 * k < 2 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 3 ≤ 2 * 2 ^ m := le_of_lt (lt_of_le_of_lt (by omega) ih)
    rw [pow_succ']; omega

/-- Strict 1D FFT speedup over naive $(2^k)^2$ matrix-vector multiplication for every $k \ge 3$. -/
theorem radix2FFTOpCount_lt_sq {k : ℕ} (hk : 3 ≤ k) : radix2FFTOpCount k < (2 ^ k) ^ 2 := by
  have hlin : 3 * k < 2 * 2 ^ k := three_mul_lt_two_mul_two_pow_of_le hk
  have hmul : 2 * radix2FFTOpCount k < 2 * (2 ^ k) ^ 2 := by
    rw [two_mul_radix2FFTOpCount, sq]
    calc 3 * k * 2 ^ k
        < (2 * 2 ^ k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlin (pow_pos (by decide) k)
      _ = 2 * (2 ^ k * 2 ^ k) := by ring
  omega

/-- Strict multi-axis FFT speedup over naive $N^2$ matvec whenever $3 \le \sum_i K_i$. -/
theorem piVarRadix2OpCount_lt_sq {d : ℕ} {K : Fin d → ℕ} (hK : 3 ≤ ∑ i : Fin d, K i) :
    piVarRadix2OpCount K < (piVarRadix2Size K) ^ 2 := by
  set S : ℕ := ∑ i : Fin d, K i
  have hlin : 3 * S < 2 * 2 ^ S := three_mul_lt_two_mul_two_pow_of_le hK
  have hmul : 2 * piVarRadix2OpCount K < 2 * (piVarRadix2Size K) ^ 2 := by
    rw [two_mul_piVarRadix2OpCount, piVarRadix2Size_eq_two_pow, sq]
    calc 3 * S * 2 ^ S
        < (2 * 2 ^ S) * 2 ^ S := Nat.mul_lt_mul_of_pos_right hlin (pow_pos (by decide) S)
      _ = 2 * (2 ^ S * 2 ^ S) := by ring
  omega

end Complexity

/-! ### Zero-Stage Boundary Check and Concrete 1D and 2D Witnesses -/

section Witnesses

/-- Zero-stage boundary check: `ZMod.cooleyTukeyFFT 0` performs zero arithmetic operations. -/
theorem radix2FFTOpCount_zero : radix2FFTOpCount 0 = 0 := by
  rw [radix2FFTOpCount_apply, radix2FFTAddCount_zero, radix2FFTMulCount_apply,
    radix2ButterflyCount_zero]

/-- Concrete 4-point signal `![1, 2, -1, 0]` on `ZMod (2 ^ 2)`. -/
def fin4Radix2WitnessSignal (j : ZMod (2 ^ 2)) : ℂ :=
  (![1, 2, -1, 0] : Fin (2 ^ 2) → ℂ) ⟨j.val, j.val_lt⟩

theorem fin4Radix2WitnessSignal_def :
    fin4Radix2WitnessSignal =
      fun j : ZMod (2 ^ 2) ↦ (![1, 2, -1, 0] : Fin (2 ^ 2) → ℂ) ⟨j.val, j.val_lt⟩ := by rfl

@[simp, grind =] theorem fin4Radix2WitnessSignal_apply (j : ZMod (2 ^ 2)) :
    fin4Radix2WitnessSignal j = (![1, 2, -1, 0] : Fin (2 ^ 2) → ℂ) ⟨j.val, j.val_lt⟩ := by rfl

/-- `ZMod.cooleyTukeyFFT 2` agrees with `ZMod.dft` on `ZMod.fin4Radix2WitnessSignal`. -/
theorem cooleyTukeyFFT_fin4Radix2WitnessSignal_eq_dft :
    cooleyTukeyFFT 2 fin4Radix2WitnessSignal = 𝓕 fin4Radix2WitnessSignal :=
  cooleyTukeyFFT_eq_dft 2 fin4Radix2WitnessSignal

private lemma stdAddChar_neg_one_zmodFour : stdAddChar (-1 : ZMod 4) = -Complex.I := by
  rw [show (-1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by rfl, stdAddChar_coe]
  have hexp : (2 * ↑Real.pi * Complex.I * ((-1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ)) =
      ↑(-(Real.pi / 2)) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma cooleyTukeyFFT_fin4_eval (m : ZMod (2 ^ 2)) :
    cooleyTukeyFFT 2 fin4Radix2WitnessSignal m =
      1 + 2 * stdAddChar (-m) - stdAddChar (-(2 * m)) := by
  have huniv : (Finset.univ : Finset (ZMod (2 ^ 2))) = {0, 1, 2, 3} := by decide
  have h01 : (0 : ZMod (2 ^ 2)) ≠ 1 := by decide
  have h02 : (0 : ZMod (2 ^ 2)) ≠ 2 := by decide
  have h03 : (0 : ZMod (2 ^ 2)) ≠ 3 := by decide
  have h12 : (1 : ZMod (2 ^ 2)) ≠ 2 := by decide
  have h13 : (1 : ZMod (2 ^ 2)) ≠ 3 := by decide
  have h23 : (2 : ZMod (2 ^ 2)) ≠ 3 := by decide
  have hf0 : fin4Radix2WitnessSignal 0 = 1 := by
    rw [fin4Radix2WitnessSignal_apply, show (⟨(0 : ZMod (2 ^ 2)).val, _⟩ : Fin (2 ^ 2)) = 0 from
      Fin.ext (by decide)]; rfl
  have hf1 : fin4Radix2WitnessSignal 1 = 2 := by
    rw [fin4Radix2WitnessSignal_apply, show (⟨(1 : ZMod (2 ^ 2)).val, _⟩ : Fin (2 ^ 2)) = 1 from
      Fin.ext (by decide)]; rfl
  have hf2 : fin4Radix2WitnessSignal 2 = -1 := by
    rw [fin4Radix2WitnessSignal_apply, show (⟨(2 : ZMod (2 ^ 2)).val, _⟩ : Fin (2 ^ 2)) = 2 from
      Fin.ext (by decide)]; rfl
  have hf3 : fin4Radix2WitnessSignal 3 = 0 := by
    rw [fin4Radix2WitnessSignal_apply, show (⟨(3 : ZMod (2 ^ 2)).val, _⟩ : Fin (2 ^ 2)) = 3 from
      Fin.ext (by decide)]; rfl
  rw [cooleyTukeyFFT_fin4Radix2WitnessSignal_eq_dft, dft_apply, huniv,
    Finset.sum_insert (by simp [h01, h02, h03]), Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, hf0, hf1, hf2, hf3]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, one_mul, mul_zero, add_zero]
  ring

/-- Mode `0` evaluation of `ZMod.cooleyTukeyFFT 2 fin4Radix2WitnessSignal` equals `2`. -/
theorem cooleyTukeyFFT_fin4Radix2WitnessSignal_zero :
    cooleyTukeyFFT 2 fin4Radix2WitnessSignal 0 = 2 := by
  rw [cooleyTukeyFFT_fin4_eval]; simp

/-- Mode `1` evaluation of `ZMod.cooleyTukeyFFT 2 fin4Radix2WitnessSignal` equals
`2 - 2 * Complex.I`. -/
theorem cooleyTukeyFFT_fin4Radix2WitnessSignal_one :
    cooleyTukeyFFT 2 fin4Radix2WitnessSignal 1 = 2 - 2 * Complex.I := by
  rw [cooleyTukeyFFT_fin4_eval, show -(1 : ZMod (2 ^ 2)) = (-1 : ZMod 4) by rfl,
    stdAddChar_neg_one_zmodFour, show -(2 * (1 : ZMod (2 ^ 2))) = ((2 : ℕ) : ZMod 4) by decide,
    stdAddChar_half_period (h := 2) rfl]
  ring

/-- Mode `2` evaluation of `ZMod.cooleyTukeyFFT 2 fin4Radix2WitnessSignal` equals `-2`. -/
theorem cooleyTukeyFFT_fin4Radix2WitnessSignal_two :
    cooleyTukeyFFT 2 fin4Radix2WitnessSignal 2 = -2 := by
  rw [cooleyTukeyFFT_fin4_eval, show -(2 : ZMod (2 ^ 2)) = ((2 : ℕ) : ZMod 4) by decide,
    stdAddChar_half_period (h := 2) rfl,
    show -(2 * (2 : ZMod (2 ^ 2))) = 0 by decide, AddChar.map_zero_eq_one]
  ring

/-- Mode `3` evaluation of `ZMod.cooleyTukeyFFT 2 fin4Radix2WitnessSignal` equals
`2 + 2 * Complex.I`. -/
theorem cooleyTukeyFFT_fin4Radix2WitnessSignal_three :
    cooleyTukeyFFT 2 fin4Radix2WitnessSignal 3 = 2 + 2 * Complex.I := by
  rw [cooleyTukeyFFT_fin4_eval, show -(3 : ZMod (2 ^ 2)) = 1 by decide,
    ← neg_neg (1 : ZMod 4), AddChar.map_neg_eq_inv, stdAddChar_neg_one_zmodFour,
    show -(2 * (3 : ZMod (2 ^ 2))) = ((2 : ℕ) : ZMod 4) by decide,
    stdAddChar_half_period (h := 2) rfl]
  simp only [inv_neg, Complex.inv_I, neg_neg]; ring

/-- Exact complex arithmetic operation count for stage `k = 2`: `radix2FFTOpCount 2 = 12`. -/
theorem radix2FFTOpCount_two : radix2FFTOpCount 2 = 12 := by
  have h := two_mul_radix2FFTOpCount 2; omega

/-- Concrete 4-point operation-count savings: `radix2FFTOpCount 2 < (2 ^ 2) ^ 2` ($12 < 16$). -/
theorem radix2FFTOpCount_two_lt_sq : radix2FFTOpCount 2 < (2 ^ 2) ^ 2 := by
  rw [radix2FFTOpCount_two]; norm_num

/-- Two-axis $2 \times 4$ modulus vector `![2, 4]` on `Fin 2`. -/
@[expose] def twoFourMod : Fin 2 → ℕ := ![2, 4]

theorem twoFourMod_def : twoFourMod = ![2, 4] := by rfl

@[simp, grind =] theorem twoFourMod_apply (i : Fin 2) : twoFourMod i = ![2, 4] i := by rfl

/-- `NeZero` instance for every coordinate of `ZMod.twoFourMod`. -/
instance instNeZeroTwoFourMod (i : Fin 2) : NeZero (twoFourMod i) := by
  fin_cases i <;> exact ⟨by decide⟩

private lemma two_pow_one_two_eq_twoFourMod (i : Fin 2) : 2 ^ (![1, 2] i) = twoFourMod i := by
  fin_cases i <;> rfl

/-- Canonical additive equivalence identifying `(i : Fin 2) → ZMod (2 ^ (![1, 2] i))` with
`(i : Fin 2) → ZMod (twoFourMod i)`. -/
def twoFourModEquiv :
    ((i : Fin 2) → ZMod (2 ^ (![1, 2] i))) ≃+ ((i : Fin 2) → ZMod (twoFourMod i)) :=
  AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (by fin_cases i <;> rfl)).toAddEquiv

theorem twoFourModEquiv_def :
    (twoFourModEquiv :
      ((i : Fin 2) → ZMod (2 ^ (![1, 2] i))) → ((i : Fin 2) → ZMod (twoFourMod i))) =
      fun x i ↦ ZMod.ringEquivCongr (by fin_cases i <;> rfl) (x i) := by rfl

@[simp, grind =] theorem twoFourModEquiv_apply
    (x : (i : Fin 2) → ZMod (2 ^ (![1, 2] i))) (i : Fin 2) :
    twoFourModEquiv x i = ZMod.ringEquivCongr (by fin_cases i <;> rfl) (x i) := by rfl

@[simp, grind =] theorem twoFourModEquiv_symm_apply
    (y : (i : Fin 2) → ZMod (twoFourMod i)) (i : Fin 2) :
    twoFourModEquiv.symm y i = (ZMod.ringEquivCongr (by fin_cases i <;> rfl)).symm (y i) := by rfl

/-- Concrete nontrivial signal on the $2 \times 4$ dyadic product torus. -/
def twoFourRadix2WitnessSignal (x : (i : Fin 2) → ZMod (2 ^ (![1, 2] i))) : ℂ :=
  if x 0 = 0 ∧ x 1 = 0 then 1 else if x 0 = 1 ∧ x 1 = 1 then 2
  else if x 0 = 0 ∧ x 1 = 2 then -1 else 0

theorem twoFourRadix2WitnessSignal_def :
    twoFourRadix2WitnessSignal = fun x : (i : Fin 2) → ZMod (2 ^ (![1, 2] i)) ↦
      if x 0 = 0 ∧ x 1 = 0 then (1 : ℂ) else if x 0 = 1 ∧ x 1 = 1 then 2
      else if x 0 = 0 ∧ x 1 = 2 then -1 else 0 := by rfl

@[simp, grind =] theorem twoFourRadix2WitnessSignal_apply
    (x : (i : Fin 2) → ZMod (2 ^ (![1, 2] i))) :
    twoFourRadix2WitnessSignal x =
      if x 0 = 0 ∧ x 1 = 0 then 1 else if x 0 = 1 ∧ x 1 = 1 then 2
      else if x 0 = 0 ∧ x 1 = 2 then -1 else 0 := by rfl

/-- `ZMod.piVarRadix2FFT ![1, 2]` equals `ZMod.piVarDFT (fun i ↦ 2 ^ (![1, 2] i))` on
`ZMod.twoFourRadix2WitnessSignal`. -/
theorem piVarRadix2FFT_twoFourRadix2WitnessSignal_eq_piVarDFT :
    piVarRadix2FFT ![1, 2] twoFourRadix2WitnessSignal =
      piVarDFT (fun i ↦ 2 ^ (![1, 2] i)) twoFourRadix2WitnessSignal :=
  piVarRadix2FFT_eq_piVarDFT ![1, 2] twoFourRadix2WitnessSignal

private lemma stdAddChar_ringEquivCongr {m n : ℕ} [instM : NeZero m] [instN : NeZero n]
    (h : m = n) (a : ZMod m) : stdAddChar (ZMod.ringEquivCongr h a) = stdAddChar a := by
  subst h; have hinst : instM = instN := Subsingleton.elim _ _; subst hinst
  rw [← natCast_zmod_val a, map_natCast, natCast_zmod_val]

/-- Pointwise identification of `ZMod.piVarRadix2FFT ![1, 2]` with `ZMod.piVarDFT twoFourMod`
(where `twoFourMod = ![2, 4]`) along `ZMod.twoFourModEquiv`. -/
theorem piVarRadix2FFT_twoFourRadix2WitnessSignal_eq_piVarDFT_twoFourMod
    (x : (i : Fin 2) → ZMod (2 ^ (![1, 2] i))) :
    piVarRadix2FFT ![1, 2] twoFourRadix2WitnessSignal x =
      piVarDFT twoFourMod (fun y ↦ twoFourRadix2WitnessSignal (twoFourModEquiv.symm y))
        (twoFourModEquiv x) := by
  rw [piVarRadix2FFT_twoFourRadix2WitnessSignal_eq_piVarDFT, piVarDFT_apply_stdAddChar,
    piVarDFT_apply_stdAddChar]
  refine Fintype.sum_equiv twoFourModEquiv.toEquiv _ _ fun s ↦ ?_
  simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, AddEquiv.symm_apply_apply]
  refine congrArg (· * twoFourRadix2WitnessSignal s) (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [twoFourModEquiv_apply, twoFourModEquiv_apply, ← map_mul, ← map_neg]
  exact (stdAddChar_ringEquivCongr (two_pow_one_two_eq_twoFourMod i) (-(x i * s i))).symm

private def twoFourPt (a : ZMod (2 ^ (![1, 2] 0))) (b : ZMod (2 ^ (![1, 2] 1))) :
    (i : Fin 2) → ZMod (2 ^ (![1, 2] i)) := fun i ↦ match i with | 0 => a | 1 => b

private lemma piVarRadix2FFT_twoFour_sum (m : (i : Fin 2) → ZMod (2 ^ (![1, 2] i))) :
    piVarRadix2FFT ![1, 2] twoFourRadix2WitnessSignal m =
      1 + 2 * (stdAddChar (-(m 0 * 1)) * stdAddChar (-(m 1 * 1))) -
        stdAddChar (-(m 1 * 2)) := by
  let s₀₀ := twoFourPt 0 0; let s₁₁ := twoFourPt 1 1; let s₀₂ := twoFourPt 0 2
  have h00_11 : s₀₀ ≠ s₁₁ := fun h ↦ (by decide : (0 : ZMod 2) ≠ 1) (congrFun h 0)
  have h00_02 : s₀₀ ≠ s₀₂ := fun h ↦ (by decide : (0 : ZMod 4) ≠ 2) (congrFun h 1)
  have h11_02 : s₁₁ ≠ s₀₂ := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrFun h 0)
  have hf00 : twoFourRadix2WitnessSignal s₀₀ = 1 := by
    rw [twoFourRadix2WitnessSignal_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h
  have hf11 : twoFourRadix2WitnessSignal s₁₁ = 2 := by
    have h0 : ¬(s₁₁ 0 = 0 ∧ s₁₁ 1 = 0) := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) h.1
    rw [twoFourRadix2WitnessSignal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h
  have hf02 : twoFourRadix2WitnessSignal s₀₂ = -1 := by
    have h0 : ¬(s₀₂ 0 = 0 ∧ s₀₂ 1 = 0) := fun h ↦ (by decide : (2 : ZMod 4) ≠ 0) h.2
    have h1 : ¬(s₀₂ 0 = 1 ∧ s₀₂ 1 = 1) := fun h ↦ (by decide : (0 : ZMod 2) ≠ 1) h.1
    rw [twoFourRadix2WitnessSignal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h
  rw [piVarRadix2FFT_twoFourRadix2WitnessSignal_eq_piVarDFT, piVarDFT_apply_stdAddChar,
    ← Finset.sum_subset (Finset.subset_univ ({s₀₀, s₁₁, s₀₂} : Finset _))]
  · rw [Finset.sum_insert (by simp [h00_11, h00_02]), Finset.sum_insert (by simp [h11_02]),
      Finset.sum_singleton, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
      hf00, hf11, hf02]
    change (stdAddChar (-(m 0 * 0)) * stdAddChar (-(m 1 * 0))) * 1 +
      ((stdAddChar (-(m 0 * 1)) * stdAddChar (-(m 1 * 1))) * 2 +
        (stdAddChar (-(m 0 * 0)) * stdAddChar (-(m 1 * 2))) * -1) = _
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one, one_mul]; ring
  · intro s _ hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have hn00 : ¬(s 0 = 0 ∧ s 1 = 0) := fun ⟨h0, h1⟩ ↦
      hs.1 (by ext i; fin_cases i <;> [exact h0; exact h1])
    have hn11 : ¬(s 0 = 1 ∧ s 1 = 1) := fun ⟨h0, h1⟩ ↦
      hs.2.1 (by ext i; fin_cases i <;> [exact h0; exact h1])
    have hn02 : ¬(s 0 = 0 ∧ s 1 = 2) := fun ⟨h0, h1⟩ ↦
      hs.2.2 (by ext i; fin_cases i <;> [exact h0; exact h1])
    have hval : twoFourRadix2WitnessSignal s = 0 := by
      rw [twoFourRadix2WitnessSignal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hn00,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn11, ite_eq_right_iff.mpr fun h ↦ absurd h hn02]
    rw [hval, mul_zero]

/-- Mode `(0, 0)` evaluation of `ZMod.piVarRadix2FFT ![1, 2] twoFourRadix2WitnessSignal` equals
`2`. -/
theorem piVarRadix2FFT_twoFourRadix2WitnessSignal_zero :
    piVarRadix2FFT ![1, 2] twoFourRadix2WitnessSignal 0 = 2 := by
  rw [piVarRadix2FFT_twoFour_sum]
  simp only [Pi.zero_apply, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one]; norm_num

private lemma stdAddChar_intCast_two_pow_eq {N : ℕ} [NeZero N] (a : ℤ) (r : ℝ)
    (h : 2 * Real.pi * (a : ℝ) / (N : ℝ) = r) :
    stdAddChar (a : ZMod N) = ↑(Real.cos r) + ↑(Real.sin r) * Complex.I := by
  rw [stdAddChar_coe]
  have hexp : 2 * ↑Real.pi * Complex.I * (a : ℂ) / (N : ℂ) = ↑r * Complex.I := by
    rw [← h]; push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Mode `(1, 1)` evaluation of `ZMod.piVarRadix2FFT ![1, 2] twoFourRadix2WitnessSignal` equals
`2 + 2 * Complex.I`. -/
theorem piVarRadix2FFT_twoFourRadix2WitnessSignal_one_one :
    piVarRadix2FFT ![1, 2] twoFourRadix2WitnessSignal (fun i ↦ match i with | 0 => 1 | 1 => 1) =
      2 + 2 * Complex.I := by
  rw [piVarRadix2FFT_twoFour_sum]; dsimp only
  have hm0 : ((2 ^ (![1, 2] 0) : ℕ) : ℝ) = 2 := by norm_num [show ![1, 2] 0 = 1 by rfl]
  have hm1 : ((2 ^ (![1, 2] 1) : ℕ) : ℝ) = 4 := by norm_num [show ![1, 2] 1 = 2 by rfl]
  have h2 : stdAddChar (-((1 : ZMod (2 ^ (![1, 2] 0))) * 1)) = -1 := by
    rw [show -((1 : ZMod (2 ^ (![1, 2] 0))) * 1) = ((-1 : ℤ) : ZMod (2 ^ (![1, 2] 0))) by
      rw [mul_one, Int.cast_neg, Int.cast_one]]
    rw [stdAddChar_intCast_two_pow_eq (-1) (-Real.pi) (by rw [hm0]; push_cast; ring)]
    simp
  have h4a : stdAddChar (-((1 : ZMod (2 ^ (![1, 2] 1))) * 1)) = -Complex.I := by
    rw [show -((1 : ZMod (2 ^ (![1, 2] 1))) * 1) = ((-1 : ℤ) : ZMod (2 ^ (![1, 2] 1))) by
      rw [mul_one, Int.cast_neg, Int.cast_one]]
    rw [stdAddChar_intCast_two_pow_eq (-1) (-(Real.pi / 2)) (by rw [hm1]; push_cast; ring)]
    simp
  have h4b : stdAddChar (-((1 : ZMod (2 ^ (![1, 2] 1))) * 2)) = -1 := by
    rw [show -((1 : ZMod (2 ^ (![1, 2] 1))) * 2) = ((-2 : ℤ) : ZMod (2 ^ (![1, 2] 1))) by
      rw [one_mul, Int.cast_neg, Int.cast_ofNat]]
    rw [stdAddChar_intCast_two_pow_eq (-2) (-Real.pi) (by rw [hm1]; push_cast; ring)]
    simp
  rw [h2, h4a, h4b]; ring

/-- Total grid size of the $2 \times 4$ dyadic torus: `piVarRadix2Size ![1, 2] = 8`. -/
theorem piVarRadix2Size_twoFour : piVarRadix2Size ![1, 2] = 8 := by
  rw [piVarRadix2Size_eq_two_pow, Fin.sum_univ_two]; norm_num

/-- Total complex addition count for `K = ![1, 2]`: `piVarRadix2AddCount ![1, 2] = 24`. -/
theorem piVarRadix2AddCount_twoFour : piVarRadix2AddCount ![1, 2] = 24 := by
  rw [piVarRadix2AddCount_eq, piVarRadix2Size_twoFour, Fin.sum_univ_two]; norm_num

/-- Total complex operation count for `K = ![1, 2]`: `piVarRadix2OpCount ![1, 2] = 36`. -/
theorem piVarRadix2OpCount_twoFour : piVarRadix2OpCount ![1, 2] = 36 := by
  have h := two_mul_piVarRadix2OpCount ![1, 2]
  have hsum : ∑ i : Fin 2, ![1, 2] i = 3 := by decide
  rw [piVarRadix2Size_twoFour, hsum] at h; omega

/-- Concrete $2 \times 4$ product-torus operation-count savings: `36 < 64`. -/
theorem piVarRadix2OpCount_twoFour_lt_sq :
    piVarRadix2OpCount ![1, 2] < (piVarRadix2Size ![1, 2]) ^ 2 := by
  rw [piVarRadix2OpCount_twoFour, piVarRadix2Size_twoFour]; norm_num

end Witnesses

end ZMod
