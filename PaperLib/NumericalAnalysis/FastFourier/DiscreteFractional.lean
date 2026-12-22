module

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.Fourier.ZMod

/-!
# Fractional Discrete Fourier Transform and Bailey–Swarztrauber Reduction

This module develops the fractional discrete Fourier transform (FRFT) on arbitrary complex vector
spaces together with the Bailey–Swarztrauber chirp-convolution algorithm reducing shifted-grid FRFT
evaluations of length $M$ to cyclic convolutions of length $2M$ via `ZMod.cyclicConv` and
`ZMod.dft`:

1. **Fractional discrete Fourier transform (`FastFourier.frft`)**:
   $\mathrm{FRFT}(x, u, \delta) = \sum_{j = 0}^{M - 1} \exp(-2\pi i j u \delta) \cdot x_j$
   for signals `x : Fin M → E` valued in any complex module `E`, with full algebraic API,
   linearity, scaling symmetries, and unit-circle norm bounds for real parameters.
2. **Specialization to `ZMod.dft` (`FastFourier.frft_one_div_eq_dft`)**:
   at $\delta = 1 / M$ and integer frequencies $u = k$, `FastFourier.frft` coincides with
   Mathlib's `ZMod.dft`, and at $\delta = -1 / M$ (after scaling by $M^{-1}$) with `ZMod.dft.symm`.
3. **Bailey–Swarztrauber $2M$-extension (`FastFourier.frftInput`, `FastFourier.frftKernel`)**:
   chirp-modulated length-$2M$ zero-padded input and wrap-around chirp kernel on `ZMod (2 * M)`,
   satisfying `FastFourier.frft_eq_chirp_sum`, `FastFourier.frft_eq_chirp_mul_cyclicConv`, and
   `FastFourier.frft_eq_chirp_mul_invDFT_dft` for all complex shifts $s, \delta \in \mathbb{C}$ and
   indices $k < M$.
4. **Concrete finite witnesses (`FastFourier.frft_fin2_witness`, `FastFourier.frft_fin2_eval`)**:
   explicit verification on length-$2$ signals comparing direct FRFT evaluation with the
   Bailey–Swarztrauber `ZMod.dft.symm` / `ZMod.dft` formula.

## Main declarations

* `FastFourier.frft`, `FastFourier.frft_def`, `FastFourier.frft_apply`,
  `FastFourier.frft_apply_complex`, `FastFourier.frft_zero_len`, `FastFourier.frft_zero`,
  `FastFourier.frft_add`, `FastFourier.frft_smul`, `FastFourier.frft_neg`, `FastFourier.frft_sub`,
  `FastFourier.frft_congr`, `FastFourier.frft_const_mul`, `FastFourier.frft_zero_freq`,
  `FastFourier.frft_zero_param`, `FastFourier.frft_mul_param_left`,
  `FastFourier.frft_neg_freq_neg_param`, `FastFourier.norm_frft_le_sum_norm`.
* `FastFourier.frft_one_div_eq_dft`, `FastFourier.frft_neg_one_div_eq_invDFT`.
* `FastFourier.frftInput`, `FastFourier.frftInput_def`, `FastFourier.frftInput_apply`,
  `FastFourier.frftKernel`, `FastFourier.frftKernel_def`, `FastFourier.frftKernel_apply`.
* `FastFourier.frft_eq_chirp_sum`, `FastFourier.frft_eq_chirp_mul_cyclicConv`,
  `FastFourier.frft_eq_chirp_mul_invDFT_dft`.
* `FastFourier.frft_fin2_witness`, `FastFourier.frft_fin2_eval`.

## References

* A. H. Nzokem, *Enhanced Fractional Fourier Transform (FRFT) scheme based on closed
  Newton-Cotes rules*, arXiv:2311.16379 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace FastFourier

/-! ### Fractional Discrete Fourier Transform and Algebraic API -/

section FRFT

/-- The fractional discrete Fourier transform (FRFT) of a length-`M` signal `x : Fin M → E` at
frequency coordinate `u : ℂ` and fractional parameter `δ : ℂ`, defined by
$\sum_{j = 0}^{M - 1} \exp(-2\pi i j u \delta) \cdot x_j$. -/
noncomputable def frft {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (x : Fin M → E) (u δ : ℂ) : E :=
  ∑ j : Fin M, Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * u * δ) • x j

/-- Function-level definitional formula for `FastFourier.frft`. -/
theorem frft_def {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E] (x : Fin M → E) :
    frft x = fun u δ ↦
      ∑ j : Fin M, Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * u * δ) • x j := by
  rfl

/-- Pointwise evaluation formula for `FastFourier.frft`. -/
@[simp, grind =]
theorem frft_apply {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (x : Fin M → E) (u δ : ℂ) :
    frft x u δ =
      ∑ j : Fin M, Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * u * δ) • x j := by
  rfl

/-- Complex-scalar evaluation formula for `FastFourier.frft`, written with ordinary
multiplication in $\mathbb{C}$. -/
theorem frft_apply_complex {M : ℕ} (x : Fin M → ℂ) (u δ : ℂ) :
    frft x u δ =
      ∑ j : Fin M, x j * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * u * δ) := by
  rw [frft_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- A length-`0` FRFT vanishes identically. -/
theorem frft_zero_len {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (x : Fin 0 → E) (u δ : ℂ) : frft x u δ = 0 := by
  simp

/-- The FRFT of the zero signal vanishes identically. -/
theorem frft_zero {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E] (u δ : ℂ) :
    frft (0 : Fin M → E) u δ = 0 := by
  simp

/-- Additivity of `FastFourier.frft` in the signal argument. -/
theorem frft_add {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (x y : Fin M → E) (u δ : ℂ) :
    frft (x + y) u δ = frft x u δ + frft y u δ := by
  simp only [frft_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Complex scalar homogeneity of `FastFourier.frft` in the signal argument. -/
theorem frft_smul {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (c : ℂ) (x : Fin M → E) (u δ : ℂ) :
    frft (c • x) u δ = c • frft x u δ := by
  simp only [frft_apply, Pi.smul_apply, Finset.smul_sum, smul_comm c]

/-- Negation equivariance of `FastFourier.frft` in the signal argument. -/
theorem frft_neg {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (x : Fin M → E) (u δ : ℂ) :
    frft (-x) u δ = -frft x u δ := by
  simp only [frft_apply, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

/-- Subtractivity of `FastFourier.frft` in the signal argument. -/
theorem frft_sub {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (x y : Fin M → E) (u δ : ℂ) :
    frft (x - y) u δ = frft x u δ - frft y u δ := by
  rw [sub_eq_add_neg, frft_add, frft_neg, ← sub_eq_add_neg]

/-- Congruence for `FastFourier.frft` under pointwise equality of signals. -/
theorem frft_congr {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    {x y : Fin M → E} (h : ∀ j : Fin M, x j = y j) (u δ : ℂ) :
    frft x u δ = frft y u δ := by
  simp only [frft_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h j]

/-- Left scalar multiplication formula for complex-valued `FastFourier.frft`. -/
theorem frft_const_mul {M : ℕ} (c : ℂ) (x : Fin M → ℂ) (u δ : ℂ) :
    frft (fun j ↦ c * x j) u δ = c * frft x u δ := by
  simp only [frft_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Evaluation of `FastFourier.frft` at zero frequency `u = 0` gives the signal sum. -/
theorem frft_zero_freq {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (x : Fin M → E) (δ : ℂ) :
    frft x 0 δ = ∑ j : Fin M, x j := by
  simp

/-- Evaluation of `FastFourier.frft` at fractional parameter `δ = 0` gives the signal sum. -/
theorem frft_zero_param {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (x : Fin M → E) (u : ℂ) :
    frft x u 0 = ∑ j : Fin M, x j := by
  simp

/-- Symmetry between scaling the frequency `u` and scaling the fractional parameter `δ`. -/
theorem frft_mul_param_left {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (x : Fin M → E) (a u δ : ℂ) :
    frft x (a * u) δ = frft x u (a * δ) := by
  simp only [frft_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  ring

/-- Simultaneous sign reversal of frequency `u` and fractional parameter `δ` leaves `frft`
invariant. -/
theorem frft_neg_freq_neg_param {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (x : Fin M → E) (u δ : ℂ) :
    frft x (-u) (-δ) = frft x u δ := by
  simp only [frft_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  ring

/-- Triangle-inequality $L^\infty$–$L^1$ norm bound for `FastFourier.frft` at real frequency `u`
and real fractional parameter `δ`. -/
theorem norm_frft_le_sum_norm {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : Fin M → E) (u δ : ℝ) :
    ‖frft x (u : ℂ) (δ : ℂ)‖ ≤ ∑ j : Fin M, ‖x j‖ := by
  rw [frft_apply]
  refine (norm_sum_le Finset.univ _).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : -2 * (Real.pi : ℂ) * Complex.I * ((j : ℕ) : ℂ) * (u : ℂ) * (δ : ℂ) =
      ((((-2 * Real.pi * ((j : ℕ) : ℝ) * u * δ) : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_smul, show (j : ℂ) = ((j : ℕ) : ℂ) by rfl, harg, Complex.norm_exp_ofReal_mul_I,
    one_mul]

end FRFT

/-! ### Specialization to `ZMod.dft` and `ZMod.dft.symm` -/

section DFTBridge

private lemma zmodFinEquiv_apply {n : ℕ} [NeZero n] (j : Fin n) :
    (ZMod.finEquiv n).toEquiv j = (j.val : ZMod n) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact (Fin.cast_val_eq_self j).symm

/-- At fractional parameter $\delta = 1 / M$ and integer frequency `u = k.1`, `FastFourier.frft`
specializes to Mathlib's `ZMod.dft`. -/
theorem frft_one_div_eq_dft {M : ℕ} [NeZero M] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (x : ZMod M → E) (k : Fin M) :
    frft (fun j : Fin M ↦ x (j.val : ZMod M)) (k.val : ℂ) (1 / (M : ℂ)) =
      ZMod.dft x (k.val : ZMod M) := by
  rw [frft_apply, ZMod.dft_apply]
  refine Fintype.sum_equiv (ZMod.finEquiv M).toEquiv _ _ fun j ↦ ?_
  rw [zmodFinEquiv_apply]
  congr 1
  have hcast : -((j.val : ZMod M) * (k.val : ZMod M)) =
      (((-(j.val * k.val : ℕ) : ℤ) : ℤ) : ZMod M) := by
    push_cast
    rfl
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- At fractional parameter $\delta = -1 / M$ and integer frequency `u = k.1`, scaling
`FastFourier.frft` by $M^{-1}$ recovers Mathlib's inverse DFT `ZMod.dft.symm`. -/
theorem frft_neg_one_div_eq_invDFT {M : ℕ} [NeZero M] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (x : ZMod M → E) (k : Fin M) :
    (M : ℂ)⁻¹ • frft (fun j : Fin M ↦ x (j.val : ZMod M)) (k.val : ℂ) (-1 / (M : ℂ)) =
      ZMod.dft.symm x (k.val : ZMod M) := by
  rw [frft_apply, ZMod.invDFT_apply]
  congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv M).toEquiv _ _ fun j ↦ ?_
  rw [zmodFinEquiv_apply]
  congr 1
  have hcast : (j.val : ZMod M) * (k.val : ZMod M) = (((j.val * k.val : ℕ) : ℤ) : ZMod M) := by
    push_cast
    rfl
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

end DFTBridge

/-! ### Bailey–Swarztrauber $2M$-Extension and Cyclic Convolution Reduction -/

section BaileySwarztrauber

/-- Zero-padded chirp-weighted input sequence of length $2M$ on $\mathbb{Z}/(2M)\mathbb{Z}$ for
the Bailey–Swarztrauber FRFT algorithm, equal to $x_j \exp(-\pi i j^2 \delta)$ for $j < M$ and
$0$ for $M \le j < 2M$. -/
noncomputable def frftInput {M : ℕ} (x : Fin M → ℂ) (δ : ℂ) (j : ZMod (2 * M)) : ℂ :=
  if hj : j.val < M then
    x ⟨j.val, hj⟩ * Complex.exp (-Real.pi * Complex.I * (j.val : ℂ) ^ 2 * δ)
  else 0

/-- Function-level definitional formula for `FastFourier.frftInput`. -/
theorem frftInput_def {M : ℕ} (x : Fin M → ℂ) (δ : ℂ) :
    frftInput x δ = fun j ↦
      if hj : j.val < M then
        x ⟨j.val, hj⟩ * Complex.exp (-Real.pi * Complex.I * (j.val : ℂ) ^ 2 * δ)
      else 0 := by
  rfl

/-- Pointwise evaluation formula for `FastFourier.frftInput`. -/
@[simp, grind =]
theorem frftInput_apply {M : ℕ} (x : Fin M → ℂ) (δ : ℂ) (j : ZMod (2 * M)) :
    frftInput x δ j =
      if hj : j.val < M then
        x ⟨j.val, hj⟩ * Complex.exp (-Real.pi * Complex.I * (j.val : ℂ) ^ 2 * δ)
      else 0 := by
  rfl

/-- Wrap-around Bailey–Swarztrauber chirp convolution kernel on $\mathbb{Z}/(2M)\mathbb{Z}$ with
shift $s \in \mathbb{C}$, equal to $\exp(\pi i (j + s)^2 \delta)$ for $0 \le j < M$ and
$\exp(\pi i (j + s - 2M)^2 \delta)$ for $M \le j < 2M$. -/
noncomputable def frftKernel (M : ℕ) (s δ : ℂ) (j : ZMod (2 * M)) : ℂ :=
  if j.val < M then
    Complex.exp (Real.pi * Complex.I * ((j.val : ℂ) + s) ^ 2 * δ)
  else
    Complex.exp (Real.pi * Complex.I * ((j.val : ℂ) + s - (2 * M : ℂ)) ^ 2 * δ)

/-- Function-level definitional formula for `FastFourier.frftKernel`. -/
theorem frftKernel_def (M : ℕ) (s δ : ℂ) :
    frftKernel M s δ = fun j ↦
      if j.val < M then
        Complex.exp (Real.pi * Complex.I * ((j.val : ℂ) + s) ^ 2 * δ)
      else
        Complex.exp (Real.pi * Complex.I * ((j.val : ℂ) + s - (2 * M : ℂ)) ^ 2 * δ) := by
  rfl

/-- Pointwise evaluation formula for `FastFourier.frftKernel`. -/
@[simp, grind =]
theorem frftKernel_apply (M : ℕ) (s δ : ℂ) (j : ZMod (2 * M)) :
    frftKernel M s δ j =
      if j.val < M then
        Complex.exp (Real.pi * Complex.I * ((j.val : ℂ) + s) ^ 2 * δ)
      else
        Complex.exp (Real.pi * Complex.I * ((j.val : ℂ) + s - (2 * M : ℂ)) ^ 2 * δ) := by
  rfl

/-- Algebraic chirp factorization identity for `FastFourier.frft` at shifted frequency `k + s`:
$-2 j (k + s) = -(k + s)^2 - j^2 + (k - j + s)^2$. -/
theorem frft_eq_chirp_sum {M : ℕ} (x : Fin M → ℂ) (k : ℕ) (s δ : ℂ) :
    frft x ((k : ℂ) + s) δ =
      Complex.exp (-Real.pi * Complex.I * ((k : ℂ) + s) ^ 2 * δ) *
        ∑ j : Fin M,
          x j * Complex.exp (-Real.pi * Complex.I * (j : ℂ) ^ 2 * δ) *
            Complex.exp (Real.pi * Complex.I * ((k : ℂ) - (j : ℂ) + s) ^ 2 * δ) := by
  rw [frft_apply_complex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp :
      Complex.exp (-Real.pi * Complex.I * ((k : ℂ) + s) ^ 2 * δ) *
          (x j * Complex.exp (-Real.pi * Complex.I * (j : ℂ) ^ 2 * δ) *
            Complex.exp (Real.pi * Complex.I * ((k : ℂ) - (j : ℂ) + s) ^ 2 * δ)) =
        x j *
          (Complex.exp (-Real.pi * Complex.I * ((k : ℂ) + s) ^ 2 * δ) *
            Complex.exp (-Real.pi * Complex.I * (j : ℂ) ^ 2 * δ) *
            Complex.exp (Real.pi * Complex.I * ((k : ℂ) - (j : ℂ) + s) ^ 2 * δ)) := by
    ring
  rw [hexp, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

private lemma frftKernel_sub_natCast {M : ℕ} (s δ : ℂ)
    {k ℓ : ℕ} (hk : k < M) (hℓ : ℓ < M) :
    frftKernel M s δ ((k : ZMod (2 * M)) - (ℓ : ZMod (2 * M))) =
      Complex.exp (Real.pi * Complex.I * ((k : ℂ) - (ℓ : ℂ) + s) ^ 2 * δ) := by
  rw [frftKernel_apply]
  by_cases hle : ℓ ≤ k
  · have hsub : (k : ZMod (2 * M)) - (ℓ : ZMod (2 * M)) = ((k - ℓ : ℕ) : ZMod (2 * M)) := by
      rw [Nat.cast_sub hle]
    have hval : ((k : ZMod (2 * M)) - (ℓ : ZMod (2 * M))).val = k - ℓ := by
      rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hlt : k - ℓ < M := by omega
    rw [hval]
    simp only [hlt, ↓reduceIte]
    congr 2
    rw [Nat.cast_sub hle]
  · have hlt : k < ℓ := Nat.lt_of_not_ge hle
    have hsub :
        (k : ZMod (2 * M)) - (ℓ : ZMod (2 * M)) = ((2 * M - (ℓ - k) : ℕ) : ZMod (2 * M)) := by
      symm
      apply eq_sub_of_add_eq
      rw [← Nat.cast_add, show 2 * M - (ℓ - k) + ℓ = 2 * M + k by omega, Nat.cast_add,
        ZMod.natCast_self, zero_add]
    have hval : ((k : ZMod (2 * M)) - (ℓ : ZMod (2 * M))).val = 2 * M - (ℓ - k) := by
      rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hge : ¬ (2 * M - (ℓ - k) < M) := by omega
    rw [hval]
    simp only [hge, ↓reduceIte]
    congr 2
    rw [Nat.cast_sub (by omega : ℓ - k ≤ 2 * M), Nat.cast_sub hlt.le]
    push_cast
    ring

/-- Bailey–Swarztrauber cyclic convolution theorem: for any nonzero length $M$, complex shift
$s \in \mathbb{C}$, parameter $\delta \in \mathbb{C}$, signal `x : Fin M → ℂ`, and frequency index
$k < M$, `FastFourier.frft x (k + s) δ` equals the outer chirp factor
$\exp(-\pi i (k + s)^2 \delta)$ times the length-$2M$ cyclic convolution of
`FastFourier.frftInput x δ` and `FastFourier.frftKernel M s δ` evaluated at `k`. -/
theorem frft_eq_chirp_mul_cyclicConv {M : ℕ} [NeZero M] (x : Fin M → ℂ)
    {k : ℕ} (hk : k < M) (s δ : ℂ) :
    frft x ((k : ℂ) + s) δ =
      Complex.exp (-Real.pi * Complex.I * ((k : ℂ) + s) ^ 2 * δ) *
        ZMod.cyclicConv (frftInput x δ) (frftKernel M s δ) (k : ZMod (2 * M)) := by
  rw [frft_eq_chirp_sum, ZMod.cyclicConv_apply]
  congr 1
  have hsum_zmod :
      ∑ t : ZMod (2 * M), frftInput x δ t * frftKernel M s δ ((k : ZMod (2 * M)) - t) =
        ∑ ℓ ∈ Finset.range (2 * M),
          frftInput x δ (ℓ : ZMod (2 * M)) *
            frftKernel M s δ ((k : ZMod (2 * M)) - (ℓ : ZMod (2 * M))) := by
    rw [← Fintype.sum_equiv (ZMod.finEquiv (2 * M)).toEquiv
      (fun ℓ : Fin (2 * M) ↦
        frftInput x δ (ℓ.val : ZMod (2 * M)) *
          frftKernel M s δ ((k : ZMod (2 * M)) - (ℓ.val : ZMod (2 * M))))
      (fun t : ZMod (2 * M) ↦
        frftInput x δ t * frftKernel M s δ ((k : ZMod (2 * M)) - t))
      (fun ℓ ↦ by rw [zmodFinEquiv_apply])]
    exact Fin.sum_univ_eq_sum_range (fun ℓ ↦
      frftInput x δ (ℓ : ZMod (2 * M)) *
        frftKernel M s δ ((k : ZMod (2 * M)) - (ℓ : ZMod (2 * M)))) (2 * M)
  rw [hsum_zmod, ← Finset.sum_subset (Finset.range_mono (by omega : M ≤ 2 * M))
    (fun ℓ hℓ2 hℓM ↦ by
      have hℓlt : ℓ < 2 * M := Finset.mem_range.mp hℓ2
      have hℓge : ¬ (ℓ < M) := by simpa [Finset.mem_range] using hℓM
      rw [frftInput_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hℓlt]
      simp only [hℓge, ↓reduceDIte, zero_mul])]
  symm
  rw [← Fin.sum_univ_eq_sum_range (fun ℓ : ℕ ↦
    frftInput x δ (ℓ : ZMod (2 * M)) *
      frftKernel M s δ ((k : ZMod (2 * M)) - (ℓ : ZMod (2 * M)))) M]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjlt : j.val < M := j.isLt
  have hj2 : j.val < 2 * M := by omega
  rw [frftInput_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hj2]
  simp only [hjlt, ↓reduceDIte]
  rw [frftKernel_sub_natCast s δ hk hjlt]

/-- Bailey–Swarztrauber FFT-based evaluation formula: `FastFourier.frft x (k + s) δ` equals the
outer chirp factor $\exp(-\pi i (k + s)^2 \delta)$ times the inverse length-$2M$ DFT of the
pointwise product `ZMod.dft (frftInput x δ) * ZMod.dft (frftKernel M s δ)` at `k`. -/
theorem frft_eq_chirp_mul_invDFT_dft {M : ℕ} [NeZero M] (x : Fin M → ℂ)
    {k : ℕ} (hk : k < M) (s δ : ℂ) :
    frft x ((k : ℂ) + s) δ =
      Complex.exp (-Real.pi * Complex.I * ((k : ℂ) + s) ^ 2 * δ) *
        ZMod.dft.symm
          (ZMod.dft (frftInput x δ) * ZMod.dft (frftKernel M s δ))
          (k : ZMod (2 * M)) := by
  rw [frft_eq_chirp_mul_cyclicConv x hk s δ, ← ZMod.dft_cyclicConv, ZMod.dft.symm_apply_apply]

end BaileySwarztrauber

/-! ### Concrete Nontrivial Witness -/

section Witnesses

/-- Concrete length-$2$ witness verifying both the Bailey–Swarztrauber inverse-DFT evaluation at
$x = [1, i]$, $s = 1/3$, $\delta = 1/4$, $k = 1$ and the direct evaluation
$\mathrm{FRFT}([1, 0], 1, 1/2) = 1$. -/
theorem frft_fin2_witness :
    frft (![1, Complex.I] : Fin 2 → ℂ) ((1 : ℂ) + 1 / 3) (1 / 4) =
      Complex.exp (-Real.pi * Complex.I * ((1 : ℂ) + 1 / 3) ^ 2 * (1 / 4)) *
        ZMod.dft.symm
          (ZMod.dft (frftInput (![1, Complex.I] : Fin 2 → ℂ) (1 / 4)) *
            ZMod.dft (frftKernel 2 (1 / 3) (1 / 4)))
          (1 : ZMod (2 * 2)) ∧
      frft (![1, 0] : Fin 2 → ℂ) 1 (1 / 2) = 1 := by
  refine ⟨?_, ?_⟩
  · simpa using
      frft_eq_chirp_mul_invDFT_dft (![1, Complex.I] : Fin 2 → ℂ) (by decide : 1 < 2) (1 / 3) (1 / 4)
  · simp [frft_apply, Fin.sum_univ_two]

/-- Closed-form evaluations of `FastFourier.frft` on the nontrivial length-$2$ signal $[1, i]$ at
fractional parameters $(u, \delta) = (1 + 1/3, 1/4)$ and $(u, \delta) = (1, 1/2)$. -/
theorem frft_fin2_eval :
    frft (![1, Complex.I] : Fin 2 → ℂ) ((1 : ℂ) + 1 / 3) (1 / 4) =
      1 + Complex.I * Complex.exp (-2 * Real.pi * Complex.I / 3) ∧
      frft (![1, Complex.I] : Fin 2 → ℂ) 1 (1 / 2) = 1 - Complex.I := by
  refine ⟨?_, ?_⟩
  · simp only [frft_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Nat.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, Nat.cast_one, mul_one, smul_eq_mul]
    rw [mul_comm Complex.I _]
    congr 2
    ring
  · simp only [frft_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Nat.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, Nat.cast_one, mul_one, smul_eq_mul]
    have hexp :
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (1 / 2)) = -1 := by
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (1 / 2) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp]
    ring

end Witnesses

end FastFourier
