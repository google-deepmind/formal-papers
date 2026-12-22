module

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Analysis.Fourier.RectangularDFT
public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.FinEquiv

/-!
# Fast Fourier Transform Factorizations: Cooley–Tukey, Good–Thomas, Rader, and Bluestein

Algebraic and index-theoretic factorization theorems for the one-dimensional discrete Fourier
transform `ZMod.dft` on $\mathbb{Z}/N\mathbb{Z}$, built directly on Mathlib's `ZMod.dft`,
`ZMod.stdAddChar`, and `ZMod.chineseRemainder` together with `ZMod.cyclicConv` and `ZMod.dft2D`:

1. **Primitive Fourier twiddle factor `FastFourier.omega`**:
   $\omega_N = e^{-2\pi i / N}$ with complete unit-modulus, conjugation, periodicity, scaling,
   half-period, and `ZMod.stdAddChar` bridge API.
2. **Cooley–Tukey radix factorization (`FastFourier.dft_cooleyTukey`)**:
   for $N = n_1 n_2$ ($n_1, n_2 \neq 0$) and any complex vector space $E$, expressing `ZMod.dft X`
   at frequency $k_1 + k_2 n_1$ as nested length-$n_1$ and length-$n_2$ transforms coupled by
   twiddle factors $\omega_{n_1 n_2}^{\ell_2 k_1}$, alongside complex-scalar and `Finset.range`
   forms.
3. **Good–Thomas prime-factor algorithm (`FastFourier.dft_primeFactor`)**:
   when $\gcd(n_1, n_2) = 1$, reindexing $\mathbb{Z}/(n_1 n_2)\mathbb{Z}$ via the bijective
   Ruritanian map `FastFourier.pfaIndex` $(p_1, p_2) \mapsto p_1 n_2 + p_2 n_1$ converts the 1D
   DFT directly into `ZMod.dft2D` at $(k \bmod n_1, k \bmod n_2)$ with zero twiddle factors.
4. **Rader's prime-size DFT algorithm (`FastFourier.dft_rader`)**:
   for prime $p$ and any primitive root $g \in (\mathbb{Z}/p\mathbb{Z})^\times$ (whose existence is
   guaranteed by `FastFourier.exists_rader_generator`), expressing the nonzero-frequency DFT
   entries as $X(0)$ plus a length-$(p - 1)$ cyclic convolution `ZMod.cyclicConv`.
5. **Bluestein's chirp-$z$ algorithm (`FastFourier.dft_bluestein`)**:
   factoring $\omega_N^{\ell k} = c_N(\ell)\, c_N(k)\, \overline{c_N(k - \ell)}$ via the quadratic
   chirp $c_N(m) = e^{-\pi i m^2 / N}$ to express an arbitrary-length-$N$ DFT as a length-$M$
   cyclic convolution for every $M \ge 2N - 1$.
6. **Concrete nontrivial witnesses**:
   explicit verification of Cooley–Tukey and Good–Thomas at $N = 6 = 2 \cdot 3$, Rader at prime
   $p = 5$ with primitive root $g = 2$, and Bluestein at $N = 3, M = 8$.

## Main declarations

* `FastFourier.omega`, `FastFourier.omega_def`, `FastFourier.norm_omega`, `FastFourier.omega_pow`,
  `FastFourier.omega_pow_eq_stdAddChar`, `FastFourier.omega_pow_mul_left`,
  `FastFourier.omega_pow_mul_right`, `FastFourier.omega_pow_self`, `FastFourier.omega_one`,
  `FastFourier.omega_two`, `FastFourier.star_omega`, `FastFourier.omega_pow_add`,
  `FastFourier.omega_pow_sub_eq_star`.
* `FastFourier.dft_cooleyTukey`, `FastFourier.dft_cooleyTukey_complex`,
  `FastFourier.dft_cooleyTukey_range`.
* `FastFourier.pfaIndex`, `FastFourier.pfaIndex_def`, `FastFourier.pfaIndex_apply`,
  `FastFourier.pfaIndex_bijective`, `FastFourier.dft_primeFactor`,
  `FastFourier.dft_primeFactor_chineseRemainder`.
* `FastFourier.raderInput`, `FastFourier.raderKernel`, `FastFourier.dft_rader_zero`,
  `FastFourier.dft_rader`, `FastFourier.exists_rader_generator`.
* `FastFourier.chirp`, `FastFourier.chirp_def`, `FastFourier.chirp_neg`,
  `FastFourier.norm_chirp`, `FastFourier.star_chirp`, `FastFourier.omega_pow_eq_chirp_mul`,
  `FastFourier.bluesteinInput`, `FastFourier.bluesteinKernel`, `FastFourier.dft_bluestein`.
* `FastFourier.dft_cooleyTukey_six`, `FastFourier.pfaIndex_two_three_bijective`,
  `FastFourier.dft_primeFactor_two_three`, `FastFourier.raderGenFive`,
  `FastFourier.raderGenFive_generates`, `FastFourier.dft_rader_five`,
  `FastFourier.dft_bluestein_three_eight`.

## References

* Steven G. Johnson, Matteo Frigo, *Implementing FFTs in Practice*, arXiv:2602.23525 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace FastFourier

/-! ### Primitive Root of Unity `omega` -/

section Omega

/-- The principal Fourier twiddle factor $\omega_N = \exp(-2\pi i / N) \in \mathbb{C}$. -/
noncomputable def omega (N : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))

/-- Definitional formula for `FastFourier.omega`. -/
theorem omega_def (N : ℕ) :
    omega N = Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)) := by rfl

/-- Every twiddle factor `FastFourier.omega N` lies on the unit circle. -/
@[simp]
theorem norm_omega (N : ℕ) : ‖omega N‖ = 1 := by
  rw [omega_def]
  have harg : -2 * (Real.pi : ℂ) * Complex.I / (N : ℂ) =
      (((-2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Every twiddle factor `FastFourier.omega N` is nonzero. -/
theorem omega_ne_zero (N : ℕ) : omega N ≠ 0 :=
  Complex.exp_ne_zero _

/-- Natural power formula $\omega_N^k = \exp(-2\pi i k / N)$. -/
theorem omega_pow (N k : ℕ) :
    omega N ^ k = Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
  rw [omega_def, ← Complex.exp_natCast_mul]
  congr 1
  ring

/-- Single-index bridge between `FastFourier.omega` and `ZMod.stdAddChar`:
$\omega_N^m = \mathrm{stdAddChar}(-m)$ for any nonzero modulus $N$. -/
theorem omega_pow_nat_eq_stdAddChar {N : ℕ} [NeZero N] (m : ℕ) :
    omega N ^ m = ZMod.stdAddChar (-(m : ZMod N)) := by
  rw [omega_pow, show -(m : ZMod N) = ((-(m : ℤ) : ℤ) : ZMod N) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Bilinear bridge between `FastFourier.omega` and `ZMod.stdAddChar`:
$\omega_N^{\ell k} = \mathrm{stdAddChar}(-(\ell \cdot k))$ for any nonzero modulus $N$. -/
theorem omega_pow_eq_stdAddChar {N : ℕ} [NeZero N] (ℓ k : ℕ) :
    omega N ^ (ℓ * k) = ZMod.stdAddChar (-((ℓ : ZMod N) * (k : ZMod N))) := by
  rw [omega_pow_nat_eq_stdAddChar, Nat.cast_mul]

/-- Cancellation of the right modulus factor: $\omega_{n_1 n_2}^{n_2 a} = \omega_{n_1}^a$
whenever $n_2 \neq 0$. -/
theorem omega_pow_mul_left {n₁ n₂ : ℕ} (hn₂ : n₂ ≠ 0) (a : ℕ) :
    omega (n₁ * n₂) ^ (n₂ * a) = omega n₁ ^ a := by
  have hn₂' : (n₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂
  rw [omega_pow, omega_pow]
  congr 1
  push_cast
  rw [show -2 * (Real.pi : ℂ) * Complex.I * ((n₂ : ℂ) * (a : ℂ)) =
      (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) * (n₂ : ℂ) by ring,
    mul_div_mul_right _ _ hn₂']

/-- Cancellation of the left modulus factor: $\omega_{n_1 n_2}^{n_1 a} = \omega_{n_2}^a$
whenever $n_1 \neq 0$. -/
theorem omega_pow_mul_right {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (a : ℕ) :
    omega (n₁ * n₂) ^ (n₁ * a) = omega n₂ ^ a := by
  rw [mul_comm n₁ n₂]
  exact omega_pow_mul_left hn₁ a

/-- Periodicity of the twiddle factor: $\omega_N^N = 1$ whenever $N \neq 0$. -/
theorem omega_pow_self {N : ℕ} (hN : N ≠ 0) : omega N ^ N = 1 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [omega_pow, mul_div_cancel_right₀ _ hN', show -2 * (Real.pi : ℂ) * Complex.I =
    -(2 * (Real.pi : ℂ) * Complex.I) by ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

/-- The order-$1$ twiddle factor equals $1$. -/
@[simp]
theorem omega_one : omega 1 = 1 := by
  simpa only [pow_one] using omega_pow_self (N := 1) one_ne_zero

/-- The order-$2$ twiddle factor equals $-1$. -/
@[simp]
theorem omega_two : omega 2 = -1 := by
  rw [omega_def]
  have harg : -2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- Complex conjugate of `FastFourier.omega N`:
$\overline{\omega_N} = \exp(2\pi i / N)$. -/
theorem star_omega (N : ℕ) :
    star (omega N) = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) := by
  rw [omega_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast]
  ring

/-- Unit-modulus product identity $\omega_N \overline{\omega_N} = 1$. -/
theorem omega_mul_star (N : ℕ) : omega N * star (omega N) = 1 := by
  rw [star_omega, omega_def, ← Complex.exp_add]
  have hzero : -2 * (Real.pi : ℂ) * Complex.I / (N : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I / (N : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero]

/-- Unit-modulus product identity in `starRingEnd ℂ` normal form:
$\omega_N \overline{\omega_N} = 1$. -/
@[simp]
theorem omega_mul_starRingEnd (N : ℕ) : omega N * starRingEnd ℂ (omega N) = 1 :=
  omega_mul_star N

/-- Additive law for powers of `FastFourier.omega`:
$\omega_N^{a + b} = \omega_N^a \omega_N^b$. -/
theorem omega_pow_add (N a b : ℕ) :
    omega N ^ (a + b) = omega N ^ a * omega N ^ b :=
  pow_add (omega N) a b

/-- Complementary exponent conjugation: $\omega_N^{N - k} = \overline{\omega_N^k}$ for every
$k \le N$. -/
theorem omega_pow_sub_eq_star {N k : ℕ} (hk : k ≤ N) :
    omega N ^ (N - k) = star (omega N ^ k) := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp
  · apply mul_right_cancel₀ (pow_ne_zero k (omega_ne_zero N))
    rw [← pow_add, Nat.sub_add_cancel hk, omega_pow_self hN, star_pow, ← mul_pow,
      mul_comm (star (omega N)), omega_mul_star, one_pow]

end Omega

/-! ### Cooley–Tukey Radix Factorization -/

section CooleyTukey

private def mixedRadixEquiv (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] :
    Fin n₁ × Fin n₂ ≃ ZMod (n₁ * n₂) where
  toFun p := ((p.1.val * n₂ + p.2.val : ℕ) : ZMod (n₁ * n₂))
  invFun ℓ :=
    (⟨ℓ.val / n₂, Nat.div_lt_of_lt_mul ((ZMod.val_lt ℓ).trans_eq (mul_comm n₁ n₂))⟩,
      ⟨ℓ.val % n₂, Nat.mod_lt _ (NeZero.pos n₂)⟩)
  left_inv p := by
    have hlt : p.1.val * n₂ + p.2.val < n₁ * n₂ := by
      have h1 : p.1.val + 1 ≤ n₁ := p.1.isLt
      calc p.1.val * n₂ + p.2.val < p.1.val * n₂ + n₂ := Nat.add_lt_add_left p.2.isLt _
        _ = (p.1.val + 1) * n₂ := by ring
        _ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ h1
    have hval : (((p.1.val * n₂ + p.2.val : ℕ) : ZMod (n₁ * n₂))).val = p.1.val * n₂ + p.2.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    ext
    · dsimp only
      rw [hval, mul_comm p.1.val n₂, Nat.mul_add_div (NeZero.pos n₂),
        Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv ℓ := by
    dsimp only
    rw [mul_comm (ℓ.val / n₂) n₂, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- Cooley–Tukey radix factorization in `Finset.range` form: for nonzero factors $n_1, n_2$, any
complex vector space $E$, any signal $X \colon \mathbb{Z}/(n_1 n_2)\mathbb{Z} \to E$, and all
$k_1, k_2 \in \mathbb{N}$, the length-$(n_1 n_2)$ DFT at frequency $k_1 + k_2 n_1$ factors into
length-$n_1$ inner DFTs, twiddle multiplications by $\omega_{n_1 n_2}^{\ell_2 k_1}$, and a
length-$n_2$ outer DFT. -/
theorem dft_cooleyTukey_range {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (X : ZMod (n₁ * n₂) → E) (k₁ k₂ : ℕ) :
    ZMod.dft X ((k₁ + k₂ * n₁ : ℕ) : ZMod (n₁ * n₂)) =
      ∑ ℓ₂ ∈ Finset.range n₂, (omega n₂ ^ (ℓ₂ * k₂)) •
        ((omega (n₁ * n₂) ^ (ℓ₂ * k₁)) •
          ∑ ℓ₁ ∈ Finset.range n₁, (omega n₁ ^ (ℓ₁ * k₁)) •
            X ((ℓ₁ * n₂ + ℓ₂ : ℕ) : ZMod (n₁ * n₂))) := by
  rw [ZMod.dft_apply]
  rw [← Fintype.sum_equiv (mixedRadixEquiv n₁ n₂)
    (fun p ↦ ZMod.stdAddChar
      (-((mixedRadixEquiv n₁ n₂ p) * ((k₁ + k₂ * n₁ : ℕ) : ZMod (n₁ * n₂)))) •
      X (mixedRadixEquiv n₁ n₂ p))
    (fun ℓ ↦ ZMod.stdAddChar (-(ℓ * ((k₁ + k₂ * n₁ : ℕ) : ZMod (n₁ * n₂)))) • X ℓ)
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type_right]
  dsimp only [mixedRadixEquiv, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range
    (fun ℓ₂ ↦ ∑ x : Fin n₁,
      ZMod.stdAddChar (-(((x.val * n₂ + ℓ₂ : ℕ) : ZMod (n₁ * n₂)) *
        ((k₁ + k₂ * n₁ : ℕ) : ZMod (n₁ * n₂)))) •
      X ((x.val * n₂ + ℓ₂ : ℕ) : ZMod (n₁ * n₂)))]
  refine Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range
    (fun ℓ₁ ↦ ZMod.stdAddChar (-(((ℓ₁ * n₂ + ℓ₂ : ℕ) : ZMod (n₁ * n₂)) *
      ((k₁ + k₂ * n₁ : ℕ) : ZMod (n₁ * n₂)))) •
      X ((ℓ₁ * n₂ + ℓ₂ : ℕ) : ZMod (n₁ * n₂))), Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  rw [← omega_pow_eq_stdAddChar]
  have hexp : (ℓ₁ * n₂ + ℓ₂) * (k₁ + k₂ * n₁) =
      (n₁ * n₂) * (ℓ₁ * k₂) + (n₂ * (ℓ₁ * k₁) + (ℓ₂ * k₁ + n₁ * (ℓ₂ * k₂))) := by ring
  rw [hexp, pow_add, pow_add, pow_add, pow_mul,
    omega_pow_self (mul_ne_zero (NeZero.ne n₁) (NeZero.ne n₂)), one_pow, one_mul,
    omega_pow_mul_left (NeZero.ne n₂), omega_pow_mul_right (NeZero.ne n₁)]
  ring

/-- Cooley–Tukey radix factorization on `Fin n₁` and `Fin n₂`: for nonzero factors $n_1, n_2$ and
any complex vector space $E$, decomposing input indices as $\ell = \ell_1 n_2 + \ell_2$ and
output frequencies as $k = k_1 + k_2 n_1$ factors `ZMod.dft X` into nested length-$n_1$ and
length-$n_2$ transforms coupled by twiddle factors $\omega_{n_1 n_2}^{\ell_2 k_1}$. -/
theorem dft_cooleyTukey {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (X : ZMod (n₁ * n₂) → E) (k₁ : Fin n₁) (k₂ : Fin n₂) :
    ZMod.dft X ((k₁.val + k₂.val * n₁ : ℕ) : ZMod (n₁ * n₂)) =
      ∑ ℓ₂ : Fin n₂, (omega n₂ ^ (ℓ₂.val * k₂.val)) •
        ((omega (n₁ * n₂) ^ (ℓ₂.val * k₁.val)) •
          ∑ ℓ₁ : Fin n₁, (omega n₁ ^ (ℓ₁.val * k₁.val)) •
            X ((ℓ₁.val * n₂ + ℓ₂.val : ℕ) : ZMod (n₁ * n₂))) := by
  rw [dft_cooleyTukey_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]

/-- Complex-scalar specialization of `FastFourier.dft_cooleyTukey` written with ordinary
multiplication in $\mathbb{C}$. -/
theorem dft_cooleyTukey_complex {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (X : ZMod (n₁ * n₂) → ℂ) (k₁ : Fin n₁) (k₂ : Fin n₂) :
    ZMod.dft X ((k₁.val + k₂.val * n₁ : ℕ) : ZMod (n₁ * n₂)) =
      ∑ ℓ₂ : Fin n₂, omega n₂ ^ (ℓ₂.val * k₂.val) *
        (omega (n₁ * n₂) ^ (ℓ₂.val * k₁.val) *
          ∑ ℓ₁ : Fin n₁, omega n₁ ^ (ℓ₁.val * k₁.val) *
            X ((ℓ₁.val * n₂ + ℓ₂.val : ℕ) : ZMod (n₁ * n₂))) := by
  simpa only [smul_eq_mul] using dft_cooleyTukey X k₁ k₂

end CooleyTukey

/-! ### Good–Thomas Prime-Factor Algorithm (PFA) -/

section PrimeFactor

/-- The Ruritanian index map $(p_1, p_2) \mapsto (p_1 n_2 + p_2 n_1) \bmod (n_1 n_2)$ used in the
Good–Thomas prime-factor FFT algorithm. -/
def pfaIndex (n₁ n₂ : ℕ) (p : ZMod n₁ × ZMod n₂) : ZMod (n₁ * n₂) :=
  ((p.1.val * n₂ + p.2.val * n₁ : ℕ) : ZMod (n₁ * n₂))

/-- Function-level definitional formula for `FastFourier.pfaIndex`. -/
theorem pfaIndex_def (n₁ n₂ : ℕ) :
    pfaIndex n₁ n₂ = fun p ↦ ((p.1.val * n₂ + p.2.val * n₁ : ℕ) : ZMod (n₁ * n₂)) := by rfl

/-- Pointwise evaluation formula for `FastFourier.pfaIndex`. -/
@[simp, grind =]
theorem pfaIndex_apply (n₁ n₂ : ℕ) (p : ZMod n₁ × ZMod n₂) :
    pfaIndex n₁ n₂ p = ((p.1.val * n₂ + p.2.val * n₁ : ℕ) : ZMod (n₁ * n₂)) := by rfl

/-- When $n_1, n_2$ are nonzero and coprime, `FastFourier.pfaIndex n₁ n₂` is a bijection from
$\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}$ onto $\mathbb{Z}/(n_1 n_2)\mathbb{Z}$. -/
theorem pfaIndex_bijective {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (hcop : Nat.Coprime n₁ n₂) :
    Function.Bijective (pfaIndex n₁ n₂) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [ZMod.card]⟩
  intro p q hpq
  have hcrt := congrArg (ZMod.chineseRemainder hcop) hpq
  rw [pfaIndex_apply, pfaIndex_apply, map_natCast, map_natCast] at hcrt
  have h1 : (((p.1.val * n₂ + p.2.val * n₁ : ℕ) : ZMod n₁)) =
      (((q.1.val * n₂ + q.2.val * n₁ : ℕ) : ZMod n₁)) := congrArg Prod.fst hcrt
  have h2 : (((p.1.val * n₂ + p.2.val * n₁ : ℕ) : ZMod n₂)) =
      (((q.1.val * n₂ + q.2.val * n₁ : ℕ) : ZMod n₂)) := congrArg Prod.snd hcrt
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero,
    add_zero, zero_add] at h1 h2
  have hu₁ : IsUnit (n₂ : ZMod n₁) := (ZMod.isUnit_iff_coprime n₂ n₁).mpr hcop.symm
  have hu₂ : IsUnit (n₁ : ZMod n₂) := (ZMod.isUnit_iff_coprime n₁ n₂).mpr hcop
  exact Prod.ext (hu₁.mul_right_cancel h1) (hu₂.mul_right_cancel h2)

/-- Good–Thomas Prime-Factor Algorithm (PFA): for nonzero coprime factors $n_1, n_2$ and any
complex vector space $E$, reindexing $X \colon \mathbb{Z}/(n_1 n_2)\mathbb{Z} \to E$ by
`FastFourier.pfaIndex` converts the 1D DFT into the 2D rectangular DFT `ZMod.dft2D` at
$(k \bmod n_1, k \bmod n_2)$ with no twiddle factors. -/
theorem dft_primeFactor {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (hcop : Nat.Coprime n₁ n₂)
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (X : ZMod (n₁ * n₂) → E) (k : ZMod (n₁ * n₂)) :
    ZMod.dft X k = ZMod.dft2D (fun p ↦ X (pfaIndex n₁ n₂ p)) (k.cast, k.cast) := by
  rw [ZMod.dft_apply, ZMod.dft2D_apply]
  rw [← Fintype.sum_equiv (Equiv.ofBijective _ (pfaIndex_bijective hcop))
    (fun p ↦ ZMod.stdAddChar (-(pfaIndex n₁ n₂ p * k)) • X (pfaIndex n₁ n₂ p))
    (fun ℓ ↦ ZMod.stdAddChar (-(ℓ * k)) • X ℓ)
    (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  rw [pfaIndex_apply]
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  rw [← omega_pow_eq_stdAddChar]
  have hexp : (p.1.val * n₂ + p.2.val * n₁) * k.val =
      n₂ * (p.1.val * k.val) + n₁ * (p.2.val * k.val) := by ring
  rw [hexp, pow_add, omega_pow_mul_left (NeZero.ne n₂), omega_pow_mul_right (NeZero.ne n₁),
    omega_pow_eq_stdAddChar, omega_pow_eq_stdAddChar, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ZMod.cast_eq_val, ZMod.cast_eq_val]

/-- Good–Thomas Prime-Factor Algorithm stated directly at the Chinese Remainder image
`ZMod.chineseRemainder hcop k`. -/
theorem dft_primeFactor_chineseRemainder {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hcop : Nat.Coprime n₁ n₂) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (X : ZMod (n₁ * n₂) → E) (k : ZMod (n₁ * n₂)) :
    ZMod.dft X k =
      ZMod.dft2D (fun p ↦ X (pfaIndex n₁ n₂ p)) (ZMod.chineseRemainder hcop k) := by
  have hcrt : ZMod.chineseRemainder hcop k = (k.cast, k.cast) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val k]
    rw [map_natCast]
    exact Prod.ext (ZMod.cast_eq_val k).symm (ZMod.cast_eq_val k).symm
  rw [hcrt, dft_primeFactor hcop]

end PrimeFactor

/-! ### Rader's Prime-Size DFT Algorithm -/

section Rader

/-- Scoped `NeZero (p - 1)` instance derived from `[Fact p.Prime]` for Rader cyclic convolutions
on `ZMod (p - 1)`. -/
scoped instance instNeZeroSubOneOfPrime (p : ℕ) [Fact p.Prime] : NeZero (p - 1) :=
  ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩

/-- Rader's multiplicatively permuted input sequence on $\mathbb{Z}/(p - 1)\mathbb{Z}$, defined by
$j \mapsto X(g^j)$ for a unit $g \in (\mathbb{Z}/p\mathbb{Z})^\times$. -/
def raderInput {p : ℕ} (X : ZMod p → ℂ) (g : (ZMod p)ˣ) (j : ZMod (p - 1)) : ℂ :=
  X (((g ^ j.val : (ZMod p)ˣ) : ZMod p))

/-- Function-level definitional formula for `FastFourier.raderInput`. -/
theorem raderInput_def {p : ℕ} (X : ZMod p → ℂ) (g : (ZMod p)ˣ) :
    raderInput X g = fun j ↦ X (((g ^ j.val : (ZMod p)ˣ) : ZMod p)) := by rfl

/-- Pointwise evaluation formula for `FastFourier.raderInput`. -/
@[simp, grind =]
theorem raderInput_apply {p : ℕ} (X : ZMod p → ℂ) (g : (ZMod p)ˣ) (j : ZMod (p - 1)) :
    raderInput X g j = X (((g ^ j.val : (ZMod p)ˣ) : ZMod p)) := by rfl

/-- Rader's Fourier convolution kernel on $\mathbb{Z}/(p - 1)\mathbb{Z}$, defined by
$j \mapsto \omega_p^{(g^{-j}).\mathrm{val}}$. -/
noncomputable def raderKernel (p : ℕ) (g : (ZMod p)ˣ) (j : ZMod (p - 1)) : ℂ :=
  omega p ^ (((g⁻¹ ^ j.val : (ZMod p)ˣ) : ZMod p).val)

/-- Function-level definitional formula for `FastFourier.raderKernel`. -/
theorem raderKernel_def (p : ℕ) (g : (ZMod p)ˣ) :
    raderKernel p g = fun j ↦ omega p ^ (((g⁻¹ ^ j.val : (ZMod p)ˣ) : ZMod p).val) := by rfl

/-- Pointwise evaluation formula for `FastFourier.raderKernel`. -/
@[simp, grind =]
theorem raderKernel_apply (p : ℕ) (g : (ZMod p)ˣ) (j : ZMod (p - 1)) :
    raderKernel p g j = omega p ^ (((g⁻¹ ^ j.val : (ZMod p)ˣ) : ZMod p).val) := by rfl

/-- Character representation of `FastFourier.raderKernel` for any nonzero modulus $p$. -/
theorem raderKernel_eq_stdAddChar {p : ℕ} [NeZero p] (g : (ZMod p)ˣ) (j : ZMod (p - 1)) :
    raderKernel p g j = ZMod.stdAddChar (-(((g⁻¹ ^ j.val : (ZMod p)ˣ) : ZMod p))) := by
  rw [raderKernel_apply, omega_pow_nat_eq_stdAddChar, ZMod.natCast_zmod_val]

/-- Zero-frequency component in Rader's prime-size DFT:
$(\mathcal{F} X)(0) = \sum_{\ell} X(\ell)$. -/
theorem dft_rader_zero {p : ℕ} [NeZero p] (X : ZMod p → ℂ) :
    ZMod.dft X 0 = ∑ ℓ : ZMod p, X ℓ :=
  ZMod.dft_apply_zero X

private lemma orderOf_eq_sub_one_of_zpowers {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    orderOf g = p - 1 := by
  have hp : p.Prime := Fact.out
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun u _ ↦ hg u
  rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime hp]

private lemma raderPow_bijective {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    Function.Bijective (fun t : ZMod (p - 1) ↦ g ^ t.val) := by
  have hp : p.Prime := Fact.out
  have hord : orderOf g = p - 1 := orderOf_eq_sub_one_of_zpowers hg
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun t₁ t₂ h ↦ ?_, by
    rw [ZMod.card, ZMod.card_units_eq_totient, Nat.totient_prime hp]⟩
  rw [pow_eq_pow_iff_modEq, hord, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt t₁),
    Nat.mod_eq_of_lt (ZMod.val_lt t₂)] at h
  exact ZMod.val_injective (p - 1) h

private lemma raderInvPow_sub {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) (q t : ZMod (p - 1)) :
    g ^ t.val * g⁻¹ ^ q.val = g⁻¹ ^ (q - t).val := by
  have hord : orderOf g = p - 1 := orderOf_eq_sub_one_of_zpowers hg
  have hgpow : g⁻¹ ^ (p - 1) = 1 := by
    rw [inv_pow, ← hord, pow_orderOf_eq_one, inv_one]
  have hmod (m : ℕ) : g⁻¹ ^ (m % (p - 1)) = g⁻¹ ^ m := by
    conv_rhs => rw [← Nat.div_add_mod m (p - 1)]
    rw [pow_add, pow_mul, hgpow, one_pow, one_mul]
  have hadd (a b : ZMod (p - 1)) : g⁻¹ ^ (a + b).val = g⁻¹ ^ a.val * g⁻¹ ^ b.val := by
    rw [ZMod.val_add, hmod, pow_add]
  have hq : g⁻¹ ^ q.val = g⁻¹ ^ (q - t).val * g⁻¹ ^ t.val := by
    rw [← hadd, sub_add_cancel]
  rw [hq, mul_left_comm, mul_comm (g ^ t.val), ← mul_pow, inv_mul_cancel, one_pow, mul_one]

/-- Rader's Prime-Size DFT Theorem: for a prime $p$, a primitive root
$g \in (\mathbb{Z}/p\mathbb{Z})^\times$, and any $X \colon \mathbb{Z}/p\mathbb{Z} \to \mathbb{C}$,
the nonzero-frequency DFT entries $(\mathcal{F} X)(g^{-q})$ equal $X(0)$ plus the
length-$(p - 1)$ cyclic convolution of `FastFourier.raderInput X g` with
`FastFourier.raderKernel p g`. -/
theorem dft_rader {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g)
    (X : ZMod p → ℂ) (q : ZMod (p - 1)) :
    ZMod.dft X (((g⁻¹ ^ q.val : (ZMod p)ˣ) : ZMod p)) =
      X 0 + ZMod.cyclicConv (raderInput X g) (raderKernel p g) q := by
  rw [ZMod.dft_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_smul]
  congr 1
  have hsum_units :
      ∑ ℓ ∈ Finset.univ.erase (0 : ZMod p),
        ZMod.stdAddChar (-(ℓ * ((g⁻¹ ^ q.val : (ZMod p)ˣ) : ZMod p))) • X ℓ =
      ∑ u : (ZMod p)ˣ,
        ZMod.stdAddChar (-((u : ZMod p) * ((g⁻¹ ^ q.val : (ZMod p)ˣ) : ZMod p))) •
          X (u : ZMod p) := by
    symm
    refine Finset.sum_bij (fun u _ ↦ (u : ZMod p))
      (fun u _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun ℓ hℓ ↦ ⟨Units.mk0 ℓ (Finset.mem_erase.mp hℓ).1, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_units,
    ← Fintype.sum_equiv (Equiv.ofBijective _ (raderPow_bijective hg))
      (fun t ↦ ZMod.stdAddChar
        (-(((g ^ t.val : (ZMod p)ˣ) : ZMod p) * ((g⁻¹ ^ q.val : (ZMod p)ˣ) : ZMod p))) •
        X (((g ^ t.val : (ZMod p)ˣ) : ZMod p)))
      (fun u ↦ ZMod.stdAddChar (-((u : ZMod p) * ((g⁻¹ ^ q.val : (ZMod p)ˣ) : ZMod p))) •
        X (u : ZMod p))
      (fun _ ↦ rfl),
    ZMod.cyclicConv_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_eq_mul, mul_comm, raderInput_apply, raderKernel_eq_stdAddChar]
  congr 3
  exact_mod_cast raderInvPow_sub hg q t

/-- Existence of a primitive root modulo every prime $p$, guaranteeing the applicability of
`FastFourier.dft_rader`. -/
theorem exists_rader_generator (p : ℕ) [Fact p.Prime] :
    ∃ g : (ZMod p)ˣ, ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g :=
  IsCyclic.exists_generator

end Rader

/-! ### Bluestein's Chirp-z Algorithm -/

section Bluestein

/-- The quadratic Bluestein chirp factor $c_N(m) = \exp(-\pi i m^2 / N) \in \mathbb{C}$. -/
noncomputable def chirp (N : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * ((m : ℂ) ^ 2) / (N : ℂ))

/-- Definitional formula for `FastFourier.chirp`. -/
theorem chirp_def (N : ℕ) (m : ℤ) :
    chirp N m = Complex.exp (-Real.pi * Complex.I * ((m : ℂ) ^ 2) / (N : ℂ)) := by rfl

/-- The chirp factor at index $0$ equals $1$. -/
@[simp]
theorem chirp_zero (N : ℕ) : chirp N 0 = 1 := by
  rw [chirp_def]
  simp

/-- Even symmetry of `FastFourier.chirp`: $c_N(-m) = c_N(m)$. -/
@[simp, grind =]
theorem chirp_neg (N : ℕ) (m : ℤ) : chirp N (-m) = chirp N m := by
  rw [chirp_def, chirp_def]
  congr 1
  push_cast
  ring

/-- Every Bluestein chirp factor lies on the unit circle. -/
@[simp]
theorem norm_chirp (N : ℕ) (m : ℤ) : ‖chirp N m‖ = 1 := by
  rw [chirp_def]
  have harg : -Real.pi * Complex.I * ((m : ℂ) ^ 2) / (N : ℂ) =
      (((-Real.pi * ((m : ℝ) ^ 2) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Complex conjugate of `FastFourier.chirp`:
$\overline{c_N(m)} = \exp(\pi i m^2 / N)$. -/
theorem star_chirp (N : ℕ) (m : ℤ) :
    star (chirp N m) = Complex.exp (Real.pi * Complex.I * ((m : ℂ) ^ 2) / (N : ℂ)) := by
  rw [chirp_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_pow, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]
  ring

/-- Bluestein's identity factoring the Fourier kernel into quadratic chirps:
$\omega_N^{\ell k} = c_N(\ell)\, c_N(k)\, \overline{c_N(k - \ell)}$. -/
theorem omega_pow_eq_chirp_mul {N : ℕ} [NeZero N] (ℓ k : ℕ) :
    omega N ^ (ℓ * k) = chirp N ℓ * chirp N k * star (chirp N ((k : ℤ) - (ℓ : ℤ))) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [omega_pow, chirp_def, chirp_def, star_chirp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hN]
  ring

/-- Zero-padded chirp-weighted Bluestein input sequence on $\mathbb{Z}/M\mathbb{Z}$, equal to
$X(j) c_N(j)$ for $j < N$ and $0$ otherwise. -/
noncomputable def bluesteinInput {N : ℕ} (X : ZMod N → ℂ) (M : ℕ) (j : ZMod M) : ℂ :=
  if j.val < N then X (j.val : ZMod N) * chirp N j.val else 0

/-- Function-level definitional formula for `FastFourier.bluesteinInput`. -/
theorem bluesteinInput_def {N : ℕ} (X : ZMod N → ℂ) (M : ℕ) :
    bluesteinInput X M =
      fun j ↦ if j.val < N then X (j.val : ZMod N) * chirp N j.val else 0 := by rfl

/-- Pointwise evaluation formula for `FastFourier.bluesteinInput`. -/
@[simp, grind =]
theorem bluesteinInput_apply {N : ℕ} (X : ZMod N → ℂ) (M : ℕ) (j : ZMod M) :
    bluesteinInput X M j =
      if j.val < N then X (j.val : ZMod N) * chirp N j.val else 0 := by rfl

/-- Wrap-around Bluestein chirp kernel on $\mathbb{Z}/M\mathbb{Z}$, equal to
$\overline{c_N(j)}$ for $0 \le j < N$, $\overline{c_N(M - j)}$ for $M - N < j < M$, and $0$ in
the zero-padded middle range. -/
noncomputable def bluesteinKernel (N M : ℕ) (j : ZMod M) : ℂ :=
  if j.val < N then star (chirp N (j.val : ℤ))
  else if M - N < j.val then star (chirp N ((M - j.val : ℕ) : ℤ))
  else 0

/-- Function-level definitional formula for `FastFourier.bluesteinKernel`. -/
theorem bluesteinKernel_def (N M : ℕ) :
    bluesteinKernel N M = fun j ↦
      if j.val < N then star (chirp N (j.val : ℤ))
      else if M - N < j.val then star (chirp N ((M - j.val : ℕ) : ℤ))
      else 0 := by rfl

/-- Pointwise evaluation formula for `FastFourier.bluesteinKernel`. -/
@[simp, grind =]
theorem bluesteinKernel_apply (N M : ℕ) (j : ZMod M) :
    bluesteinKernel N M j =
      if j.val < N then star (chirp N (j.val : ℤ))
      else if M - N < j.val then star (chirp N ((M - j.val : ℕ) : ℤ))
      else 0 := by rfl

private lemma bluesteinKernel_sub_natCast {N M : ℕ} [NeZero N] (hM : 2 * N - 1 ≤ M)
    {k ℓ : ℕ} (hk : k < N) (hℓ : ℓ < N) :
    bluesteinKernel N M ((k : ZMod M) - (ℓ : ZMod M)) =
      star (chirp N ((k : ℤ) - (ℓ : ℤ))) := by
  have hNM : N ≤ M := by have := NeZero.pos N; omega
  rw [bluesteinKernel_apply]
  by_cases hle : ℓ ≤ k
  · have hsub : (k : ZMod M) - (ℓ : ZMod M) = ((k - ℓ : ℕ) : ZMod M) := by
      rw [Nat.cast_sub hle]
    have hval : ((k : ZMod M) - (ℓ : ZMod M)).val = k - ℓ := by
      rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hlt1 : k - ℓ < N := by omega
    rw [hval]
    simp only [hlt1, ↓reduceIte, Int.ofNat_sub hle]
  · have hlt : k < ℓ := Nat.lt_of_not_ge hle
    have hsub : (k : ZMod M) - (ℓ : ZMod M) = ((M - (ℓ - k) : ℕ) : ZMod M) := by
      symm
      apply eq_sub_of_add_eq
      rw [← Nat.cast_add, show M - (ℓ - k) + ℓ = M + k by omega, Nat.cast_add,
        ZMod.natCast_self, zero_add]
    have hval : ((k : ZMod M) - (ℓ : ZMod M)).val = M - (ℓ - k) := by
      rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hge1 : ¬ (M - (ℓ - k) < N) := by omega
    have hgt2 : M - N < M - (ℓ - k) := by omega
    rw [hval]
    simp only [hge1, hgt2, ↓reduceIte]
    rw [show M - (M - (ℓ - k)) = ℓ - k by omega, Int.ofNat_sub hlt.le,
      show ((ℓ : ℤ) - (k : ℤ)) = -((k : ℤ) - (ℓ : ℤ)) by ring, chirp_neg]

/-- Bluestein's Chirp-$z$ Theorem: for any nonzero $N, M$ with $2N - 1 \le M$, any signal
$X \colon \mathbb{Z}/N\mathbb{Z} \to \mathbb{C}$, and every $k < N$, the length-$N$ DFT at
frequency $k$ equals $c_N(k)$ times the length-$M$ cyclic convolution of
`FastFourier.bluesteinInput X M` with `FastFourier.bluesteinKernel N M`. -/
theorem dft_bluestein {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 * N - 1 ≤ M)
    (X : ZMod N → ℂ) {k : ℕ} (hk : k < N) :
    ZMod.dft X (k : ZMod N) =
      chirp N k * ZMod.cyclicConv (bluesteinInput X M) (bluesteinKernel N M) (k : ZMod M) := by
  have hNM : N ≤ M := by have := NeZero.pos N; omega
  have hsum_zmod {L : ℕ} [NeZero L] (f : ZMod L → ℂ) :
      ∑ j : ZMod L, f j = ∑ i ∈ Finset.range L, f (i : ZMod L) := by
    rw [show ∑ j : ZMod L, f j = ∑ j : ZMod L, f (j.val : ZMod L) by
        simp_rw [ZMod.natCast_zmod_val],
      ZMod.sum_val_eq_sum_range (fun i ↦ f (i : ZMod L))]
  rw [ZMod.dft_apply, hsum_zmod, ZMod.cyclicConv_apply, hsum_zmod, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.range_mono hNM) (fun ℓ hℓM hℓN ↦ by
    have hℓlt : ℓ < M := Finset.mem_range.mp hℓM
    have hℓge : ¬ (ℓ < N) := by simpa [Finset.mem_range] using hℓN
    rw [bluesteinInput_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hℓlt]
    simp only [hℓge, ↓reduceIte, zero_mul, mul_zero])]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓlt : ℓ < N := Finset.mem_range.mp hℓ
  rw [smul_eq_mul, ← omega_pow_eq_stdAddChar, omega_pow_eq_chirp_mul, bluesteinInput_apply,
    ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hℓlt hNM)]
  simp only [hℓlt, ↓reduceIte]
  rw [bluesteinKernel_sub_natCast hM hk hℓlt]
  ring

end Bluestein

/-! ### Concrete Nontrivial Witnesses -/

section Witnesses

/-- A concrete nontrivial test signal on $\mathbb{Z}/(2 \cdot 3)\mathbb{Z}$, equal to $1$ at $0$
and $1$, and $0$ elsewhere. -/
def cooleyTukeySixSignal (j : ZMod (2 * 3)) : ℂ :=
  if j = 0 ∨ j = 1 then 1 else 0

/-- Function-level definitional formula for `FastFourier.cooleyTukeySixSignal`. -/
theorem cooleyTukeySixSignal_def :
    cooleyTukeySixSignal = fun j : ZMod (2 * 3) ↦ if j = 0 ∨ j = 1 then (1 : ℂ) else 0 := by rfl

/-- Pointwise evaluation formula for `FastFourier.cooleyTukeySixSignal`. -/
@[simp, grind =]
theorem cooleyTukeySixSignal_apply (j : ZMod (2 * 3)) :
    cooleyTukeySixSignal j = if j = 0 ∨ j = 1 then 1 else 0 := by rfl

/-- Concrete Cooley–Tukey witness on $N = 6 = 2 \cdot 3$. -/
theorem dft_cooleyTukey_six (X : ZMod (2 * 3) → ℂ) (k₁ : Fin 2) (k₂ : Fin 3) :
    ZMod.dft X ((k₁.val + k₂.val * 2 : ℕ) : ZMod (2 * 3)) =
      ∑ ℓ₂ : Fin 3, omega 3 ^ (ℓ₂.val * k₂.val) *
        (omega (2 * 3) ^ (ℓ₂.val * k₁.val) *
          ∑ ℓ₁ : Fin 2, omega 2 ^ (ℓ₁.val * k₁.val) *
            X ((ℓ₁.val * 3 + ℓ₂.val : ℕ) : ZMod (2 * 3))) :=
  dft_cooleyTukey_complex X k₁ k₂

/-- Exact evaluation of `FastFourier.cooleyTukeySixSignal` at frequency
$(k_1, k_2) = (1, 1)$ (i.e. $k = 3 \in \mathbb{Z}/6\mathbb{Z}$) via Cooley–Tukey:
the transform vanishes because $1 + \omega_6^3 = 1 + \omega_2 = 0$. -/
theorem dft_cooleyTukeySixSignal_three :
    ZMod.dft cooleyTukeySixSignal (((1 : Fin 2).val + (1 : Fin 3).val * 2 : ℕ) : ZMod (2 * 3)) =
      0 := by
  rw [dft_cooleyTukey_six, Fin.sum_univ_three]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, mul_one,
    add_zero, zero_add, pow_zero, pow_one, omega_two, cooleyTukeySixSignal_apply]
  have h1 : ((1 : ℕ) : ZMod (2 * 3)) = 1 := by decide
  have h2 : ((2 : ℕ) : ZMod (2 * 3)) ≠ 0 ∧ ((2 : ℕ) : ZMod (2 * 3)) ≠ 1 := by decide
  have h3 : ((3 : ℕ) : ZMod (2 * 3)) ≠ 0 ∧ ((3 : ℕ) : ZMod (2 * 3)) ≠ 1 := by decide
  have h4 : ((4 : ℕ) : ZMod (2 * 3)) ≠ 0 ∧ ((4 : ℕ) : ZMod (2 * 3)) ≠ 1 := by decide
  have h5 : ((5 : ℕ) : ZMod (2 * 3)) ≠ 0 ∧ ((5 : ℕ) : ZMod (2 * 3)) ≠ 1 := by decide
  have h13 : omega 3 * omega (2 * 3) = -1 := by
    have h6 : omega (2 * 3) ^ (2 * 1) = omega 3 ^ 1 := omega_pow_mul_right (by decide : 2 ≠ 0) 1
    rw [pow_one, mul_one] at h6
    rw [← h6, ← pow_succ, show (2 : ℕ) + 1 = 3 * 1 by rfl,
      omega_pow_mul_left (by decide : 3 ≠ 0) 1, pow_one, omega_two]
  simp only [Nat.cast_zero, true_or, ↓reduceIte, h1, or_true, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
    h5.1, h5.2, or_self]
  linear_combination h13

/-- Concrete bijectivity witness for `FastFourier.pfaIndex` at coprime factors $2$ and $3$. -/
theorem pfaIndex_two_three_bijective : Function.Bijective (pfaIndex 2 3) :=
  pfaIndex_bijective (by decide : Nat.Coprime 2 3)

/-- Explicit values of `FastFourier.pfaIndex 2 3` on nontrivial pairs in
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$. -/
theorem pfaIndex_two_three_values :
    pfaIndex 2 3 (1, 0) = 3 ∧ pfaIndex 2 3 (0, 1) = 2 ∧ pfaIndex 2 3 (1, 1) = 5 := by
  decide

/-- Concrete Good–Thomas Prime-Factor witness on $N = 6 = 2 \cdot 3$ ($\gcd(2, 3) = 1$). -/
theorem dft_primeFactor_two_three (X : ZMod (2 * 3) → ℂ) (k : ZMod (2 * 3)) :
    ZMod.dft X k = ZMod.dft2D (fun p ↦ X (pfaIndex 2 3 p)) (k.cast, k.cast) :=
  dft_primeFactor (by decide : Nat.Coprime 2 3) X k

/-- The primitive root $g = 2 \in (\mathbb{Z}/5\mathbb{Z})^\times$ with inverse $g^{-1} = 3$. -/
def raderGenFive : (ZMod 5)ˣ :=
  Units.mkOfMulEqOne (2 : ZMod 5) (3 : ZMod 5) (by decide)

/-- Underlying residue of `FastFourier.raderGenFive` in $\mathbb{Z}/5\mathbb{Z}$. -/
@[simp]
theorem raderGenFive_val : ((raderGenFive : (ZMod 5)ˣ) : ZMod 5) = 2 := by rfl

/-- Underlying residue of `FastFourier.raderGenFive⁻¹` in $\mathbb{Z}/5\mathbb{Z}$. -/
@[simp]
theorem raderGenFive_inv_val : ((raderGenFive⁻¹ : (ZMod 5)ˣ) : ZMod 5) = 3 := by rfl

/-- Verification that $g = 2$ generates $(\mathbb{Z}/5\mathbb{Z})^\times$. -/
theorem raderGenFive_generates : ∀ u : (ZMod 5)ˣ, u ∈ Subgroup.zpowers raderGenFive := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro u
  have hu0 : (u : ZMod 5) ≠ 0 := Units.ne_zero u
  have hval := (u : ZMod 5).val_lt
  have hcases : (u : ZMod 5) = 1 ∨ (u : ZMod 5) = 2 ∨ (u : ZMod 5) = 3 ∨ (u : ZMod 5) = 4 := by
    have hv : (u : ZMod 5).val = 1 ∨ (u : ZMod 5).val = 2 ∨ (u : ZMod 5).val = 3 ∨
        (u : ZMod 5).val = 4 := by
      have hne0 : (u : ZMod 5).val ≠ 0 := fun h ↦ hu0 (by
        rw [← ZMod.natCast_zmod_val (u : ZMod 5), h, Nat.cast_zero])
      omega
    rcases hv with h | h | h | h
    · left; rw [← ZMod.natCast_zmod_val (u : ZMod 5), h]; rfl
    · right; left; rw [← ZMod.natCast_zmod_val (u : ZMod 5), h]; rfl
    · right; right; left; rw [← ZMod.natCast_zmod_val (u : ZMod 5), h]; rfl
    · right; right; right; rw [← ZMod.natCast_zmod_val (u : ZMod 5), h]; rfl
  rcases hcases with h | h | h | h
  · exact ⟨(0 : ℤ), Units.ext (by simpa using h.symm)⟩
  · exact ⟨(1 : ℤ), Units.ext (by simpa using h.symm)⟩
  · exact ⟨(3 : ℤ), Units.ext (by
      change ((raderGenFive ^ (3 : ℕ) : (ZMod 5)ˣ) : ZMod 5) = (u : ZMod 5)
      rw [Units.val_pow_eq_pow_val, raderGenFive_val, h]; rfl)⟩
  · exact ⟨(2 : ℤ), Units.ext (by
      change ((raderGenFive ^ (2 : ℕ) : (ZMod 5)ˣ) : ZMod 5) = (u : ZMod 5)
      rw [Units.val_pow_eq_pow_val, raderGenFive_val, h]; rfl)⟩

/-- Concrete Rader prime-size DFT witness at prime $p = 5$ with primitive root $g = 2$. -/
theorem dft_rader_five (X : ZMod 5 → ℂ) (q : ZMod 4) :
    ZMod.dft X (((raderGenFive⁻¹ ^ q.val : (ZMod 5)ˣ) : ZMod 5)) =
      X 0 + ZMod.cyclicConv (raderInput X raderGenFive) (raderKernel 5 raderGenFive) q := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact dft_rader raderGenFive_generates X q

/-- Explicit positive, zero-padded, and wrap-around entries of `FastFourier.bluesteinKernel 3 8`. -/
theorem bluesteinKernel_three_eight_values :
    bluesteinKernel 3 8 0 = 1 ∧
      bluesteinKernel 3 8 1 = star (chirp 3 1) ∧
      bluesteinKernel 3 8 4 = 0 ∧
      bluesteinKernel 3 8 6 = star (chirp 3 2) ∧
      bluesteinKernel 3 8 7 = star (chirp 3 1) := by
  have h1 : (1 : ZMod 8).val = 1 := rfl
  have h4 : (4 : ZMod 8).val = 4 := rfl
  have h6 : (6 : ZMod 8).val = 6 := rfl
  have h7 : (7 : ZMod 8).val = 7 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [bluesteinKernel_apply]
  · rw [bluesteinKernel_apply, h1]; simp
  · rw [bluesteinKernel_apply, h4]; simp
  · rw [bluesteinKernel_apply, h6]; simp
  · rw [bluesteinKernel_apply, h7]; simp

/-- Concrete Bluestein chirp-$z$ witness at $N = 3$ and padded length $M = 8 \ge 2 \cdot 3 - 1$. -/
theorem dft_bluestein_three_eight (X : ZMod 3 → ℂ) {k : ℕ} (hk : k < 3) :
    ZMod.dft X (k : ZMod 3) =
      chirp 3 k * ZMod.cyclicConv (bluesteinInput X 8) (bluesteinKernel 3 8) (k : ZMod 8) :=
  dft_bluestein (by decide : 2 * 3 - 1 ≤ 8) X hk

end Witnesses

end FastFourier
