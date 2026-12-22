module

public import PaperLib.InformationTheory.Coding.Cazac.ZadoffChu
public import PaperLib.NumberTheory.GaussSum.Basic

import PaperLib.NumberTheory.LegendreSymbol.KroneckerReciprocity
import TauCeti.Data.ZMod.Count

/-!
# Discrete Fourier Transform and Gauss Sum Evaluation of Odd-Length Zadoff–Chu Sequences

For odd positive integers $N \ge 1$ and root indices $u \in \mathbb{Z}$ with $\gcd(u, N) = 1$,
the Discrete Fourier Transform (DFT) and unnormalized inverse DFT of a Zadoff–Chu sequence
$x_{N, u, q}(k) = W_N^{u(k + 1 + 2 q)k / 2}$ on $\mathbb{Z}/N\mathbb{Z}$ factor explicitly in
terms of the inverse-root sequence and the zero-frequency Generalized Quadratic Gauss Sum.
Building on `PaperLib.InformationTheory.Coding.Cazac.ZadoffChu` and
`PaperLib.NumberTheory.GaussSum.Basic`, this module establishes:

1. **Unnormalized inverse DFT and conjugation laws**:
   `PaperLib.ZMod.unnormInvDFT` ($\Psi^\vee(k) = \sum_{j \in \mathbb{Z}/N\mathbb{Z}}
   e_N(j k)\,\Psi(j) = N\,(\mathcal{F}^{-1}\Psi)(k)$), its reflection identity
   $\Psi^\vee(k) = (\mathcal{F}\Psi)(-k)$, conjugation duality
   $\Psi^\vee(k) = \overline{(\mathcal{F}\overline{\Psi})(k)}$, and exact conjugation
   $\overline{x_{N, u, q}(k)} = x_{N, -u, q}(k)$.
2. **Beyme–Leung DFT and cyclic-shift identities for odd length**:
   for every odd positive integer $N$ and every $u, u^{-1} \in \mathbb{Z}$ with
   $u u^{-1} \equiv 1 \pmod{N}$ (equivalently $\gcd(u, N) = 1$), the DFT of the cyclically
   shifted sequence $j \mapsto x_{N, u, 0}(j + T_s)$ satisfies
   \[
     \mathcal{F}\bigl(x_{N, u, 0}(\cdot + T_s)\bigr)(k)
     \;=\; x_{N, -u^{-1}, 0}(k)\,
       e_N\!\Bigl(\Bigl(\frac{N + 1}{2}(1 - u^{-1}) + T_s\Bigr) k\Bigr)\,
       \bigl(\mathcal{F} x_{N, u, 0}\bigr)(0),
   \]
   together with the unshifted ($T_s = 0$) Beyme–Leung identity and the unnormalized and normalized
   inverse DFT formulas (`PaperLib.ZMod.unnormInvDFT_zadoffChu_shift_odd`,
   `PaperLib.ZMod.unnormInvDFT_zadoffChu_odd`, `PaperLib.ZMod.invDFT_zadoffChu_odd`).
3. **Generalized Quadratic Gauss Sum evaluation of the zero-frequency term**:
   by completing the square modulo $2N$ along $j = 2 x + (N - 1)/2$, the zero-frequency sum
   $(\mathcal{F}x_{N, u, 0})(0)$ reduces to $e_N(u ((N + 1)/2)^3)\,G(-2 u, 0, N)$, yielding
   \[
     (\mathcal{F}x_{N, u, 0})(0)
     \;=\; \sqrt{N}\,\left(\frac{2 u}{N}\right)\,\eta_N\,
       \exp\!\left(\frac{2\pi i u ((N + 1)/2)^3}{N}\right)
   \]
   via the Kronecker/Jacobi symbol (`PaperLib.ZMod.dft_zadoffChu_zero_odd`) and the Legendre symbol
   when $N = p$ is an odd prime (`PaperLib.ZMod.dft_zadoffChu_zero_prime`), together with its exact
   magnitude $\lVert(\mathcal{F}x_{N, u, 0})(0)\rVert = \sqrt{N}$ and phase-exponential form.

## Main declarations

* `PaperLib.ZMod.unnormInvDFT`, `PaperLib.ZMod.unnormInvDFT_def`,
  `PaperLib.ZMod.unnormInvDFT_apply`: unnormalized inverse discrete Fourier transform on
  `ZMod N → E`.
* `PaperLib.ZMod.unnormInvDFT_eq_dft_neg`, `PaperLib.ZMod.unnormInvDFT_eq_star_dft_star`:
  reflection and complex conjugation identities for `PaperLib.ZMod.unnormInvDFT`.
* `PaperLib.ZMod.star_zadoffChu`: complex conjugation of `PaperLib.ZMod.zadoffChu`.
* `PaperLib.ZMod.dft_zadoffChu_shift_odd`, `PaperLib.ZMod.dft_zadoffChu_odd`: closed-form DFT of
  cyclically shifted and unshifted odd-length Zadoff–Chu sequences.
* `PaperLib.ZMod.unnormInvDFT_zadoffChu_shift_odd`, `PaperLib.ZMod.unnormInvDFT_zadoffChu_odd`,
  `PaperLib.ZMod.invDFT_zadoffChu_shift_odd`, `PaperLib.ZMod.invDFT_zadoffChu_odd`: closed-form
  inverse DFT identities for odd-length Zadoff–Chu sequences.
* `PaperLib.ZMod.etaSign`, `PaperLib.ZMod.etaSign_def`,
  `PaperLib.ZMod.etaSign_eq_star_oddGaussSign`: fourth-root sign $\eta_N \in \{1, -i, 0\}$ and its
  conjugation bridge to `GaussSum.oddGaussSign`.
* `PaperLib.ZMod.dft_zadoffChu_zero_eq_genQuadGaussSum`, `PaperLib.ZMod.dft_zadoffChu_zero_odd`,
  `PaperLib.ZMod.dft_zadoffChu_zero_prime`, `PaperLib.ZMod.norm_dft_zadoffChu_zero_odd`,
  `PaperLib.ZMod.dft_zadoffChu_zero_prime_exp`: Generalized Quadratic Gauss Sum evaluation of the
  zero-frequency Zadoff–Chu sum for odd moduli and odd primes.

## References

* Fanping Du, *Efficient DFT of Zadoff-Chu Sequences using lmFH Pattern*, arXiv:2507.23200
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ZMod

namespace PaperLib.ZMod

open _root_.ZMod

/-! ### Private Arithmetic and Character Helpers -/

section PrivateHelpers

private lemma isUnit_intCast_of_gcd_one {N : ℕ} {u : ℤ} (hu : Int.gcd u N = 1) :
    IsUnit (u : ZMod N) := by
  have hbez := Int.gcd_eq_gcd_ab u N
  rw [hu, Nat.cast_one] at hbez
  have hcast : ((1 : ℤ) : ZMod N) = ((u * Int.gcdA u N + ↑N * Int.gcdB u N : ℤ) : ZMod N) :=
    congrArg Int.cast hbez
  push_cast at hcast
  rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
  exact IsUnit.of_mul_eq_one (Int.gcdA u N : ZMod N) hcast.symm

private lemma star_stdAddChar_eq {N : ℕ} [NeZero N] (a : ZMod N) :
    star (stdAddChar a) = stdAddChar (-a) := by
  have hnorm : ‖stdAddChar a‖ = 1 := (stdAddChar (N := N)).norm_apply a
  have hne : stdAddChar a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hmul : stdAddChar a * star (stdAddChar a) = 1 := by
    change stdAddChar a * starRingEnd ℂ (stdAddChar a) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    simp
  apply mul_left_cancel₀ hne
  rw [hmul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private lemma zadoffChu_shift_exponent_congr {N : ℕ} (hN : Odd N)
    {u iu : ℤ} (hinv : u * iu ≡ 1 [ZMOD (N : ℤ)]) (T k j : ℤ) :
    u * ((j + T) + (N % 2 : ℕ)) * (j + T) + 2 * j * k ≡
      (-iu) * (k + (N % 2 : ℕ)) * k + 2 * (-(((N + 1 : ℤ) / 2 * (1 - iu) + T) * k)) +
        u * ((j + T + iu * k) + (N % 2 : ℕ)) * (j + T + iu * k) [ZMOD 2 * (N : ℤ)] := by
  have hmod2 : N % 2 = 1 := Nat.odd_iff.mp hN
  obtain ⟨n0, hn0⟩ := hN
  have hN_eq : (N : ℤ) = 2 * (n0 : ℤ) + 1 := by omega
  have hhalf : (N + 1 : ℤ) / 2 = (n0 : ℤ) + 1 := by omega
  rcases hinv.symm.dvd with ⟨m, hm⟩
  have hu_iu : u * iu = 1 + (N : ℤ) * m := by linarith
  have hdiff :
      ((-iu) * (k + 1) * k + 2 * (-(((N + 1 : ℤ) / 2 * (1 - iu) + T) * k)) +
          u * (j + T + iu * k + 1) * (j + T + iu * k)) -
        (u * (j + T + 1) * (j + T) + 2 * j * k) =
      (N : ℤ) * (k * (m * (2 * j + 2 * T + iu * k + 1) + (iu - 1))) := by
    rw [hhalf, hN_eq]
    calc ((-iu) * (k + 1) * k + 2 * (-((((n0 : ℤ) + 1) * (1 - iu) + T) * k)) +
            u * (j + T + iu * k + 1) * (j + T + iu * k)) -
          (u * (j + T + 1) * (j + T) + 2 * j * k)
        = (u * iu - 1) * k * (2 * j + 2 * T + iu * k + 1) +
            (2 * (n0 : ℤ) + 1) * k * (iu - 1) := by ring
      _ = ((2 * (n0 : ℤ) + 1) * m) * k * (2 * j + 2 * T + iu * k + 1) +
            (2 * (n0 : ℤ) + 1) * k * (iu - 1) := by rw [← hN_eq, hu_iu, add_sub_cancel_left]
      _ = (2 * (n0 : ℤ) + 1) * (k * (m * (2 * j + 2 * T + iu * k + 1) + (iu - 1))) := by ring
  have heven : (2 : ℤ) ∣ k * (m * (2 * j + 2 * T + iu * k + 1) + (iu - 1)) := by
    rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (m * (2 * j + 2 * T + iu * (r + r) + 1) + (iu - 1)), by ring⟩
    · rcases Int.even_or_odd iu with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · have hm_odd : m % 2 = 1 := by
          have hm' : u * (s + s) - 1 = (2 * (n0 : ℤ) + 1) * m := by rwa [hN_eq] at hm
          have hmul : ((2 * (n0 : ℤ) + 1) * m) % 2 = 1 := by
            rw [← hm']
            have : u * (s + s) - 1 = 2 * (u * s) - 1 := by ring
            omega
          rw [Int.mul_emod, (by omega : (2 * (n0 : ℤ) + 1) % 2 = 1), one_mul] at hmul
          exact Int.emod_emod (m) 2 ▸ hmul
        obtain ⟨qm, hqm⟩ : ∃ qm, m = 2 * qm + 1 := ⟨m / 2, by omega⟩
        refine ⟨(2 * r + 1) * ((2 * qm + 1) * (j + T + s * (2 * r + 1)) + qm + s), ?_⟩
        rw [hqm]; ring
      · refine ⟨(2 * r + 1) * (m * (j + T + (2 * s + 1) * r + s + 1) + s), ?_⟩
        ring
  rw [hmod2, Nat.cast_one, Int.modEq_iff_dvd, hdiff]
  rcases heven with ⟨q, hq⟩
  exact ⟨q, by rw [hq]; ring⟩

private lemma zadoffChu_shift_term_eq {N : ℕ} [NeZero N] (hN : Odd N)
    {u iu : ℤ} (hinv : u * iu ≡ 1 [ZMOD (N : ℤ)]) (T k j : ℤ) :
    zadoffChu N u 0 ((j + T : ℤ) : ZMod N) * stdAddChar (-(((j : ZMod N) * (k : ZMod N)))) =
      zadoffChu N (-iu) 0 (k : ZMod N) *
        stdAddChar (((((N + 1 : ℤ) / 2 : ℤ) * (1 - iu) + T) * k : ℤ) : ZMod N) *
        zadoffChu N u 0 ((j + T + iu * k : ℤ) : ZMod N) := by
  rw [zadoffChu_intCast, zadoffChu_intCast, zadoffChu_intCast]
  have h1 : stdAddChar (-((j : ZMod N) * (k : ZMod N))) = twiddle N (j * k) := by
    rw [twiddle_def]
    congr 1
    push_cast
    ring
  have h2 : stdAddChar (((((N + 1 : ℤ) / 2 : ℤ) * (1 - iu) + T) * k : ℤ) : ZMod N) =
      twiddle N (-(((N + 1 : ℤ) / 2 * (1 - iu) + T) * k)) := by
    rw [twiddle_neg_eq_stdAddChar]
  rw [h1, h2, ← twiddleHalf_two_mul, ← twiddleHalf_two_mul, ← twiddleHalf_add,
    ← twiddleHalf_add, ← twiddleHalf_add]
  refine twiddleHalf_congr_mod ?_
  have hbase := zadoffChu_shift_exponent_congr hN hinv T k j
  have hclean :
      u * (j + T + (N % 2 : ℕ) + 2 * 0) * (j + T) + 2 * (j * k) =
        u * ((j + T) + (N % 2 : ℕ)) * (j + T) + 2 * j * k := by ring
  have hclean_r :
      (-iu) * (k + (N % 2 : ℕ) + 2 * 0) * k +
          2 * (-(((N + 1 : ℤ) / 2 * (1 - iu) + T) * k)) +
          u * (j + T + iu * k + (N % 2 : ℕ) + 2 * 0) * (j + T + iu * k) =
        (-iu) * (k + (N % 2 : ℕ)) * k +
          2 * (-(((N + 1 : ℤ) / 2 * (1 - iu) + T) * k)) +
          u * ((j + T + iu * k) + (N % 2 : ℕ)) * (j + T + iu * k) := by ring
  rw [hclean, hclean_r]
  exact hbase

private lemma zadoffChu_zero_square_congr {N : ℕ} (hN : Odd N) (u x : ℤ) :
    u * ((2 * x + (N - 1 : ℤ) / 2) + (N % 2 : ℕ)) * (2 * x + (N - 1 : ℤ) / 2) ≡
      4 * u * x ^ 2 + 2 * u * x * (N : ℤ) - 2 * u * ((N + 1 : ℤ) / 2) ^ 3 [ZMOD 2 * (N : ℤ)] := by
  have hmod2 : N % 2 = 1 := Nat.odd_iff.mp hN
  obtain ⟨n0, hn0⟩ := hN
  have hN_eq : (N : ℤ) = 2 * (n0 : ℤ) + 1 := by omega
  have hc : (N - 1 : ℤ) / 2 = (n0 : ℤ) := by omega
  have hh : (N + 1 : ℤ) / 2 = (n0 : ℤ) + 1 := by omega
  have hprod : (2 : ℤ) ∣ ((n0 : ℤ) + 1) * ((n0 : ℤ) + 2) := by
    rcases Int.even_or_odd (n0 : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨((m + m) + 1) * (m + 1), ?_⟩; rw [hm]; ring
    · refine ⟨(m + 1) * (2 * m + 3), ?_⟩; rw [hm]; ring
  have hexp :
      (4 * u * x ^ 2 + 2 * u * x * (N : ℤ) - 2 * u * ((N + 1 : ℤ) / 2) ^ 3) -
        u * ((2 * x + (N - 1 : ℤ) / 2) + 1) * (2 * x + (N - 1 : ℤ) / 2) =
      -(u * (N : ℤ) * (((n0 : ℤ) + 1) * ((n0 : ℤ) + 2))) := by
    rw [hc, hh, hN_eq]
    ring
  rw [hmod2, Nat.cast_one, Int.modEq_iff_dvd, hexp]
  rcases hprod with ⟨q, hq⟩
  exact ⟨-(u * q), by rw [hq]; ring⟩

end PrivateHelpers

/-! ### Unnormalized Inverse DFT and Conjugation of Zadoff–Chu Sequences -/

section UnnormInvDft

/-- Unnormalized inverse discrete Fourier transform of `Ψ : ZMod N → E`:
`unnormInvDFT Ψ k = ∑ j : ZMod N, stdAddChar (j * k) • Ψ j = (N : ℂ) • (𝓕⁻ Ψ k)`. -/
noncomputable def unnormInvDFT {N : ℕ} [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Ψ : ZMod N → E) (k : ZMod N) : E :=
  (N : ℂ) • (𝓕⁻ Ψ k)

/-- Definitional formula for `ZMod.unnormInvDFT`. -/
theorem unnormInvDFT_def {N : ℕ} [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Ψ : ZMod N → E) :
    unnormInvDFT Ψ = fun k ↦ (N : ℂ) • (𝓕⁻ Ψ k) := by rfl

/-- Pointwise sum evaluation of `ZMod.unnormInvDFT` for positive length `N` (`[NeZero N]`). -/
@[grind =]
theorem unnormInvDFT_apply {N : ℕ} [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Ψ : ZMod N → E) (k : ZMod N) :
    unnormInvDFT Ψ k = ∑ j : ZMod N, stdAddChar (j * k) • Ψ j := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  dsimp only [unnormInvDFT]
  rw [invDFT_apply, smul_smul, mul_inv_cancel₀ hN, one_smul]

/-- Reflection law: `unnormInvDFT Ψ k` equals `𝓕 Ψ (-k)`. -/
theorem unnormInvDFT_eq_dft_neg {N : ℕ} [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Ψ : ZMod N → E) (k : ZMod N) :
    unnormInvDFT Ψ k = 𝓕 Ψ (-k) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  dsimp only [unnormInvDFT]
  rw [invDFT_apply', smul_smul, mul_inv_cancel₀ hN, one_smul]

/-- Complex conjugation duality between `ZMod.unnormInvDFT` and `ZMod.dft` on `ZMod N → ℂ`. -/
theorem unnormInvDFT_eq_star_dft_star {N : ℕ} [NeZero N] (Ψ : ZMod N → ℂ) (k : ZMod N) :
    unnormInvDFT Ψ k = star (𝓕 (fun j ↦ star (Ψ j)) k) := by
  rw [unnormInvDFT_apply, dft_apply]
  change ∑ j : ZMod N, stdAddChar (j * k) * Ψ j =
    starRingEnd ℂ (∑ j : ZMod N, stdAddChar (-(j * k)) * starRingEnd ℂ (Ψ j))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstar : starRingEnd ℂ (stdAddChar (-(j * k))) = stdAddChar (j * k) := by
    simpa [neg_neg] using star_stdAddChar_eq (-(j * k))
  change stdAddChar (j * k) * Ψ j =
    starRingEnd ℂ (stdAddChar (-(j * k)) * starRingEnd ℂ (Ψ j))
  rw [(starRingEnd ℂ).map_mul, hstar, Complex.conj_conj]

/-- Zero-frequency evaluation of `ZMod.unnormInvDFT`. -/
theorem unnormInvDFT_apply_zero {N : ℕ} [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Ψ : ZMod N → E) :
    unnormInvDFT Ψ 0 = ∑ j : ZMod N, Ψ j := by
  rw [unnormInvDFT_eq_dft_neg, neg_zero, dft_apply_zero]

/-- Complex conjugation negates the root index `u` of `ZMod.zadoffChu`:
`star (zadoffChu N u q k) = zadoffChu N (-u) q k`. -/
theorem star_zadoffChu (N : ℕ) [NeZero N] (u q : ℤ) (k : ZMod N) :
    star (zadoffChu N u q k) = zadoffChu N (-u) q k := by
  rw [zadoffChu_def, zadoffChu_def, star_twiddleHalf]
  congr 1
  ring

end UnnormInvDft

/-! ### Beyme–Leung DFT, Cyclic Shift, and IDFT Formulas for Odd Length -/

section BeymeLeung

/-- Closed-form DFT of a cyclically time-shifted odd-length Zadoff–Chu sequence:
for `Odd N`, `u * iu ≡ 1 [ZMOD N]`, and integer cyclic shift `T`,
`𝓕 (fun j ↦ zadoffChu N u 0 (j + (T : ZMod N))) k` equals
`zadoffChu N (-iu) 0 k * stdAddChar (((((N + 1 : ℤ) / 2) * (1 - iu) + T) : ZMod N) * k) *
  𝓕 (zadoffChu N u 0) 0`. -/
theorem dft_zadoffChu_shift_odd {N : ℕ} [NeZero N] (hN : Odd N) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (N : ℤ)]) (T : ℤ) (k : ZMod N) :
    𝓕 (fun j : ZMod N ↦ zadoffChu N u 0 (j + (T : ZMod N))) k =
      zadoffChu N (-iu) 0 k *
        stdAddChar (((((N + 1 : ℤ) / 2 : ℤ) * (1 - iu) + T : ℤ) : ZMod N) * k) *
        𝓕 (zadoffChu N u 0) 0 := by
  have hk_cast : ((k.val : ℤ) : ZMod N) = k := by simp
  rw [dft_apply, dft_apply_zero]
  have hsum :
      (∑ j : ZMod N, stdAddChar (-(j * k)) • zadoffChu N u 0 (j + (T : ZMod N))) =
        zadoffChu N (-iu) 0 k *
          stdAddChar (((((N + 1 : ℤ) / 2 : ℤ) * (1 - iu) + T : ℤ) : ZMod N) * k) *
          ∑ j : ZMod N, zadoffChu N u 0 (j + ((T + iu * (k.val : ℤ) : ℤ) : ZMod N)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_cast : ((j.val : ℤ) : ZMod N) = j := by simp
    have hjT : j + (T : ZMod N) = (((j.val : ℤ) + T : ℤ) : ZMod N) := by push_cast; simp
    have hjTik : j + ((T + iu * (k.val : ℤ) : ℤ) : ZMod N) =
        (((j.val : ℤ) + T + iu * (k.val : ℤ) : ℤ) : ZMod N) := by
      push_cast; simp [add_assoc]
    have hchar1 : stdAddChar (-(j * k)) =
        stdAddChar (-(((j.val : ℤ) : ZMod N) * ((k.val : ℤ) : ZMod N))) := by
      rw [hj_cast, hk_cast]
    have hchar2 : stdAddChar (((((N + 1 : ℤ) / 2 : ℤ) * (1 - iu) + T : ℤ) : ZMod N) * k) =
        stdAddChar (((((N + 1 : ℤ) / 2 : ℤ) * (1 - iu) + T) * (k.val : ℤ) : ℤ) : ZMod N) := by
      nth_rw 1 [← hk_cast]; push_cast; rfl
    rw [smul_eq_mul, mul_comm (stdAddChar (-(j * k))), hjT, hchar1, hjTik, hchar2]
    have hterm := zadoffChu_shift_term_eq hN hinv T (k.val : ℤ) (j.val : ℤ)
    simpa only [hk_cast] using hterm
  rw [hsum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight ((T + iu * (k.val : ℤ) : ℤ) : ZMod N)) _ _
    fun _ ↦ rfl

/-- Beyme–Leung DFT identity for an unshifted odd-length Zadoff–Chu sequence:
`𝓕 (zadoffChu N u 0) k = star (zadoffChu N iu 0 k) *
  stdAddChar ((((N + 1 : ℤ) / 2 * (1 - iu) : ℤ) : ZMod N) * k) * 𝓕 (zadoffChu N u 0) 0`. -/
theorem dft_zadoffChu_odd {N : ℕ} [NeZero N] (hN : Odd N) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (N : ℤ)]) (k : ZMod N) :
    𝓕 (zadoffChu N u 0) k =
      star (zadoffChu N iu 0 k) *
        stdAddChar (((((N + 1 : ℤ) / 2 : ℤ) * (1 - iu) : ℤ) : ZMod N) * k) *
        𝓕 (zadoffChu N u 0) 0 := by
  have h := dft_zadoffChu_shift_odd hN hinv 0 k
  simp only [Int.cast_zero, add_zero] at h
  rw [h, star_zadoffChu]

/-- Closed-form unnormalized inverse DFT of a cyclically time-shifted odd-length Zadoff–Chu
sequence: `unnormInvDFT (fun j ↦ zadoffChu N u 0 (j + (T : ZMod N))) k` equals
`star (zadoffChu N iu 0 k) *
  stdAddChar (-(((((N + 1 : ℤ) / 2) * (iu + 1) + T : ℤ) : ZMod N) * k)) *
  𝓕 (zadoffChu N u 0) 0`. -/
theorem unnormInvDFT_zadoffChu_shift_odd {N : ℕ} [NeZero N] (hN : Odd N) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (N : ℤ)]) (T : ℤ) (k : ZMod N) :
    unnormInvDFT (fun j : ZMod N ↦ zadoffChu N u 0 (j + (T : ZMod N))) k =
      star (zadoffChu N iu 0 k) *
        stdAddChar (-(((((N + 1 : ℤ) / 2 : ℤ) * (iu + 1) + T : ℤ) : ZMod N) * k)) *
        𝓕 (zadoffChu N u 0) 0 := by
  have hinv_neg : (-u) * (-iu) ≡ 1 [ZMOD (N : ℤ)] := by
    simpa [neg_mul_neg] using hinv
  have hdft := dft_zadoffChu_shift_odd hN hinv_neg T k
  have hstar_seq :
      (fun j : ZMod N ↦ star (zadoffChu N u 0 (j + (T : ZMod N)))) =
        fun j : ZMod N ↦ zadoffChu N (-u) 0 (j + (T : ZMod N)) := by
    ext j
    exact star_zadoffChu N u 0 (j + (T : ZMod N))
  have hstar_zero : star (𝓕 (zadoffChu N (-u) 0) 0) = 𝓕 (zadoffChu N u 0) 0 := by
    rw [dft_apply_zero, dft_apply_zero]
    change starRingEnd ℂ (∑ j : ZMod N, zadoffChu N (-u) 0 j) = ∑ j : ZMod N, zadoffChu N u 0 j
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change star (zadoffChu N (-u) 0 j) = zadoffChu N u 0 j
    rw [star_zadoffChu, neg_neg]
  rw [unnormInvDFT_eq_star_dft_star, hstar_seq, hdft]
  change starRingEnd ℂ
      (zadoffChu N (-(-iu)) 0 k *
        stdAddChar (((((N + 1 : ℤ) / 2 : ℤ) * (1 - (-iu)) + T : ℤ) : ZMod N) * k) *
        𝓕 (zadoffChu N (-u) 0) 0) = _
  rw [map_mul, map_mul, neg_neg]
  change star (zadoffChu N iu 0 k) *
      star (stdAddChar (((((N + 1 : ℤ) / 2 : ℤ) * (1 - (-iu)) + T : ℤ) : ZMod N) * k)) *
      star (𝓕 (zadoffChu N (-u) 0) 0) = _
  rw [hstar_zero, star_stdAddChar_eq]
  congr 2
  have harg : ((((N + 1 : ℤ) / 2 : ℤ) * (1 - (-iu)) + T : ℤ) : ZMod N) * k =
      ((((N + 1 : ℤ) / 2 : ℤ) * (iu + 1) + T : ℤ) : ZMod N) * k := by
    congr 1; push_cast; ring
  rw [harg]

/-- Closed-form unnormalized inverse DFT of an unshifted odd-length Zadoff–Chu sequence:
`unnormInvDFT (zadoffChu N u 0) k = star (zadoffChu N iu 0 k) *
  stdAddChar ((((N - 1 : ℤ) / 2 * (iu + 1) : ℤ) : ZMod N) * k) * 𝓕 (zadoffChu N u 0) 0`. -/
theorem unnormInvDFT_zadoffChu_odd {N : ℕ} [NeZero N] (hN : Odd N) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (N : ℤ)]) (k : ZMod N) :
    unnormInvDFT (zadoffChu N u 0) k =
      star (zadoffChu N iu 0 k) *
        stdAddChar (((((N - 1 : ℤ) / 2 : ℤ) * (iu + 1) : ℤ) : ZMod N) * k) *
        𝓕 (zadoffChu N u 0) 0 := by
  have h := unnormInvDFT_zadoffChu_shift_odd hN hinv 0 k
  simp only [Int.cast_zero, add_zero] at h
  rw [h]
  congr 2
  obtain ⟨n0, hn0⟩ := hN
  have hsum : (N + 1 : ℤ) / 2 + (N - 1 : ℤ) / 2 = (N : ℤ) := by omega
  have hcongr : -(((N + 1 : ℤ) / 2) * (iu + 1)) ≡ ((N - 1 : ℤ) / 2) * (iu + 1) [ZMOD (N : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨iu + 1, ?_⟩
    calc ((N - 1 : ℤ) / 2) * (iu + 1) - -(((N + 1 : ℤ) / 2) * (iu + 1))
        = ((N + 1 : ℤ) / 2 + (N - 1 : ℤ) / 2) * (iu + 1) := by ring
      _ = (N : ℤ) * (iu + 1) := by rw [hsum]
  have hcast : -((((N + 1 : ℤ) / 2 : ℤ) * (iu + 1) : ℤ) : ZMod N) =
      ((((N - 1 : ℤ) / 2 : ℤ) * (iu + 1) : ℤ) : ZMod N) := by
    rw [← Int.cast_neg]
    exact (ZMod.intCast_eq_intCast_iff _ _ N).mpr hcongr
  rw [← neg_mul, hcast]

/-- Normalized `ZMod.dft.symm` (`𝓕⁻`) identity for a cyclically shifted odd-length Zadoff–Chu
sequence. -/
theorem invDFT_zadoffChu_shift_odd {N : ℕ} [NeZero N] (hN : Odd N) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (N : ℤ)]) (T : ℤ) (k : ZMod N) :
    𝓕⁻ (fun j : ZMod N ↦ zadoffChu N u 0 (j + (T : ZMod N))) k =
      (N : ℂ)⁻¹ *
        (star (zadoffChu N iu 0 k) *
          stdAddChar (-(((((N + 1 : ℤ) / 2 : ℤ) * (iu + 1) + T : ℤ) : ZMod N) * k)) *
          𝓕 (zadoffChu N u 0) 0) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 := unnormInvDFT_zadoffChu_shift_odd hN hinv T k
  dsimp only [unnormInvDFT] at h1
  rw [← h1, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- Normalized `ZMod.dft.symm` (`𝓕⁻`) identity for an odd-length Zadoff–Chu sequence:
`𝓕⁻ (zadoffChu N u 0) k = (N : ℂ)⁻¹ * (star (zadoffChu N iu 0 k) *
  stdAddChar ((((N - 1 : ℤ) / 2 * (iu + 1) : ℤ) : ZMod N) * k) * 𝓕 (zadoffChu N u 0) 0)`. -/
theorem invDFT_zadoffChu_odd {N : ℕ} [NeZero N] (hN : Odd N) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (N : ℤ)]) (k : ZMod N) :
    𝓕⁻ (zadoffChu N u 0) k =
      (N : ℂ)⁻¹ *
        (star (zadoffChu N iu 0 k) *
          stdAddChar (((((N - 1 : ℤ) / 2 : ℤ) * (iu + 1) : ℤ) : ZMod N) * k) *
          𝓕 (zadoffChu N u 0) 0) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 := unnormInvDFT_zadoffChu_odd hN hinv k
  dsimp only [unnormInvDFT] at h1
  rw [← h1, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

end BeymeLeung

/-! ### Generalized Quadratic Gauss Sum Evaluation of the Zero-Frequency Term -/

section ZeroFreqGaussSum

/-- The fourth-root sign coefficient $\eta_N \in \{1, -i, 0\}$ defined by
$\eta_N = 1$ if $N \equiv 1 \pmod 4$, $\eta_N = -i$ if $N \equiv 3 \pmod 4$, and $0$ otherwise. -/
noncomputable def etaSign (N : ℕ) : ℂ :=
  if N % 4 = 1 then 1 else if N % 4 = 3 then -Complex.I else 0

/-- Definitional formula for `ZMod.etaSign`. -/
theorem etaSign_def (N : ℕ) :
    etaSign N = if N % 4 = 1 then 1 else if N % 4 = 3 then -Complex.I else 0 := by rfl

/-- When `N % 4 = 1`, `etaSign N = 1`. -/
@[simp, grind =]
theorem etaSign_of_mod_four_eq_one {N : ℕ} (h : N % 4 = 1) : etaSign N = 1 := by
  simp [etaSign_def, h]

/-- When `N % 4 = 3`, `etaSign N = -Complex.I`. -/
@[simp, grind =]
theorem etaSign_of_mod_four_eq_three {N : ℕ} (h : N % 4 = 3) : etaSign N = -Complex.I := by
  simp [etaSign_def, h]

/-- When `Even N`, `etaSign N = 0`. -/
@[simp, grind =]
theorem etaSign_of_even {N : ℕ} (h : Even N) : etaSign N = 0 := by
  obtain ⟨k, rfl⟩ := h
  have h1 : (k + k) % 4 ≠ 1 := by omega
  have h3 : (k + k) % 4 ≠ 3 := by omega
  simp [etaSign_def, h1, h3]

/-- Conjugate relation between `ZMod.etaSign` and `GaussSum.oddGaussSign`:
`etaSign N = star (GaussSum.oddGaussSign (N : ℤ))`. -/
theorem etaSign_eq_star_oddGaussSign (N : ℕ) :
    etaSign N = star (GaussSum.oddGaussSign (N : ℤ)) := by
  rw [etaSign_def, GaussSum.oddGaussSign_def]
  have hmod : (N : ℤ) % 4 = ((N % 4 : ℕ) : ℤ) := by omega
  rcases (by omega : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3) with h | h | h | h
  · simp [h, hmod]
  · simp [h, hmod]
  · simp [h, hmod]
  · simp [h, hmod]

/-- Phase exponential formula for `ZMod.etaSign` when `Odd N`:
`etaSign N = Complex.exp (2 * Real.pi * Complex.I * (1 - ((N % 4 : ℕ) : ℂ)) / 8)`. -/
theorem etaSign_eq_exp {N : ℕ} (hN : Odd N) :
    etaSign N = Complex.exp (2 * Real.pi * Complex.I * (1 - ((N % 4 : ℕ) : ℂ)) / 8) := by
  have hcases : N % 4 = 1 ∨ N % 4 = 3 := by obtain ⟨k, rfl⟩ := hN; omega
  rcases hcases with h | h
  · rw [etaSign_of_mod_four_eq_one h, h]
    simp
  · rw [etaSign_of_mod_four_eq_three h, h]
    have hexp : 2 * Real.pi * Complex.I * (1 - ((3 : ℕ) : ℂ)) / 8 =
        -(Real.pi / 2 * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- Bridge between the zero-frequency Zadoff–Chu sum and `GaussSum.genQuadGaussSum` for odd
lengths `N`: `𝓕 (zadoffChu N u 0) 0 =
  stdAddChar ((u * ((N + 1 : ℤ) / 2) ^ 3 : ℤ) : ZMod N) * GaussSum.genQuadGaussSum (-2 * u) 0 N`. -/
theorem dft_zadoffChu_zero_eq_genQuadGaussSum {N : ℕ} [NeZero N] (hN : Odd N) (u : ℤ) :
    𝓕 (zadoffChu N u 0) 0 =
      stdAddChar ((u * ((N + 1 : ℤ) / 2) ^ 3 : ℤ) : ZMod N) *
        GaussSum.genQuadGaussSum (-2 * u) 0 (N : ℤ) := by
  have hcop2 : Int.gcd (2 : ℤ) N = 1 := by
    change Nat.gcd 2 N = 1
    exact Nat.coprime_two_left.mpr hN
  have hunit2 : IsUnit ((2 : ℤ) : ZMod N) := isUnit_intCast_of_gcd_one hcop2
  let σ : ZMod N ≃ ZMod N :=
    (Units.mulLeft hunit2.unit).trans (Equiv.addRight (((N - 1 : ℤ) / 2 : ℤ) : ZMod N))
  rw [dft_apply_zero, GaussSum.genQuadGaussSum_natCast_eq_sum_zmod, Finset.mul_sum]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hσ : σ x = ((2 * (x.val : ℤ) + (N - 1 : ℤ) / 2 : ℤ) : ZMod N) := by
    change ((2 : ℤ) : ZMod N) * x + (((N - 1 : ℤ) / 2 : ℤ) : ZMod N) = _
    push_cast
    simp
  rw [hσ, zadoffChu_intCast]
  have hrhs :
      stdAddChar ((u * ((N + 1 : ℤ) / 2) ^ 3 : ℤ) : ZMod N) *
          stdAddChar (((-2 * u : ℤ) : ZMod N) * x ^ 2 + ((0 : ℤ) : ZMod N) * x) =
        twiddleHalf N (4 * u * (x.val : ℤ) ^ 2 + 2 * u * (x.val : ℤ) * (N : ℤ) -
          2 * u * ((N + 1 : ℤ) / 2) ^ 3) := by
    have hx : ((x.val : ℤ) : ZMod N) = x := by simp
    have hmul : (((-2 * u : ℤ) : ZMod N) * x ^ 2 + ((0 : ℤ) : ZMod N) * x) =
        ((-2 * u * (x.val : ℤ) ^ 2 : ℤ) : ZMod N) := by
      nth_rw 1 [← hx]
      push_cast
      ring
    rw [hmul, ← AddChar.map_add_eq_mul, ← Int.cast_add, ← twiddle_neg_eq_stdAddChar,
      ← twiddleHalf_two_mul]
    refine twiddleHalf_congr_mod ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨u * (x.val : ℤ), ?_⟩
    ring
  rw [hrhs]
  refine twiddleHalf_congr_mod ?_
  have hsq := zadoffChu_zero_square_congr hN u (x.val : ℤ)
  simpa only [add_zero, mul_zero] using hsq

/-- Closed-form Generalized Quadratic Gauss Sum evaluation of `𝓕 (zadoffChu N u 0) 0` for any
odd positive integer `N` and integer `u` with `Int.gcd u N = 1` (using `TauCeti.kroneckerSym`):
`𝓕 (zadoffChu N u 0) 0 =
  (Real.sqrt N : ℂ) * (TauCeti.kroneckerSym (2 * u) N : ℂ) * etaSign N *
    Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (((N + 1 : ℤ) / 2 : ℤ) : ℂ) ^ 3 /
      (N : ℂ))`. -/
theorem dft_zadoffChu_zero_odd {N : ℕ} [NeZero N] (hN : Odd N) {u : ℤ}
    (hu : Int.gcd u N = 1) :
    𝓕 (zadoffChu N u 0) 0 =
      (Real.sqrt N : ℂ) * (TauCeti.kroneckerSym (2 * u) N : ℂ) * etaSign N *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) *
          (((N + 1 : ℤ) / 2 : ℤ) : ℂ) ^ 3 / (N : ℂ)) := by
  have h2u_cop : Nat.Coprime (-2 * u).natAbs N := by
    rw [Int.natAbs_mul, Int.natAbs_neg]
    have h2 : Nat.Coprime (2 : ℤ).natAbs N := Nat.coprime_two_left.mpr hN
    exact h2.mul_left hu
  have hgauss := GaussSum.genQuadGaussSum_zero_linear_of_odd hN h2u_cop
  have hkron_mul :
      TauCeti.kroneckerSym (-2 * u) (N : ℤ) =
        TauCeti.kroneckerSym (-1) (N : ℤ) * TauCeti.kroneckerSym (2 * u) (N : ℤ) := by
    rw [show (-2 * u : ℤ) = (-1) * (2 * u) by ring]
    exact TauCeti.kroneckerSym_mul_left_of_pos (Int.natCast_pos.mpr hN.pos) (-1) (2 * u)
  have hsign_prod :
      GaussSum.oddGaussSign (N : ℤ) * (TauCeti.kroneckerSym (-1) (N : ℤ) : ℂ) = etaSign N := by
    rw [TauCeti.kroneckerSym_neg_one_left_of_odd (Int.odd_natCast N |>.mpr hN),
      GaussSum.oddGaussSign_def, etaSign_def]
    have hmodZ : (N : ℤ) % 4 = ((N % 4 : ℕ) : ℤ) := by omega
    have hmod4 : ((N : ℤ) : ZMod 4) = ((N % 4 : ℕ) : ZMod 4) := by
      rw [Int.cast_natCast, ← ZMod.natCast_mod]
    have hcases : N % 4 = 1 ∨ N % 4 = 3 := by obtain ⟨k, rfl⟩ := hN; omega
    rcases hcases with h | h
    · have hχ : ZMod.χ₄ (N : ℤ) = 1 := by
        rw [hmod4, h]
        decide
      rw [hχ]
      simp [hmodZ, h]
    · have hχ : ZMod.χ₄ (N : ℤ) = -1 := by
        rw [hmod4, h]
        decide
      rw [hχ]
      simp [hmodZ, h]
  rw [dft_zadoffChu_zero_eq_genQuadGaussSum hN u, hgauss, hkron_mul, ZMod.stdAddChar_coe]
  simp only [Int.cast_mul, Int.cast_pow]
  have hexp_assoc :
      2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) * (((N + 1 : ℤ) / 2 : ℤ) : ℂ) ^ 3) / (N : ℂ) =
        2 * Real.pi * Complex.I * (u : ℂ) * (((N + 1 : ℤ) / 2 : ℤ) : ℂ) ^ 3 / (N : ℂ) := by
    ring
  rw [hexp_assoc, ← hsign_prod]
  ring

/-- Closed-form Legendre-symbol evaluation of `𝓕 (zadoffChu p u 0) 0` for an odd prime `p`
and root index `u` with `¬ ((p : ℤ) ∣ u)`:
`𝓕 (zadoffChu p u 0) 0 =
  (Real.sqrt p : ℂ) * (legendreSym p (2 * u) : ℂ) * etaSign p *
    Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (((p + 1 : ℤ) / 2 : ℤ) : ℂ) ^ 3 /
      (p : ℂ))`. -/
theorem dft_zadoffChu_zero_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ}
    (hu : ¬ ((p : ℤ) ∣ u)) :
    𝓕 (zadoffChu p u 0) 0 =
      (Real.sqrt p : ℂ) * (legendreSym p (2 * u) : ℂ) * etaSign p *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) *
          (((p + 1 : ℤ) / 2 : ℤ) : ℂ) ^ 3 / (p : ℂ)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hcop : Int.gcd u p = 1 := by
    change Nat.Coprime u.natAbs p
    exact (hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
      hu (Int.dvd_natAbs.mp (Int.natCast_dvd.mpr hdvd))).symm
  rw [dft_zadoffChu_zero_odd hp_odd hcop, TauCeti.kroneckerSym_eq_legendreSym (2 * u) p hp2]

/-- Exact modulus `‖𝓕 (zadoffChu N u 0) 0‖ = Real.sqrt N` for odd `N` and `Int.gcd u N = 1`. -/
theorem norm_dft_zadoffChu_zero_odd {N : ℕ} [NeZero N] (hN : Odd N) {u : ℤ}
    (hu : Int.gcd u N = 1) :
    ‖𝓕 (zadoffChu N u 0) 0‖ = Real.sqrt N := by
  have hk_abs : ‖(TauCeti.kroneckerSym (2 * u) N : ℂ)‖ = 1 := by
    have hcop : (2 * u).gcd (N : ℤ) = 1 := by
      change Nat.Coprime (2 * u).natAbs N
      rw [Int.natAbs_mul]
      have h2 : Nat.Coprime (2 : ℤ).natAbs N := Nat.coprime_two_left.mpr hN
      exact h2.mul_left hu
    rcases TauCeti.kroneckerSym_trichotomy (2 * u) N with h0 | h1 | hneg
    · exact absurd hcop ((TauCeti.kroneckerSym_eq_zero_iff).mp h0)
    · simp [h1]
    · simp [hneg]
  have heta_norm : ‖etaSign N‖ = 1 := by
    rw [etaSign_eq_exp hN]
    have hexp :
        2 * Real.pi * Complex.I * (1 - ((N % 4 : ℕ) : ℂ)) / 8 =
          ((2 * Real.pi * (1 - ((N % 4 : ℕ) : ℝ)) / 8 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hphase_norm :
      ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) *
          (((N + 1 : ℤ) / 2 : ℤ) : ℂ) ^ 3 / (N : ℂ))‖ = 1 := by
    have hexp :
        2 * Real.pi * Complex.I * (u : ℂ) * (((N + 1 : ℤ) / 2 : ℤ) : ℂ) ^ 3 / (N : ℂ) =
          ((2 * Real.pi * (u : ℝ) * (((N + 1 : ℤ) / 2 : ℤ) : ℝ) ^ 3 / (N : ℝ) : ℝ) : ℂ) *
            Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  rw [dft_zadoffChu_zero_odd hN hu, norm_mul, norm_mul, norm_mul, hk_abs, heta_norm,
    hphase_norm, mul_one, mul_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Phase-exponential form of `𝓕 (zadoffChu p u 0) 0` for an odd prime `p` and `¬ ((p : ℤ) ∣ u)`:
`𝓕 (zadoffChu p u 0) 0 = (Real.sqrt p : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
  (((3 - 2 * legendreSym p (2 * u) - (p % 4 : ℕ) : ℤ) : ℂ) * p +
    (u : ℂ) * ((p : ℂ) + 1) ^ 3) / (8 * (p : ℂ)))`. -/
theorem dft_zadoffChu_zero_prime_exp {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ}
    (hu : ¬ ((p : ℤ) ∣ u)) :
    𝓕 (zadoffChu p u 0) 0 =
      (Real.sqrt p : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((3 - 2 * legendreSym p (2 * u) - ((p % 4 : ℕ) : ℤ) : ℤ) : ℂ) * (p : ℂ) +
            (u : ℂ) * ((p : ℂ) + 1) ^ 3) / (8 * (p : ℂ)))) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have h2u_ne : ((2 * u : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hdvd2u : p ∣ 2 * u.natAbs := by
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp h0
    rcases hp_prime.dvd_mul.mp hdvd2u with hp2' | hpu
    · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp2' |>.resolve_left hp_prime.ne_one)
    · exact hu (Int.dvd_natAbs.mp (Int.natCast_dvd.mpr hpu))
  have hl_cases : legendreSym p (2 * u) = 1 ∨ legendreSym p (2 * u) = -1 :=
    legendreSym.eq_one_or_neg_one p h2u_ne
  have hl_exp :
      (legendreSym p (2 * u) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * (1 - (legendreSym p (2 * u) : ℂ)) / 4) := by
    rcases hl_cases with hl | hl
    · rw [hl]; simp
    · rw [hl]
      have harg : 2 * Real.pi * Complex.I * (1 - ((-1 : ℤ) : ℂ)) / 4 = Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
      norm_num
  have hhalf : (((p + 1 : ℤ) / 2 : ℤ) : ℂ) = ((p : ℂ) + 1) / 2 := by
    obtain ⟨k, hk⟩ := hp_odd
    have hk_eq : (p + 1 : ℤ) / 2 = (k : ℤ) + 1 := by omega
    rw [hk_eq]
    have hp_eq : (p : ℂ) = 2 * (k : ℂ) + 1 := by exact_mod_cast hk
    rw [hp_eq]
    push_cast
    ring
  rw [dft_zadoffChu_zero_prime hp2 hu, hl_exp, etaSign_eq_exp hp_odd, hhalf]
  rw [mul_assoc (Real.sqrt p : ℂ), mul_assoc (Real.sqrt p : ℂ),
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  have hmod_cast : (((p % 4 : ℕ) : ℤ) : ℂ) = ((p % 4 : ℕ) : ℂ) := Int.cast_natCast (p % 4)
  rw [Int.cast_sub, Int.cast_sub, Int.cast_ofNat, Int.cast_mul, Int.cast_ofNat, hmod_cast]
  field_simp
  ring

end ZeroFreqGaussSum

end PaperLib.ZMod
