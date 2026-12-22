module

public import Mathlib.Analysis.Fourier.ZMod

import PaperLib.Analysis.Fourier.CyclicPlancherel
import TauCeti.Data.ZMod.FinEquiv

/-!
# Radix-2 Danielson--Lanczos Decimation for Cyclic Discrete Fourier Transforms

One-dimensional radix-2 decimation-in-time (Danielson--Lanczos) butterfly identities for
`ZMod.dft` (`𝓕`) and its inverse `ZMod.dft.symm` (`𝓕⁻`) on $\mathbb{Z}/(2M)\mathbb{Z}$
(`ZMod (2 * M)`, `[NeZero M]`) with values in any complex vector space $E$:

1. **Even and odd subsequence extraction**: `ZMod.evenSubsignal` and `ZMod.oddSubsignal`
   mapping a signal $f \colon \mathbb{Z}/(2M)\mathbb{Z} \to E$ to its even-indexed and
   odd-indexed $M$-point subsequences on $\mathbb{Z}/M\mathbb{Z}$.
2. **Radix-2 butterfly identities for `ZMod.dft`**: exact decompositions
   `ZMod.dft_two_mul_cast` and `ZMod.dft_two_mul_cast_add` expressing $(\mathcal{F} f)(k)$ and
   $(\mathcal{F} f)(k + M)$ in terms of $(\mathcal{F} f_{\mathrm{even}})(k)$,
   $(\mathcal{F} f_{\mathrm{odd}})(k)$, and the twiddle factor $e^{-2\pi i k / (2M)}$, together
   with explicit `Finset.range M` complex-exponential sum forms
   (`ZMod.dft_two_mul_range_eq_sum`, `ZMod.dft_two_mul_range_add_eq_sum`).
3. **Radix-2 butterfly identities for `ZMod.dft.symm`**: exact decompositions
   `ZMod.invDFT_two_mul_cast` and `ZMod.invDFT_two_mul_cast_add` for $\mathcal{F}^{-1} f$.
4. **Concrete four-point witness**: `ZMod.danielsonLanczos_zmodFour_witness` verifying the
   butterfly decomposition on a unit impulse in $\mathbb{Z}/4\mathbb{Z}$.

## Main declarations

* `ZMod.evenSubsignal`, `ZMod.evenSubsignal_def`, `ZMod.evenSubsignal_apply`,
  `ZMod.oddSubsignal`, `ZMod.oddSubsignal_def`, `ZMod.oddSubsignal_apply`
* `ZMod.dft_two_mul_cast`, `ZMod.dft_two_mul_cast_add`, `ZMod.dft_two_mul_range_eq_sum`,
  `ZMod.dft_two_mul_range_add_eq_sum`
* `ZMod.invDFT_two_mul_cast`, `ZMod.invDFT_two_mul_cast_add`
* `ZMod.danielsonLanczos_zmodFour_witness`

## References

* Saulo Queiroz, João P. Vilela, Edmundo Monteiro, *Is FFT Fast Enough for Beyond-5G
  Communications?*, arXiv:2012.07497 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ZMod

namespace ZMod

section Helpers

private lemma sum_zmod_range {N : ℕ} [NeZero N] {A : Type*} [AddCommMonoid A]
    (g : ZMod N → A) : ∑ x : ZMod N, g x = ∑ i ∈ Finset.range N, g (i : ZMod N) := by
  rw [← sum_val_eq_sum_range (fun i ↦ g (i : ZMod N))]
  simp_rw [natCast_zmod_val]

private lemma sum_range_two_mul {A : Type*} [AddCommMonoid A] (M : ℕ) (g : ℕ → A) :
    ∑ u ∈ Finset.range (2 * M), g u =
      (∑ t ∈ Finset.range M, g (2 * t)) + ∑ t ∈ Finset.range M, g (2 * t + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

private lemma stdAddChar_natCast_mul_neg_exp {N : ℕ} [NeZero N] (a b : ℕ) :
    stdAddChar (-((a : ZMod N) * (b : ZMod N))) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (N : ℂ))) := by
  rw [show -((a : ZMod N) * (b : ZMod N)) = (((-((a * b : ℕ) : ℤ)) : ℤ) : ZMod N) by
    push_cast; ring, stdAddChar_coe]
  congr 1; push_cast; ring

private lemma stdAddChar_natCast_mul_pos_exp {N : ℕ} [NeZero N] (a b : ℕ) :
    stdAddChar ((a : ZMod N) * (b : ZMod N)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (N : ℂ))) := by
  rw [show ((a : ZMod N) * (b : ZMod N)) = (((a * b : ℕ) : ℤ) : ZMod N) by push_cast; rfl,
    stdAddChar_coe]
  congr 1; push_cast; ring

private lemma stdAddChar_neg_natCast_exp {N : ℕ} [NeZero N] (k : ℕ) :
    stdAddChar (-(k : ZMod N)) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ((k : ℂ) / (N : ℂ))) := by
  have h := stdAddChar_natCast_mul_neg_exp (N := N) 1 k
  simpa using h

private lemma stdAddChar_pos_natCast_exp {N : ℕ} [NeZero N] (k : ℕ) :
    stdAddChar (k : ZMod N) =
      Complex.exp (2 * ↑Real.pi * Complex.I * ((k : ℂ) / (N : ℂ))) := by
  have h := stdAddChar_natCast_mul_pos_exp (N := N) 1 k
  simpa using h

private lemma stdAddChar_two_mul_even {M : ℕ} [NeZero M] (t k : ℕ) :
    stdAddChar (-(((2 * t : ℕ) : ZMod (2 * M)) * (k : ZMod (2 * M)))) =
      stdAddChar (-((t : ZMod M) * (k : ZMod M))) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [stdAddChar_natCast_mul_neg_exp (N := 2 * M), stdAddChar_natCast_mul_neg_exp (N := M)]
  congr 1; push_cast; field_simp [hM]

private lemma stdAddChar_two_mul_odd {M : ℕ} [NeZero M] (t k : ℕ) :
    stdAddChar (-(((2 * t + 1 : ℕ) : ZMod (2 * M)) * (k : ZMod (2 * M)))) =
      stdAddChar (-(k : ZMod (2 * M))) * stdAddChar (-((t : ZMod M) * (k : ZMod M))) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [stdAddChar_natCast_mul_neg_exp (N := 2 * M), stdAddChar_neg_natCast_exp (N := 2 * M),
    stdAddChar_natCast_mul_neg_exp (N := M), ← Complex.exp_add]
  congr 1; push_cast; field_simp [hM]; ring

private lemma stdAddChar_two_mul_even_add {M : ℕ} [NeZero M] (t k : ℕ) :
    stdAddChar (-(((2 * t : ℕ) : ZMod (2 * M)) * ((k + M : ℕ) : ZMod (2 * M)))) =
      stdAddChar (-((t : ZMod M) * (k : ZMod M))) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [stdAddChar_natCast_mul_neg_exp (N := 2 * M), stdAddChar_natCast_mul_neg_exp (N := M)]
  have hexp : -2 * ↑Real.pi * Complex.I * (((2 * t : ℕ) : ℂ) * ((k + M : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) =
      -2 * ↑Real.pi * Complex.I * ((t : ℂ) * (k : ℂ) / (M : ℂ)) +
      (((-(t : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I)) := by
    push_cast; field_simp [hM]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma stdAddChar_two_mul_odd_add {M : ℕ} [NeZero M] (t k : ℕ) :
    stdAddChar (-(((2 * t + 1 : ℕ) : ZMod (2 * M)) * ((k + M : ℕ) : ZMod (2 * M)))) =
      -(stdAddChar (-(k : ZMod (2 * M))) * stdAddChar (-((t : ZMod M) * (k : ZMod M)))) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [stdAddChar_natCast_mul_neg_exp (N := 2 * M), stdAddChar_neg_natCast_exp (N := 2 * M),
    stdAddChar_natCast_mul_neg_exp (N := M), ← Complex.exp_add]
  have hexp : -2 * ↑Real.pi * Complex.I * (((2 * t + 1 : ℕ) : ℂ) * ((k + M : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) =
      ((-2 * ↑Real.pi * Complex.I * ((k : ℂ) / ((2 * M : ℕ) : ℂ)) +
        -2 * ↑Real.pi * Complex.I * ((t : ℂ) * (k : ℂ) / (M : ℂ))) +
      ↑Real.pi * Complex.I) + (((-(t : ℤ) - 1 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I)) := by
    push_cast; field_simp [hM]; ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_neg_one]

private lemma stdAddChar_two_mul_even_pos {M : ℕ} [NeZero M] (t k : ℕ) :
    stdAddChar (((2 * t : ℕ) : ZMod (2 * M)) * (k : ZMod (2 * M))) =
      stdAddChar ((t : ZMod M) * (k : ZMod M)) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [stdAddChar_natCast_mul_pos_exp (N := 2 * M), stdAddChar_natCast_mul_pos_exp (N := M)]
  congr 1; push_cast; field_simp [hM]

private lemma stdAddChar_two_mul_odd_pos {M : ℕ} [NeZero M] (t k : ℕ) :
    stdAddChar (((2 * t + 1 : ℕ) : ZMod (2 * M)) * (k : ZMod (2 * M))) =
      stdAddChar (k : ZMod (2 * M)) * stdAddChar ((t : ZMod M) * (k : ZMod M)) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [stdAddChar_natCast_mul_pos_exp (N := 2 * M), stdAddChar_pos_natCast_exp (N := 2 * M),
    stdAddChar_natCast_mul_pos_exp (N := M), ← Complex.exp_add]
  congr 1; push_cast; field_simp [hM]; ring

private lemma stdAddChar_two_mul_even_add_pos {M : ℕ} [NeZero M] (t k : ℕ) :
    stdAddChar (((2 * t : ℕ) : ZMod (2 * M)) * ((k + M : ℕ) : ZMod (2 * M))) =
      stdAddChar ((t : ZMod M) * (k : ZMod M)) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [stdAddChar_natCast_mul_pos_exp (N := 2 * M), stdAddChar_natCast_mul_pos_exp (N := M)]
  have hexp : 2 * ↑Real.pi * Complex.I * (((2 * t : ℕ) : ℂ) * ((k + M : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) =
      2 * ↑Real.pi * Complex.I * ((t : ℂ) * (k : ℂ) / (M : ℂ)) +
      (((t : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I)) := by
    push_cast; field_simp [hM]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma stdAddChar_two_mul_odd_add_pos {M : ℕ} [NeZero M] (t k : ℕ) :
    stdAddChar (((2 * t + 1 : ℕ) : ZMod (2 * M)) * ((k + M : ℕ) : ZMod (2 * M))) =
      -(stdAddChar (k : ZMod (2 * M)) * stdAddChar ((t : ZMod M) * (k : ZMod M))) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [stdAddChar_natCast_mul_pos_exp (N := 2 * M), stdAddChar_pos_natCast_exp (N := 2 * M),
    stdAddChar_natCast_mul_pos_exp (N := M), ← Complex.exp_add]
  have hexp : 2 * ↑Real.pi * Complex.I * (((2 * t + 1 : ℕ) : ℂ) * ((k + M : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) =
      ((2 * ↑Real.pi * Complex.I * ((k : ℂ) / ((2 * M : ℕ) : ℂ)) +
        2 * ↑Real.pi * Complex.I * ((t : ℂ) * (k : ℂ) / (M : ℂ))) +
      ↑Real.pi * Complex.I) + (((t : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I)) := by
    push_cast; field_simp [hM]; ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_neg_one]

end Helpers

section Subsignals

variable {M : ℕ} {E : Type*}

/-- Even-indexed $M$-point subsequence extracted from a $(2M)$-point cyclic signal
$f \colon \mathbb{Z}/(2M)\mathbb{Z} \to E$, given by $t \mapsto f(2t)$. -/
def evenSubsignal (f : ZMod (2 * M) → E) (t : ZMod M) : E :=
  f (2 * t.val : ZMod (2 * M))

/-- Definitional equality for `ZMod.evenSubsignal`. -/
theorem evenSubsignal_def (f : ZMod (2 * M) → E) :
    evenSubsignal f = fun t : ZMod M ↦ f (2 * t.val : ZMod (2 * M)) := by rfl

/-- Pointwise evaluation formula for `ZMod.evenSubsignal`. -/
@[simp, grind =]
theorem evenSubsignal_apply (f : ZMod (2 * M) → E) (t : ZMod M) :
    evenSubsignal f t = f (2 * t.val : ZMod (2 * M)) := by rfl

@[simp]
theorem evenSubsignal_zero [Zero E] : evenSubsignal (0 : ZMod (2 * M) → E) = 0 := by rfl

@[simp]
theorem evenSubsignal_add [Add E] (f g : ZMod (2 * M) → E) :
    evenSubsignal (f + g) = evenSubsignal f + evenSubsignal g := by rfl

@[simp]
theorem evenSubsignal_smul [SMul ℂ E] (c : ℂ) (f : ZMod (2 * M) → E) :
    evenSubsignal (c • f) = c • evenSubsignal f := by rfl

/-- Odd-indexed $M$-point subsequence extracted from a $(2M)$-point cyclic signal
$f \colon \mathbb{Z}/(2M)\mathbb{Z} \to E$, given by $t \mapsto f(2t + 1)$. -/
def oddSubsignal (f : ZMod (2 * M) → E) (t : ZMod M) : E :=
  f (2 * t.val + 1 : ZMod (2 * M))

/-- Definitional equality for `ZMod.oddSubsignal`. -/
theorem oddSubsignal_def (f : ZMod (2 * M) → E) :
    oddSubsignal f = fun t : ZMod M ↦ f (2 * t.val + 1 : ZMod (2 * M)) := by rfl

/-- Pointwise evaluation formula for `ZMod.oddSubsignal`. -/
@[simp, grind =]
theorem oddSubsignal_apply (f : ZMod (2 * M) → E) (t : ZMod M) :
    oddSubsignal f t = f (2 * t.val + 1 : ZMod (2 * M)) := by rfl

@[simp]
theorem oddSubsignal_zero [Zero E] : oddSubsignal (0 : ZMod (2 * M) → E) = 0 := by rfl

@[simp]
theorem oddSubsignal_add [Add E] (f g : ZMod (2 * M) → E) :
    oddSubsignal (f + g) = oddSubsignal f + oddSubsignal g := by rfl

@[simp]
theorem oddSubsignal_smul [SMul ℂ E] (c : ℂ) (f : ZMod (2 * M) → E) :
    oddSubsignal (c • f) = c • oddSubsignal f := by rfl

end Subsignals

section RadixTwoDecimation

variable {M : ℕ} [NeZero M] {E : Type*} [AddCommGroup E] [Module ℂ E]

omit [NeZero M] [AddCommGroup E] [Module ℂ E] in
private lemma evenSubsignal_natCast (f : ZMod (2 * M) → E) {t : ℕ} (ht : t < M) :
    evenSubsignal f (t : ZMod M) = f (2 * t : ZMod (2 * M)) := by
  rw [evenSubsignal_apply, val_natCast_of_lt ht]

omit [NeZero M] [AddCommGroup E] [Module ℂ E] in
private lemma oddSubsignal_natCast (f : ZMod (2 * M) → E) {t : ℕ} (ht : t < M) :
    oddSubsignal f (t : ZMod M) = f (2 * t + 1 : ZMod (2 * M)) := by
  rw [oddSubsignal_apply, val_natCast_of_lt ht]

/-- Lower-half Danielson--Lanczos radix-2 butterfly identity for `ZMod.dft`:
for any $k \in \mathbb{Z}/M\mathbb{Z}$,
$(\mathcal{F}f)(k) = (\mathcal{F} f_{\mathrm{even}})(k) +
e^{-2\pi i k / (2M)} (\mathcal{F} f_{\mathrm{odd}})(k)$. -/
theorem dft_two_mul_cast (f : ZMod (2 * M) → E) (k : ZMod M) :
    𝓕 f (k.val : ZMod (2 * M)) =
      𝓕 (evenSubsignal f) k +
        stdAddChar (-(k.val : ZMod (2 * M))) • 𝓕 (oddSubsignal f) k := by
  rw [dft_apply, sum_zmod_range, sum_range_two_mul]
  rw [dft_apply, sum_zmod_range, dft_apply, sum_zmod_range, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [evenSubsignal_natCast f (Finset.mem_range.mp ht),
      stdAddChar_two_mul_even (M := M) t k.val, natCast_zmod_val]
    push_cast; rfl
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [oddSubsignal_natCast f (Finset.mem_range.mp ht), smul_smul,
      stdAddChar_two_mul_odd (M := M) t k.val, natCast_zmod_val]
    push_cast; rfl

/-- Upper-half Danielson--Lanczos radix-2 butterfly identity for `ZMod.dft`:
for any $k \in \mathbb{Z}/M\mathbb{Z}$,
$(\mathcal{F}f)(k + M) = (\mathcal{F} f_{\mathrm{even}})(k) -
e^{-2\pi i k / (2M)} (\mathcal{F} f_{\mathrm{odd}})(k)$. -/
theorem dft_two_mul_cast_add (f : ZMod (2 * M) → E) (k : ZMod M) :
    𝓕 f ((k.val + M : ℕ) : ZMod (2 * M)) =
      𝓕 (evenSubsignal f) k -
        stdAddChar (-(k.val : ZMod (2 * M))) • 𝓕 (oddSubsignal f) k := by
  rw [dft_apply, sum_zmod_range, sum_range_two_mul]
  rw [dft_apply, sum_zmod_range, dft_apply, sum_zmod_range, Finset.smul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [evenSubsignal_natCast f (Finset.mem_range.mp ht),
      stdAddChar_two_mul_even_add (M := M) t k.val, natCast_zmod_val]
    push_cast; rfl
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [oddSubsignal_natCast f (Finset.mem_range.mp ht), smul_smul,
      stdAddChar_two_mul_odd_add (M := M) t k.val, natCast_zmod_val, neg_smul]
    push_cast; rfl

/-- Explicit finite-range exponential sum form of the lower-half Danielson--Lanczos identity on
$\mathbb{Z}/(2M)\mathbb{Z}$ for $0 \le k < M$. -/
theorem dft_two_mul_range_eq_sum (f : ZMod (2 * M) → E) {k : ℕ} (hk : k < M) :
    𝓕 f (k : ZMod (2 * M)) =
      (∑ t ∈ Finset.range M,
        Complex.exp (-2 * ↑Real.pi * Complex.I * ((t : ℂ) * (k : ℂ) / (M : ℂ))) •
          f (2 * t : ZMod (2 * M))) +
      Complex.exp (-2 * ↑Real.pi * Complex.I * ((k : ℂ) / ((2 * M : ℕ) : ℂ))) •
        (∑ t ∈ Finset.range M,
          Complex.exp (-2 * ↑Real.pi * Complex.I * ((t : ℂ) * (k : ℂ) / (M : ℂ))) •
            f (2 * t + 1 : ZMod (2 * M))) := by
  have h := dft_two_mul_cast f (k : ZMod M)
  rw [val_natCast_of_lt hk] at h
  rw [h, dft_apply, sum_zmod_range, dft_apply, sum_zmod_range, stdAddChar_neg_natCast_exp]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [evenSubsignal_natCast f (Finset.mem_range.mp ht), stdAddChar_natCast_mul_neg_exp (N := M)]
  · congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [oddSubsignal_natCast f (Finset.mem_range.mp ht), stdAddChar_natCast_mul_neg_exp (N := M)]

/-- Explicit finite-range exponential sum form of the upper-half Danielson--Lanczos identity on
$\mathbb{Z}/(2M)\mathbb{Z}$ for $0 \le k < M$. -/
theorem dft_two_mul_range_add_eq_sum (f : ZMod (2 * M) → E) {k : ℕ} (hk : k < M) :
    𝓕 f ((k + M : ℕ) : ZMod (2 * M)) =
      (∑ t ∈ Finset.range M,
        Complex.exp (-2 * ↑Real.pi * Complex.I * ((t : ℂ) * (k : ℂ) / (M : ℂ))) •
          f (2 * t : ZMod (2 * M))) -
      Complex.exp (-2 * ↑Real.pi * Complex.I * ((k : ℂ) / ((2 * M : ℕ) : ℂ))) •
        (∑ t ∈ Finset.range M,
          Complex.exp (-2 * ↑Real.pi * Complex.I * ((t : ℂ) * (k : ℂ) / (M : ℂ))) •
            f (2 * t + 1 : ZMod (2 * M))) := by
  have h := dft_two_mul_cast_add f (k : ZMod M)
  rw [val_natCast_of_lt hk] at h
  rw [h, dft_apply, sum_zmod_range, dft_apply, sum_zmod_range, stdAddChar_neg_natCast_exp]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [evenSubsignal_natCast f (Finset.mem_range.mp ht), stdAddChar_natCast_mul_neg_exp (N := M)]
  · congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [oddSubsignal_natCast f (Finset.mem_range.mp ht), stdAddChar_natCast_mul_neg_exp (N := M)]

/-- Lower-half Danielson--Lanczos radix-2 butterfly identity for the inverse DFT `ZMod.dft.symm`
(`𝓕⁻`) on $\mathbb{Z}/(2M)\mathbb{Z}$. -/
theorem invDFT_two_mul_cast (f : ZMod (2 * M) → E) (k : ZMod M) :
    𝓕⁻ f (k.val : ZMod (2 * M)) =
      (2 : ℂ)⁻¹ • (𝓕⁻ (evenSubsignal f) k +
        stdAddChar (k.val : ZMod (2 * M)) • 𝓕⁻ (oddSubsignal f) k) := by
  rw [invDFT_apply, sum_zmod_range, sum_range_two_mul, invDFT_apply, invDFT_apply]
  have hscale : (((2 * M : ℕ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ * (M : ℂ)⁻¹ := by push_cast; ring
  rw [hscale, ← smul_smul, smul_add (M : ℂ)⁻¹, smul_add (2 : ℂ)⁻¹, smul_add (2 : ℂ)⁻¹,
    smul_comm (stdAddChar (k.val : ZMod (2 * M))) (M : ℂ)⁻¹]
  congr 2
  · rw [Finset.smul_sum, Finset.smul_sum, sum_zmod_range]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [evenSubsignal_natCast f (Finset.mem_range.mp ht),
      stdAddChar_two_mul_even_pos (M := M) t k.val, natCast_zmod_val]
    push_cast; rfl
  · rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, sum_zmod_range]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [oddSubsignal_natCast f (Finset.mem_range.mp ht), smul_smul, smul_smul, smul_smul,
      stdAddChar_two_mul_odd_pos (M := M) t k.val, natCast_zmod_val]
    push_cast; congr 1; ring

/-- Upper-half Danielson--Lanczos radix-2 butterfly identity for the inverse DFT `ZMod.dft.symm`
(`𝓕⁻`) on $\mathbb{Z}/(2M)\mathbb{Z}$. -/
theorem invDFT_two_mul_cast_add (f : ZMod (2 * M) → E) (k : ZMod M) :
    𝓕⁻ f ((k.val + M : ℕ) : ZMod (2 * M)) =
      (2 : ℂ)⁻¹ • (𝓕⁻ (evenSubsignal f) k -
        stdAddChar (k.val : ZMod (2 * M)) • 𝓕⁻ (oddSubsignal f) k) := by
  rw [invDFT_apply, sum_zmod_range, sum_range_two_mul, invDFT_apply, invDFT_apply]
  have hscale : (((2 * M : ℕ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ * (M : ℂ)⁻¹ := by push_cast; ring
  rw [hscale, ← smul_smul, smul_add (M : ℂ)⁻¹, smul_add (2 : ℂ)⁻¹, sub_eq_add_neg,
    smul_add (2 : ℂ)⁻¹, ← neg_smul,
    smul_comm (-stdAddChar (k.val : ZMod (2 * M))) (M : ℂ)⁻¹]
  congr 2
  · rw [Finset.smul_sum, Finset.smul_sum, sum_zmod_range]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [evenSubsignal_natCast f (Finset.mem_range.mp ht),
      stdAddChar_two_mul_even_add_pos (M := M) t k.val, natCast_zmod_val]
    push_cast; rfl
  · rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, sum_zmod_range]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [oddSubsignal_natCast f (Finset.mem_range.mp ht), smul_smul, smul_smul, smul_smul,
      stdAddChar_two_mul_odd_add_pos (M := M) t k.val, natCast_zmod_val]
    push_cast; congr 1; ring

end RadixTwoDecimation

section Witness

/-- Concrete four-point witness (`ZMod 4`, $M = 2$) verifying `ZMod.dft_two_mul_cast` and
`ZMod.dft_two_mul_cast_add` on the unit impulse at $1 \in \mathbb{Z}/4\mathbb{Z}$. -/
theorem danielsonLanczos_zmodFour_witness :
    let f : ZMod (2 * 2) → ℂ := fun t ↦ if t = 1 then 1 else 0
    𝓕 f (1 : ZMod (2 * 2)) = -Complex.I ∧
      𝓕 f (3 : ZMod (2 * 2)) = Complex.I ∧
      𝓕 f (1 : ZMod (2 * 2)) =
        𝓕 (evenSubsignal f) (1 : ZMod 2) +
          stdAddChar (-(1 : ZMod (2 * 2))) • 𝓕 (oddSubsignal f) (1 : ZMod 2) := by
  intro f
  have h1 := dft_two_mul_range_eq_sum f (k := 1) (by decide)
  have h3 := dft_two_mul_range_add_eq_sum f (k := 1) (by decide)
  have htwid : Complex.exp (-2 * ↑Real.pi * Complex.I * (((1 : ℕ) : ℂ) / ((2 * 2 : ℕ) : ℂ))) =
      -Complex.I := by
    have hexp : (-2 * ↑Real.pi * Complex.I * (((1 : ℕ) : ℂ) / ((2 * 2 : ℕ) : ℂ))) =
        -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg]
  have h0 : f (2 * (0 : ℕ) : ZMod (2 * 2)) = 0 := ite_eq_right_iff.mpr (by decide)
  have h2 : f (2 * (1 : ℕ) : ZMod (2 * 2)) = 0 := ite_eq_right_iff.mpr (by decide)
  have h1v : f (2 * (0 : ℕ) + 1 : ZMod (2 * 2)) = 1 := ite_eq_left_iff.mpr (by decide)
  have h3v : f (2 * (1 : ℕ) + 1 : ZMod (2 * 2)) = 0 := ite_eq_right_iff.mpr (by decide)
  have hf1 : 𝓕 f (1 : ZMod (2 * 2)) = -Complex.I := by
    rw [show (1 : ZMod (2 * 2)) = ((1 : ℕ) : ZMod (2 * 2)) by rfl, h1,
      Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h2, h1v, h3v, htwid]
    simp
  have hf3 : 𝓕 f (3 : ZMod (2 * 2)) = Complex.I := by
    rw [show (3 : ZMod (2 * 2)) = ((1 + 2 : ℕ) : ZMod (2 * 2)) by rfl, h3,
      Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h2, h1v, h3v, htwid]
    simp
  have hcast := dft_two_mul_cast f (1 : ZMod 2)
  rw [show ((1 : ZMod 2).val : ZMod (2 * 2)) = (1 : ZMod (2 * 2)) by rfl] at hcast
  exact ⟨hf1, hf3, hcast⟩

end Witness

end ZMod
