module

public import Mathlib.Analysis.Fourier.ZMod

import PaperLib.Analysis.Fourier.CyclicPlancherel
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.FinEquiv

/-!
# Cyclotomic Galois Vanishing, Frequency Decimation, and Cyclic Repetition on `ZMod N`

One-dimensional algebraic and structural theory for `ZMod.dft` (`𝓕`) on $\mathbb{Z}/N\mathbb{Z}$
(`ZMod N`, `[NeZero N]`): conjugate symmetry and Fourier mode orthogonality, cyclotomic Galois
vanishing and divisor-set uniqueness for integer signals, cyclic periodization (frequency
decimation) and its block-identity matrix, time repetition and frequency-repetition zero-padding,
prime-reciprocal ternary ambiguity signals with exact coprime and divisor DFT supports, and
concrete `[Nontrivial]` witnesses on $\mathbb{Z}/6\mathbb{Z}$ and $\mathbb{Z}/3\mathbb{Z}$.

## Main declarations

* `ZMod.dft_real_neg`, `ZMod.dft_intCast_neg`, `ZMod.sum_stdAddChar_mul_conj`
* `ZMod.dft_intCast_eq_zero_of_mul_unit`, `ZMod.dft_intCast_eq_zero_iff_of_gcd_eq`,
  `ZMod.eq_of_dft_intCast_eq_on_divisors`
* `ZMod.cyclicPeriodize`, `ZMod.cyclicPeriodizeMatrix`, `ZMod.cyclicPeriodizeMatrix_mulVec`,
  `ZMod.dft_cyclicPeriodize`, `ZMod.cyclicPeriodize_cyclicPeriodize`,
  `ZMod.cyclicPeriodize_eq_of_dvd`
* `ZMod.cyclicRepeat`, `ZMod.cyclicPeriodize_cyclicRepeat`, `ZMod.dft_cyclicRepeat`,
  `ZMod.cyclicZeroPad`, `ZMod.dft_cyclicZeroPad`, `ZMod.eq_cyclicZeroPad_of_dft_eq_cyclicRepeat`
* `ZMod.coprimeTernarySignal`, `ZMod.coprimeTernarySignal_mem`,
  `ZMod.dft_coprimeTernarySignal_eq_prod`, `ZMod.dft_coprimeTernarySignal_ne_zero_iff`,
  `ZMod.divisorTernarySignal`, `ZMod.divisorTernarySignal_mem`,
  `ZMod.dft_divisorTernarySignal_ne_zero_iff`
* `ZMod.coprimeTernarySignal_six_values`, `ZMod.support_dft_coprimeTernarySignal_six`,
  `ZMod.zmodThreeSingleMode`, `ZMod.dft_zmodThreeSingleMode_one`,
  `ZMod.dft_zmodThreeSingleMode_two`

## References

* Helen E. Read, Giada Risso, Adel Djellouli, Katia Bertoldi, Arnaud Lazarus, *Wave-number
  lock-in in buckled elastic structures: an analogue to parametric instabilities*,
  arXiv:2509.01805 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix ZMod

namespace ZMod

/-! ### Conjugate Symmetry and Mode Orthogonality -/

section ConjAndOrtho

variable {N : ℕ} [NeZero N]

private lemma star_stdAddChar (a : ZMod N) : star (stdAddChar a) = stdAddChar (-a) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    Complex.star_def]

/-- Conjugate symmetry of `ZMod.dft` for real-valued signals. -/
theorem dft_real_neg (x : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (fun n ↦ (x n : ℂ)) (-k) = star (𝓕 (fun n ↦ (x n : ℂ)) k) := by
  rw [dft_apply, dft_apply, star_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, star_mul', star_stdAddChar, Complex.star_def, Complex.conj_ofReal,
    mul_neg, neg_neg, mul_comm]

/-- Conjugate symmetry of `ZMod.dft` for integer-valued signals. -/
theorem dft_intCast_neg (x : ZMod N → ℤ) (k : ZMod N) :
    𝓕 (fun n ↦ (x n : ℂ)) (-k) = star (𝓕 (fun n ↦ (x n : ℂ)) k) := by
  simpa only [Complex.ofReal_intCast] using dft_real_neg (fun n ↦ (x n : ℝ)) k

/-- Orthogonality of complex exponential Fourier modes on `ZMod N`. -/
theorem sum_stdAddChar_mul_conj (k l : ZMod N) :
    ∑ n : ZMod N, stdAddChar (-(n * k)) * star (stdAddChar (-(n * l))) =
      if k = l then (N : ℂ) else 0 := by
  have hterm (n : ZMod N) :
      stdAddChar (-(n * k)) * star (stdAddChar (-(n * l))) = stdAddChar ((l - k) * n) := by
    rw [star_stdAddChar, neg_neg, ← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [hterm]
  split_ifs with hkl
  · subst hkl; simp [ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N (sub_ne_zero.mpr (Ne.symm hkl)))

end ConjAndOrtho

/-! ### Cyclotomic Galois Vanishing for Integer Signals -/

section GaloisVanishing

variable {N : ℕ} [NeZero N]

private lemma isPrimitiveRoot_stdAddChar_neg (k : ZMod N) :
    IsPrimitiveRoot (stdAddChar (-k)) (N / Nat.gcd k.val N) := by
  set d := Nat.gcd k.val N
  have hd_dvd_N : d ∣ N := Nat.gcd_dvd_right k.val N
  have hd_dvd_k : d ∣ k.val := Nat.gcd_dvd_left k.val N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right k.val (NeZero.pos N)
  have hpow (r : ℕ) : (stdAddChar (-k)) ^ r = 1 ↔ N / d ∣ r := by
    rw [← AddChar.map_nsmul_eq_pow, ← (stdAddChar (N := N)).map_zero_eq_one,
      injective_stdAddChar.eq_iff, nsmul_eq_mul, mul_neg, neg_eq_zero,
      ← natCast_zmod_val k, ← Nat.cast_mul, natCast_eq_zero_iff]
    constructor
    · intro h
      have h1 : d * (N / d) ∣ d * (r * (k.val / d)) := by
        rwa [Nat.mul_div_cancel' hd_dvd_N, ← mul_assoc, mul_comm d r, mul_assoc,
          Nat.mul_div_cancel' hd_dvd_k]
      exact (Nat.coprime_div_gcd_div_gcd hd_pos).symm.dvd_of_dvd_mul_right
        ((Nat.mul_dvd_mul_iff_left hd_pos).mp h1)
    · rintro ⟨t, rfl⟩
      exact ⟨t * (k.val / d), by
        calc N / d * t * k.val
            = N / d * t * (d * (k.val / d)) := by rw [Nat.mul_div_cancel' hd_dvd_k]
          _ = (d * (N / d)) * (t * (k.val / d)) := by ring
          _ = N * (t * (k.val / d)) := by rw [Nat.mul_div_cancel' hd_dvd_N]⟩
  rw [IsPrimitiveRoot.iff_def]
  exact ⟨(hpow (N / d)).mpr (dvd_refl _), fun r hr ↦ (hpow r).mp hr⟩

private lemma dft_intCast_eq_aeval (x : ZMod N → ℤ) (k : ZMod N) :
    𝓕 (fun n ↦ (x n : ℂ)) k =
      Polynomial.aeval (stdAddChar (-k))
        (∑ n : ZMod N, Polynomial.C (x n : ℚ) * Polynomial.X ^ n.val) := by
  rw [dft_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_eq_mul, map_mul, Polynomial.aeval_C, eq_ratCast, Rat.cast_intCast, map_pow,
    Polynomial.aeval_X, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val, mul_neg,
    mul_comm]

/-- Cyclotomic Galois invariance of DFT zeros for integer signals: if $\gcd(k, N) = \gcd(k', N)$,
then $(\mathcal{F} x)(k) = 0 \iff (\mathcal{F} x)(k') = 0$. -/
theorem dft_intCast_eq_zero_iff_of_gcd_eq (x : ZMod N → ℤ) {k k' : ZMod N}
    (hgcd : Nat.gcd k.val N = Nat.gcd k'.val N) :
    𝓕 (fun n ↦ (x n : ℂ)) k = 0 ↔ 𝓕 (fun n ↦ (x n : ℂ)) k' = 0 := by
  suffices h : ∀ a b : ZMod N, Nat.gcd a.val N = Nat.gcd b.val N →
      𝓕 (fun n ↦ (x n : ℂ)) a = 0 → 𝓕 (fun n ↦ (x n : ℂ)) b = 0 from
    ⟨h k k' hgcd, h k' k hgcd.symm⟩
  intro a b hab ha
  let P : Polynomial ℚ := ∑ n : ZMod N, Polynomial.C (x n : ℚ) * Polynomial.X ^ n.val
  set m := N / Nat.gcd a.val N
  have hm_pos : 0 < m :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.gcd_dvd_right a.val N))
      (Nat.gcd_pos_of_pos_right a.val (NeZero.pos N))
  have hprim_b : IsPrimitiveRoot (stdAddChar (-b)) m := by
    simpa only [m, hab] using isPrimitiveRoot_stdAddChar_neg b
  have hdvd : minpoly ℚ (stdAddChar (-a)) ∣ P :=
    minpoly.dvd ℚ (stdAddChar (-a)) (by rwa [← dft_intCast_eq_aeval])
  rw [← Polynomial.cyclotomic_eq_minpoly_rat (isPrimitiveRoot_stdAddChar_neg a) hm_pos] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  have hcyc : Polynomial.aeval (stdAddChar (-b)) (Polynomial.cyclotomic m ℚ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hprim_b.isRoot_cyclotomic hm_pos
  rw [dft_intCast_eq_aeval]
  change Polynomial.aeval (stdAddChar (-b)) P = 0
  rw [hQ, map_mul, hcyc, zero_mul]

/-- Multiplying a zero frequency of an integer signal's DFT by a unit in
$(\mathbb{Z}/N\mathbb{Z})^\times$ preserves vanishing. -/
theorem dft_intCast_eq_zero_of_mul_unit (x : ZMod N → ℤ) (k : ZMod N) (u : (ZMod N)ˣ)
    (hk : 𝓕 (fun n ↦ (x n : ℂ)) k = 0) :
    𝓕 (fun n ↦ (x n : ℂ)) (u.val * k) = 0 := by
  have hgcd : Nat.gcd k.val N = Nat.gcd (u.val * k).val N := by
    rw [val_mul, ← Nat.gcd_rec N (u.val.val * k.val), Nat.gcd_comm N (u.val.val * k.val)]
    exact ((val_coe_unit_coprime u).gcd_mul_left_cancel k.val).symm
  exact (dft_intCast_eq_zero_iff_of_gcd_eq x hgcd).mp hk

/-- Divisor-set uniqueness for integer signals: agreement of `ZMod.dft` at all divisor
frequencies $d \bmod N$ ($d \mid N$) uniquely determines an integer signal. -/
theorem eq_of_dft_intCast_eq_on_divisors {x y : ZMod N → ℤ}
    (h : ∀ d ∈ N.divisors,
      𝓕 (fun n ↦ (x n : ℂ)) (d : ZMod N) = 𝓕 (fun n ↦ (y n : ℂ)) (d : ZMod N)) :
    x = y := by
  have hsub : (fun n ↦ ((x n - y n : ℤ) : ℂ)) = (fun n ↦ (x n : ℂ)) - (fun n ↦ (y n : ℂ)) := by
    ext n; simp
  have hdft : 𝓕 (fun n ↦ (x n : ℂ)) = 𝓕 (fun n ↦ (y n : ℂ)) := by
    ext k
    set d := Nat.gcd k.val N
    have hd_dvd : d ∣ N := Nat.gcd_dvd_right k.val N
    have hgcd : Nat.gcd (d : ZMod N).val N = Nat.gcd k.val N := by
      rw [val_natCast, ← Nat.gcd_rec N d, Nat.gcd_eq_right hd_dvd]
    have hk : 𝓕 (fun n ↦ ((x n - y n : ℤ) : ℂ)) k = 0 := by
      refine (dft_intCast_eq_zero_iff_of_gcd_eq (fun n ↦ x n - y n) hgcd).mp ?_
      rw [hsub, map_sub, Pi.sub_apply, h d (Nat.mem_divisors.mpr ⟨hd_dvd, NeZero.ne N⟩), sub_self]
    rw [hsub, map_sub, Pi.sub_apply, sub_eq_zero] at hk
    exact hk
  exact funext fun n ↦ Int.cast_injective (congrFun (dft.injective hdft) n)

end GaloisVanishing

/-! ### Frequency Decimation (Cyclic Periodization) -/

section CyclicPeriodize

private lemma neZero_div_of_dvd {N d : ℕ} [NeZero N] (hd : d ∣ N) : NeZero (N / d) :=
  ⟨Nat.div_ne_zero_iff.mpr
    ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hd, Nat.le_of_dvd (NeZero.pos N) hd⟩⟩

private lemma neZero_of_dvd {N d : ℕ} [NeZero N] (hd : d ∣ N) : NeZero d :=
  ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hd⟩

private lemma stdAddChar_mul_dvd {N d : ℕ} [NeZero N] [NeZero (N / d)] (hd : d ∣ N) (a : ℤ) :
    stdAddChar (((d * a : ℤ) : ZMod N)) = stdAddChar (a : ZMod (N / d)) := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_zero_of_dvd_ne_zero (NeZero.ne N) hd)
  have hq0 : ((N / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N / d))
  have hN : (N : ℂ) = (d : ℂ) * ((N / d : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [stdAddChar_coe, stdAddChar_coe, hN]; congr 1; push_cast; field_simp

private def quotRemEquiv {N d : ℕ} [NeZero N] (hd : d ∣ N) :
    ZMod (N / d) × Fin d ≃ ZMod N :=
  have : NeZero (N / d) := neZero_div_of_dvd hd
  have hq : 0 < N / d := NeZero.pos (N / d)
  have hmul : (N / d) * d = N := Nat.div_mul_cancel hd
  { toFun p := ((p.1.val + p.2.val * (N / d) : ℕ) : ZMod N)
    invFun n :=
      ((n.val : ZMod (N / d)),
        ⟨n.val / (N / d), (Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_comm, hmul]; exact n.val_lt)⟩)
    left_inv p := by
      rcases p with ⟨m, t⟩
      have hlt : m.val + t.val * (N / d) < N := by
        have : (t.val + 1) * (N / d) ≤ d * (N / d) := Nat.mul_le_mul_right _ t.isLt
        linarith [m.val_lt, Nat.mul_div_cancel' hd]
      have hval : ((m.val + t.val * (N / d) : ℕ) : ZMod N).val = m.val + t.val * (N / d) :=
        val_cast_of_lt hlt
      apply Prod.ext
      · dsimp only
        rw [hval, Nat.cast_add, Nat.cast_mul, natCast_self, mul_zero, add_zero, natCast_zmod_val]
      · apply Fin.ext; dsimp only
        rw [hval, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt m.val_lt, zero_add]
    right_inv n := by
      have hmod : ((n.val : ZMod (N / d))).val = n.val % (N / d) := val_natCast (n := N / d) n.val
      simp only [hmod]
      rw [mul_comm (n.val / (N / d)) (N / d), Nat.mod_add_div, natCast_zmod_val] }

section PeriodizeBasic
variable {N d : ℕ} [NeZero N] (hd : d ∣ N) {M : Type*} [AddCommMonoid M]

/-- Cyclic periodization (frequency decimation) of $x \colon \mathbb{Z}/N\mathbb{Z} \to M$
along the fibers of $\mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}/(N/d)\mathbb{Z}$ for $d \mid N$. -/
def cyclicPeriodize (x : ZMod N → M) (m : ZMod (N / d)) : M :=
  ∑ n ∈ Finset.univ.filter (fun n : ZMod N ↦ castHom (Nat.div_dvd_of_dvd hd) (ZMod (N / d)) n = m),
    x n

/-- Function-level definitional formula for `ZMod.cyclicPeriodize`. -/
theorem cyclicPeriodize_def (x : ZMod N → M) :
    cyclicPeriodize hd x = fun m ↦
      ∑ n ∈ Finset.univ.filter
        (fun n : ZMod N ↦ castHom (Nat.div_dvd_of_dvd hd) (ZMod (N / d)) n = m), x n := by rfl

/-- Explicit stride-sum evaluation formula for `ZMod.cyclicPeriodize`. -/
@[simp, grind =]
theorem cyclicPeriodize_apply (x : ZMod N → M) (m : ZMod (N / d)) :
    cyclicPeriodize hd x m =
      ∑ t : Fin d, x ((m.val : ZMod N) + (t.val : ZMod N) * ((N / d : ℕ) : ZMod N)) := by
  have : NeZero (N / d) := neZero_div_of_dvd hd
  rw [cyclicPeriodize]; symm
  refine Finset.sum_bij (fun t _ ↦ quotRemEquiv hd (m, t)) ?_ ?_ ?_ ?_
  · intro t _
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    change castHom (Nat.div_dvd_of_dvd hd) (ZMod (N / d))
      ((m.val + t.val * (N / d) : ℕ) : ZMod N) = m
    rw [castHom_apply, cast_natCast (Nat.div_dvd_of_dvd hd), Nat.cast_add, Nat.cast_mul,
      natCast_self, mul_zero, add_zero, natCast_zmod_val]
  · intro t₁ _ t₂ _ h; exact congrArg Prod.snd ((quotRemEquiv hd).injective h)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, castHom_apply, ← natCast_val] at hn
    refine ⟨((quotRemEquiv hd).symm n).2, Finset.mem_univ _, ?_⟩
    rw [show (m, ((quotRemEquiv hd).symm n).2) = (quotRemEquiv hd).symm n from Prod.ext hn.symm rfl,
      (quotRemEquiv hd).apply_symm_apply]
  · intro t _; simp [quotRemEquiv]

/-- Cyclic periodization of the zero signal vanishes identically. -/
@[simp]
theorem cyclicPeriodize_zero : cyclicPeriodize hd (0 : ZMod N → M) = 0 := by ext m; simp

/-- Cyclic periodization is additive in the input signal. -/
theorem cyclicPeriodize_add (x y : ZMod N → M) :
    cyclicPeriodize hd (x + y) = cyclicPeriodize hd x + cyclicPeriodize hd y := by
  ext m; simp [Finset.sum_add_distrib]

/-- Cyclic periodization commutes with distributive scalar multiplication. -/
theorem cyclicPeriodize_smul {R : Type*} [DistribSMul R M] (r : R) (x : ZMod N → M) :
    cyclicPeriodize hd (r • x) = r • cyclicPeriodize hd x := by ext m; simp [Finset.smul_sum]

/-- Cyclic periodization commutes with every additive monoid homomorphism. -/
theorem cyclicPeriodize_map {M' : Type*} [AddCommMonoid M'] (f : M →+ M') (x : ZMod N → M)
    (m : ZMod (N / d)) :
    cyclicPeriodize hd (fun n ↦ f (x n)) m = f (cyclicPeriodize hd x m) := by simp [map_sum]

end PeriodizeBasic

/-- Trivial decimation by $d = 1$ returns the input signal evaluated at `m.val`. -/
theorem cyclicPeriodize_one {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (x : ZMod N → M) (m : ZMod (N / 1)) :
    cyclicPeriodize (one_dvd N) x m = x (m.val : ZMod N) := by simp

/-- Full decimation by $d = N$ sums all entries of the signal. -/
theorem cyclicPeriodize_self {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (x : ZMod N → M) (m : ZMod (N / N)) :
    cyclicPeriodize (dvd_refl N) x m = ∑ n : ZMod N, x n := by
  have : NeZero (N / N) := neZero_div_of_dvd (dvd_refl N)
  have h1 : N / N = 1 := Nat.div_self (NeZero.pos N)
  have hm0 : m.val = 0 := by have hlt := m.val_lt; omega
  rw [cyclicPeriodize_apply]
  simp only [hm0, h1, Nat.cast_zero, zero_add, Nat.cast_one, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ x (i : ZMod N)), ← sum_val_eq_sum_range]
  simp only [natCast_zmod_val]

section PeriodizeMatrix
variable {N d : ℕ} (hd : d ∣ N) (R : Type*) [Zero R] [One R]

/-- Block-identity matrix representation of `ZMod.cyclicPeriodize`: $d$ horizontally stacked
$(N/d) \times (N/d)$ identity blocks. -/
def cyclicPeriodizeMatrix : Matrix (ZMod (N / d)) (ZMod N) R :=
  Matrix.of fun m n ↦ if castHom (Nat.div_dvd_of_dvd hd) (ZMod (N / d)) n = m then 1 else 0

/-- Function-level definitional formula for `ZMod.cyclicPeriodizeMatrix`. -/
theorem cyclicPeriodizeMatrix_def :
    cyclicPeriodizeMatrix hd R =
      Matrix.of fun m n ↦
        if castHom (Nat.div_dvd_of_dvd hd) (ZMod (N / d)) n = m then 1 else 0 := by rfl

/-- Entrywise evaluation formula for `ZMod.cyclicPeriodizeMatrix`. -/
@[simp, grind =]
theorem cyclicPeriodizeMatrix_apply (m : ZMod (N / d)) (n : ZMod N) :
    cyclicPeriodizeMatrix hd R m n =
      if (ZMod.cast n : ZMod (N / d)) = m then 1 else 0 := by rfl

/-- Each of the $d$ contiguous blocks of length $N/d$ in `ZMod.cyclicPeriodizeMatrix` is the
$(N/d) \times (N/d)$ identity matrix. -/
theorem cyclicPeriodizeMatrix_block_apply [NeZero N] (m m' : ZMod (N / d)) (t : Fin d) :
    cyclicPeriodizeMatrix hd R m (((m'.val + t.val * (N / d) : ℕ) : ZMod N)) =
      (1 : Matrix (ZMod (N / d)) (ZMod (N / d)) R) m m' := by
  have : NeZero (N / d) := neZero_div_of_dvd hd
  rw [cyclicPeriodizeMatrix_apply, cast_natCast (Nat.div_dvd_of_dvd hd), Nat.cast_add,
    Nat.cast_mul, natCast_self, mul_zero, add_zero, natCast_zmod_val, Matrix.one_apply]
  by_cases h : m = m' <;> simp [h, eq_comm]

end PeriodizeMatrix

/-- Multiplying a signal by `ZMod.cyclicPeriodizeMatrix` computes `ZMod.cyclicPeriodize`. -/
theorem cyclicPeriodizeMatrix_mulVec {N d : ℕ} [NeZero N] (hd : d ∣ N) {R : Type*}
    [NonAssocSemiring R] (x : ZMod N → R) :
    cyclicPeriodizeMatrix hd R *ᵥ x = cyclicPeriodize hd x := by
  ext m
  rw [Matrix.mulVec, dotProduct, cyclicPeriodize_def]; dsimp only; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [cyclicPeriodizeMatrix_apply, castHom_apply]; split_ifs <;> simp

section PeriodizeDFT
variable {N d : ℕ} [NeZero N] [NeZero (N / d)] (hd : d ∣ N)
  {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Frequency-decimation theorem for `ZMod.dft`: the DFT of `ZMod.cyclicPeriodize hd x` at
frequency $k$ equals the DFT of $x$ at frequency $d k$. -/
theorem dft_cyclicPeriodize (x : ZMod N → E) (k : ZMod (N / d)) :
    𝓕 (cyclicPeriodize hd x) k = 𝓕 x ((d : ZMod N) * (k.val : ZMod N)) := by
  rw [dft_apply, dft_apply, ← Equiv.sum_comp (quotRemEquiv hd), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [cyclicPeriodize_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hNd : ((N / d : ℕ) : ZMod N) * (d : ZMod N) = 0 := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hd, natCast_self]
  have harg :
      -(quotRemEquiv hd (m, t) * ((d : ZMod N) * (k.val : ZMod N))) =
        (((d : ℤ) * (-((m.val : ℤ) * (k.val : ℤ))) : ℤ) : ZMod N) := by
    simp only [quotRemEquiv, Equiv.coe_fn_mk]; push_cast
    linear_combination -(t.val : ZMod N) * (k.val : ZMod N) * hNd
  have hchar :
      stdAddChar (-(quotRemEquiv hd (m, t) * ((d : ZMod N) * (k.val : ZMod N)))) =
        stdAddChar (-(m * k)) := by
    rw [harg, stdAddChar_mul_dvd hd]; congr 1; push_cast; rw [natCast_zmod_val, natCast_zmod_val]
  rw [hchar]; simp [quotRemEquiv]

/-- Natural-number frequency form of `ZMod.dft_cyclicPeriodize`. -/
theorem dft_cyclicPeriodize_natCast (x : ZMod N → E) (k : ℕ) :
    𝓕 (cyclicPeriodize hd x) (k : ZMod (N / d)) = 𝓕 x ((d * k : ℕ) : ZMod N) := by
  rw [dft_cyclicPeriodize, ← Nat.cast_mul]
  refine congrArg (𝓕 x) ?_
  rw [ZMod.natCast_eq_natCast_iff, val_natCast (n := N / d)]
  have hmod := (Nat.mod_modEq k (N / d)).mul_left' d
  rwa [Nat.mul_div_cancel' hd] at hmod

end PeriodizeDFT

/-- Composition law for cyclic periodization: periodizing by $d_1 \mid N$ and then by
$d_2 \mid (N / d_1)$ equals periodizing directly by $d_1 d_2 \mid N$. -/
theorem cyclicPeriodize_cyclicPeriodize {N d₁ d₂ : ℕ} [NeZero N] [NeZero (N / d₁)]
    (hd₁ : d₁ ∣ N) (hd₂ : d₂ ∣ N / d₁) {M : Type*} [AddCommMonoid M] (x : ZMod N → M)
    (m : ZMod ((N / d₁) / d₂)) :
    cyclicPeriodize hd₂ (cyclicPeriodize hd₁ x) m =
      cyclicPeriodize (Nat.mul_dvd_of_dvd_div hd₁ hd₂) x (m.val : ZMod (N / (d₁ * d₂))) := by
  have hq : (N / d₁) / d₂ = N / (d₁ * d₂) := Nat.div_div_eq_div_mul N d₁ d₂
  have : NeZero (N / (d₁ * d₂)) := neZero_div_of_dvd (Nat.mul_dvd_of_dvd_div hd₁ hd₂)
  have : NeZero ((N / d₁) / d₂) := hq.symm ▸ ‹NeZero (N / (d₁ * d₂))›
  have hq1 : N / d₁ = d₂ * (N / (d₁ * d₂)) := by rw [← hq, Nat.mul_div_cancel' hd₂]
  rw [cyclicPeriodize_apply, cyclicPeriodize_apply, val_cast_of_lt (hq ▸ m.val_lt)]
  simp_rw [cyclicPeriodize_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨t₁, t₂⟩ ↦ ?_
  have hinner_lt : m.val + t₂.val * ((N / d₁) / d₂) < N / d₁ := by
    have : (t₂.val + 1) * ((N / d₁) / d₂) ≤ d₂ * ((N / d₁) / d₂) :=
      Nat.mul_le_mul_right _ t₂.isLt
    linarith [m.val_lt, Nat.mul_div_cancel' hd₂]
  have hinner_val :
      ((m.val : ZMod (N / d₁)) +
          (t₂.val : ZMod (N / d₁)) * (((N / d₁) / d₂ : ℕ) : ZMod (N / d₁))).val =
        m.val + t₂.val * ((N / d₁) / d₂) := by
    rw [← Nat.cast_mul, ← Nat.cast_add]; exact val_cast_of_lt hinner_lt
  rw [hinner_val]; congr 1
  have hfin : (finProdFinEquiv (t₁, t₂)).val = t₁.val * d₂ + t₂.val := by
    simp [finProdFinEquiv]; ring
  set a := m.val
  rw [hfin, hq, hq1]; push_cast; ring

/-- Divisibility monotonicity of cyclic periodization: if $d \mid d' \mid N$ and two signals
agree after $d$-fold periodization, they also agree after $d'$-fold periodization. -/
theorem cyclicPeriodize_eq_of_dvd {N d d' : ℕ} [NeZero N] (hd : d ∣ N) (hd' : d' ∣ N)
    (hdd' : d ∣ d') {M : Type*} [AddCommMonoid M] {x y : ZMod N → M}
    (hxy : cyclicPeriodize hd x = cyclicPeriodize hd y) :
    cyclicPeriodize hd' x = cyclicPeriodize hd' y := by
  obtain ⟨k, rfl⟩ := hdd'
  have : NeZero (N / d) := neZero_div_of_dvd hd
  have : NeZero (N / (d * k)) := neZero_div_of_dvd hd'
  have hk : k ∣ N / d := (Nat.dvd_div_iff_mul_dvd hd).mpr hd'
  have hq : (N / d) / k = N / (d * k) := Nat.div_div_eq_div_mul N d k
  have : NeZero ((N / d) / k) := hq.symm ▸ ‹NeZero (N / (d * k))›
  ext m
  let m' : ZMod ((N / d) / k) := (m.val : ZMod ((N / d) / k))
  have hm : (m'.val : ZMod (N / (d * k))) = m := by
    rw [val_cast_of_lt (hq.symm ▸ m.val_lt), natCast_zmod_val]
  have hx := cyclicPeriodize_cyclicPeriodize hd hk x m'
  have hy := cyclicPeriodize_cyclicPeriodize hd hk y m'
  rw [hm] at hx hy; rw [← hx, ← hy, hxy]

end CyclicPeriodize

/-! ### Time Repetition and Frequency Repetition (Zero-Padding) -/

section CyclicRepeatAndZeroPad

section RepeatBasic
variable {N d : ℕ} (hd : d ∣ N) {α : Type*}

/-- Time-domain cyclic repetition: stacks $d$ copies of $x$ along
$\mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}/(N/d)\mathbb{Z}$. -/
def cyclicRepeat (x : ZMod (N / d) → α) (n : ZMod N) : α :=
  x (castHom (Nat.div_dvd_of_dvd hd) (ZMod (N / d)) n)

/-- Function-level definitional formula for `ZMod.cyclicRepeat`. -/
theorem cyclicRepeat_def (x : ZMod (N / d) → α) :
    cyclicRepeat hd x = fun n ↦ x (castHom (Nat.div_dvd_of_dvd hd) (ZMod (N / d)) n) := by rfl

/-- Pointwise evaluation formula for `ZMod.cyclicRepeat`. -/
@[simp, grind =]
theorem cyclicRepeat_apply (x : ZMod (N / d) → α) (n : ZMod N) :
    cyclicRepeat hd x n = x (ZMod.cast n) := by rfl

/-- Evaluation of `ZMod.cyclicRepeat` via `ZMod.val` when $N \neq 0$. -/
theorem cyclicRepeat_apply_val [NeZero N] (x : ZMod (N / d) → α) (n : ZMod N) :
    cyclicRepeat hd x n = x (n.val : ZMod (N / d)) := by rw [cyclicRepeat_apply, natCast_val]

end RepeatBasic

/-- Periodizing a $d$-fold cyclic repetition recovers $d \cdot x$. -/
theorem cyclicPeriodize_cyclicRepeat {N d : ℕ} [NeZero N] (hd : d ∣ N) {M : Type*}
    [AddCommMonoid M] (x : ZMod (N / d) → M) :
    cyclicPeriodize hd (cyclicRepeat hd x) = d • x := by
  have : NeZero (N / d) := neZero_div_of_dvd hd
  ext m; rw [cyclicPeriodize_apply, Pi.smul_apply]
  have hterm (t : Fin d) :
      cyclicRepeat hd x ((m.val : ZMod N) + (t.val : ZMod N) * ((N / d : ℕ) : ZMod N)) = x m := by
    rw [cyclicRepeat_apply, ← Nat.cast_mul, ← Nat.cast_add,
      cast_natCast (Nat.div_dvd_of_dvd hd), Nat.cast_add, Nat.cast_mul, natCast_self, mul_zero,
      add_zero, natCast_zmod_val]
  simp_rw [hterm]; simp

section RepeatDFT
variable {N d : ℕ} [NeZero N] [NeZero (N / d)] (hd : d ∣ N)
  {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- DFT of a $d$-fold time-repeated signal at a natural-number frequency $k$. -/
theorem dft_cyclicRepeat (x : ZMod (N / d) → E) (k : ℕ) :
    𝓕 (cyclicRepeat hd x) (k : ZMod N) =
      if d ∣ k then d • 𝓕 x ((k / d : ℕ) : ZMod (N / d)) else 0 := by
  have hfn : cyclicRepeat hd x = fun j : ZMod N ↦ x (j.val : ZMod (N / d)) :=
    funext (cyclicRepeat_apply_val hd x)
  have htau := dft_comp_natCast_val (v := N / d) (N := N) (Nat.div_dvd_of_dvd hd) x (k : ℤ)
  rw [hfn, ← Int.cast_natCast k]
  simpa only [Nat.div_div_self hd (NeZero.ne N), Int.ofNat_dvd, ← Int.natCast_ediv,
    Int.cast_natCast] using htau

/-- DFT of a $d$-fold time-repeated signal at $k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem dft_cyclicRepeat_apply (x : ZMod (N / d) → E) (k : ZMod N) :
    𝓕 (cyclicRepeat hd x) k =
      if d ∣ k.val then d • 𝓕 x ((k.val / d : ℕ) : ZMod (N / d)) else 0 := by
  simpa only [natCast_zmod_val] using dft_cyclicRepeat hd x k.val

/-- At frequency $d k$, the DFT of `ZMod.cyclicRepeat hd x` equals $d \cdot (\mathcal{F} x)(k)$. -/
theorem dft_cyclicRepeat_mul_natCast (x : ZMod (N / d) → E) (k : ZMod (N / d)) :
    𝓕 (cyclicRepeat hd x) ((d : ZMod N) * (k.val : ZMod N)) = d • 𝓕 x k := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (NeZero.ne N) hd)
  rw [← Nat.cast_mul, dft_cyclicRepeat]
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hd0, natCast_zmod_val]

/-- Off the multiples of $d$, the DFT of `ZMod.cyclicRepeat hd x` vanishes. -/
theorem dft_cyclicRepeat_of_not_dvd (x : ZMod (N / d) → E) {k : ZMod N} (hk : ¬ d ∣ k.val) :
    𝓕 (cyclicRepeat hd x) k = 0 := by rw [dft_cyclicRepeat_apply]; simp [hk]

end RepeatDFT

section ZeroPadBasic
variable {N d : ℕ} (hd : d ∣ N) {M : Type*} [Zero M]

/-- Zero-padding (upsampling by factor $d$): places $x(m)$ at indices $d m$ and $0$ elsewhere. -/
def cyclicZeroPad (x : ZMod (N / d) → M) (n : ZMod N) : M :=
  if castHom hd (ZMod d) n = 0 then x ((n.val / d : ℕ) : ZMod (N / d)) else 0

/-- Function-level definitional formula for `ZMod.cyclicZeroPad`. -/
theorem cyclicZeroPad_def (x : ZMod (N / d) → M) :
    cyclicZeroPad hd x =
      fun n ↦ if castHom hd (ZMod d) n = 0 then x ((n.val / d : ℕ) : ZMod (N / d)) else 0 := by rfl

/-- Pointwise evaluation formula for `ZMod.cyclicZeroPad` when $N \neq 0$. -/
@[simp, grind =]
theorem cyclicZeroPad_apply [NeZero N] (x : ZMod (N / d) → M) (n : ZMod N) :
    cyclicZeroPad hd x n = if d ∣ n.val then x ((n.val / d : ℕ) : ZMod (N / d)) else 0 := by
  have : NeZero d := neZero_of_dvd hd
  simp only [cyclicZeroPad, castHom_apply, ← natCast_val, natCast_eq_zero_iff]

/-- Zero-padding the zero signal yields the zero signal. -/
@[simp]
theorem cyclicZeroPad_zero : cyclicZeroPad hd (0 : ZMod (N / d) → M) = 0 := by
  ext n; simp only [cyclicZeroPad, Pi.zero_apply, ite_self]

/-- Evaluating `ZMod.cyclicZeroPad hd x` at a multiple $d m$ recovers $x(m)$. -/
theorem cyclicZeroPad_mul_natCast [NeZero N] (x : ZMod (N / d) → M) (m : ZMod (N / d)) :
    cyclicZeroPad hd x ((d : ZMod N) * (m.val : ZMod N)) = x m := by
  have : NeZero (N / d) := neZero_div_of_dvd hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (NeZero.ne N) hd)
  have hlt : d * m.val < N :=
    (Nat.mul_lt_mul_of_pos_left m.val_lt hd0).trans_eq (Nat.mul_div_cancel' hd)
  have hval : ((d : ZMod N) * (m.val : ZMod N)).val = d * m.val := by
    rw [← Nat.cast_mul]; exact val_cast_of_lt hlt
  rw [cyclicZeroPad_apply, hval]
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hd0, natCast_zmod_val]

/-- `ZMod.cyclicZeroPad hd x` vanishes at residues not divisible by $d$. -/
theorem cyclicZeroPad_of_not_dvd [NeZero N] (x : ZMod (N / d) → M) {n : ZMod N}
    (hn : ¬ d ∣ n.val) :
    cyclicZeroPad hd x n = 0 := by rw [cyclicZeroPad_apply]; simp [hn]

end ZeroPadBasic

section ZeroPadDFT
variable {N d : ℕ} [NeZero N] [NeZero (N / d)] (hd : d ∣ N)
  {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Frequency-repetition duality: the DFT of a $d$-fold zero-padded signal equals the $d$-fold
cyclic repetition of its DFT. -/
theorem dft_cyclicZeroPad (x : ZMod (N / d) → E) :
    𝓕 (cyclicZeroPad hd x) = cyclicRepeat hd (𝓕 x) := by
  have hdiv : N / (N / d) = d := Nat.div_div_self hd (NeZero.ne N)
  ext k; rw [dft_apply, cyclicRepeat_apply_val, dft_apply]
  have hrew (n : ZMod N) :
      stdAddChar (-(n * k)) • cyclicZeroPad hd x n =
        if N / (N / d) ∣ n.val then
          stdAddChar (-((((d * (n.val / (N / (N / d))) : ℕ) : ZMod N)) * k)) •
            x ((n.val / (N / (N / d)) : ℕ) : ZMod (N / d))
        else 0 := by
    rw [cyclicZeroPad_apply, hdiv]
    split_ifs with hn
    · congr 2; rw [Nat.mul_div_cancel' hn, natCast_zmod_val]
    · simp
  simp_rw [hrew]
  rw [sum_ite_dvd_val (m := N / d) (n := N) (Nat.div_dvd_of_dvd hd)
    (fun j ↦ stdAddChar (-(((d * j : ℕ) : ZMod N) * k)) • x (j : ZMod (N / d)))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [natCast_zmod_val]; congr 1
  have harg : -(((d * m.val : ℕ) : ZMod N) * k) =
      (((d : ℤ) * (-((m.val : ℤ) * (k.val : ℤ))) : ℤ) : ZMod N) := by
    conv_lhs => rw [← natCast_zmod_val k]
    push_cast; ring
  rw [harg, stdAddChar_mul_dvd hd]; congr 1; push_cast; rw [natCast_zmod_val]

/-- Uniqueness of frequency repetition: if `𝓕 y = cyclicRepeat hd (𝓕 x)`, then
`y = cyclicZeroPad hd x`. -/
theorem eq_cyclicZeroPad_of_dft_eq_cyclicRepeat {x : ZMod (N / d) → E} {y : ZMod N → E}
    (h : 𝓕 y = cyclicRepeat hd (𝓕 x)) : y = cyclicZeroPad hd x :=
  dft.injective (h.trans (dft_cyclicZeroPad hd x).symm)

end ZeroPadDFT

end CyclicRepeatAndZeroPad

/-! ### Prime-Reciprocal Ternary Ambiguity Signals -/

section TernarySignals

private lemma stdAddChar_sum {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (f : ι → ZMod N) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma primeQuotientSum_injOn_powerset (N : ℕ) [NeZero N] :
    Set.InjOn (fun T : Finset ℕ ↦ ∑ p ∈ T, ((N / p : ℕ) : ZMod N))
      (N.primeFactors.powerset : Set (Finset ℕ)) := by
  suffices hsub : ∀ A B : Finset ℕ, A ⊆ N.primeFactors → B ⊆ N.primeFactors →
      (∑ p ∈ A, ((N / p : ℕ) : ZMod N)) = ∑ p ∈ B, ((N / p : ℕ) : ZMod N) → A ⊆ B from
    fun T₁ hT₁ T₂ hT₂ heq ↦
      Finset.Subset.antisymm (hsub T₁ T₂ (Finset.mem_powerset.mp hT₁)
        (Finset.mem_powerset.mp hT₂) heq)
        (hsub T₂ T₁ (Finset.mem_powerset.mp hT₂) (Finset.mem_powerset.mp hT₁) heq.symm)
  intro A B hA hB hAB q hqA; by_contra hqB
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hA hqA)
  set e := N.factorization q
  have hqe : q ^ e ∣ N := Nat.ordProj_dvd N q
  have hdiv : ∀ p ∈ N.primeFactors, p ≠ q → q ^ e ∣ N / p := fun p hp hpq ↦
    (((Nat.coprime_primes hq_prime (Nat.prime_of_mem_primeFactors hp)).mpr hpq.symm).pow_left
      e).dvd_of_dvd_mul_left
      (by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]; exact hqe)
  have hcast_eq := congrArg (castHom hqe (ZMod (q ^ e))) hAB
  simp only [map_sum, map_natCast] at hcast_eq
  have hB0 : ∑ p ∈ B, ((N / p : ℕ) : ZMod (q ^ e)) = 0 :=
    Finset.sum_eq_zero fun p hp ↦
      (natCast_eq_zero_iff _ _).mpr (hdiv p (hB hp) fun h ↦ hqB (h ▸ hp))
  have hA0 : ∑ p ∈ A.erase q, ((N / p : ℕ) : ZMod (q ^ e)) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ (natCast_eq_zero_iff _ _).mpr
      (hdiv p (hA (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp))
  rw [hB0, ← Finset.add_sum_erase _ _ hqA, hA0, add_zero, natCast_eq_zero_iff] at hcast_eq
  have hq_succ : q ^ (e + 1) ∣ N := by
    rw [pow_succ', ← Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (hA hqA))]
    exact Nat.mul_dvd_mul_left q hcast_eq
  have hle := (hq_prime.pow_dvd_iff_le_factorization (NeZero.ne N)).mp hq_succ
  omega

/-- The prime-reciprocal ternary signal on $\mathbb{Z}/N\mathbb{Z}$:
$\sum_{T \subseteq \mathrm{primeFactors}(N)} (-1)^{|T|} \delta_{\sum_{p \in T} N / p}$. -/
def coprimeTernarySignal (N : ℕ) : ZMod N → ℤ :=
  ∑ T ∈ N.primeFactors.powerset,
    ((-1 : ℤ) ^ T.card) • Pi.single (∑ p ∈ T, ((N / p : ℕ) : ZMod N)) (1 : ℤ)

/-- Function-level definitional formula for `ZMod.coprimeTernarySignal`. -/
theorem coprimeTernarySignal_def (N : ℕ) :
    coprimeTernarySignal N =
      ∑ T ∈ N.primeFactors.powerset,
        ((-1 : ℤ) ^ T.card) • Pi.single (∑ p ∈ T, ((N / p : ℕ) : ZMod N)) (1 : ℤ) := by rfl

/-- Pointwise evaluation formula for `ZMod.coprimeTernarySignal`. -/
theorem coprimeTernarySignal_apply (N : ℕ) (n : ZMod N) :
    coprimeTernarySignal N n =
      ∑ T ∈ N.primeFactors.powerset,
        if n = ∑ p ∈ T, ((N / p : ℕ) : ZMod N) then (-1 : ℤ) ^ T.card else 0 := by
  rw [coprimeTernarySignal, Finset.sum_apply]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases h : n = ∑ p ∈ T, ((N / p : ℕ) : ZMod N) <;> simp [h]

section CoprimeSignal
variable (N : ℕ) [NeZero N]

/-- Every entry of `ZMod.coprimeTernarySignal N` lies in $\{-1, 0, 1\}$. -/
theorem coprimeTernarySignal_mem (n : ZMod N) :
    coprimeTernarySignal N n ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [coprimeTernarySignal_apply]
  by_cases hex : ∃ T ∈ N.primeFactors.powerset, n = ∑ p ∈ T, ((N / p : ℕ) : ZMod N)
  · obtain ⟨T, hT, rfl⟩ := hex
    rw [Finset.sum_eq_single T]
    · simp only [↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases neg_one_pow_eq_or ℤ T.card with h1 | hm1
      · exact Or.inr (Or.inr h1)
      · exact Or.inl hm1
    · intro T' hT' hne
      simp [show (∑ p ∈ T, ((N / p : ℕ) : ZMod N)) ≠ ∑ p ∈ T', ((N / p : ℕ) : ZMod N) from
        fun heq ↦ hne (primeQuotientSum_injOn_powerset N hT' hT heq.symm)]
    · exact fun hnot ↦ absurd hT hnot
  · push Not at hex
    rw [Finset.sum_eq_zero fun T hT ↦ by simp [hex T hT]]; simp

/-- At index `0`, `ZMod.coprimeTernarySignal N` takes the value `1`. -/
@[simp]
theorem coprimeTernarySignal_zero : coprimeTernarySignal N 0 = 1 := by
  rw [coprimeTernarySignal_apply, Finset.sum_eq_single (∅ : Finset ℕ)]
  · simp
  · intro T hT hne
    simp [show (0 : ZMod N) ≠ ∑ p ∈ T, ((N / p : ℕ) : ZMod N) from fun heq ↦
      hne (primeQuotientSum_injOn_powerset N hT (Finset.empty_mem_powerset _)
        (heq.symm.trans (by simp)))]
  · exact fun hnot ↦ absurd (Finset.empty_mem_powerset _) hnot

/-- Exact product formula for the DFT of `ZMod.coprimeTernarySignal N`. -/
theorem dft_coprimeTernarySignal_eq_prod (k : ZMod N) :
    𝓕 (fun n ↦ (coprimeTernarySignal N n : ℂ)) k =
      ∏ p ∈ N.primeFactors, (1 - stdAddChar (-(((N / p : ℕ) : ZMod N) * k))) := by
  have hcast : (fun n : ZMod N ↦ (coprimeTernarySignal N n : ℂ)) =
      ∑ T ∈ N.primeFactors.powerset,
        ((-1 : ℂ) ^ T.card) • Pi.single (∑ p ∈ T, ((N / p : ℕ) : ZMod N)) (1 : ℂ) := by
    ext n; rw [coprimeTernarySignal_apply, Int.cast_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h : n = ∑ p ∈ T, ((N / p : ℕ) : ZMod N) <;> simp [h]
  rw [hcast, map_sum, Finset.sum_apply]
  have hterm (T : Finset ℕ) :
      𝓕 (((-1 : ℂ) ^ T.card) • Pi.single (∑ p ∈ T, ((N / p : ℕ) : ZMod N)) (1 : ℂ)) k =
        ∏ p ∈ T, (-stdAddChar (-(((N / p : ℕ) : ZMod N) * k))) := by
    rw [dft.map_smul, Pi.smul_apply, smul_eq_mul, dft_delta, Finset.prod_neg, Finset.sum_mul,
      ← Finset.sum_neg_distrib, stdAddChar_sum]
  simp_rw [hterm]
  simpa only [sub_eq_add_neg] using
    (Finset.prod_one_add (s := N.primeFactors)
      (f := fun p ↦ -stdAddChar (-(((N / p : ℕ) : ZMod N) * k)))).symm

/-- Exact nonzero DFT support of `ZMod.coprimeTernarySignal N`:
$(\mathcal{F} x)(k) \neq 0 \iff \gcd(k, N) = 1$. -/
theorem dft_coprimeTernarySignal_ne_zero_iff (k : ZMod N) :
    𝓕 (fun n ↦ (coprimeTernarySignal N n : ℂ)) k ≠ 0 ↔ Nat.Coprime k.val N := by
  rw [dft_coprimeTernarySignal_eq_prod, Finset.prod_ne_zero_iff]
  have hfactor : ∀ p ∈ N.primeFactors,
      1 - stdAddChar (-(((N / p : ℕ) : ZMod N) * k)) ≠ 0 ↔ ¬ p ∣ k.val := by
    intro p hp
    have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hq_pos : 0 < N / p :=
      Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hp_dvd) (Nat.prime_of_mem_primeFactors hp).pos
    have hmul : (((N / p : ℕ) : ZMod N) * k = 0) ↔ p ∣ k.val := by
      conv_lhs => rw [← natCast_zmod_val k, ← Nat.cast_mul]
      rw [natCast_eq_zero_iff]
      calc N ∣ N / p * k.val ↔ N / p * p ∣ N / p * k.val := by rw [Nat.div_mul_cancel hp_dvd]
        _ ↔ p ∣ k.val := Nat.mul_dvd_mul_iff_left hq_pos
    rw [sub_ne_zero, ne_comm, ← (stdAddChar (N := N)).map_zero_eq_one,
      injective_stdAddChar.ne_iff, neg_ne_zero, ne_eq, hmul]
  constructor
  · intro h; rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp_prime, hp_dvd_gcd⟩ := Nat.exists_prime_and_dvd hne
    have hp_mem : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_gcd.trans (Nat.gcd_dvd_right _ _), NeZero.ne N⟩
    exact (hfactor p hp_mem).mp (h p hp_mem) (hp_dvd_gcd.trans (Nat.gcd_dvd_left _ _))
  · intro hcop p hp
    refine (hfactor p hp).mpr fun hpk ↦ (Nat.prime_of_mem_primeFactors hp).not_dvd_one ?_
    exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hpk (Nat.dvd_of_mem_primeFactors hp)

end CoprimeSignal

/-- The divisor-targeted ternary ambiguity signal on $\mathbb{Z}/N\mathbb{Z}$ ($d \mid N$):
the $d$-fold cyclic repetition of `ZMod.coprimeTernarySignal (N / d)`. -/
def divisorTernarySignal (N d : ℕ) (hd : d ∣ N) : ZMod N → ℤ :=
  cyclicRepeat hd (coprimeTernarySignal (N / d))

/-- Function-level definitional formula for `ZMod.divisorTernarySignal`. -/
theorem divisorTernarySignal_def (N d : ℕ) (hd : d ∣ N) :
    divisorTernarySignal N d hd = cyclicRepeat hd (coprimeTernarySignal (N / d)) := by rfl

/-- Pointwise evaluation formula for `ZMod.divisorTernarySignal`. -/
@[simp, grind =]
theorem divisorTernarySignal_apply (N d : ℕ) (hd : d ∣ N) (n : ZMod N) :
    divisorTernarySignal N d hd n = coprimeTernarySignal (N / d) (ZMod.cast n) := by rfl

section DivisorSignal
variable (N d : ℕ) [NeZero N] (hd : d ∣ N)

/-- Every entry of `ZMod.divisorTernarySignal N d hd` lies in $\{-1, 0, 1\}$. -/
theorem divisorTernarySignal_mem (n : ZMod N) :
    divisorTernarySignal N d hd n ∈ ({-1, 0, 1} : Set ℤ) := by
  have : NeZero (N / d) := neZero_div_of_dvd hd
  exact coprimeTernarySignal_mem (N / d) (ZMod.cast n)

/-- At index `0`, `ZMod.divisorTernarySignal N d hd` takes the value `1`. -/
theorem divisorTernarySignal_zero : divisorTernarySignal N d hd 0 = 1 := by
  have : NeZero (N / d) := neZero_div_of_dvd hd; simp

/-- Exact nonzero DFT support of `ZMod.divisorTernarySignal N d hd`:
$(\mathcal{F} x)(k) \neq 0 \iff \gcd(k, N) = d$. -/
theorem dft_divisorTernarySignal_ne_zero_iff (k : ZMod N) :
    𝓕 (fun n ↦ (divisorTernarySignal N d hd n : ℂ)) k ≠ 0 ↔ Nat.gcd k.val N = d := by
  have : NeZero (N / d) := neZero_div_of_dvd hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (NeZero.ne N) hd)
  have hcast : (fun n ↦ (divisorTernarySignal N d hd n : ℂ)) =
      cyclicRepeat hd (fun m ↦ (coprimeTernarySignal (N / d) m : ℂ)) := by ext n; simp
  rw [hcast, dft_cyclicRepeat_apply]
  split_ifs with hk
  · rw [nsmul_eq_mul, mul_ne_zero_iff, and_iff_right (Nat.cast_ne_zero.mpr hd_pos.ne'),
      dft_coprimeTernarySignal_ne_zero_iff]
    have hlt : k.val / d < N / d := by
      rw [Nat.div_lt_iff_lt_mul hd_pos, mul_comm, Nat.mul_div_cancel' hd]; exact k.val_lt
    rw [val_cast_of_lt hlt, Nat.coprime_iff_gcd_eq_one]
    have hgcd_eq : Nat.gcd k.val N = d * Nat.gcd (k.val / d) (N / d) := by
      have h1 := Nat.gcd_mul_left d (k.val / d) (N / d)
      rwa [Nat.mul_div_cancel' hk, Nat.mul_div_cancel' hd] at h1
    rw [hgcd_eq]
    exact ⟨fun h1 ↦ by rw [h1, mul_one],
      fun hmul ↦ mul_left_cancel₀ hd_pos.ne' (hmul.trans (mul_one d).symm)⟩
  · simp only [ne_eq, not_true_eq_false, false_iff]
    exact fun hgcd ↦ hk (hgcd ▸ Nat.gcd_dvd_left k.val N)

end DivisorSignal
end TernarySignals

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Explicit entries of `ZMod.coprimeTernarySignal 6`: `[1, 0, -1, -1, 0, 1]`. -/
theorem coprimeTernarySignal_six_values :
    coprimeTernarySignal 6 0 = 1 ∧ coprimeTernarySignal 6 1 = 0 ∧
      coprimeTernarySignal 6 2 = -1 ∧ coprimeTernarySignal 6 3 = -1 ∧
      coprimeTernarySignal 6 4 = 0 ∧ coprimeTernarySignal 6 5 = 1 := by
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hp, hdvd⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> decide⟩
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    interval_cases p <;>
      first | exact absurd hp (by decide) | exact absurd hdvd (by decide) | decide
  have eval6 (n : ZMod 6) :
      coprimeTernarySignal 6 n =
        ∑ T ∈ ({2, 3} : Finset ℕ).powerset,
          if n = ∑ p ∈ T, ((6 / p : ℕ) : ZMod 6) then (-1 : ℤ) ^ T.card else 0 := by
    rw [coprimeTernarySignal_apply, hpf]
  simp only [eval6]; decide

/-- The nonzero DFT support of `ZMod.coprimeTernarySignal 6` is precisely `{1, 5}`. -/
theorem support_dft_coprimeTernarySignal_six :
    Function.support (𝓕 (fun n ↦ (coprimeTernarySignal 6 n : ℂ))) = ({1, 5} : Set (ZMod 6)) := by
  ext k
  rw [Function.mem_support, dft_coprimeTernarySignal_ne_zero_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hlt : k.val < 6 := k.val_lt
  have hk : (k.val : ZMod 6) = k := natCast_zmod_val k
  interval_cases h : k.val <;> rw [← hk] <;> decide

/-- Single-mode complex signal $n \mapsto e^{2\pi i \cdot 2n / 3}$ on `ZMod 3`, refuting
cyclotomic Galois vanishing for non-integer signals. -/
noncomputable def zmodThreeSingleMode (n : ZMod 3) : ℂ := stdAddChar (2 * n)

/-- Function-level definitional formula for `ZMod.zmodThreeSingleMode`. -/
theorem zmodThreeSingleMode_def : zmodThreeSingleMode = fun n : ZMod 3 ↦ stdAddChar (2 * n) := by
  rfl

/-- Pointwise evaluation formula for `ZMod.zmodThreeSingleMode`. -/
@[simp, grind =]
theorem zmodThreeSingleMode_apply (n : ZMod 3) : zmodThreeSingleMode n = stdAddChar (2 * n) := by
  rfl

private lemma dft_zmodThreeSingleMode (k : ZMod 3) :
    𝓕 zmodThreeSingleMode k = if k = 2 then (3 : ℂ) else 0 := by
  have h := sum_stdAddChar_mul_conj k (2 : ZMod 3)
  rw [Nat.cast_ofNat] at h; rw [dft_apply, ← h]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_eq_mul, zmodThreeSingleMode_apply, star_stdAddChar, neg_neg, mul_comm (2 : ZMod 3) n]

/-- The complex signal `ZMod.zmodThreeSingleMode` vanishes in frequency at $k = 1$. -/
theorem dft_zmodThreeSingleMode_one : 𝓕 zmodThreeSingleMode 1 = 0 := by
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  simp [dft_zmodThreeSingleMode, h12]

/-- The complex signal `ZMod.zmodThreeSingleMode` is nonzero at $k = 2$
(despite $\gcd(1, 3) = \gcd(2, 3) = 1$). -/
theorem dft_zmodThreeSingleMode_two : 𝓕 zmodThreeSingleMode 2 ≠ 0 := by
  simp [dft_zmodThreeSingleMode]

end Witnesses
end ZMod
