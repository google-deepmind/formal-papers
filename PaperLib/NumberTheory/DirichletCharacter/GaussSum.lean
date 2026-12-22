module

public import PaperLib.NumberTheory.DirichletCharacter.Decomposition
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Twisted Multiplicativity and Reduction of General Dirichlet Gauss Sums

This module determines the shifted Dirichlet Gauss sums
$g(\chi, e_{N, a}) = \sum_{x \in \mathbb{Z}/N\mathbb{Z}} \chi(x)\,e^{2\pi i a x / N}$
for arbitrary (possibly imprimitive) complex Dirichlet characters $\chi$ modulo $N \ge 1$ and
arbitrary integer shifts $a \in \mathbb{Z}$:

1. **Twisted Chinese Remainder multiplicativity**: for coprime $m, n \ge 1$,
   $g(\chi_1 \boxtimes \chi_2, e_{mn, a}) = \chi_1(n)\,\chi_2(m)\,g(\chi_1, e_{m, a})\,
   g(\chi_2, e_{n, a})$, yielding twisted multiplicativity along exact divisors $Q \parallel N$.
2. **Complete reduction of general shifted Gauss sums**: writing $f = f(\chi)$, $q = N / f$,
   $g = \gcd(a, N)$, and $N_1 = N / g$, $g(\chi, e_{N, a})$ expands over $d \mid q$ with
   $(q / d) \mid a$, vanishes when $f \nmid N_1$, and reduces for $f \mid N_1$ to
   $\frac{\varphi(N)}{\varphi(N_1)}\,\mu(N_1 / f)\,\chi^\ast(N_1 / f)\,(\chi^\ast)^{-1}(a / g)\,
   g(\chi^\ast)$.
3. **Unshifted imprimitive Gauss sum formula and norm**: at $a = 1$,
   $g(\chi) = \mu(N / f)\,\chi^\ast(N / f)\,g(\chi^\ast)$, so $g(\chi) \neq 0$ iff $N / f$ is
   squarefree and coprime to $f$ (giving $\lvert g(\chi) \rvert = \sqrt{f}$), with composite
   imprimitive witnesses at $N = 12$ and $N = 8$.

## Main declarations

- `DirichletCharacter.instNeZeroDivConductor`:
  nonzero-modulus instance for $N / f(\chi)$.
- `DirichletCharacter.gaussSum_chineseRemainderProd_mulShift_stdAddChar`,
  `DirichletCharacter.gaussSum_chineseRemainderProd_stdAddChar`,
  `DirichletCharacter.gaussSum_mulShift_stdAddChar_eq_exactDivisorFst_mul_snd`,
  `DirichletCharacter.gaussSum_stdAddChar_eq_exactDivisorFst_mul_snd`: Chinese Remainder and
  exact-divisor multiplicativity of Gauss sums.
- `DirichletCharacter.gaussSum_mulShift_stdAddChar_intCast_eq_sum_divisors`,
  `DirichletCharacter.gaussSum_mulShift_stdAddChar_intCast_eq_zero_of_not_dvd`,
  `DirichletCharacter.gaussSum_mulShift_stdAddChar_intCast_of_dvd`,
  `DirichletCharacter.gaussSum_mulShift_stdAddChar_intCast_eq_ite`,
  `DirichletCharacter.gaussSum_mulShift_stdAddChar_eq_ite`,
  `DirichletCharacter.gaussSum_mulShift_stdAddChar_intCast_of_coprime_div_conductor`: complete
  reduction and Ramanujan-sum factorization of shifted Gauss sums.
- `DirichletCharacter.gaussSum_stdAddChar_eq_moebius_mul_primitiveCharacter`,
  `DirichletCharacter.gaussSum_stdAddChar_ne_zero_iff`,
  `DirichletCharacter.norm_gaussSum_stdAddChar_of_ne_zero`,
  `DirichletCharacter.norm_gaussSum_stdAddChar_eq_ite`,
  `DirichletCharacter.exists_imprimitive_twelve_gaussSum_ne_zero`,
  `DirichletCharacter.exists_imprimitive_eight_gaussSum_eq_zero`: unshifted imprimitive Gauss sums,
  norms, and composite-modulus witnesses.

## References

* Pierre-Alexandre Bazin, Ihor Pylaiev, Fred Tyrrell, *Bounded Exponential Sums with
  Multiplicative Coefficients*, arXiv:2506.12845 (2025) (source licensed under CC BY 4.0).
-/

public section

open AddChar ZMod
open scoped ArithmeticFunction.Moebius TauCeti.ExactDivisor

namespace DirichletCharacter

/-! ### Nonzero quotient-by-conductor instance -/

/-- For any Dirichlet character modulo a nonzero level $N$, $N / f(\chi)$ is nonzero. -/
instance instNeZeroDivConductor {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N]
    (χ : DirichletCharacter R N) : NeZero (N / χ.conductor) :=
  ⟨(Nat.div_ne_zero_iff_of_dvd χ.conductor_dvd_level).mpr ⟨NeZero.ne N, χ.conductor_ne_zero⟩⟩

/-! ### Twisted Chinese Remainder multiplicativity of shifted Gauss sums -/

section TwistedMultiplicativity

/-- **Twisted Chinese Remainder multiplicativity of shifted Gauss sums** (`ℤ`-cast shift): for
coprime $m, n \ge 1$, complex Dirichlet characters $\chi_1$ modulo $m$ and $\chi_2$ modulo $n$, and
$a \in \mathbb{Z}$,
$g(\chi_1 \boxtimes \chi_2, e_{mn, a})
  = \chi_1(n)\,\chi_2(m)\,g(\chi_1, e_{m, a})\,g(\chi_2, e_{n, a}).$ -/
theorem gaussSum_chineseRemainderProd_mulShift_stdAddChar {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n) (a : ℤ) :
    gaussSum (chineseRemainderProd h χ₁ χ₂) (ZMod.stdAddChar.mulShift (a : ZMod (m * n))) =
      χ₁ n * χ₂ m * gaussSum χ₁ (ZMod.stdAddChar.mulShift (a : ZMod m)) *
        gaussSum χ₂ (ZMod.stdAddChar.mulShift (a : ZMod n)) := by
  let e : ZMod m × ZMod n ≃ ZMod (m * n) :=
    ((ZMod.unitOfCoprime n h.symm).mulLeft.prodCongr
      (ZMod.unitOfCoprime m h).mulLeft).trans (ZMod.chineseRemainder h).symm.toEquiv
  have he_symm (x₁ : ZMod m) (x₂ : ZMod n) :
      e (x₁, x₂) = (ZMod.chineseRemainder h).symm ((n : ZMod m) * x₁, (m : ZMod n) * x₂) := rfl
  have he_cast (x₁ : ZMod m) (x₂ : ZMod n) :
      e (x₁, x₂) = ((n * x₁.val + m * x₂.val : ℕ) : ZMod (m * n)) := by
    apply (ZMod.chineseRemainder h).injective
    rw [he_symm, RingEquiv.apply_symm_apply, map_natCast]
    ext <;> simp
  rw [gaussSum, ← e.sum_comp, Fintype.sum_prod_type]
  have hterm (x₁ : ZMod m) (x₂ : ZMod n) :
      chineseRemainderProd h χ₁ χ₂ (e (x₁, x₂)) *
          (ZMod.stdAddChar.mulShift (a : ZMod (m * n))) (e (x₁, x₂)) =
        (χ₁ n * χ₂ m) * (χ₁ x₁ * (ZMod.stdAddChar.mulShift (a : ZMod m)) x₁) *
          (χ₂ x₂ * (ZMod.stdAddChar.mulShift (a : ZMod n)) x₂) := by
    rw [he_symm, chineseRemainderProd_chineseRemainder_symm, map_mul, map_mul,
      ← he_symm, he_cast, mulShift_apply, mulShift_apply, mulShift_apply]
    have hadd : (a : ZMod (m * n)) * ((n * x₁.val + m * x₂.val : ℕ) : ZMod (m * n)) =
        (((n * (a * x₁.val) : ℤ) : ZMod (m * n)) + ((m * (a * x₂.val) : ℤ) : ZMod (m * n))) := by
      push_cast; ring
    rw [hadd, AddChar.map_add_eq_mul, ZMod.stdAddChar_intCast_natCast_mul rfl,
      ZMod.stdAddChar_intCast_natCast_mul (mul_comm m n)]
    rw [show ((a * (x₁.val : ℤ) : ℤ) : ZMod m) = (a : ZMod m) * x₁ by
        push_cast; rw [ZMod.natCast_zmod_val],
      show ((a * (x₂.val : ℤ) : ℤ) : ZMod n) = (a : ZMod n) * x₂ by
        push_cast; rw [ZMod.natCast_zmod_val]]
    ring
  simp_rw [hterm]
  rw [gaussSum, gaussSum, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x₂ _ ↦ by ring

/-- **Twisted Chinese Remainder multiplicativity of shifted Gauss sums** (`ℕ`-cast shift). -/
theorem gaussSum_chineseRemainderProd_mulShift_stdAddChar_natCast {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n) (a : ℕ) :
    gaussSum (chineseRemainderProd h χ₁ χ₂) (ZMod.stdAddChar.mulShift (a : ZMod (m * n))) =
      χ₁ n * χ₂ m * gaussSum χ₁ (ZMod.stdAddChar.mulShift (a : ZMod m)) *
        gaussSum χ₂ (ZMod.stdAddChar.mulShift (a : ZMod n)) := by
  simpa only [Int.cast_natCast] using
    gaussSum_chineseRemainderProd_mulShift_stdAddChar h χ₁ χ₂ (a : ℤ)

/-- **Twisted Chinese Remainder multiplicativity of unshifted Gauss sums**: for coprime $m, n \ge 1$
and complex Dirichlet characters $\chi_1$ modulo $m$ and $\chi_2$ modulo $n$,
$g(\chi_1 \boxtimes \chi_2) = \chi_1(n)\,\chi_2(m)\,g(\chi_1)\,g(\chi_2).$ -/
theorem gaussSum_chineseRemainderProd_stdAddChar {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n) :
    gaussSum (chineseRemainderProd h χ₁ χ₂) ZMod.stdAddChar =
      χ₁ n * χ₂ m * gaussSum χ₁ ZMod.stdAddChar * gaussSum χ₂ ZMod.stdAddChar := by
  simpa only [Int.cast_one, AddChar.mulShift_one] using
    gaussSum_chineseRemainderProd_mulShift_stdAddChar h χ₁ χ₂ 1

private lemma gaussSum_congr_level {M N : ℕ} [NeZero M] [NeZero N] (hMN : M = N)
    (ψ : DirichletCharacter ℂ M) (χ : DirichletCharacter ℂ N)
    (hchar : ∀ k : ℕ, ψ k = χ k) (a : ℤ) :
    gaussSum ψ (ZMod.stdAddChar.mulShift (a : ZMod M)) =
      gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N)) := by
  subst hMN
  have hψχ : ψ = χ := by
    ext u; have hu := hchar (u : ZMod M).val; rwa [ZMod.natCast_zmod_val] at hu
  rw [hψχ]

private lemma apply_natCast_eq_exactDivisorFst_mul_snd {R : Type*} [CommMonoidWithZero R]
    {Q N : ℕ} (h : Q ∥ N) (χ : DirichletCharacter R N) (k : ℕ) :
    χ k = exactDivisorFst h χ k * exactDivisorSnd h χ k := by
  by_cases hk : k.Coprime N
  · conv_lhs => rw [eq_changeLevel_exactDivisorFst_mul_snd h χ]
    rw [MulChar.mul_apply, changeLevel_natCast_of_coprime h.dvd _ hk,
      changeLevel_natCast_of_coprime (Nat.div_dvd_of_dvd h.dvd) _ hk]
  · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime])]
    have hbad : ¬ k.Coprime Q ∨ ¬ k.Coprime (N / Q) := by
      by_contra! hboth
      exact hk (Nat.mul_div_cancel' h.dvd ▸ hboth.1.mul_right hboth.2)
    rcases hbad with hQ | hNQ
    · rw [(exactDivisorFst h χ).map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    · rw [(exactDivisorSnd h χ).map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]

/-- **Exact-divisor factorization of shifted Gauss sums**: along an exact divisor $Q \parallel N$,
the shifted Gauss sum of $\chi$ modulo $N$ factors into the shifted Gauss sums of its $Q$-component
and $(N / Q)$-component twisted by $\chi_Q(N / Q)\,\chi_{N/Q}(Q)$. -/
theorem gaussSum_mulShift_stdAddChar_eq_exactDivisorFst_mul_snd {Q N : ℕ}
    [NeZero N] [NeZero Q] [NeZero (N / Q)] (h : Q ∥ N) (χ : DirichletCharacter ℂ N) (a : ℤ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N)) =
      exactDivisorFst h χ (N / Q) * exactDivisorSnd h χ Q *
        gaussSum (exactDivisorFst h χ) (ZMod.stdAddChar.mulShift (a : ZMod Q)) *
        gaussSum (exactDivisorSnd h χ) (ZMod.stdAddChar.mulShift (a : ZMod (N / Q))) := by
  rw [← gaussSum_congr_level (Nat.mul_div_cancel' h.dvd)
    (chineseRemainderProd h.coprime (exactDivisorFst h χ) (exactDivisorSnd h χ)) χ
    (fun k ↦ by rw [chineseRemainderProd_natCast, ← apply_natCast_eq_exactDivisorFst_mul_snd h χ k])
    a, gaussSum_chineseRemainderProd_mulShift_stdAddChar]

/-- **Exact-divisor factorization of unshifted Gauss sums**: along $Q \parallel N$,
$g(\chi) = \chi_Q(N / Q)\,\chi_{N/Q}(Q)\,g(\chi_Q)\,g(\chi_{N/Q}).$ -/
theorem gaussSum_stdAddChar_eq_exactDivisorFst_mul_snd {Q N : ℕ}
    [NeZero N] [NeZero Q] [NeZero (N / Q)] (h : Q ∥ N) (χ : DirichletCharacter ℂ N) :
    gaussSum χ ZMod.stdAddChar =
      exactDivisorFst h χ (N / Q) * exactDivisorSnd h χ Q *
        gaussSum (exactDivisorFst h χ) ZMod.stdAddChar *
        gaussSum (exactDivisorSnd h χ) ZMod.stdAddChar := by
  simpa only [Int.cast_one, AddChar.mulShift_one] using
    gaussSum_mulShift_stdAddChar_eq_exactDivisorFst_mul_snd h χ 1

end TwistedMultiplicativity

/-! ### Complete reduction of general shifted Dirichlet Gauss sums -/

section ShiftedReduction

private lemma sum_moebius_divisors (m : ℕ) :
    ∑ d ∈ m.divisors, (μ d : ℂ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ ↦ f m)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  simpa only [ArithmeticFunction.intCoe_apply] using h

private lemma apply_natCast_eq_primitiveCharacter_mul_sum_moebius {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (x : ℕ) :
    χ (x : ZMod N) =
      ∑ d ∈ (N / χ.conductor).divisors,
        if d ∣ x then (μ d : ℂ) * χ.primitiveCharacter (x : ZMod χ.conductor) else 0 := by
  set f := χ.conductor; set q := N / f
  have hfq : f * q = N := Nat.mul_div_cancel' χ.conductor_dvd_level
  have hq0 : q ≠ 0 := NeZero.ne q; have hgcd0 : Nat.gcd x q ≠ 0 := Nat.gcd_ne_zero_right hq0
  have hfilt : ∑ d ∈ q.divisors,
      (if d ∣ x then (μ d : ℂ) * χ.primitiveCharacter (x : ZMod f) else 0) =
        (∑ d ∈ (Nat.gcd x q).divisors, (μ d : ℂ)) * χ.primitiveCharacter (x : ZMod f) := by
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d; simp [Finset.mem_filter, Nat.mem_divisors, hq0, hgcd0, Nat.dvd_gcd_iff, and_comm]
  rw [hfilt, sum_moebius_divisors (Nat.gcd x q)]
  by_cases hxf : x.Coprime f
  · by_cases hxq : x.Coprime q
    · have hxN : IsCoprime (x : ℤ) N :=
        Nat.isCoprime_iff_coprime.mpr (hfq ▸ hxf.mul_right hxq)
      have hprim := χ.primitiveCharacter_apply_of_isCoprime hxN
      simp only [Int.cast_natCast] at hprim
      rw [ite_eq_left hxq, one_mul, hprim]
    · have hxN : ¬ IsUnit (x : ZMod N) := by
        rw [ZMod.isUnit_iff_coprime]
        exact fun h ↦ hxq (h.coprime_dvd_right (Nat.div_dvd_of_dvd χ.conductor_dvd_level))
      rw [ite_eq_right hxq, zero_mul, χ.map_nonunit hxN]
  · have hxf' : ¬ IsUnit (x : ZMod f) := by rwa [ZMod.isUnit_iff_coprime]
    have hxN : ¬ IsUnit (x : ZMod N) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun h ↦ hxf (h.coprime_dvd_right χ.conductor_dvd_level)
    rw [χ.primitiveCharacter.map_nonunit hxf', mul_zero, χ.map_nonunit hxN]

private lemma stdAddChar_intCast_mul_dvd {d N : ℕ} [NeZero N] [NeZero (N / d)]
    (hd : d ∣ N) (hd0 : d ≠ 0) (a : ℤ) (k : ℕ) :
    ZMod.stdAddChar ((a : ZMod N) * ((d * k : ℕ) : ZMod N)) =
      ZMod.stdAddChar ((a : ZMod (N / d)) * (k : ZMod (N / d))) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hNC : (N : ℂ) = ((N / d : ℕ) : ℂ) * (d : ℂ) := by
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  rw [show (a : ZMod N) * ((d * k : ℕ) : ZMod N) = (((a * d * k : ℤ)) : ZMod N) by push_cast; ring,
    show (a : ZMod (N / d)) * (k : ZMod (N / d)) = (((a * k : ℤ)) : ZMod (N / d)) by
      push_cast; ring,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1; rw [hNC]; push_cast; field_simp

/-- **Divisor-sum expansion of general shifted Dirichlet Gauss sums** (`ℤ`-cast form): for any
complex Dirichlet character $\chi$ modulo $N \ge 1$ and $a \in \mathbb{Z}$, writing
$q = N / f(\chi)$,
$g(\chi, e_{N, a})
  = \left(\sum_{\substack{d \mid q \\ (q/d) \mid a}}
    \mu(d)\,(q/d)\,\chi^\ast(d)\,(\chi^\ast)^{-1}\!\left(\frac{a}{q/d}\right)\right)
    g(\chi^\ast).$ -/
theorem gaussSum_mulShift_stdAddChar_intCast_eq_sum_divisors {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ℤ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N)) =
      (∑ d ∈ ((N / χ.conductor).divisors).filter
          (fun d ↦ (((N / χ.conductor) / d : ℕ) : ℤ) ∣ a),
        (μ d : ℂ) * (((N / χ.conductor) / d : ℕ) : ℂ) *
          χ.primitiveCharacter d *
          χ.primitiveCharacter⁻¹ ((a / (((N / χ.conductor) / d : ℕ) : ℤ) : ℤ) :
            ZMod χ.conductor)) *
        gaussSum χ.primitiveCharacter ZMod.stdAddChar := by
  set f := χ.conductor; set q := N / f
  have hfq : f * q = N := Nat.mul_div_cancel' χ.conductor_dvd_level
  have hlhs : gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N)) =
      ∑ d ∈ q.divisors, ∑ x : ZMod N,
        (if d ∣ x.val then
          (μ d : ℂ) * χ.primitiveCharacter (x.val : ZMod f) *
            ZMod.stdAddChar ((a : ZMod N) * (x.val : ZMod N))
        else 0) := by
    rw [gaussSum, ← Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [mulShift_apply, apply_natCast_eq_primitiveCharacter_mul_sum_moebius, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> ring
  rw [hlhs, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hdN : d ∣ N := hdq.trans (Nat.div_dvd_of_dvd χ.conductor_dvd_level)
  have : NeZero (N / d) := ⟨(Nat.div_ne_zero_iff_of_dvd hdN).mpr ⟨NeZero.ne N, hd0⟩⟩
  have hdiv_self : N / (N / d) = d := Nat.div_div_self hdN (NeZero.ne N)
  have hf_dvd_Nd : f ∣ N / d := by
    rw [← hfq, Nat.mul_div_assoc f hdq]; exact Nat.dvd_mul_right f (q / d)
  have hNd_div_f : (N / d) / f = q / d := by
    rw [← hfq, Nat.mul_div_assoc f hdq, Nat.mul_div_cancel_left (q / d) (NeZero.pos f)]
  have hinner :
      ∑ x : ZMod N,
        (if d ∣ x.val then
          (μ d : ℂ) * χ.primitiveCharacter (x.val : ZMod f) *
            ZMod.stdAddChar ((a : ZMod N) * (x.val : ZMod N))
        else 0) =
      (μ d : ℂ) * χ.primitiveCharacter d *
        𝓕 (fun y : ZMod (N / d) ↦ χ.primitiveCharacter (y.val : ZMod f))
          ((-a : ℤ) : ZMod (N / d)) := by
    have hstep := ZMod.sum_ite_dvd_val (m := N / d) (n := N) (Nat.div_dvd_of_dvd hdN)
      (fun k ↦ (μ d : ℂ) * χ.primitiveCharacter d *
        (χ.primitiveCharacter (k : ZMod f) *
          ZMod.stdAddChar ((a : ZMod (N / d)) * (k : ZMod (N / d)))))
    rw [hdiv_self] at hstep
    calc
      _ = ∑ x : ZMod N,
          if d ∣ x.val then
            (μ d : ℂ) * χ.primitiveCharacter d *
              (χ.primitiveCharacter (x.val / d : ZMod f) *
                ZMod.stdAddChar ((a : ZMod (N / d)) * (x.val / d : ZMod (N / d))))
          else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs with hdx
        · have hx_eq : x.val = d * (x.val / d) := (Nat.mul_div_cancel' hdx).symm
          have hprim : χ.primitiveCharacter (x.val : ZMod f) =
              χ.primitiveCharacter d * χ.primitiveCharacter (x.val / d : ZMod f) := by
            conv_lhs => rw [hx_eq]; rw [Nat.cast_mul, map_mul]
          have hchar : ZMod.stdAddChar ((a : ZMod N) * (x.val : ZMod N)) =
              ZMod.stdAddChar ((a : ZMod (N / d)) * (x.val / d : ZMod (N / d))) := by
            conv_lhs => rw [hx_eq]; exact stdAddChar_intCast_mul_dvd hdN hd0 a (x.val / d)
          rw [hprim, hchar]; ring
        · rfl
      _ = _ := hstep
      _ = _ := by
        rw [ZMod.dft_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [smul_eq_mul, ZMod.natCast_zmod_val]
        have hneg : -(y * ((-a : ℤ) : ZMod (N / d))) = (a : ZMod (N / d)) * y := by
          push_cast; ring
        rw [hneg]; ring
  rw [hinner, ZMod.dft_comp_natCast_val hf_dvd_Nd, hNd_div_f]
  simp only [Int.dvd_neg]
  split_ifs with hda
  · rw [Int.neg_ediv_of_dvd hda,
      χ.primitiveCharacter_isPrimitive.fourierTransform_eq_inv_mul_gaussSum,
      Int.cast_neg, neg_neg, nsmul_eq_mul]
    ring
  · simp

/-- **Divisor-sum expansion of general shifted Dirichlet Gauss sums** (`ℕ`-cast form). -/
theorem gaussSum_mulShift_stdAddChar_natCast_eq_sum_divisors {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ℕ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N)) =
      (∑ d ∈ ((N / χ.conductor).divisors).filter (fun d ↦ (N / χ.conductor) / d ∣ a),
        (μ d : ℂ) * (((N / χ.conductor) / d : ℕ) : ℂ) * χ.primitiveCharacter d *
          χ.primitiveCharacter⁻¹ ((a / ((N / χ.conductor) / d) : ℕ) : ZMod χ.conductor)) *
        gaussSum χ.primitiveCharacter ZMod.stdAddChar := by
  simpa only [Int.cast_natCast, Int.ofNat_dvd, ← Int.natCast_ediv] using
    gaussSum_mulShift_stdAddChar_intCast_eq_sum_divisors χ (a : ℤ)

/-- **Divisor-sum expansion of general shifted Dirichlet Gauss sums** (`ZMod N` form). -/
theorem gaussSum_mulShift_stdAddChar_eq_sum_divisors {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    gaussSum χ (ZMod.stdAddChar.mulShift a) =
      (∑ d ∈ ((N / χ.conductor).divisors).filter (fun d ↦ (N / χ.conductor) / d ∣ a.val),
        (μ d : ℂ) * (((N / χ.conductor) / d : ℕ) : ℂ) * χ.primitiveCharacter d *
          χ.primitiveCharacter⁻¹ ((a.val / ((N / χ.conductor) / d) : ℕ) : ZMod χ.conductor)) *
        gaussSum χ.primitiveCharacter ZMod.stdAddChar := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact gaussSum_mulShift_stdAddChar_natCast_eq_sum_divisors χ a.val

/-- **Vanishing of shifted Gauss sums outside conductor divisibility** (`ℤ`-cast form): if
$f(\chi) \nmid N / \gcd(a, N)$, then $g(\chi, e_{N, a}) = 0$. -/
theorem gaussSum_mulShift_stdAddChar_intCast_eq_zero_of_not_dvd {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ℤ) (hf : ¬ χ.conductor ∣ N / Int.gcd a N) :
    gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N)) = 0 := by
  rw [gaussSum_mulShift_stdAddChar_intCast_eq_sum_divisors, Finset.sum_eq_zero, zero_mul]
  intro d hd
  simp only [Finset.mem_filter] at hd
  set f := χ.conductor; set q := N / f; set m := q / d
  have hfq : f * q = N := Nat.mul_div_cancel' χ.conductor_dvd_level
  have hdm : d * m = q := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd.1)
  have hnot_cop : ¬ IsCoprime (a / (m : ℤ)) (f : ℤ) := by
    rintro ⟨u, v, huv⟩
    set g := Int.gcd a N
    have hqb : (q : ℤ) * (a / (m : ℤ)) = (d : ℤ) * a := by
      calc (q : ℤ) * (a / (m : ℤ)) = ((d : ℤ) * (m : ℤ)) * (a / (m : ℤ)) := by
            rw [← Nat.cast_mul, hdm]
        _ = (d : ℤ) * ((m : ℤ) * (a / (m : ℤ))) := by ring
        _ = (d : ℤ) * a := by rw [Int.mul_ediv_cancel' hd.2]
    have hqf : (q : ℤ) * (f : ℤ) = (N : ℤ) := by rw [mul_comm, ← Nat.cast_mul, hfq]
    have hgq_int : (g : ℤ) ∣ (q : ℤ) := by
      have hbez : (q : ℤ) = u * ((q : ℤ) * (a / (m : ℤ))) + v * ((q : ℤ) * (f : ℤ)) := by
        calc (q : ℤ) = (q : ℤ) * (u * (a / (m : ℤ)) + v * (f : ℤ)) := by rw [huv, mul_one]
          _ = u * ((q : ℤ) * (a / (m : ℤ))) + v * ((q : ℤ) * (f : ℤ)) := by ring
      rw [hbez, hqb, hqf]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Int.gcd_dvd_left a N) _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right a N) _)
    have hgfN : g * f ∣ N := by
      rw [mul_comm]; exact hfq ▸ Nat.mul_dvd_mul_left f (Int.ofNat_dvd.mp hgq_int)
    exact hf (Nat.dvd_div_of_mul_dvd hgfN)
  rw [(apply_eq_zero_iff χ.primitiveCharacter⁻¹ (a / (m : ℤ))).mpr hnot_cop, mul_zero]

/-- **Vanishing of shifted Gauss sums outside conductor divisibility** (`ℕ`-cast form). -/
theorem gaussSum_mulShift_stdAddChar_natCast_eq_zero_of_not_dvd {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ℕ) (hf : ¬ χ.conductor ∣ N / Nat.gcd a N) :
    gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N)) = 0 := by
  simpa only [Int.cast_natCast] using
    gaussSum_mulShift_stdAddChar_intCast_eq_zero_of_not_dvd χ (a : ℤ)
      (by rwa [Int.gcd_natCast_natCast])

/-- **Vanishing of shifted Gauss sums outside conductor divisibility** (`ZMod N` form). -/
theorem gaussSum_mulShift_stdAddChar_eq_zero_of_not_dvd {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ZMod N) (hf : ¬ χ.conductor ∣ N / Nat.gcd a.val N) :
    gaussSum χ (ZMod.stdAddChar.mulShift a) = 0 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact gaussSum_mulShift_stdAddChar_natCast_eq_zero_of_not_dvd χ a.val hf

/-! #### Multiplicative evaluation of the coprime-divisor totient ratio -/

private def coprimeMoebiusArithFun (N₁ : ℕ) : ArithmeticFunction ℤ where
  toFun e := if e = 0 then 0 else if e.Coprime N₁ then μ e else 0
  map_zero' := rfl

private lemma isMultiplicative_coprimeMoebiusArithFun (N₁ : ℕ) :
    (coprimeMoebiusArithFun N₁).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [coprimeMoebiusArithFun], fun {m n} hm hn hmn ↦ ?_⟩
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [coprimeMoebiusArithFun, ArithmeticFunction.coe_mk, ite_eq_right hm, ite_eq_right hn,
    ite_eq_right hmn0, Nat.coprime_mul_iff_left]
  by_cases hmN : m.Coprime N₁ <;> by_cases hnN : n.Coprime N₁
  · rw [ite_eq_left ⟨hmN, hnN⟩, ite_eq_left hmN, ite_eq_left hnN,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn]
  · rw [ite_eq_right (fun h ↦ hnN h.2), ite_eq_right hnN, mul_zero]
  · rw [ite_eq_right (fun h ↦ hmN h.1), ite_eq_right hmN, zero_mul]
  · rw [ite_eq_right (fun h ↦ hmN h.1), ite_eq_right hmN, zero_mul]

private def intIdArithFun : ArithmeticFunction ℤ where
  toFun d := (d : ℤ)
  map_zero' := rfl

private lemma isMultiplicative_intIdArithFun : intIdArithFun.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  exact ⟨by simp [intIdArithFun], fun {m n} _ _ _ ↦ by simp [intIdArithFun]⟩

private def totientRatioArithFun (N₁ : ℕ) : ArithmeticFunction ℤ where
  toFun g := if g = 0 then 0 else (((N₁ * g).totient / N₁.totient : ℕ) : ℤ)
  map_zero' := rfl

private lemma isMultiplicative_totientRatioArithFun {N₁ : ℕ} (hN₁ : N₁ ≠ 0) :
    (totientRatioArithFun N₁).IsMultiplicative := by
  have hphi_pos : 0 < N₁.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN₁)
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [totientRatioArithFun, hN₁], fun {g₁ g₂} hg₁ hg₂ hcop ↦ ?_⟩
  have hg₁₂ : g₁ * g₂ ≠ 0 := mul_ne_zero hg₁ hg₂
  have hgcd₁ : (N₁ * g₁).gcd (N₁ * g₂) = N₁ := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  have hid₁ := Nat.totient_gcd_mul_totient_mul (N₁ * g₁) (N₁ * g₂)
  rw [hgcd₁, show (N₁ * g₁) * (N₁ * g₂) = N₁ * (N₁ * (g₁ * g₂)) by ring] at hid₁
  have hid₂ := Nat.totient_gcd_mul_totient_mul N₁ (N₁ * (g₁ * g₂))
  rw [Nat.gcd_eq_left (Nat.dvd_mul_right N₁ _)] at hid₂
  have hstep₂ : (N₁ * (N₁ * (g₁ * g₂))).totient = (N₁ * (g₁ * g₂)).totient * N₁ :=
    Nat.eq_of_mul_eq_mul_left hphi_pos (by linarith)
  rw [hstep₂] at hid₁
  have hprod : N₁.totient * (N₁ * (g₁ * g₂)).totient = (N₁ * g₁).totient * (N₁ * g₂).totient :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hN₁) (by linarith)
  have hdvd₁ : N₁.totient ∣ (N₁ * g₁).totient := Nat.totient_dvd_of_dvd (Nat.dvd_mul_right N₁ g₁)
  have hdvd₂ : N₁.totient ∣ (N₁ * g₂).totient := Nat.totient_dvd_of_dvd (Nat.dvd_mul_right N₁ g₂)
  have hquot : (N₁ * (g₁ * g₂)).totient / N₁.totient =
      ((N₁ * g₁).totient / N₁.totient) * ((N₁ * g₂).totient / N₁.totient) := by
    apply Nat.eq_of_mul_eq_mul_left hphi_pos
    have hdvd₁₂ : N₁.totient ∣ (N₁ * (g₁ * g₂)).totient :=
      Nat.totient_dvd_of_dvd (Nat.dvd_mul_right N₁ (g₁ * g₂))
    calc
      N₁.totient * ((N₁ * (g₁ * g₂)).totient / N₁.totient)
          = ((N₁ * g₁).totient * (N₁ * g₂).totient) / N₁.totient := by
        rw [Nat.mul_div_cancel' hdvd₁₂, ← hprod, Nat.mul_div_cancel_left _ hphi_pos]
      _ = N₁.totient * (((N₁ * g₁).totient / N₁.totient) * ((N₁ * g₂).totient / N₁.totient)) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂]
        rw [show N₁.totient * ((N₁ * g₁).totient / N₁.totient) *
              (N₁.totient * ((N₁ * g₂).totient / N₁.totient)) =
            N₁.totient * (N₁.totient * (((N₁ * g₁).totient / N₁.totient) *
              ((N₁ * g₂).totient / N₁.totient))) by ring,
          Nat.mul_div_cancel_left _ hphi_pos]
  simp only [totientRatioArithFun, ArithmeticFunction.coe_mk, ite_eq_right hg₁, ite_eq_right hg₂,
    ite_eq_right hg₁₂, hquot, Nat.cast_mul]

private lemma totient_mul_prime_pow_of_dvd {N₁ p : ℕ} (hpN₁ : p ∣ N₁) (s : ℕ) :
    (N₁ * p ^ s).totient = p ^ s * N₁.totient := by
  induction s with
  | zero => simp
  | succ s ih =>
    calc (N₁ * p ^ (s + 1)).totient = (p * (N₁ * p ^ s)).totient := by ring_nf
      _ = p * (N₁ * p ^ s).totient := Nat.totient_mul_of_dvd (dvd_mul_of_dvd_left hpN₁ _)
      _ = p ^ (s + 1) * N₁.totient := by rw [ih]; ring

private lemma sum_coprime_divisors_moebius_mul_div {N₁ g : ℕ} (hN₁ : N₁ ≠ 0) (hg : g ≠ 0) :
    ∑ e ∈ g.divisors, (if e.Coprime N₁ then μ e * ((g / e : ℕ) : ℤ) else 0) =
      (((N₁ * g).totient / N₁.totient : ℕ) : ℤ) := by
  have heq : coprimeMoebiusArithFun N₁ * intIdArithFun = totientRatioArithFun N₁ := by
    refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      (coprimeMoebiusArithFun N₁ * intIdArithFun)
      ((isMultiplicative_coprimeMoebiusArithFun N₁).mul isMultiplicative_intIdArithFun)
      (totientRatioArithFun N₁) (isMultiplicative_totientRatioArithFun hN₁)).mpr ?_
    intro p s hp
    have hphi_pos : 0 < N₁.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN₁)
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [pow_zero, ((isMultiplicative_coprimeMoebiusArithFun N₁).mul
        isMultiplicative_intIdArithFun).map_one,
        (isMultiplicative_totientRatioArithFun hN₁).map_one]
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    have hps_ne : p ^ s ≠ 0 := pow_ne_zero s hp.ne_zero
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun x y ↦ coprimeMoebiusArithFun N₁ x * intIdArithFun y),
      Nat.sum_divisors_prime_pow hp]
    simp only [totientRatioArithFun, ArithmeticFunction.coe_mk, ite_eq_right hps_ne]
    by_cases hpN₁ : p ∣ N₁
    · rw [totient_mul_prime_pow_of_dvd hpN₁ s, Nat.mul_div_cancel _ hphi_pos,
        Finset.sum_eq_single 0]
      · simp [coprimeMoebiusArithFun, intIdArithFun]
      · intro j _ hj0
        have hnot_cop : ¬ (p ^ j).Coprime N₁ := by
          rw [Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hj0), hp.coprime_iff_not_dvd]
          exact not_not.mpr hpN₁
        simp [coprimeMoebiusArithFun, hnot_cop]
      · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h0
    · have hcop_p : p.Coprime N₁ := hp.coprime_iff_not_dvd.mpr hpN₁
      rw [Nat.totient_mul (hcop_p.pow_left s).symm, Nat.mul_div_cancel_left _ hphi_pos]
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, (Nat.sub_add_cancel hs_pos).symm⟩
      have hlhs_sum :
          ∑ j ∈ Finset.range (m + 1 + 1),
            coprimeMoebiusArithFun N₁ (p ^ j) * intIdArithFun (p ^ (m + 1) / p ^ j) =
          coprimeMoebiusArithFun N₁ 1 * intIdArithFun (p ^ (m + 1)) +
            coprimeMoebiusArithFun N₁ p * intIdArithFun (p ^ m) := by
        rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ m, Finset.sum_eq_zero]
        · rw [zero_add, pow_zero, pow_one, Nat.div_one, pow_succ', Nat.mul_div_right _ hp.pos,
            add_comm]
        · intro j _
          have hmu0 : μ (p ^ (j + 2)) = 0 := by
            rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
          simp [coprimeMoebiusArithFun, hmu0]
      rw [hlhs_sum, Nat.totient_prime_pow_succ hp m]
      dsimp only [coprimeMoebiusArithFun, intIdArithFun, ArithmeticFunction.coe_mk]
      rw [ite_eq_right one_ne_zero, ite_eq_left (Nat.coprime_one_left N₁),
        ite_eq_right hp.ne_zero, ite_eq_left hcop_p, ArithmeticFunction.moebius_apply_one,
        ArithmeticFunction.moebius_apply_prime hp]
      have hp1 : 1 ≤ p := hp.pos
      zify [hp1]; ring
  have hval := congrArg (fun F : ArithmeticFunction ℤ ↦ F g) heq
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun x y ↦ coprimeMoebiusArithFun N₁ x * intIdArithFun y),
    totientRatioArithFun, ArithmeticFunction.coe_mk, ite_eq_right hg] at hval
  rw [← hval]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
  by_cases hcop : e.Coprime N₁ <;> simp [coprimeMoebiusArithFun, intIdArithFun, he0, hcop]

private lemma moebius_mul_eq_zero_of_not_coprime {k e : ℕ} (h : ¬ k.Coprime e) :
    μ (k * e) = 0 := by
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd h
  have hpk : p ∣ k := hpg.trans (Nat.gcd_dvd_left k e)
  have hpe : p ∣ e := hpg.trans (Nat.gcd_dvd_right k e)
  exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    fun hsq ↦ hp.not_isUnit (hsq p (mul_dvd_mul hpk hpe))

/-- **Closed-form reduction of general shifted Dirichlet Gauss sums** (`ℤ`-cast form): when
$f(\chi) \mid N / \gcd(a, N)$, setting $g = \gcd(a, N)$ and $N_1 = N / g$,
$g(\chi, e_{N, a})
  = \frac{\varphi(N)}{\varphi(N_1)}\,\mu(N_1 / f(\chi))\,\chi^\ast(N_1 / f(\chi))\,
    (\chi^\ast)^{-1}(a / g)\,g(\chi^\ast).$ -/
theorem gaussSum_mulShift_stdAddChar_intCast_of_dvd {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ℤ) (hf : χ.conductor ∣ N / Int.gcd a N) :
    gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N)) =
      ((N.totient / (N / Int.gcd a N).totient : ℕ) : ℂ) * μ ((N / Int.gcd a N) / χ.conductor) *
        χ.primitiveCharacter ((N / Int.gcd a N) / χ.conductor) *
        χ.primitiveCharacter⁻¹ ((a / (Int.gcd a N : ℤ) : ℤ) : ZMod χ.conductor) *
        gaussSum χ.primitiveCharacter ZMod.stdAddChar := by
  set f := χ.conductor; set q := N / f; set g := Int.gcd a N; set N₁ := N / g; set k := N₁ / f
  have hgN : g ∣ N := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a N)
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne N) hgN
  have hN₁g : N₁ * g = N := Nat.div_mul_cancel hgN
  have hN₁0 : N₁ ≠ 0 := left_ne_zero_of_mul (hN₁g ▸ NeZero.ne N)
  have hfk : f * k = N₁ := Nat.mul_div_cancel' hf
  have hk0 : k ≠ 0 := right_ne_zero_of_mul (hfk ▸ hN₁0); have hk_pos := Nat.pos_of_ne_zero hk0
  have hq_eq : q = k * g :=
    (Nat.eq_div_of_mul_eq_right (NeZero.ne f) (by rw [← mul_assoc, hfk, hN₁g])).symm
  have hdvd_iff (d : ℕ) (hd : d ∈ q.divisors) : (((q / d : ℕ) : ℤ) ∣ a) ↔ k ∣ d := by
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hm_dvd_N : q / d ∣ N :=
      (Nat.div_dvd_of_dvd hdq).trans (Nat.div_dvd_of_dvd χ.conductor_dvd_level)
    have hm_pos : 0 < q / d := Nat.pos_of_ne_zero
      ((Nat.div_ne_zero_iff_of_dvd hdq).mpr ⟨NeZero.ne q, (Nat.pos_of_mem_divisors hd).ne'⟩)
    have hdm : d * (q / d) = k * g := (Nat.mul_div_cancel' hdq).trans hq_eq
    have hg_def : g = a.natAbs.gcd N := rfl
    rw [Int.ofNat_dvd_left, show (q / d ∣ a.natAbs) ↔ q / d ∣ g from by
      rw [hg_def, Nat.dvd_gcd_iff]; exact ⟨fun h ↦ ⟨h, hm_dvd_N⟩, fun h ↦ h.1⟩]
    refine ⟨fun ⟨e, he⟩ ↦ ⟨e, Nat.eq_of_mul_eq_mul_right hm_pos ?_⟩,
      fun ⟨e, he⟩ ↦ ⟨e, Nat.eq_of_mul_eq_mul_left hk_pos ?_⟩⟩
    · linear_combination hdm + k * he
    · linear_combination -hdm + he * (q / d)
  rw [gaussSum_mulShift_stdAddChar_intCast_eq_sum_divisors]
  congr 1
  have hbij :
      ∑ d ∈ q.divisors.filter (fun d ↦ (((q / d : ℕ) : ℤ) ∣ a)),
        (μ d : ℂ) * (((q / d : ℕ) : ℂ)) * χ.primitiveCharacter d *
          χ.primitiveCharacter⁻¹ ((a / (((q / d : ℕ) : ℤ)) : ℤ) : ZMod f) =
      ∑ e ∈ g.divisors,
        (μ (k * e) : ℂ) * (((g / e : ℕ) : ℂ)) * χ.primitiveCharacter (k * e : ℕ) *
          χ.primitiveCharacter⁻¹ (((e : ℤ) * (a / (g : ℤ)) : ℤ) : ZMod f) := by
    symm
    refine Finset.sum_nbij' (fun e ↦ k * e) (fun d ↦ d / k) ?_ ?_ ?_ ?_ ?_
    · intro e he
      have hdq : k * e ∈ q.divisors :=
        Nat.mem_divisors.mpr ⟨hq_eq ▸ mul_dvd_mul_left k (Nat.dvd_of_mem_divisors he), NeZero.ne q⟩
      exact Finset.mem_filter.mpr ⟨hdq, (hdvd_iff (k * e) hdq).mpr (Nat.dvd_mul_right k e)⟩
    · intro d hd
      obtain ⟨hdq_mem, hda⟩ := Finset.mem_filter.mp hd
      have hkd : k ∣ d := (hdvd_iff d hdq_mem).mp hda
      have hdq : d ∣ k * g := hq_eq ▸ Nat.dvd_of_mem_divisors hdq_mem
      exact Nat.mem_divisors.mpr
        ⟨(mul_dvd_mul_iff_left hk0).mp (by rwa [Nat.mul_div_cancel' hkd]), hg0⟩
    · exact fun e _ ↦ Nat.mul_div_cancel_left e hk_pos
    · intro d hd
      obtain ⟨hdq_mem, hda⟩ := Finset.mem_filter.mp hd
      exact Nat.mul_div_cancel' ((hdvd_iff d hdq_mem).mp hda)
    · intro e he
      have heg : e ∣ g := Nat.dvd_of_mem_divisors he
      have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
      have hq_div : q / (k * e) = g / e := by rw [hq_eq, Nat.mul_div_mul_left g e hk_pos]
      have hge0 : ((g / e : ℕ) : ℤ) ≠ 0 :=
        Nat.cast_ne_zero.mpr ((Nat.div_ne_zero_iff_of_dvd heg).mpr ⟨hg0, he0⟩)
      have ha_div : a / (((q / (k * e) : ℕ) : ℤ)) = (e : ℤ) * (a / (g : ℤ)) := by
        rw [hq_div]
        have ha_eq : a = ((g / e : ℕ) : ℤ) * ((e : ℤ) * (a / (g : ℤ))) := by
          have hge_mul : ((g / e : ℕ) : ℤ) * (e : ℤ) = (g : ℤ) := by
            exact_mod_cast Nat.div_mul_cancel heg
          calc a = (g : ℤ) * (a / (g : ℤ)) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a N)).symm
            _ = (((g / e : ℕ) : ℤ) * (e : ℤ)) * (a / (g : ℤ)) := by rw [hge_mul]
            _ = ((g / e : ℕ) : ℤ) * ((e : ℤ) * (a / (g : ℤ))) := by ring
        conv_lhs => rw [ha_eq]
        exact Int.mul_ediv_cancel_left _ hge0
      rw [ha_div, hq_div]
  rw [hbij]
  by_cases hkf : k.Coprime f
  · have hsum_eval :
        ∑ e ∈ g.divisors,
          (μ (k * e) : ℂ) * (((g / e : ℕ) : ℂ)) * χ.primitiveCharacter (k * e : ℕ) *
            χ.primitiveCharacter⁻¹ (((e : ℤ) * (a / (g : ℤ)) : ℤ) : ZMod f) =
        (μ k : ℂ) * χ.primitiveCharacter k *
          χ.primitiveCharacter⁻¹ ((a / (g : ℤ) : ℤ) : ZMod f) *
          ∑ e ∈ g.divisors, (if e.Coprime N₁ then (μ e : ℂ) * (((g / e : ℕ) : ℂ)) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hchar_ke : χ.primitiveCharacter ((k * e : ℕ) : ZMod f) =
          χ.primitiveCharacter k * χ.primitiveCharacter e := by rw [Nat.cast_mul, map_mul]
      have hchar_inv : χ.primitiveCharacter⁻¹ (((e : ℤ) * (a / (g : ℤ)) : ℤ) : ZMod f) =
          χ.primitiveCharacter⁻¹ e * χ.primitiveCharacter⁻¹ ((a / (g : ℤ) : ℤ) : ZMod f) := by
        rw [Int.cast_mul, Int.cast_natCast, map_mul]
      rw [hchar_ke, hchar_inv]
      have hcop_iff : e.Coprime N₁ ↔ e.Coprime f ∧ e.Coprime k := by
        rw [← hfk, Nat.coprime_mul_iff_right]
      by_cases heN₁ : e.Coprime N₁
      · obtain ⟨hef, hek⟩ := hcop_iff.mp heN₁
        have he_unit : IsUnit (e : ZMod f) := (ZMod.isUnit_iff_coprime e f).mpr hef
        have hchar_cancel : χ.primitiveCharacter e * χ.primitiveCharacter⁻¹ e = 1 := by
          rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply he_unit]
        rw [ite_eq_left heN₁,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hek.symm, Int.cast_mul]
        calc
          (μ k : ℂ) * (μ e : ℂ) * ((g / e : ℕ) : ℂ) *
              (χ.primitiveCharacter k * χ.primitiveCharacter e) *
              (χ.primitiveCharacter⁻¹ e * χ.primitiveCharacter⁻¹ ((a / (g : ℤ) : ℤ) : ZMod f))
              = (μ k : ℂ) * χ.primitiveCharacter k *
                  χ.primitiveCharacter⁻¹ ((a / (g : ℤ) : ℤ) : ZMod f) *
                  ((μ e : ℂ) * ((g / e : ℕ) : ℂ)) *
                  (χ.primitiveCharacter e * χ.primitiveCharacter⁻¹ e) := by ring
          _ = _ := by rw [hchar_cancel, mul_one]
      · rw [ite_eq_right heN₁, mul_zero]
        have hbad : ¬ e.Coprime f ∨ ¬ k.Coprime e := by
          by_contra! hboth; exact heN₁ (hcop_iff.mpr ⟨hboth.1, hboth.2.symm⟩)
        rcases hbad with hef | hke
        · have he_zero : χ.primitiveCharacter (e : ZMod f) = 0 :=
            χ.primitiveCharacter.map_nonunit (by rwa [ZMod.isUnit_iff_coprime])
          rw [he_zero, mul_zero, mul_zero, zero_mul]
        · rw [moebius_mul_eq_zero_of_not_coprime hke, Int.cast_zero, zero_mul, zero_mul, zero_mul]
    have htot := congrArg (Int.cast (R := ℂ)) (sum_coprime_divisors_moebius_mul_div hN₁0 hg0)
    rw [hN₁g, Int.cast_natCast, Int.cast_sum] at htot
    have htot' :
        ∑ e ∈ g.divisors, (if e.Coprime N₁ then (μ e : ℂ) * (((g / e : ℕ) : ℂ)) else 0) =
          ((N.totient / N₁.totient : ℕ) : ℂ) := by
      rw [← htot]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> push_cast <;> rfl
    rw [hsum_eval, htot']; ring
  · have hk_zero : χ.primitiveCharacter k = 0 :=
      χ.primitiveCharacter.map_nonunit (by rwa [ZMod.isUnit_iff_coprime])
    rw [hk_zero, mul_zero, zero_mul, Finset.sum_eq_zero]
    intro e _
    have hchar_ke : χ.primitiveCharacter ((k * e : ℕ) : ZMod f) =
        χ.primitiveCharacter k * χ.primitiveCharacter e := by rw [Nat.cast_mul, map_mul]
    rw [hchar_ke, hk_zero, zero_mul, mul_zero, zero_mul]

/-- **Closed-form reduction of general shifted Dirichlet Gauss sums** (`ℕ`-cast form). -/
theorem gaussSum_mulShift_stdAddChar_natCast_of_dvd {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ℕ) (hf : χ.conductor ∣ N / Nat.gcd a N) :
    gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N)) =
      ((N.totient / (N / Nat.gcd a N).totient : ℕ) : ℂ) * μ ((N / Nat.gcd a N) / χ.conductor) *
        χ.primitiveCharacter ((N / Nat.gcd a N) / χ.conductor) *
        χ.primitiveCharacter⁻¹ ((a / Nat.gcd a N : ℕ) : ZMod χ.conductor) *
        gaussSum χ.primitiveCharacter ZMod.stdAddChar := by
  have hf' : χ.conductor ∣ N / Int.gcd (a : ℤ) N := by rwa [Int.gcd_natCast_natCast]
  simpa only [Int.cast_natCast, Int.gcd_natCast_natCast, ← Int.natCast_ediv] using
    gaussSum_mulShift_stdAddChar_intCast_of_dvd χ (a : ℤ) hf'

/-- **Closed-form reduction of general shifted Dirichlet Gauss sums** (`ZMod N` form). -/
theorem gaussSum_mulShift_stdAddChar_of_dvd {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ZMod N) (hf : χ.conductor ∣ N / Nat.gcd a.val N) :
    gaussSum χ (ZMod.stdAddChar.mulShift a) =
      ((N.totient / (N / Nat.gcd a.val N).totient : ℕ) : ℂ) *
        μ ((N / Nat.gcd a.val N) / χ.conductor) *
        χ.primitiveCharacter ((N / Nat.gcd a.val N) / χ.conductor) *
        χ.primitiveCharacter⁻¹ ((a.val / Nat.gcd a.val N : ℕ) : ZMod χ.conductor) *
        gaussSum χ.primitiveCharacter ZMod.stdAddChar := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact gaussSum_mulShift_stdAddChar_natCast_of_dvd χ a.val hf

/-- **Complete unconditional evaluation of shifted Dirichlet Gauss sums** (`ℤ`-cast `ite` form). -/
theorem gaussSum_mulShift_stdAddChar_intCast_eq_ite {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ℤ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N)) =
      if χ.conductor ∣ N / Int.gcd a N then
        ((N.totient / (N / Int.gcd a N).totient : ℕ) : ℂ) * μ ((N / Int.gcd a N) / χ.conductor) *
          χ.primitiveCharacter ((N / Int.gcd a N) / χ.conductor) *
          χ.primitiveCharacter⁻¹ ((a / (Int.gcd a N : ℤ) : ℤ) : ZMod χ.conductor) *
          gaussSum χ.primitiveCharacter ZMod.stdAddChar
      else 0 := by
  by_cases hf : χ.conductor ∣ N / Int.gcd a N
  · rw [ite_eq_left hf, gaussSum_mulShift_stdAddChar_intCast_of_dvd χ a hf]
  · rw [ite_eq_right hf, gaussSum_mulShift_stdAddChar_intCast_eq_zero_of_not_dvd χ a hf]

/-- **Complete unconditional evaluation of shifted Dirichlet Gauss sums** (`ℕ`-cast `ite` form). -/
theorem gaussSum_mulShift_stdAddChar_natCast_eq_ite {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ℕ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N)) =
      if χ.conductor ∣ N / Nat.gcd a N then
        ((N.totient / (N / Nat.gcd a N).totient : ℕ) : ℂ) * μ ((N / Nat.gcd a N) / χ.conductor) *
          χ.primitiveCharacter ((N / Nat.gcd a N) / χ.conductor) *
          χ.primitiveCharacter⁻¹ ((a / Nat.gcd a N : ℕ) : ZMod χ.conductor) *
          gaussSum χ.primitiveCharacter ZMod.stdAddChar
      else 0 := by
  by_cases hf : χ.conductor ∣ N / Nat.gcd a N
  · rw [ite_eq_left hf, gaussSum_mulShift_stdAddChar_natCast_of_dvd χ a hf]
  · rw [ite_eq_right hf, gaussSum_mulShift_stdAddChar_natCast_eq_zero_of_not_dvd χ a hf]

/-- **Complete unconditional evaluation of shifted Dirichlet Gauss sums** (`ZMod N` `ite` form). -/
theorem gaussSum_mulShift_stdAddChar_eq_ite {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    gaussSum χ (ZMod.stdAddChar.mulShift a) =
      if χ.conductor ∣ N / Nat.gcd a.val N then
        ((N.totient / (N / Nat.gcd a.val N).totient : ℕ) : ℂ) *
          μ ((N / Nat.gcd a.val N) / χ.conductor) *
          χ.primitiveCharacter ((N / Nat.gcd a.val N) / χ.conductor) *
          χ.primitiveCharacter⁻¹ ((a.val / Nat.gcd a.val N : ℕ) : ZMod χ.conductor) *
          gaussSum χ.primitiveCharacter ZMod.stdAddChar
      else 0 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact gaussSum_mulShift_stdAddChar_natCast_eq_ite χ a.val

/-- When $N / f(\chi)$ is coprime to the conductor $f(\chi)$ (so $f(\chi) \parallel N$), the
shifted Gauss sum factors directly into a primitive twist and Ramanujan's sum modulo
$N / f(\chi)$. -/
theorem gaussSum_mulShift_stdAddChar_intCast_of_coprime_div_conductor {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hcop : (N / χ.conductor).Coprime χ.conductor) (a : ℤ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N)) =
      χ.primitiveCharacter (N / χ.conductor) *
        χ.primitiveCharacter⁻¹ (a : ZMod χ.conductor) *
        ZMod.ramanujanSum (N / χ.conductor) (a : ZMod (N / χ.conductor)) *
        gaussSum χ.primitiveCharacter ZMod.stdAddChar := by
  have hex : χ.conductor ∥ N := ⟨χ.conductor_dvd_level, hcop.symm⟩
  have hfst : exactDivisorFst hex χ = χ.primitiveCharacter := by
    simpa only [χ.changeLevel_primitiveCharacter] using
      exactDivisorFst_changeLevel_left hex χ.primitiveCharacter
  have hsnd : exactDivisorSnd hex χ = 1 := by
    simpa only [χ.changeLevel_primitiveCharacter] using
      exactDivisorSnd_changeLevel_left hex χ.primitiveCharacter
  have hf_unit : IsUnit (χ.conductor : ZMod (N / χ.conductor)) :=
    (ZMod.isUnit_iff_coprime χ.conductor (N / χ.conductor)).mpr hcop.symm
  rw [gaussSum_mulShift_stdAddChar_eq_exactDivisorFst_mul_snd hex χ a, hfst, hsnd,
    MulChar.one_apply hf_unit, mul_one,
    gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar χ.primitiveCharacter_isPrimitive,
    gaussSum_one_mulShift_stdAddChar]
  ring

end ShiftedReduction

/-! ### Unshifted imprimitive Gauss sum formula, nonvanishing, norm, and witnesses -/

section UnshiftedImprimitive

/-- **Unshifted imprimitive Gauss sum formula**: for every complex Dirichlet character $\chi$
modulo $N \ge 1$ with conductor $f = f(\chi)$ and inducing primitive character $\chi^\ast$,
$g(\chi) = \mu(N / f)\,\chi^\ast(N / f)\,g(\chi^\ast).$ -/
theorem gaussSum_stdAddChar_eq_moebius_mul_primitiveCharacter {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    gaussSum χ ZMod.stdAddChar =
      μ (N / χ.conductor) * χ.primitiveCharacter (N / χ.conductor) *
        gaussSum χ.primitiveCharacter ZMod.stdAddChar := by
  have hf : χ.conductor ∣ N / Int.gcd 1 N := by
    rw [Int.gcd_one_left, Nat.div_one]; exact χ.conductor_dvd_level
  have h := gaussSum_mulShift_stdAddChar_intCast_of_dvd χ 1 hf
  rw [Int.cast_one, AddChar.mulShift_one, Int.gcd_one_left, Nat.div_one,
    Nat.div_self (Nat.totient_pos.mpr (NeZero.pos N))] at h
  simpa only [Nat.cast_one, one_mul, Int.ediv_one, Int.cast_one, map_one, mul_one] using h

/-- **Nonvanishing criterion for unshifted Dirichlet Gauss sums**: $g(\chi) \neq 0$ if and only if
$N / f(\chi)$ is squarefree and coprime to $f(\chi)$. -/
theorem gaussSum_stdAddChar_ne_zero_iff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gaussSum χ ZMod.stdAddChar ≠ 0 ↔
      Squarefree (N / χ.conductor) ∧ (N / χ.conductor).Coprime χ.conductor := by
  have hg_ne : gaussSum χ.primitiveCharacter ZMod.stdAddChar ≠ 0 :=
    gaussSum_ne_zero_of_isPrimitive χ.primitiveCharacter_isPrimitive
      (ZMod.isPrimitive_stdAddChar χ.conductor)
  rw [gaussSum_stdAddChar_eq_moebius_mul_primitiveCharacter, mul_ne_zero_iff, mul_ne_zero_iff,
    Int.cast_ne_zero, ArithmeticFunction.moebius_ne_zero_iff_squarefree,
    MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hg_ne⟩⟩

/-- **Vanishing criterion for unshifted Dirichlet Gauss sums**: $g(\chi) = 0$ if and only if
$N / f(\chi)$ is not squarefree or not coprime to $f(\chi)$. -/
theorem gaussSum_stdAddChar_eq_zero_iff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gaussSum χ ZMod.stdAddChar = 0 ↔
      ¬ Squarefree (N / χ.conductor) ∨ ¬ (N / χ.conductor).Coprime χ.conductor := by
  rw [← not_iff_not, ← ne_eq, gaussSum_stdAddChar_ne_zero_iff]
  push Not; rfl

private lemma norm_moebius_of_squarefree {q : ℕ} (hq : Squarefree q) : ‖(μ q : ℂ)‖ = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hq, Int.cast_pow, Int.cast_neg, Int.cast_one,
    norm_pow, norm_neg, norm_one, one_pow]

private lemma norm_apply_of_coprime {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) {k : ℕ}
    (hk : k.Coprime M) : ‖ψ k‖ = 1 := by
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime k hk
  have hu_eq : (u : ZMod M) = k := ZMod.coe_unitOfCoprime k hk
  have hpow : (ψ k) ^ Fintype.card (ZMod M)ˣ = 1 := by
    rw [← hu_eq, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero

/-- Whenever $g(\chi) \neq 0$, the Euclidean norm of $g(\chi)$ equals $\sqrt{f(\chi)}$. -/
theorem norm_gaussSum_stdAddChar_of_ne_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (h : gaussSum χ ZMod.stdAddChar ≠ 0) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt χ.conductor := by
  obtain ⟨hsq, hcop⟩ := (gaussSum_stdAddChar_ne_zero_iff χ).mp h
  rw [gaussSum_stdAddChar_eq_moebius_mul_primitiveCharacter, norm_mul, norm_mul,
    norm_moebius_of_squarefree hsq, norm_apply_of_coprime χ.primitiveCharacter hcop,
    χ.primitiveCharacter_isPrimitive.norm_gaussSum (ZMod.isPrimitive_stdAddChar χ.conductor),
    one_mul, one_mul]

/-- When $N / f(\chi)$ is squarefree and coprime to $f(\chi)$,
$\lvert g(\chi) \rvert = \sqrt{f(\chi)}$. -/
theorem norm_gaussSum_stdAddChar_of_squarefree_of_coprime {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hsq : Squarefree (N / χ.conductor))
    (hcop : (N / χ.conductor).Coprime χ.conductor) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt χ.conductor :=
  norm_gaussSum_stdAddChar_of_ne_zero ((gaussSum_stdAddChar_ne_zero_iff χ).mpr ⟨hsq, hcop⟩)

/-- **Unconditional norm formula for unshifted Dirichlet Gauss sums**:
$\lvert g(\chi) \rvert = \sqrt{f(\chi)}$ when $N / f(\chi)$ is squarefree and coprime to $f(\chi)$,
and $0$ otherwise. -/
theorem norm_gaussSum_stdAddChar_eq_ite {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ‖gaussSum χ ZMod.stdAddChar‖ =
      if Squarefree (N / χ.conductor) ∧ (N / χ.conductor).Coprime χ.conductor then
        Real.sqrt χ.conductor
      else 0 := by
  by_cases h : Squarefree (N / χ.conductor) ∧ (N / χ.conductor).Coprime χ.conductor
  · rw [ite_eq_left h, norm_gaussSum_stdAddChar_of_squarefree_of_coprime h.1 h.2]
  · have hz : gaussSum χ ZMod.stdAddChar = 0 := by
      by_contra hne; exact h ((gaussSum_stdAddChar_ne_zero_iff χ).mp hne)
    rw [ite_eq_right h, hz, norm_zero]

/-! #### Explicit composite-modulus imprimitive witnesses (`N = 12` and `N = 8`) -/

private def quadCharFourInt : DirichletCharacter ℤ 4 where
  toFun x := if x = 1 then 1 else if x = 3 then -1 else 0
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' := by decide

private noncomputable def quadCharFour : DirichletCharacter ℂ 4 :=
  quadCharFourInt.ringHomComp (Int.castRingHom ℂ)

private lemma conductor_quadCharFour : quadCharFour.conductor = 4 := by
  rw [quadCharFour, conductor_ringHomComp _ _ Int.cast_injective]
  exact conductor_eq_four_of_apply_one_ne_apply_three quadCharFourInt (by decide)

private lemma quadCharFour_ne_one : quadCharFour ≠ 1 := by
  rw [ne_eq, eq_one_iff_conductor_eq_one, conductor_quadCharFour]; decide

private noncomputable def quadCharTwelve : DirichletCharacter ℂ 12 :=
  changeLevel (by decide : 4 ∣ 12) quadCharFour

private lemma conductor_quadCharTwelve : quadCharTwelve.conductor = 4 := by
  rw [quadCharTwelve, conductor_changeLevel, conductor_quadCharFour]

private lemma not_isPrimitive_quadCharTwelve : ¬ quadCharTwelve.IsPrimitive := by
  rw [isPrimitive_def, conductor_quadCharTwelve]; decide

/-- Composite non-vacuity witness at $N = 12$: the imprimitive character modulo $12$ induced from
the primitive quadratic character modulo $4$ has $12 / 4 = 3$ squarefree and coprime to $4$, so its
unshifted Gauss sum is nonzero of Euclidean norm $\sqrt{4} = 2$. -/
theorem exists_imprimitive_twelve_gaussSum_ne_zero :
    ∃ χ : DirichletCharacter ℂ 12,
      ¬ χ.IsPrimitive ∧ gaussSum χ ZMod.stdAddChar ≠ 0 ∧ ‖gaussSum χ ZMod.stdAddChar‖ = 2 := by
  have hsq : Squarefree (12 / quadCharTwelve.conductor) := by
    rw [conductor_quadCharTwelve]; exact Nat.prime_three.squarefree
  have hcop : (12 / quadCharTwelve.conductor).Coprime quadCharTwelve.conductor := by
    rw [conductor_quadCharTwelve]; decide
  have hne := (gaussSum_stdAddChar_ne_zero_iff quadCharTwelve).mpr ⟨hsq, hcop⟩
  refine ⟨quadCharTwelve, not_isPrimitive_quadCharTwelve, hne, ?_⟩
  rw [norm_gaussSum_stdAddChar_of_ne_zero hne, conductor_quadCharTwelve, Nat.cast_ofNat,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Composite non-vacuity witness at $N = 8$: the nonprincipal imprimitive character modulo $8$
induced from the primitive quadratic character modulo $4$ has $\gcd(8 / 4, 4) = 2 > 1$, so its
unshifted Gauss sum vanishes. -/
theorem exists_imprimitive_eight_gaussSum_eq_zero :
    ∃ χ : DirichletCharacter ℂ 8,
      ¬ χ.IsPrimitive ∧ χ ≠ 1 ∧ gaussSum χ ZMod.stdAddChar = 0 := by
  let χ : DirichletCharacter ℂ 8 := changeLevel (by decide : 4 ∣ 8) quadCharFour
  have hcond : χ.conductor = 4 := by rw [conductor_changeLevel, conductor_quadCharFour]
  refine ⟨χ, by rw [isPrimitive_def, hcond]; decide,
    (changeLevel_eq_one_iff _).not.mpr quadCharFour_ne_one, ?_⟩
  rw [gaussSum_stdAddChar_eq_zero_iff, hcond]; exact Or.inr (by decide)

/-- Composite non-vacuity witness for shifted Gauss sums at $N = 12$: for the nonprincipal
imprimitive character modulo $12$ of conductor $4$, the shifted Gauss sum vanishes at the non-unit
shift $a = 2$ ($4 \nmid 12 / \gcd(2, 12) = 6$) and is nonzero at the non-unit shift $a = 3$
($4 \mid 12 / \gcd(3, 12) = 4$). -/
theorem exists_imprimitive_twelve_mulShift_gaussSum_zero_and_ne_zero :
    ∃ χ : DirichletCharacter ℂ 12,
      ¬ χ.IsPrimitive ∧ χ ≠ 1 ∧
        (∃ a : ZMod 12, ¬ IsUnit a ∧ gaussSum χ (ZMod.stdAddChar.mulShift a) = 0) ∧
        (∃ a : ZMod 12, ¬ IsUnit a ∧ gaussSum χ (ZMod.stdAddChar.mulShift a) ≠ 0) := by
  have hz : gaussSum quadCharTwelve (ZMod.stdAddChar.mulShift ((2 : ℕ) : ZMod 12)) = 0 :=
    gaussSum_mulShift_stdAddChar_natCast_eq_zero_of_not_dvd quadCharTwelve 2
      (by rw [conductor_quadCharTwelve]; decide)
  have hnz : gaussSum quadCharTwelve (ZMod.stdAddChar.mulShift ((3 : ℕ) : ZMod 12)) ≠ 0 := by
    have hf3 : quadCharTwelve.conductor ∣ 12 / Nat.gcd 3 12 := by
      rw [conductor_quadCharTwelve]; decide
    have hdiv4 : 4 / quadCharTwelve.conductor = 1 := by rw [conductor_quadCharTwelve]
    rw [gaussSum_mulShift_stdAddChar_natCast_of_dvd quadCharTwelve 3 hf3,
      show Nat.gcd 3 12 = 3 by decide, show 12 / 3 = 4 by decide, show 3 / 3 = 1 by decide,
      show (12 : ℕ).totient = 4 by decide, show (4 : ℕ).totient = 2 by decide,
      show 4 / 2 = 2 by decide, hdiv4, ArithmeticFunction.moebius_apply_one, Int.cast_one,
      Nat.cast_one, map_one, map_one]
    simpa using gaussSum_ne_zero_of_isPrimitive quadCharTwelve.primitiveCharacter_isPrimitive
      (ZMod.isPrimitive_stdAddChar quadCharTwelve.conductor)
  exact ⟨quadCharTwelve, not_isPrimitive_quadCharTwelve,
    (changeLevel_eq_one_iff _).not.mpr quadCharFour_ne_one,
    ⟨2, by decide, hz⟩, ⟨3, by decide, hnz⟩⟩

end UnshiftedImprimitive

end DirichletCharacter
