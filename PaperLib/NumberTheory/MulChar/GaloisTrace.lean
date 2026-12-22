module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.NumberTheory.MulChar.Galois.Orbit

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Galois Traces of Multiplicative Characters, Hölder–Möbius Formulas, and Orbit Orthogonality

This module develops primitive-root coprime power sums and the arithmetic and $\ell^2$ theory of
`MulChar.galoisOrbit` and `MulChar.galoisTrace` (`TauCeti.NumberTheory.MulChar.GaloisOrbit`) over
arbitrary integral domains without fixing an ambient cyclotomic field:

1. **Primitive-root coprime power sums**: for $m \ge 1$, a primitive $m$-th root $\zeta$
   in an integral domain $R$, and $k \in \mathbb{N}$, divisor partitioning and Möbius inversion give
   the Kluyver–Ramanujan formula $\sum_{0 \le r < m,\, \gcd(r, m)=1} \zeta^{k r} =
   \sum_{d \mid \gcd(k, m)} d\,\mu(m/d)$ and Hölder's evaluation
   $\mu(m/\gcd(k, m))\,(\varphi(m)/\varphi(m/\gcd(k, m)))$.
2. **Hölder–Möbius unit evaluation and rational integrality**: for $\chi \in \mathcal{X}(M, R)$
   with finite $M^\times$ and domain $R$, $\mathrm{Tr}_{\mathrm{Gal}}(\chi)$ vanishes outside
   $M^\times$
   and evaluates at $u \in M^\times$ ($d_u = \mathrm{ord}(\chi(u)) \mid \mathrm{ord}(\chi)$) to
   $\mu(d_u)\,(\varphi(\mathrm{ord}(\chi))/\varphi(d_u))$, lifting canonically to
   `MulChar.intGaloisTrace` in $\mathbb{Z}$.
3. **Inversion symmetry, row sums, and orbit orthogonality**: Galois traces are invariant under
   $\chi \mapsto \chi^{-1}$ and $u \mapsto u^{-1}$, have row sum $|M^\times|\,\mathbf{1}_{\chi=1}$,
   and satisfy
   $\sum_{x \in M} \mathrm{Tr}_{\mathrm{Gal}}(\chi)(x)\,\mathrm{Tr}_{\mathrm{Gal}}(\psi)(x)
   = \varphi(\mathrm{ord}(\chi))\,|M^\times|\,\mathbf{1}_{\psi \in \mathcal{O}(\chi)}$.

## Main declarations

* `IsPrimitiveRoot.sum_divisors_coprime_pow_eq_sum_range`, `IsPrimitiveRoot.sum_range_pow_eq_ite`,
  `IsPrimitiveRoot.sum_coprime_pow_eq_sum_divisors_moebius`,
  `IsPrimitiveRoot.sum_coprime_pow_eq_moebius`, `IsPrimitiveRoot.sum_primitiveRoots_eq_moebius`,
  `IsPrimitiveRoot.totient_div_gcd_dvd_totient`, `IsPrimitiveRoot.sum_coprime_pow_eq_holder`:
  primitive-root divisor partition, Kluyver–Ramanujan formula, Möbius primitive-root sum, and Hölder
  evaluation.
* `MulChar.galoisOrbit_one`, `MulChar.galoisTrace_of_not_isUnit`, `MulChar.galoisTrace_one_char`,
  `MulChar.galoisTrace_eq_sum_coprime`, `MulChar.orderOf_apply_unit_dvd_orderOf`,
  `MulChar.galoisTrace_unit_eq_holder`, `MulChar.galoisTrace_unit_eq_sum_divisors`,
  `MulChar.galoisTrace_of_isPrimitiveRoot`, `MulChar.galoisTrace_of_apply_eq_one`,
  `MulChar.galoisTrace_eq_zero_of_not_squarefree`: orbit/trace unit formulas and specializations.
* `MulChar.intGaloisTrace`, `MulChar.intGaloisTrace_def`, `MulChar.intGaloisTrace_unit`,
  `MulChar.intCast_intGaloisTrace`, `MulChar.galoisTrace_mem_range_intCast`: canonical integer
  Galois trace and universal rational integrality.
* `MulChar.galoisOrbit_inv`, `MulChar.galoisTrace_inv`, `MulChar.galoisTrace_unit_inv`,
  `MulChar.sum_galoisTrace_eq_ite`, `MulChar.sum_galoisTrace_mul_of_notMem`,
  `MulChar.sum_galoisTrace_mul_of_mem`, `MulChar.sum_galoisTrace_mul_eq_ite`,
  `MulChar.sum_galoisTrace_sq`, `MulChar.sum_intGaloisTrace_mul`,
  `MulChar.sum_norm_galoisTrace_sq`,
  `MulChar.zmodFiveQuarticChar`, `MulChar.exists_zmod_five_intGaloisTrace_pos_neg_zero`: inversion
  symmetry, row sums, second-moment orbit orthogonality, and `ZMod 5` quartic character witness.

## References

* Shai Haran, *Meditations on the Farey Fractal*, arXiv:2105.14537 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open scoped ArithmeticFunction.Moebius

/-! ### 1. Primitive-Root Coprime Power Sums, Kluyver–Ramanujan Formula, and Hölder Evaluation -/

namespace IsPrimitiveRoot

private def dvdNatIdArithFun (k : ℕ) : ArithmeticFunction ℤ where
  toFun d := if d = 0 then 0 else if d ∣ k then (d : ℤ) else 0
  map_zero' := rfl

private lemma isMultiplicative_dvdNatIdArithFun (k : ℕ) :
    (dvdNatIdArithFun k).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [dvdNatIdArithFun], fun {a b} ha hb hab ↦ ?_⟩
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  have hdvd : a * b ∣ k ↔ a ∣ k ∧ b ∣ k :=
    ⟨fun h ↦ ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩,
      fun ⟨hak, hbk⟩ ↦ hab.mul_dvd_of_dvd_of_dvd hak hbk⟩
  simp only [dvdNatIdArithFun, ArithmeticFunction.coe_mk, ite_eq_right ha, ite_eq_right hb,
    ite_eq_right hab0, hdvd]
  by_cases hak : a ∣ k <;> by_cases hbk : b ∣ k <;> simp [hak, hbk, Nat.cast_mul]

private lemma filter_divisors_dvd {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    m.divisors.filter (· ∣ k) = (k.gcd m).divisors := by
  have hgcd_ne : k.gcd m ≠ 0 := Nat.gcd_ne_zero_right hm
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hm, hgcd_ne, ne_eq,
    not_false_eq_true, and_true]
  tauto

private def kluyverArithFun (k : ℕ) : ArithmeticFunction ℤ where
  toFun m := ∑ d ∈ (k.gcd m).divisors, (d : ℤ) * μ (m / d)
  map_zero' := by simp

private lemma kluyverArithFun_eq_mul_moebius (k : ℕ) :
    kluyverArithFun k = dvdNatIdArithFun k * μ := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [kluyverArithFun]
  · simp only [kluyverArithFun, ArithmeticFunction.coe_mk, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun x y ↦ dvdNatIdArithFun k x * μ y),
      ← filter_divisors_dvd hm k]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    by_cases hdk : d ∣ k <;> simp [dvdNatIdArithFun, hd0, hdk]

private lemma isMultiplicative_kluyverArithFun (k : ℕ) :
    (kluyverArithFun k).IsMultiplicative := by
  rw [kluyverArithFun_eq_mul_moebius]
  exact (isMultiplicative_dvdNatIdArithFun k).mul ArithmeticFunction.isMultiplicative_moebius

private def holderNatArithFun (k : ℕ) : ArithmeticFunction ℤ where
  toFun m := if m = 0 then 0 else μ (m / k.gcd m) * ((m.totient / (m / k.gcd m).totient : ℕ) : ℤ)
  map_zero' := rfl

private lemma isMultiplicative_holderNatArithFun (k : ℕ) :
    (holderNatArithFun k).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [holderNatArithFun], fun {a b} ha hb hab ↦ ?_⟩
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  have hga : k.gcd a ∣ a := Nat.gcd_dvd_right k a
  have hgb : k.gcd b ∣ b := Nat.gcd_dvd_right k b
  set a' := a / k.gcd a
  set b' := b / k.gcd b
  have ha'_dvd : a' ∣ a := Nat.div_dvd_of_dvd hga
  have hb'_dvd : b' ∣ b := Nat.div_dvd_of_dvd hgb
  have hdiv_mul : (a * b) / k.gcd (a * b) = a' * b' := by
    rw [hab.gcd_mul k, Nat.div_mul_div_comm hga hgb]
  have hcop' : a'.Coprime b' := hab.of_dvd ha'_dvd hb'_dvd
  have hmu : μ (a' * b') = μ a' * μ b' :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop'
  have hphi : (a * b).totient / (a' * b').totient =
      (a.totient / a'.totient) * (b.totient / b'.totient) := by
    rw [Nat.totient_mul hab, Nat.totient_mul hcop',
      Nat.div_mul_div_comm (Nat.totient_dvd_of_dvd ha'_dvd) (Nat.totient_dvd_of_dvd hb'_dvd)]
  dsimp only [holderNatArithFun, ArithmeticFunction.coe_mk]
  rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hab0, hdiv_mul, hmu, hphi]
  push_cast
  ring

private lemma kluyverArithFun_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    kluyverArithFun k (p ^ e) = holderNatArithFun k (p ^ e) := by
  rcases eq_or_ne e 0 with rfl | he0
  · simp [(isMultiplicative_kluyverArithFun k).map_one,
      (isMultiplicative_holderNatArithFun k).map_one]
  have he_pos : 0 < e := Nat.pos_of_ne_zero he0
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  obtain ⟨r, hr_le, hgcd_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right k (p ^ e))
  have hlhs : kluyverArithFun k (p ^ e) =
      ∑ j ∈ Finset.range (r + 1), (p ^ j : ℤ) * μ (p ^ (e - j)) := by
    simp only [kluyverArithFun, ArithmeticFunction.coe_mk, hgcd_eq, Nat.sum_divisors_prime_pow hp]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ e := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hr_le
    rw [Nat.pow_div hj_le hp.pos, Nat.cast_pow]
  have hrhs : holderNatArithFun k (p ^ e) =
      μ (p ^ (e - r)) * (((p ^ e).totient / (p ^ (e - r)).totient : ℕ) : ℤ) := by
    simp only [holderNatArithFun, ArithmeticFunction.coe_mk, ite_eq_right hpe_ne, hgcd_eq,
      Nat.pow_div hr_le hp.pos]
  rw [hlhs, hrhs]
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rcases Nat.lt_or_eq_of_le hr_le with hr_lt | rfl
  · have hr1_le : r + 1 ≤ e := hr_lt
    rcases Nat.lt_or_eq_of_le hr1_le with hr_lt2 | he_eq
    · rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
        zero_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
        mul_zero]
    · subst he_eq
      rw [Finset.sum_range_succ, Finset.sum_eq_zero]
      · rw [Nat.add_sub_cancel_left, pow_one, ArithmeticFunction.moebius_apply_prime hp,
          Nat.totient_prime_pow_succ hp r, Nat.totient_prime hp, Nat.mul_div_left _ hp1_pos,
          zero_add]
        push_cast
        ring
      · intro j hj
        have hj_lt : j < r := Finset.mem_range.mp hj
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
          mul_zero]
  · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, (Nat.sub_add_cancel he_pos).symm⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [Nat.sub_self, Nat.add_sub_cancel_left, pow_zero, pow_one,
        ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
        Nat.totient_one, Nat.div_one, Nat.totient_prime_pow_succ hp t, zero_add]
      have hle : 1 ≤ p := hp.pos
      zify [hle]
      ring
    · intro j hj
      have hj_lt : j < t := Finset.mem_range.mp hj
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
        mul_zero]

private lemma sum_divisors_moebius_eq_holder_int {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (∑ d ∈ (k.gcd m).divisors, (d : ℤ) * μ (m / d)) =
      μ (m / k.gcd m) * ((m.totient / (m / k.gcd m).totient : ℕ) : ℤ) := by
  have heq : kluyverArithFun k = holderNatArithFun k :=
    (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      (kluyverArithFun k) (isMultiplicative_kluyverArithFun k)
      (holderNatArithFun k) (isMultiplicative_holderNatArithFun k)).mpr
      fun p e hp ↦ kluyverArithFun_prime_pow k hp e
  simpa only [kluyverArithFun, holderNatArithFun, ArithmeticFunction.coe_mk,
    ite_eq_right hm.ne'] using congrArg (fun f : ArithmeticFunction ℤ ↦ f m) heq

/-- For every `m, k : ℕ`, `φ(m / gcd(k, m))` divides `φ(m)` in `ℕ`. -/
theorem totient_div_gcd_dvd_totient (m k : ℕ) : (m / k.gcd m).totient ∣ m.totient :=
  Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k m))

section Semiring

variable {R : Type*} [Semiring R] {m : ℕ}

/-- Partitioning `{0, ..., m - 1}` according to `gcd(r, m) = m / d` decomposes the complete power
sum `∑ r ∈ range m, ζ ^ (k * r)` across divisors `d ∣ m` and coprime residues `0 ≤ j < d`. -/
theorem sum_divisors_coprime_pow_eq_sum_range (hm : 0 < m) (ζ : R) (k : ℕ) :
    ∑ d ∈ m.divisors, ∑ j ∈ (Finset.range d).filter (·.Coprime d), (ζ ^ (m / d)) ^ (k * j) =
      ∑ r ∈ Finset.range m, ζ ^ (k * r) := by
  have hsigma :
      ∑ d ∈ m.divisors, ∑ j ∈ (Finset.range d).filter (·.Coprime d), (ζ ^ (m / d)) ^ (k * j) =
        ∑ p ∈ m.divisors.sigma (fun d ↦ (Finset.range d).filter (·.Coprime d)),
          (ζ ^ (m / p.1)) ^ (k * p.2) := by
    conv_rhs => rw [Finset.sum_sigma]
  rw [hsigma]
  refine Finset.sum_nbij' (fun p ↦ (m / p.1) * p.2)
    (fun r ↦ ⟨m / r.gcd m, r / r.gcd m⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, j⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hp
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.1.1 hm
    have hL_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hp.1.1) hd_pos
    rw [Finset.mem_range]
    calc (m / d) * j < (m / d) * d := Nat.mul_lt_mul_of_pos_left hp.2.1 hL_pos
      _ = m := Nat.div_mul_cancel hp.1.1
  · intro r hr
    rw [Finset.mem_range] at hr
    have hg_pos : 0 < r.gcd m := Nat.gcd_pos_of_pos_right r hm
    have hg_dvd_r : r.gcd m ∣ r := Nat.gcd_dvd_left r m
    have hg_dvd_m : r.gcd m ∣ m := Nat.gcd_dvd_right r m
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨Nat.div_dvd_of_dvd hg_dvd_m, hm.ne'⟩, ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hg_pos]
      simpa [Nat.div_mul_cancel hg_dvd_m] using hr
    · rw [Nat.Coprime, Nat.gcd_div hg_dvd_r hg_dvd_m, Nat.div_self hg_pos]
  · rintro ⟨d, j⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hp
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.1.1 hm
    have hL_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hp.1.1) hd_pos
    have hgcd : ((m / d) * j).gcd m = m / d := by
      calc ((m / d) * j).gcd m
          = ((m / d) * j).gcd ((m / d) * d) := by rw [Nat.div_mul_cancel hp.1.1]
        _ = m / d := by rw [Nat.gcd_mul_left, hp.2.2.gcd_eq_one, mul_one]
    exact Sigma.mk.inj_iff.mpr ⟨by rw [hgcd, Nat.div_div_self hp.1.1 hm.ne'],
      heq_of_eq (by rw [hgcd, Nat.mul_div_cancel_left j hL_pos])⟩
  · intro r _
    rw [Nat.div_div_self (Nat.gcd_dvd_right r m) hm.ne',
      Nat.mul_div_cancel' (Nat.gcd_dvd_left r m)]
  · rintro ⟨d, j⟩ _
    rw [← pow_mul]
    congr 1
    ring

end Semiring

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} {ζ : R}

/-- Over an integral domain `R`, the full geometric power sum `∑ r ∈ range m, ζ ^ (k * r)` of a
primitive `m`-th root of unity (`m > 0`) equals `m` if `m ∣ k` and `0` otherwise. -/
theorem sum_range_pow_eq_ite (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (k : ℕ) :
    ∑ r ∈ Finset.range m, ζ ^ (k * r) = if m ∣ k then (m : R) else 0 := by
  by_cases hmk : m ∣ k
  · rw [ite_eq_left hmk]
    have hpow : ζ ^ k = 1 := (hζ.pow_eq_one_iff_dvd k).mpr hmk
    have hcongr : ∑ r ∈ Finset.range m, ζ ^ (k * r) = ∑ _ ∈ Finset.range m, (1 : R) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [pow_mul, hpow, one_pow]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_one]
  · rw [ite_eq_right hmk]
    have hg_pos : 0 < k.gcd m := Nat.gcd_pos_of_pos_right k hm
    have hg_dvd_k : k.gcd m ∣ k := Nat.gcd_dvd_left k m
    have hg_dvd_m : k.gcd m ∣ m := Nat.gcd_dvd_right k m
    have hd_pos : 0 < m / k.gcd m := Nat.div_pos (Nat.le_of_dvd hm hg_dvd_m) hg_pos
    have hd_gt_one : 1 < m / k.gcd m := by
      by_contra hle
      have hd1 : m / k.gcd m = 1 := by omega
      have hgm : k.gcd m = m := by
        have hmul := Nat.div_mul_cancel hg_dvd_m
        rw [hd1, one_mul] at hmul
        exact hmul
      exact hmk (hgm ▸ hg_dvd_k)
    have hprim_g : IsPrimitiveRoot (ζ ^ k.gcd m) (m / k.gcd m) :=
      hζ.pow hm (Nat.mul_div_cancel' hg_dvd_m).symm
    have hcop : (k / k.gcd m).Coprime (m / k.gcd m) := by
      rw [Nat.Coprime, Nat.gcd_div hg_dvd_k hg_dvd_m, Nat.div_self hg_pos]
    have hprim_k : IsPrimitiveRoot (ζ ^ k) (m / k.gcd m) := by
      have hk_eq : ζ ^ k = (ζ ^ k.gcd m) ^ (k / k.gcd m) := by
        rw [← pow_mul, Nat.mul_div_cancel' hg_dvd_k]
      exact hk_eq ▸ hprim_g.pow_of_coprime _ hcop
    have hcongr : ∑ r ∈ Finset.range m, ζ ^ (k * r) =
        ∑ r ∈ Finset.range ((m / k.gcd m) * k.gcd m), (ζ ^ k) ^ r := by
      rw [Nat.div_mul_cancel hg_dvd_m]
      exact Finset.sum_congr rfl fun r _ ↦ pow_mul ζ k r
    rw [hcongr]
    have hgeom : ∀ t : ℕ, ∑ r ∈ Finset.range ((m / k.gcd m) * t), (ζ ^ k) ^ r = 0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
        have hfactor : ∑ x ∈ Finset.range (m / k.gcd m), (ζ ^ k) ^ ((m / k.gcd m) * t + x) =
            (ζ ^ k) ^ ((m / k.gcd m) * t) * ∑ x ∈ Finset.range (m / k.gcd m), (ζ ^ k) ^ x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ pow_add _ _ _
        rw [hfactor, hprim_k.geom_sum_eq_zero hd_gt_one, mul_zero]
    exact hgeom (k.gcd m)

/-- **Kluyver–Ramanujan divisor formula** for coprime power sums of a primitive `m`-th root of unity
(`m > 0`) in any integral domain `R`:
`∑_{0 ≤ r < m, gcd(r, m) = 1} ζ ^ (k * r) = ∑_{d ∣ gcd(k, m)} d * μ(m / d)`. -/
theorem sum_coprime_pow_eq_sum_divisors_moebius (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (k : ℕ) :
    ∑ r ∈ (Finset.range m).filter (·.Coprime m), ζ ^ (k * r) =
      ∑ d ∈ (k.gcd m).divisors, (d : R) * (μ (m / d) : R) := by
  classical
  let f : ℕ → R := fun d ↦ ∑ j ∈ (Finset.range d).filter (·.Coprime d), (ζ ^ (m / d)) ^ (k * j)
  let g : ℕ → R := fun d ↦ if d ∣ k then (d : R) else 0
  have hs : ∀ a b : ℕ, a ∣ b → b ∈ {n : ℕ | n ∣ m} → a ∈ {n : ℕ | n ∣ m} :=
    fun _ _ hab hbm ↦ hab.trans hbm
  have hfg : ∀ n > 0, n ∈ {n : ℕ | n ∣ m} → ∑ c ∈ n.divisors, f c = g n := by
    intro n hn hnm
    have hprim_n : IsPrimitiveRoot (ζ ^ (m / n)) n :=
      hζ.pow hm (Nat.div_mul_cancel hnm).symm
    have hcongr : ∑ c ∈ n.divisors, f c =
        ∑ c ∈ n.divisors, ∑ j ∈ (Finset.range c).filter (·.Coprime c),
          ((ζ ^ (m / n)) ^ (n / c)) ^ (k * j) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcn : c ∣ n := Nat.dvd_of_mem_divisors hc
      have hpow : (ζ ^ (m / n)) ^ (n / c) = ζ ^ (m / c) := by
        rw [← pow_mul, ← Nat.mul_div_assoc (m / n) hcn, Nat.div_mul_cancel hnm]
      dsimp only [f]
      simp_rw [hpow]
    rw [hcongr, sum_divisors_coprime_pow_eq_sum_range hn (ζ ^ (m / n)) k,
      sum_range_pow_eq_ite hn hprim_n k]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on {n : ℕ | n ∣ m} hs).mp
    hfg m hm dvd_rfl
  have hfm : f m = ∑ r ∈ (Finset.range m).filter (·.Coprime m), ζ ^ (k * r) := by
    dsimp only [f]
    rw [Nat.div_self hm, pow_one]
  rw [hfm, Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (μ x : R) * g y)] at hinv
  rw [← hinv, ← filter_divisors_dvd hm.ne' k, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hd : d ∣ k <;> simp [g, hd, mul_comm]

/-- When `gcd(k, m) = 1` and `m > 0`, the coprime power sum of a primitive `m`-th root of unity `ζ`
evaluates to `μ(m)`. -/
theorem sum_coprime_pow_eq_moebius_of_coprime (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    {k : ℕ} (hk : k.Coprime m) :
    ∑ r ∈ (Finset.range m).filter (·.Coprime m), ζ ^ (k * r) = μ m := by
  rw [sum_coprime_pow_eq_sum_divisors_moebius hm hζ k, hk.gcd_eq_one, Nat.divisors_one,
    Finset.sum_singleton, Nat.cast_one, one_mul, Nat.div_one]

/-- The sum of the primitive `m`-th powers `ζ ^ r` (`0 ≤ r < m`, `gcd(r, m) = 1`) of a primitive
`m`-th root of unity (`m > 0`) in an integral domain equals `μ(m)`. -/
theorem sum_coprime_pow_eq_moebius (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∑ r ∈ (Finset.range m).filter (·.Coprime m), ζ ^ r = μ m := by
  simpa only [one_mul] using
    sum_coprime_pow_eq_moebius_of_coprime hm hζ (Nat.coprime_one_left m)

/-- Over an integral domain `R` containing a primitive `m`-th root of unity (`m > 0`), the sum of
all primitive `m`-th roots of unity `primitiveRoots m R` equals `μ(m)`. -/
theorem sum_primitiveRoots_eq_moebius (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∑ ω ∈ primitiveRoots m R, ω = μ m := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [← sum_coprime_pow_eq_moebius hm hζ]
  symm
  refine Finset.sum_bij (fun r _ ↦ ζ ^ r) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    exact (mem_primitiveRoots hm).mpr (hζ.pow_of_coprime r hr.2)
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    exact hζ.pow_inj hr₁.1 hr₂.1 heq
  · intro ω hω
    obtain ⟨r, hrm, hcop, rfl⟩ := hζ.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hm).mp hω)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm, hcop⟩, rfl⟩

/-- **Hölder's formula** for coprime power sums of a primitive `m`-th root of unity (`m > 0`) in any
integral domain `R`: with `d' = m / gcd(k, m)`,
`∑_{0 ≤ r < m, gcd(r, m) = 1} ζ ^ (k * r) = μ(d') * (φ(m) / φ(d'))`. -/
theorem sum_coprime_pow_eq_holder (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (k : ℕ) :
    ∑ r ∈ (Finset.range m).filter (·.Coprime m), ζ ^ (k * r) =
      (μ (m / k.gcd m) : R) * ((m.totient / (m / k.gcd m).totient : ℕ) : R) := by
  rw [sum_coprime_pow_eq_sum_divisors_moebius hm hζ k]
  have hint := congrArg ((↑) : ℤ → R) (sum_divisors_moebius_eq_holder_int hm k)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hint

end IsDomain

end IsPrimitiveRoot

/-! ### 2. Closed-Form Hölder–Möbius Evaluation and Rational Integrality of `MulChar.galoisTrace` -/

namespace MulChar

section OrbitBasic

variable {M R : Type*} [CommMonoid M]

section CommMonoidWithZero

variable [CommMonoidWithZero R]

/-- The Galois orbit of the trivial multiplicative character `1` is the singleton `{1}`. -/
@[simp, grind =]
theorem galoisOrbit_one : (1 : MulChar M R).galoisOrbit = {1} := by
  ext ψ
  simp [mem_galoisOrbit_iff]

/-- Taking the inverse preserves the Galois orbit: `χ⁻¹.galoisOrbit = χ.galoisOrbit`. -/
@[simp, grind =]
theorem galoisOrbit_inv (χ : MulChar M R) : χ⁻¹.galoisOrbit = χ.galoisOrbit :=
  galoisOrbit_eq_galoisOrbit_iff.mpr χ.inv_mem_galoisOrbit

/-- For every unit `u : Mˣ`, the multiplicative order `orderOf (χ u)` divides `orderOf χ`. -/
theorem orderOf_apply_unit_dvd_orderOf (χ : MulChar M R) (u : Mˣ) :
    orderOf (χ u) ∣ orderOf χ := by
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [← pow_apply_coe, pow_orderOf_eq_one, one_apply_coe]

/-- When `Mˣ` is finite, every unit value `χ u` has strictly positive multiplicative order. -/
theorem orderOf_apply_unit_pos [Finite Mˣ] (χ : MulChar M R) (u : Mˣ) : 0 < orderOf (χ u) :=
  Nat.pos_of_dvd_of_pos (χ.orderOf_apply_unit_dvd_orderOf u) χ.orderOf_pos

/-- For every unit `u : Mˣ`, `φ(orderOf (χ u))` divides `φ(orderOf χ)` in `ℕ`. -/
theorem totient_orderOf_apply_unit_dvd (χ : MulChar M R) (u : Mˣ) :
    (orderOf (χ u)).totient ∣ (orderOf χ).totient :=
  Nat.totient_dvd_of_dvd (χ.orderOf_apply_unit_dvd_orderOf u)

/-- Canonical **integer-valued Galois trace** $\mathrm{Tr}_{\mathrm{Gal}}^{\mathbb{Z}}(\chi) : M \to
\mathbb{Z}$, equal to `0` outside `Mˣ` and `μ(orderOf (χ x)) * (φ(orderOf χ) / φ(orderOf (χ x)))`
on units `x`. Its image in `R` coincides universally with `χ.galoisTrace x` over domains. -/
noncomputable def intGaloisTrace (χ : MulChar M R) (x : M) : ℤ :=
  have := Classical.propDecidable (IsUnit x)
  if IsUnit x then
    μ (orderOf (χ x)) * (((orderOf χ).totient / (orderOf (χ x)).totient : ℕ) : ℤ)
  else 0

/-- Unfolds `MulChar.intGaloisTrace` into its unit-indicator Hölder–Möbius expression. -/
theorem intGaloisTrace_def [DecidablePred (IsUnit : M → Prop)] (χ : MulChar M R) (x : M) :
    χ.intGaloisTrace x =
      if IsUnit x then
        μ (orderOf (χ x)) * (((orderOf χ).totient / (orderOf (χ x)).totient : ℕ) : ℤ)
      else 0 := by
  dsimp only [intGaloisTrace]
  split_ifs <;> rfl

/-- `MulChar.intGaloisTrace` vanishes on non-units. -/
theorem intGaloisTrace_of_not_isUnit (χ : MulChar M R) {x : M} (hx : ¬ IsUnit x) :
    χ.intGaloisTrace x = 0 := by
  classical rw [intGaloisTrace_def, ite_eq_right hx]

/-- On units `u : Mˣ`, `χ.intGaloisTrace u` evaluates to Hölder's integer expression
`μ(orderOf (χ u)) * (φ(orderOf χ) / φ(orderOf (χ u)))`. -/
@[simp, grind =]
theorem intGaloisTrace_unit (χ : MulChar M R) (u : Mˣ) :
    χ.intGaloisTrace u =
      μ (orderOf (χ (u : M))) *
        (((orderOf χ).totient / (orderOf (χ (u : M))).totient : ℕ) : ℤ) := by
  classical rw [intGaloisTrace_def, ite_eq_left u.isUnit]

/-- At `1 : M`, `χ.intGaloisTrace 1 = φ(orderOf χ)`. -/
@[simp, grind =]
theorem intGaloisTrace_one (χ : MulChar M R) : χ.intGaloisTrace 1 = (orderOf χ).totient := by
  simpa [MulChar.map_one] using χ.intGaloisTrace_unit 1

/-- At the trivial character `1`, `intGaloisTrace` is `1` on units and `0` on non-units. -/
theorem intGaloisTrace_one_char [DecidablePred (IsUnit : M → Prop)] (x : M) :
    (1 : MulChar M R).intGaloisTrace x = if IsUnit x then 1 else 0 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    simp [u.isUnit]
  · rw [intGaloisTrace_of_not_isUnit _ hx, ite_eq_right hx]

/-- Inversion symmetry of `MulChar.intGaloisTrace` on units `u : Mˣ`. -/
theorem intGaloisTrace_unit_inv (χ : MulChar M R) (u : Mˣ) :
    χ.intGaloisTrace (↑u⁻¹ : M) = χ.intGaloisTrace u := by
  have hord : orderOf (χ (↑u⁻¹ : M)) = orderOf (χ (u : M)) := by
    have hinv : χ (↑u⁻¹ : M) = ↑(χ.toUnitHom u)⁻¹ := by
      rw [← map_inv, coe_toUnitHom]
    have hu : χ (u : M) = ↑(χ.toUnitHom u) := rfl
    rw [hinv, hu, orderOf_units, orderOf_inv, ← orderOf_units]
  rw [intGaloisTrace_unit, intGaloisTrace_unit, hord]

/-- Characters in the same Galois orbit have identical integer Galois traces. -/
theorem intGaloisTrace_eq_of_mem_galoisOrbit [Finite Mˣ] {χ ψ : MulChar M R}
    (h : ψ ∈ χ.galoisOrbit) :
    ψ.intGaloisTrace = χ.intGaloisTrace := by
  ext x
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hord_char : orderOf ψ = orderOf χ := orderOf_eq_of_mem_galoisOrbit h
    obtain ⟨a, ha, rfl⟩ := mem_galoisOrbit_iff_exists_pow.mp h
    have hcop_u : (orderOf (χ (u : M))).Coprime a :=
      (ha.coprime_dvd_right (χ.orderOf_apply_unit_dvd_orderOf u)).symm
    have hord_u : orderOf ((χ ^ a) (u : M)) = orderOf (χ (u : M)) := by
      rw [pow_apply_coe, hcop_u.orderOf_pow]
    rw [intGaloisTrace_unit, intGaloisTrace_unit, hord_char, hord_u]
  · rw [intGaloisTrace_of_not_isUnit ψ hx, intGaloisTrace_of_not_isUnit χ hx]

/-- Inversion symmetry of `MulChar.intGaloisTrace` on character space. -/
@[simp, grind =]
theorem intGaloisTrace_inv [Finite Mˣ] (χ : MulChar M R) : χ⁻¹.intGaloisTrace = χ.intGaloisTrace :=
  intGaloisTrace_eq_of_mem_galoisOrbit χ.inv_mem_galoisOrbit

end CommMonoidWithZero

section CommSemiring

variable [Finite Mˣ] [CommSemiring R]

/-- Every character in `χ.galoisOrbit` vanishes on non-units, so `χ.galoisTrace x = 0` whenever
`¬ IsUnit x`. -/
theorem galoisTrace_of_not_isUnit (χ : MulChar M R) {x : M} (hx : ¬ IsUnit x) :
    χ.galoisTrace x = 0 := by
  rw [galoisTrace_def]
  exact Finset.sum_eq_zero fun ψ _ ↦ ψ.map_nonunit hx

/-- The Galois trace of the trivial character `1` agrees pointwise with `1`. -/
@[simp, grind =]
theorem galoisTrace_one_char (x : M) :
    (1 : MulChar M R).galoisTrace x = (1 : MulChar M R) x := by
  classical
  rw [galoisTrace_def]
  have hfin : (1 : MulChar M R).finite_galoisOrbit.toFinset = {1} := by
    ext ψ
    simp [galoisOrbit_one]
  rw [hfin, Finset.sum_singleton]

/-- Expands `χ.galoisTrace x` as the sum of `(χ ^ r) x` over `0 ≤ r < orderOf χ` coprime to
`orderOf χ`. -/
theorem galoisTrace_eq_sum_coprime (χ : MulChar M R) (x : M) :
    χ.galoisTrace x =
      ∑ r ∈ (Finset.range (orderOf χ)).filter (·.Coprime (orderOf χ)), (χ ^ r) x := by
  rw [galoisTrace_def]
  symm
  refine Finset.sum_bij (fun r _ ↦ χ ^ r) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    exact (Set.Finite.mem_toFinset _).mpr ((pow_mem_galoisOrbit_iff χ r).mpr hr.2)
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    exact pow_injOn_Iio_orderOf hr₁.1 hr₂.1 heq
  · intro ψ hψ
    obtain ⟨a, ha, rfl⟩ := mem_galoisOrbit_iff_exists_pow.mp ((Set.Finite.mem_toFinset _).mp hψ)
    refine ⟨a % orderOf χ, ?_, pow_mod_orderOf χ a⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ χ.orderOf_pos, ?_⟩
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact ha

/-- Inversion symmetry of the Galois trace on character space:
`χ⁻¹.galoisTrace = χ.galoisTrace`. -/
@[simp, grind =]
theorem galoisTrace_inv (χ : MulChar M R) : χ⁻¹.galoisTrace = χ.galoisTrace :=
  galoisTrace_eq_of_mem_galoisOrbit χ.inv_mem_galoisOrbit

/-- Inversion symmetry of the Galois trace on units:
`χ.galoisTrace (u⁻¹ : M) = χ.galoisTrace u` for all `u : Mˣ`. -/
theorem galoisTrace_unit_inv (χ : MulChar M R) (u : Mˣ) :
    χ.galoisTrace (↑u⁻¹ : M) = χ.galoisTrace u := by
  calc χ.galoisTrace (↑u⁻¹ : M)
      = ∑ r ∈ (Finset.range (orderOf χ)).filter (·.Coprime (orderOf χ)), (χ ^ r) (↑u⁻¹ : M) :=
        χ.galoisTrace_eq_sum_coprime _
    _ = ∑ r ∈ (Finset.range (orderOf χ⁻¹)).filter (·.Coprime (orderOf χ⁻¹)), (χ⁻¹ ^ r) u := by
        rw [orderOf_inv]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [inv_pow]
        have hmul : (χ ^ r) u * (χ ^ r) (↑u⁻¹ : M) = 1 := by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        have hinv : (χ ^ r) u * (χ ^ r)⁻¹ u = 1 := by
          rw [← mul_apply, mul_inv_cancel, one_apply_coe]
        exact (u.isUnit.map (χ ^ r)).mul_left_cancel (hmul.trans hinv.symm)
    _ = χ⁻¹.galoisTrace u := (χ⁻¹.galoisTrace_eq_sum_coprime u).symm
    _ = χ.galoisTrace u := congrFun χ.galoisTrace_inv u

end CommSemiring

end OrbitBasic

section FormulaAndIntegrality

variable {M R : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R] [IsDomain R]

private lemma exists_primitiveRoot_pow_apply (χ : MulChar M R) (u : Mˣ) :
    ∃ ζ : R, ∃ k : ℕ, IsPrimitiveRoot ζ (orderOf χ) ∧ ζ ^ k = χ u ∧
      orderOf (χ u) = orderOf χ / k.gcd (orderOf χ) ∧
      k.gcd (orderOf χ) = orderOf χ / orderOf (χ u) := by
  obtain ⟨u₀, hu₀⟩ := χ.exists_isPrimitiveRoot_apply
  have hm : 0 < orderOf χ := χ.orderOf_pos
  have : NeZero (orderOf χ) := ⟨hm.ne'⟩
  obtain ⟨k, -, hk⟩ := hu₀.eq_pow_of_pow_eq_one (ξ := χ u) <| by
    rw [← pow_apply_coe, pow_orderOf_eq_one, one_apply_coe]
  have hord_ζ : orderOf (χ u₀) = orderOf χ := hu₀.eq_orderOf.symm
  have hfin_ζ : IsOfFinOrder (χ (u₀ : M)) :=
    orderOf_pos_iff.mp (χ.orderOf_apply_unit_pos u₀)
  have hord_u : orderOf (χ u) = orderOf χ / k.gcd (orderOf χ) := by
    rw [← hk, hfin_ζ.orderOf_pow, hord_ζ, Nat.gcd_comm]
  have hg_dvd : k.gcd (orderOf χ) ∣ orderOf χ := Nat.gcd_dvd_right k (orderOf χ)
  exact ⟨χ u₀, k, hu₀, hk, hord_u, by rw [hord_u, Nat.div_div_self hg_dvd hm.ne']⟩

/-- **Hölder's closed-form evaluation of `MulChar.galoisTrace` on units**: for any character `χ`
valued in an integral domain `R` and any unit `u : Mˣ`, with `d_u = orderOf (χ u)`,
`χ.galoisTrace u = μ(d_u) * (φ(orderOf χ) / φ(d_u))`. -/
theorem galoisTrace_unit_eq_holder (χ : MulChar M R) (u : Mˣ) :
    χ.galoisTrace u =
      (μ (orderOf (χ (u : M))) : R) *
        (((orderOf χ).totient / (orderOf (χ (u : M))).totient : ℕ) : R) := by
  obtain ⟨ζ, k, hζ, hk, hord_u, -⟩ := χ.exists_primitiveRoot_pow_apply u
  rw [galoisTrace_eq_sum_coprime]
  have hcongr :
      ∑ r ∈ (Finset.range (orderOf χ)).filter (·.Coprime (orderOf χ)), (χ ^ r) (u : M) =
        ∑ r ∈ (Finset.range (orderOf χ)).filter (·.Coprime (orderOf χ)), ζ ^ (k * r) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [pow_apply_coe, ← hk, ← pow_mul]
  rw [hcongr, hζ.sum_coprime_pow_eq_holder χ.orderOf_pos k, ← hord_u]

/-- **Kluyver–Ramanujan divisor-sum evaluation of `MulChar.galoisTrace` on units**: for any
character `χ` valued in an integral domain `R` and any unit `u : Mˣ`,
`χ.galoisTrace u = ∑ c ∈ (orderOf χ / orderOf (χ u)).divisors, c * μ(orderOf χ / c)`. -/
theorem galoisTrace_unit_eq_sum_divisors (χ : MulChar M R) (u : Mˣ) :
    χ.galoisTrace u =
      ∑ c ∈ (orderOf χ / orderOf (χ (u : M))).divisors,
        (c : R) * (μ (orderOf χ / c) : R) := by
  obtain ⟨ζ, k, hζ, hk, -, hgcd_eq⟩ := χ.exists_primitiveRoot_pow_apply u
  rw [galoisTrace_eq_sum_coprime]
  have hcongr :
      ∑ r ∈ (Finset.range (orderOf χ)).filter (·.Coprime (orderOf χ)), (χ ^ r) (u : M) =
        ∑ r ∈ (Finset.range (orderOf χ)).filter (·.Coprime (orderOf χ)), ζ ^ (k * r) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [pow_apply_coe, ← hk, ← pow_mul]
  rw [hcongr, hζ.sum_coprime_pow_eq_sum_divisors_moebius χ.orderOf_pos k, hgcd_eq]

/-- When `χ u` is a primitive `(orderOf χ)`-th root of unity, `χ.galoisTrace u = μ(orderOf χ)`. -/
theorem galoisTrace_of_isPrimitiveRoot {χ : MulChar M R} {u : Mˣ}
    (hu : IsPrimitiveRoot (χ u) (orderOf χ)) :
    χ.galoisTrace u = μ (orderOf χ) := by
  have hord : orderOf (χ (u : M)) = orderOf χ := hu.eq_orderOf.symm
  have hphi_pos : 0 < (orderOf χ).totient := Nat.totient_pos.mpr χ.orderOf_pos
  rw [galoisTrace_unit_eq_holder, hord, Nat.div_self hphi_pos, Nat.cast_one, mul_one]

/-- When `χ u = 1` at a unit `u : Mˣ`, `χ.galoisTrace u = φ(orderOf χ)`. -/
theorem galoisTrace_of_apply_eq_one {χ : MulChar M R} {u : Mˣ} (hu : χ u = 1) :
    χ.galoisTrace u = (orderOf χ).totient := by
  rw [galoisTrace_unit_eq_holder, hu, orderOf_one, ArithmeticFunction.moebius_apply_one,
    Nat.totient_one, Nat.div_one, Int.cast_one, one_mul]

/-- Whenever `orderOf (χ u)` is not squarefree, `χ.galoisTrace u = 0`. -/
theorem galoisTrace_eq_zero_of_not_squarefree {χ : MulChar M R} {u : Mˣ}
    (hsq : ¬ Squarefree (orderOf (χ (u : M)))) :
    χ.galoisTrace u = 0 := by
  rw [galoisTrace_unit_eq_holder, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq,
    Int.cast_zero, zero_mul]

/-- **Universal rational integrality bridge**: casting `χ.intGaloisTrace x : ℤ` into the target
integral domain `R` recovers `χ.galoisTrace x` for every `x : M` (including in positive
characteristic). -/
@[simp, grind =]
theorem intCast_intGaloisTrace (χ : MulChar M R) (x : M) :
    (χ.intGaloisTrace x : R) = χ.galoisTrace x := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [intGaloisTrace_unit, galoisTrace_unit_eq_holder, Int.cast_mul, Int.cast_natCast]
  · rw [intGaloisTrace_of_not_isUnit χ hx, galoisTrace_of_not_isUnit χ hx, Int.cast_zero]

/-- Every value `χ.galoisTrace x` lies in the image `Set.range (Int.castRingHom R)` of `ℤ → R`. -/
theorem galoisTrace_mem_range_intCast (χ : MulChar M R) (x : M) :
    χ.galoisTrace x ∈ Set.range (Int.castRingHom R) :=
  ⟨χ.intGaloisTrace x, χ.intCast_intGaloisTrace x⟩

end FormulaAndIntegrality

/-! ### 3. Row Sums, Second-Moment Orbit Orthogonality, and Concrete Witnesses -/

section Orthogonality

variable {M : Type*} [CommMonoid M] [Fintype M]

section CommRing

variable {R : Type*} [CommRing R]

/-- On a finite commutative monoid `M`, the row sum of `(1 : MulChar M R).galoisTrace` equals
`Fintype.card Mˣ`. -/
theorem sum_galoisTrace_one [DecidableEq M] :
    ∑ x : M, (1 : MulChar M R).galoisTrace x = Fintype.card Mˣ := by
  simp_rw [galoisTrace_one_char]
  exact sum_one_eq_card_units

end CommRing

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- On a finite commutative monoid `M`, for any nontrivial character `χ ≠ 1` valued in an integral
domain `R`, the row sum `∑ x : M, χ.galoisTrace x` vanishes. -/
theorem sum_galoisTrace_of_ne_one {χ : MulChar M R} (hχ : χ ≠ 1) :
    ∑ x : M, χ.galoisTrace x = 0 := by
  simp_rw [galoisTrace_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ψ hψ ↦ ?_
  have hψ_ne : ψ ≠ 1 := by
    rintro rfl
    rw [Set.Finite.mem_toFinset, mem_galoisOrbit_iff, Subgroup.zpowers_one_eq_bot,
      eq_comm, Subgroup.zpowers_eq_bot] at hψ
    exact hχ hψ
  exact sum_eq_zero_of_ne_one hψ_ne

/-- Complete row-sum formula for `MulChar.galoisTrace` over a finite commutative monoid `M`:
`Nat.card Mˣ` if `χ = 1` and `0` otherwise. -/
theorem sum_galoisTrace_eq_ite [DecidableEq (MulChar M R)] (χ : MulChar M R) :
    ∑ x : M, χ.galoisTrace x = if χ = 1 then (Nat.card Mˣ : R) else 0 := by
  classical
  by_cases hχ : χ = 1
  · subst hχ
    rw [ite_eq_left rfl, sum_galoisTrace_one, Nat.card_eq_fintype_card]
  · rw [ite_eq_right hχ, sum_galoisTrace_of_ne_one hχ]

/-- **Second-moment orbit orthogonality (off-diagonal vanishing)**: over any integral domain `R`,
if `ψ ∉ χ.galoisOrbit`, then `∑ x : M, χ.galoisTrace x * ψ.galoisTrace x = 0`. -/
theorem sum_galoisTrace_mul_of_notMem {χ ψ : MulChar M R} (h : ψ ∉ χ.galoisOrbit) :
    ∑ x : M, χ.galoisTrace x * ψ.galoisTrace x = 0 := by
  have hinv_tr : ∀ x : M, ψ.galoisTrace x = ψ⁻¹.galoisTrace x :=
    fun x ↦ (congrFun ψ.galoisTrace_inv x).symm
  simp_rw [hinv_tr]
  simp_rw [galoisTrace_def, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  simp_rw [← mul_apply]
  refine sum_eq_zero_of_ne_one fun hmul ↦ h ?_
  rw [Set.Finite.mem_toFinset] at hα hβ
  have hβ_inv : β⁻¹ ∈ ψ.galoisOrbit := by
    have h1 : β⁻¹ ∈ β.galoisOrbit := β.inv_mem_galoisOrbit
    have h2 : β.galoisOrbit = ψ⁻¹.galoisOrbit := galoisOrbit_eq_galoisOrbit_iff.mpr hβ
    rwa [h2, ψ.galoisOrbit_inv] at h1
  have hα_eq : α = β⁻¹ := eq_inv_of_mul_eq_one_left hmul
  rw [← hα_eq] at hβ_inv
  exact (galoisOrbit_eq_galoisOrbit_iff.mpr hα) ▸ (mem_galoisOrbit_comm.mp hβ_inv)

/-- **Second-moment orbit orthogonality (same-orbit evaluation)**: over any integral domain `R`,
if `ψ ∈ χ.galoisOrbit`, then
`∑ x : M, χ.galoisTrace x * ψ.galoisTrace x = φ(orderOf χ) * Nat.card Mˣ`. -/
theorem sum_galoisTrace_mul_of_mem {χ ψ : MulChar M R} (h : ψ ∈ χ.galoisOrbit) :
    ∑ x : M, χ.galoisTrace x * ψ.galoisTrace x = ((orderOf χ).totient * Nat.card Mˣ : R) := by
  classical
  rw [galoisTrace_eq_of_mem_galoisOrbit h]
  let s := χ.finite_galoisOrbit.toFinset
  let t := χ⁻¹.finite_galoisOrbit.toFinset
  have hinner : ∀ α ∈ s, ∑ x : M, ∑ β ∈ t, α x * β x = (Nat.card Mˣ : R) := by
    intro α hα
    rw [Finset.sum_comm, Finset.sum_eq_single α⁻¹]
    · simp_rw [← mul_apply, mul_inv_cancel, sum_one_eq_card_units, Nat.card_eq_fintype_card]
    · intro β _ hβα
      simp_rw [← mul_apply]
      exact sum_eq_zero_of_ne_one fun hmul ↦ hβα (eq_inv_of_mul_eq_one_right hmul)
    · intro hnot
      exfalso
      apply hnot
      rw [Set.Finite.mem_toFinset] at hα ⊢
      have h1 : α⁻¹ ∈ α.galoisOrbit := α.inv_mem_galoisOrbit
      rwa [galoisOrbit_eq_galoisOrbit_iff.mpr hα, ← χ.galoisOrbit_inv] at h1
  calc ∑ x : M, χ.galoisTrace x * χ.galoisTrace x
      = ∑ x : M, χ.galoisTrace x * χ⁻¹.galoisTrace x := by simp_rw [χ.galoisTrace_inv]
    _ = ∑ x : M, ∑ α ∈ s, ∑ β ∈ t, α x * β x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [galoisTrace_def, galoisTrace_def, Finset.sum_mul_sum]
    _ = ∑ α ∈ s, ∑ x : M, ∑ β ∈ t, α x * β x := Finset.sum_comm
    _ = ∑ _ ∈ s, (Nat.card Mˣ : R) := Finset.sum_congr rfl hinner
    _ = ((orderOf χ).totient * Nat.card Mˣ : R) := by
        rw [Finset.sum_const, ← Set.ncard_eq_toFinset_card _ χ.finite_galoisOrbit,
          ncard_galoisOrbit, nsmul_eq_mul]

/-- **Unified second-moment orbit orthogonality** of Galois traces over any integral domain `R`:
`∑ x : M, χ.galoisTrace x * ψ.galoisTrace x` equals `φ(orderOf χ) * Nat.card Mˣ` if
`ψ ∈ χ.galoisOrbit` and `0` otherwise. -/
theorem sum_galoisTrace_mul_eq_ite (χ ψ : MulChar M R)
    [Decidable (ψ ∈ χ.galoisOrbit)] :
    ∑ x : M, χ.galoisTrace x * ψ.galoisTrace x =
      if ψ ∈ χ.galoisOrbit then ((orderOf χ).totient * Nat.card Mˣ : R) else 0 := by
  by_cases h : ψ ∈ χ.galoisOrbit
  · rw [ite_eq_left h, sum_galoisTrace_mul_of_mem h]
  · rw [ite_eq_right h, sum_galoisTrace_mul_of_notMem h]

/-- Algebraic second moment of `MulChar.galoisTrace`:
`∑ x : M, χ.galoisTrace x ^ 2 = φ(orderOf χ) * Nat.card Mˣ`. -/
theorem sum_galoisTrace_sq (χ : MulChar M R) :
    ∑ x : M, χ.galoisTrace x ^ 2 = ((orderOf χ).totient * Nat.card Mˣ : R) := by
  simpa only [sq] using sum_galoisTrace_mul_of_mem (mem_galoisOrbit_self χ)

/-- **Integer-valued second-moment orbit orthogonality**: when `R` has characteristic zero
(e.g. `R = ℂ`), `∑ x : M, χ.intGaloisTrace x * ψ.intGaloisTrace x` in `ℤ` equals
`φ(orderOf χ) * Nat.card Mˣ` if `ψ ∈ χ.galoisOrbit` and `0` otherwise. -/
theorem sum_intGaloisTrace_mul [CharZero R] (χ ψ : MulChar M R)
    [Decidable (ψ ∈ χ.galoisOrbit)] :
    ∑ x : M, χ.intGaloisTrace x * ψ.intGaloisTrace x =
      if ψ ∈ χ.galoisOrbit then ((orderOf χ).totient * Nat.card Mˣ : ℤ) else 0 := by
  apply Int.cast_injective (α := R)
  have hlhs : ((∑ x : M, χ.intGaloisTrace x * ψ.intGaloisTrace x : ℤ) : R) =
      ∑ x : M, χ.galoisTrace x * ψ.galoisTrace x := by
    push_cast
    simp_rw [intCast_intGaloisTrace]
  rw [hlhs, sum_galoisTrace_mul_eq_ite]
  by_cases h : ψ ∈ χ.galoisOrbit
  · rw [ite_eq_left h, ite_eq_left h]
    push_cast
    rfl
  · rw [ite_eq_right h, ite_eq_right h, Int.cast_zero]

/-- In characteristic zero, `∑ x : M, χ.intGaloisTrace x ^ 2 = φ(orderOf χ) * Nat.card Mˣ` in
`ℤ`. -/
theorem sum_intGaloisTrace_sq [CharZero R] (χ : MulChar M R) :
    ∑ x : M, χ.intGaloisTrace x ^ 2 = ((orderOf χ).totient * Nat.card Mˣ : ℤ) := by
  classical
  simpa only [sq, ite_eq_left (mem_galoisOrbit_self χ)] using sum_intGaloisTrace_mul χ χ

end IsDomain

section Complex

/-- Over `ℂ`, the $\ell^2$ norm-square sum of `χ.galoisTrace` over a finite commutative monoid `M`
equals `φ(orderOf χ) * Nat.card Mˣ`. -/
theorem sum_norm_galoisTrace_sq (χ : MulChar M ℂ) :
    ∑ x : M, ‖χ.galoisTrace x‖ ^ 2 = (orderOf χ).totient * Nat.card Mˣ := by
  apply Complex.ofReal_injective
  have hrhs : (((orderOf χ).totient * Nat.card Mˣ : ℝ) : ℂ) =
      ((orderOf χ).totient * Nat.card Mˣ : ℂ) := by
    push_cast
    rfl
  rw [hrhs, ← sum_galoisTrace_sq χ]
  push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Complex.mul_conj', conj_galoisTrace, sq]

end Complex

end Orthogonality

/-! ### 4. Concrete Quartic Character Witness on `ZMod 5` -/

section ZModFiveWitness

private def twoUnitZMod5 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

private lemma twoUnitZMod5_generates : ∀ u : (ZMod 5)ˣ, u ∈ Subgroup.zpowers twoUnitZMod5 := by
  have hall : ∀ u : (ZMod 5)ˣ,
      u = 1 ∨ u = twoUnitZMod5 ∨ u = twoUnitZMod5 ^ 2 ∨ u = twoUnitZMod5 ^ 3 := by decide
  intro u
  rcases hall u with rfl | rfl | rfl | rfl
  · exact ⟨0, zpow_zero _⟩
  · exact ⟨1, zpow_one _⟩
  · exact ⟨2, zpow_natCast _ 2⟩
  · exact ⟨3, zpow_natCast _ 3⟩

private lemma orderOf_eq_four_of_pow {G : Type*} [Monoid G] {g : G}
    (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) : orderOf g = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime h4 fun p hp hdvd ↦ ?_
  have hdvd2 : p ∣ 2 ^ 2 := hdvd
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd2)).resolve_left
    hp.ne_one
  exact hp2 ▸ h2

private lemma orderOf_imagUnit_dvd_twoUnitZMod5 :
    orderOf (Units.mk0 Complex.I Complex.I_ne_zero) ∣ orderOf twoUnitZMod5 := by
  have hord : orderOf twoUnitZMod5 = 4 := orderOf_eq_four_of_pow (by decide) (by decide)
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [hord]
  ext
  norm_num

/-- Explicit quartic multiplicative character on `ZMod 5` valued in `ℂ` sending the generator
`2 : ZMod 5` to `Complex.I` (`0 ↦ 0, 1 ↦ 1, 2 ↦ i, 3 ↦ -i, 4 ↦ -1`). -/
noncomputable def zmodFiveQuarticChar : MulChar (ZMod 5) ℂ :=
  ofUnitHom <|
    monoidHomOfForallMemZpowers twoUnitZMod5_generates orderOf_imagUnit_dvd_twoUnitZMod5

/-- Value of `MulChar.zmodFiveQuarticChar` at the primitive root `2 : ZMod 5`. -/
@[simp, grind =]
theorem zmodFiveQuarticChar_apply_two : zmodFiveQuarticChar 2 = Complex.I := by
  change zmodFiveQuarticChar (twoUnitZMod5 : ZMod 5) = Complex.I
  rw [zmodFiveQuarticChar, ofUnitHom_coe, monoidHomOfForallMemZpowers_apply_gen]
  rfl

/-- Value of `MulChar.zmodFiveQuarticChar` at `-1 : ZMod 5`. -/
@[simp, grind =]
theorem zmodFiveQuarticChar_apply_neg_one : zmodFiveQuarticChar (-1) = -1 := by
  have hneg : (-1 : ZMod 5) = ((twoUnitZMod5 ^ 2 : (ZMod 5)ˣ) : ZMod 5) := by decide
  rw [hneg, zmodFiveQuarticChar, ofUnitHom_coe, map_pow, monoidHomOfForallMemZpowers_apply_gen]
  norm_num

/-- `MulChar.zmodFiveQuarticChar` has exact multiplicative order `4`. -/
@[simp, grind =]
theorem orderOf_zmodFiveQuarticChar : orderOf zmodFiveQuarticChar = 4 := by
  refine orderOf_eq_four_of_pow ?_ ?_
  · have hall : ∀ u : (ZMod 5)ˣ, u ^ 4 = 1 := by decide
    ext u
    rw [pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val, hall u,
      Units.val_one, map_one, one_apply_coe]
  · intro hpow2
    have hval := congrArg (fun χ : MulChar (ZMod 5) ℂ ↦ χ 2) hpow2
    have h2unit : IsUnit (2 : ZMod 5) := twoUnitZMod5.isUnit
    rw [pow_apply' _ (by decide), one_apply h2unit, zmodFiveQuarticChar_apply_two] at hval
    norm_num at hval

/-- The Galois orbit of `MulChar.zmodFiveQuarticChar` has cardinality `φ(4) = 2`. -/
@[simp, grind =]
theorem ncard_galoisOrbit_zmodFiveQuarticChar : zmodFiveQuarticChar.galoisOrbit.ncard = 2 := by
  rw [ncard_galoisOrbit, orderOf_zmodFiveQuarticChar]; decide

/-- At `1 : ZMod 5`, `zmodFiveQuarticChar.intGaloisTrace 1 = φ(4) = 2`. -/
theorem intGaloisTrace_zmodFiveQuarticChar_one : zmodFiveQuarticChar.intGaloisTrace 1 = 2 := by
  rw [intGaloisTrace_one, orderOf_zmodFiveQuarticChar]; decide

/-- At `-1 : ZMod 5`, `orderOf (zmodFiveQuarticChar (-1)) = 2` is prime, giving
`zmodFiveQuarticChar.intGaloisTrace (-1) = μ(2) * (φ(4) / φ(2)) = -2`. -/
@[simp, grind =]
theorem intGaloisTrace_zmodFiveQuarticChar_neg_one :
    zmodFiveQuarticChar.intGaloisTrace (-1) = -2 := by
  have hu : (-1 : ZMod 5) = ((-1 : (ZMod 5)ˣ) : ZMod 5) := rfl
  have hord : orderOf (zmodFiveQuarticChar (-1)) = 2 := by
    rw [zmodFiveQuarticChar_apply_neg_one]
    refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) fun p hp hdvd ↦ ?_
    have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one
    subst hp2
    norm_num
  rw [hu, intGaloisTrace_unit, ← hu, hord, orderOf_zmodFiveQuarticChar,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    show (4 : ℕ).totient = 2 by decide, Nat.totient_two]
  norm_num

/-- At the generator `2 : ZMod 5`, `orderOf (zmodFiveQuarticChar 2) = 4` is not squarefree, giving
`zmodFiveQuarticChar.intGaloisTrace 2 = 0` on a unit. -/
@[simp, grind =]
theorem intGaloisTrace_zmodFiveQuarticChar_two :
    zmodFiveQuarticChar.intGaloisTrace 2 = 0 := by
  have hu : (2 : ZMod 5) = (twoUnitZMod5 : ZMod 5) := rfl
  have hord : orderOf (zmodFiveQuarticChar 2) = 4 := by
    rw [zmodFiveQuarticChar_apply_two]
    exact orderOf_eq_four_of_pow (by norm_num) (by norm_num)
  have hnsq : ¬ Squarefree (4 : ℕ) := by decide
  rw [hu, intGaloisTrace_unit, ← hu, hord,
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]

/-- Non-vacuity witness on the nontrivial ring `ZMod 5`: there exists an order-`4` complex
character `χ` whose Galois orbit has size `2` and whose integer Galois trace simultaneously attains
a strictly positive value (`2` at `1`), a strictly negative value (`-2` at `-1`), and `0` at a unit
(`0` at `2`). -/
theorem exists_zmod_five_intGaloisTrace_pos_neg_zero :
    ∃ χ : MulChar (ZMod 5) ℂ, orderOf χ = 4 ∧ χ.galoisOrbit.ncard = 2 ∧
      χ.intGaloisTrace 1 = 2 ∧ χ.intGaloisTrace (-1) = -2 ∧
      IsUnit (2 : ZMod 5) ∧ χ.intGaloisTrace 2 = 0 :=
  ⟨zmodFiveQuarticChar, orderOf_zmodFiveQuarticChar, ncard_galoisOrbit_zmodFiveQuarticChar,
    intGaloisTrace_zmodFiveQuarticChar_one, intGaloisTrace_zmodFiveQuarticChar_neg_one,
    twoUnitZMod5.isUnit, intGaloisTrace_zmodFiveQuarticChar_two⟩

end ZModFiveWitness

end MulChar
