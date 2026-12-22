module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.ExponentialSum.LaurentPolyPrime
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Complete Cubic Exponential Sums and Hua's Bounds

This module defines the complete cubic exponential sum
$$
  S(q; u, v) = \sum_{n = 1}^{q} e\left(\frac{u n^3 + v n}{q}\right)
$$
over complete residue systems modulo $q$, establishes its basic API, Chinese Remainder Theorem
multiplicativity, prime-modulus Weil bound via
`ExponentialSum.norm_laurentExpSum_oneVar_prime_le`, quadratic Gauss sum norm-square evaluation
modulo odd primes, Hua's (1957) bound $O_\varepsilon(q^{1/2 + \varepsilon} \gcd(q, v))$ (Hua
1957, *Sci. Record (Peking) (N.S.)* 1, 1--4), and Hua's (1940) bound
$O_\varepsilon(q^{2/3 + \varepsilon})$ (Hua 1940, *J. Chinese Math. Soc.* 2, 301--312), all
under standard Lean axioms.

## Main declarations

- `ExponentialSum.cubicCompleteSum`, `ExponentialSum.cubicCompleteSum_def`,
  `ExponentialSum.cubicCompleteSum_zero_mod`, `ExponentialSum.cubicCompleteSum_zero_coeff`,
  `ExponentialSum.cubicCompleteSum_one`, `ExponentialSum.cubicCompleteSum_eq_sum_range`,
  `ExponentialSum.cubicCompleteSum_eq_sum_zmod`, `ExponentialSum.cubicCompleteSum_congr`,
  `ExponentialSum.norm_cubicCompleteSum_le`: complete cubic exponential sum and its core API.
- `ExponentialSum.cubicCompleteSum_mul_of_coprime`,
  `ExponentialSum.cubicCompleteSum_eq_prod_primeFactors`,
  `ExponentialSum.norm_cubicCompleteSum_le_prod_primeFactors`: CRT multiplicativity and
  prime-power factorization.
- `ExponentialSum.norm_cubicCompleteSum_prime_le`, `ExponentialSum.norm_sq_sum_stdAddChar_quad`:
  prime-modulus Weil bound and quadratic Gauss sum norm-square identity modulo odd primes.
- `ExponentialSum.norm_cubicCompleteSum_prime_pow_hua1957_le`,
  `ExponentialSum.norm_cubicCompleteSum_hua1957_le`,
  `ExponentialSum.exists_pos_norm_cubicCompleteSum_hua1957_le`: Hua (1957) prime-power and
  general composite bounds.
- `ExponentialSum.norm_cubicCompleteSum_prime_pow_hua1940_le`,
  `ExponentialSum.norm_cubicCompleteSum_hua1940_le`,
  `ExponentialSum.exists_pos_norm_cubicCompleteSum_hua1940_le`: Hua (1940) prime-power and
  general composite bounds.

## References

* D. R. Heath-Brown, *Bounds for the quartic Weyl sum*, arXiv:2312.14531 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace ExponentialSum

open Finset

/-! ### 1. Definition and basic API -/

section BasicAPI

/-- The complete cubic exponential sum modulo $q \in \mathbb{N}$ with coefficients $u, v \in
\mathbb{Z}$:
$$
  S(q; u, v) = \sum_{n = 1}^{q} e\left(\frac{u n^3 + v n}{q}\right).
$$ -/
noncomputable def cubicCompleteSum (q : ℕ) (u v : ℤ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 q,
    CircleMethod.stdExp (((u * (n : ℤ) ^ 3 + v * (n : ℤ) : ℤ) : ℝ) / q)

/-- Definitional equality for `ExponentialSum.cubicCompleteSum`. -/
theorem cubicCompleteSum_def (q : ℕ) (u v : ℤ) :
    cubicCompleteSum q u v =
      ∑ n ∈ Finset.Icc 1 q,
        CircleMethod.stdExp (((u * (n : ℤ) ^ 3 + v * (n : ℤ) : ℤ) : ℝ) / q) := by
  rfl

/-- At modulus $q = 0$, the complete cubic sum vanishes. -/
@[simp, grind =]
theorem cubicCompleteSum_zero_mod (u v : ℤ) : cubicCompleteSum 0 u v = 0 := by
  simp [cubicCompleteSum_def]

/-- When both polynomial coefficients vanish, `cubicCompleteSum q 0 0 = q`. -/
@[simp, grind =]
theorem cubicCompleteSum_zero_coeff (q : ℕ) : cubicCompleteSum q 0 0 = q := by
  simp [cubicCompleteSum_def]

/-- At modulus $q = 1$, the complete cubic sum equals $1$. -/
@[simp, grind =]
theorem cubicCompleteSum_one (u v : ℤ) : cubicCompleteSum 1 u v = 1 := by
  rw [cubicCompleteSum_def, Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.cast_one, one_pow, mul_one, div_one]
  exact CircleMethod.stdExp_intCast (u + v)

/-- Periodicity shift rewriting `cubicCompleteSum` as a sum over `Finset.range q`. -/
theorem cubicCompleteSum_eq_sum_range (q : ℕ) (u v : ℤ) :
    cubicCompleteSum q u v =
      ∑ n ∈ Finset.range q,
        CircleMethod.stdExp (((u * (n : ℤ) ^ 3 + v * (n : ℤ) : ℤ) : ℝ) / q) := by
  rcases eq_or_ne q 0 with rfl | hq; · simp
  have h1 : Finset.Icc 1 q = insert q (Finset.Ico 1 q) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have h2 : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [cubicCompleteSum_def, h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
  have hq_real : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have htop : CircleMethod.stdExp (((u * (q : ℤ) ^ 3 + v * (q : ℤ) : ℤ) : ℝ) / q) = 1 := by
    have hdiv : ((u * (q : ℤ) ^ 3 + v * (q : ℤ) : ℤ) : ℝ) / q =
        ((u * (q : ℤ) ^ 2 + v : ℤ) : ℝ) := by
      push_cast; field_simp [hq_real]
    rw [hdiv, CircleMethod.stdExp_intCast]
  rw [htop]; simp

/-- Equivalence between `Finset.range q` sums and `ZMod q` sums for nonzero `q`. -/
private lemma sum_zmod_eq_sum_range {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ x : ZMod q, f x = ∑ n ∈ Finset.range q, f (n : ZMod q) := by
  refine Finset.sum_bij (s := (Finset.univ : Finset (ZMod q))) (t := Finset.range q)
    (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
    (fun _ _ _ _ h ↦ ZMod.val_injective q h) (fun n hn ↦ ?_) (fun x _ ↦ ?_)
  · exact ⟨(n : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩
  · simp

/-- Expression of `cubicCompleteSum` as a character sum over `ZMod q` when `q ≠ 0`. -/
theorem cubicCompleteSum_eq_sum_zmod (q : ℕ) [NeZero q] (u v : ℤ) :
    cubicCompleteSum q u v =
      ∑ x : ZMod q, (ZMod.stdAddChar ((u : ZMod q) * x ^ 3 + (v : ZMod q) * x) : ℂ) := by
  rw [cubicCompleteSum_eq_sum_range, sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [CircleMethod.stdExp_div_eq_stdAddChar]; push_cast; rfl

/-- Congruence invariance of `cubicCompleteSum` modulo `q`. -/
theorem cubicCompleteSum_congr {q : ℕ} {u₁ u₂ v₁ v₂ : ℤ}
    (hu : u₁ ≡ u₂ [ZMOD q]) (hv : v₁ ≡ v₂ [ZMOD q]) :
    cubicCompleteSum q u₁ v₁ = cubicCompleteSum q u₂ v₂ := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [Nat.cast_zero, Int.modEq_zero_iff] at hu hv; rw [hu, hv]
  · have : NeZero q := ⟨hq⟩
    rw [cubicCompleteSum_eq_sum_zmod, cubicCompleteSum_eq_sum_zmod]
    have hu_z : (u₁ : ZMod q) = (u₂ : ZMod q) := (ZMod.intCast_eq_intCast_iff u₁ u₂ q).mpr hu
    have hv_z : (v₁ : ZMod q) = (v₂ : ZMod q) := (ZMod.intCast_eq_intCast_iff v₁ v₂ q).mpr hv
    simp only [hu_z, hv_z]

/-- Trivial triangle-inequality bound `‖cubicCompleteSum q u v‖ ≤ q`. -/
theorem norm_cubicCompleteSum_le (q : ℕ) (u v : ℤ) : ‖cubicCompleteSum q u v‖ ≤ q := by
  rw [cubicCompleteSum_def]; exact (norm_sum_le _ _).trans_eq (by simp)

end BasicAPI

/-! ### 2. Chinese Remainder Theorem multiplicativity -/

section CRTMultiplicativity

/-- Unit-scaling equivalence on `ZMod q` from a unit `u : (ZMod q)ˣ`. -/
private def zmodMulUnitEquiv {q : ℕ} (u : (ZMod q)ˣ) : ZMod q ≃ ZMod q where
  toFun x := (u : ZMod q) * x
  invFun x := ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * x
  left_inv x := by
    dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv x := by
    dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

private lemma factorization_mul_eq_left_of_coprime {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) (hp_mem : p ∈ a.primeFactors) :
    (a * b).factorization p = a.factorization p := by
  have hbp : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦
    Finset.disjoint_left.mp hcop.disjoint_primeFactors hp_mem
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp_mem, hd, hb⟩)
  rw [Nat.factorization_mul ha hb, add_apply, hbp, add_zero]

/-- Chinese Remainder Theorem multiplicativity for complete cubic exponential sums: whenever
$\gcd(q_1, q_2) = 1$,
$$
  S(q_1 q_2; u, v) = S(q_1; u q_2^2, v) \cdot S(q_2; u q_1^2, v).
$$ -/
theorem cubicCompleteSum_mul_of_coprime {q₁ q₂ : ℕ} (hcop : q₁.Coprime q₂) (u v : ℤ) :
    cubicCompleteSum (q₁ * q₂) u v =
      cubicCompleteSum q₁ (u * (q₂ : ℤ) ^ 2) v * cubicCompleteSum q₂ (u * (q₁ : ℤ) ^ 2) v := by
  rcases eq_or_ne q₁ 0 with rfl | hq₁; · simp
  rcases eq_or_ne q₂ 0 with rfl | hq₂; · simp
  have : NeZero q₁ := ⟨hq₁⟩
  have : NeZero q₂ := ⟨hq₂⟩
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero hq₁ hq₂⟩
  rw [cubicCompleteSum_eq_sum_zmod, cubicCompleteSum_eq_sum_zmod, cubicCompleteSum_eq_sum_zmod,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let u₂ : (ZMod q₁)ˣ := ZMod.unitOfCoprime q₂ hcop.symm
  let u₁ : (ZMod q₂)ˣ := ZMod.unitOfCoprime q₁ hcop
  let eMul : ZMod q₁ × ZMod q₂ ≃ ZMod q₁ × ZMod q₂ :=
    Equiv.prodCongr (zmodMulUnitEquiv u₂) (zmodMulUnitEquiv u₁)
  let eCRT : ZMod q₁ × ZMod q₂ ≃ ZMod (q₁ * q₂) :=
    eMul.trans (ZMod.chineseRemainder hcop).symm.toEquiv
  refine (Fintype.sum_equiv eCRT _ _ fun ⟨x, y⟩ ↦ ?_).symm
  have hcast_eq : eCRT (x, y) = ((q₂ : ZMod (q₁ * q₂)) * (x.val : ZMod (q₁ * q₂)) +
      (q₁ : ZMod (q₁ * q₂)) * (y.val : ZMod (q₁ * q₂))) := by
    apply (ZMod.chineseRemainder hcop).injective
    rw [show (ZMod.chineseRemainder hcop) (eCRT (x, y)) = eMul (x, y) by simp [eCRT]]
    ext
    · change (u₂ : ZMod q₁) * x = (ZMod.cast _ : ZMod q₁ × ZMod q₂).1
      rw [Prod.fst_zmod_cast]
      change (u₂ : ZMod q₁) * x = ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) _
      rw [map_add, map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_natCast,
        ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]; rfl
    · change (u₁ : ZMod q₂) * y = (ZMod.cast _ : ZMod q₁ × ZMod q₂).2
      rw [Prod.snd_zmod_cast]
      change (u₁ : ZMod q₂) * y = ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) _
      rw [map_add, map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_natCast,
        ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]; rfl
  set a : ℤ := (x.val : ℤ); set b : ℤ := (y.val : ℤ)
  have hL : (ZMod.stdAddChar
      ((u : ZMod (q₁ * q₂)) * (eCRT (x, y)) ^ 3 + (v : ZMod (q₁ * q₂)) * eCRT (x, y)) : ℂ) =
      CircleMethod.stdExp (((u * ((q₂ : ℤ) * a + (q₁ : ℤ) * b) ^ 3 +
        v * ((q₂ : ℤ) * a + (q₁ : ℤ) * b) : ℤ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) := by
    rw [hcast_eq, CircleMethod.stdExp_div_eq_stdAddChar]; congr 2; push_cast [a, b]; ring
  have hR1 : (ZMod.stdAddChar
      (((u * (q₂ : ℤ) ^ 2 : ℤ) : ZMod q₁) * x ^ 3 + (v : ZMod q₁) * x) : ℂ) =
      CircleMethod.stdExp (((u * (q₂ : ℤ) ^ 2 * a ^ 3 + v * a : ℤ) : ℝ) / (q₁ : ℝ)) := by
    rw [CircleMethod.stdExp_div_eq_stdAddChar]; congr 2; push_cast
    rw [show (a : ZMod q₁) = x by simp [a]]
  have hR2 : (ZMod.stdAddChar
      (((u * (q₁ : ℤ) ^ 2 : ℤ) : ZMod q₂) * y ^ 3 + (v : ZMod q₂) * y) : ℂ) =
      CircleMethod.stdExp (((u * (q₁ : ℤ) ^ 2 * b ^ 3 + v * b : ℤ) : ℝ) / (q₂ : ℝ)) := by
    rw [CircleMethod.stdExp_div_eq_stdAddChar]; congr 2; push_cast
    rw [show (b : ZMod q₂) = y by simp [b]]
  rw [hL, hR1, hR2]
  have hq₁_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁
  have hq₂_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂
  set K : ℤ := 3 * u * ((q₂ : ℤ) * a ^ 2 * b + (q₁ : ℤ) * a * b ^ 2)
  have harg : ((u * ((q₂ : ℤ) * a + (q₁ : ℤ) * b) ^ 3 +
        v * ((q₂ : ℤ) * a + (q₁ : ℤ) * b) : ℤ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) =
      ((u * (q₂ : ℤ) ^ 2 * a ^ 3 + v * a : ℤ) : ℝ) / (q₁ : ℝ) +
        ((u * (q₁ : ℤ) ^ 2 * b ^ 3 + v * b : ℤ) : ℝ) / (q₂ : ℝ) + (K : ℝ) := by
    push_cast [K]; field_simp [hq₁_ne, hq₂_ne]; ring
  rw [harg, CircleMethod.stdExp_add_intCast, CircleMethod.stdExp_add]

/-- Prime-power factorization of `cubicCompleteSum q u v` for any $q \ge 1$. -/
theorem cubicCompleteSum_eq_prod_primeFactors {q : ℕ} (hq : 1 ≤ q) (u v : ℤ) :
    cubicCompleteSum q u v =
      ∏ p ∈ q.primeFactors,
        cubicCompleteSum (p ^ q.factorization p)
          (u * ((q / p ^ q.factorization p : ℕ) : ℤ) ^ 2) v := by
  have haux : ∀ n : ℕ, 1 ≤ n → ∀ w : ℤ,
      cubicCompleteSum n w v =
        ∏ p ∈ n.primeFactors,
          cubicCompleteSum (p ^ n.factorization p)
            (w * ((n / p ^ n.factorization p : ℕ) : ℤ) ^ 2) v := by
    intro n
    induction n using Nat.recOnPrimeCoprime with
    | zero => intro h0; omega
    | prime_pow p l hp =>
      intro _ w; rcases eq_or_ne l 0 with rfl | hl0; · simp
      rw [Nat.primeFactors_pow p hl0, hp.primeFactors, Finset.prod_singleton,
        hp.factorization_pow, Finsupp.single_eq_same, Nat.div_self (pow_pos hp.pos l)]; simp
    | coprime a b ha hb hcop iha ihb =>
      intro _ w
      rw [cubicCompleteSum_mul_of_coprime hcop w v, iha (by omega) (w * (b : ℤ) ^ 2),
        ihb (by omega) (w * (a : ℤ) ^ 2), Nat.primeFactors_mul (by omega) (by omega),
        Finset.prod_union hcop.disjoint_primeFactors]
      congr 1
      · refine Finset.prod_congr rfl fun p hp_mem ↦ ?_
        rw [factorization_mul_eq_left_of_coprime (by omega) (by omega) hcop hp_mem,
          Nat.mul_div_right_comm (Nat.ordProj_dvd a p) b]
        congr 1; push_cast; ring
      · refine Finset.prod_congr rfl fun p hp_mem ↦ ?_
        rw [mul_comm a b,
          factorization_mul_eq_left_of_coprime (by omega) (by omega) hcop.symm hp_mem,
          mul_comm b a, Nat.mul_div_assoc a (Nat.ordProj_dvd b p)]
        congr 1; push_cast; ring
  exact haux q hq u

/-- Prime-power norm factorization inequality for `cubicCompleteSum q u v` valid for all
`q : ℕ`. -/
theorem norm_cubicCompleteSum_le_prod_primeFactors (q : ℕ) (u v : ℤ) :
    ‖cubicCompleteSum q u v‖ ≤
      ∏ p ∈ q.primeFactors,
        ‖cubicCompleteSum (p ^ q.factorization p)
          (u * ((q / p ^ q.factorization p : ℕ) : ℤ) ^ 2) v‖ := by
  rcases eq_or_ne q 0 with rfl | hq; · simp
  rw [cubicCompleteSum_eq_prod_primeFactors (Nat.pos_of_ne_zero hq) u v, norm_prod]

end CRTMultiplicativity

/-! ### 3. Prime bound and quadratic Gauss sum modulo odd primes -/

section PrimeAndQuadGauss

/-- Prime-modulus Weil bound for complete cubic exponential sums: for every prime $p$ and integer
$u$ with $p \nmid u$,
$$
  \|S(p; u, v)\| \le 4 \sqrt{p}.
$$ -/
theorem norm_cubicCompleteSum_prime_le {p : ℕ} (hp : p.Prime) {u : ℤ} (hu : ¬ p ∣ u.natAbs)
    (v : ℤ) :
    ‖cubicCompleteSum p u v‖ ≤ 4 * Real.sqrt p := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp5 : p < 5
  · have hsqrt_le : Real.sqrt p ≤ 4 := by
      have h := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : p ≤ 16) : (p : ℝ) ≤ 16)
      rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    have hp_le : (p : ℝ) ≤ 4 * Real.sqrt p := calc
      (p : ℝ) = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
      _ ≤ 4 * Real.sqrt p := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg p)
    exact (norm_cubicCompleteSum_le p u v).trans hp_le
  · let g : AddMonoidAlgebra (ZMod p) ℤ :=
      AddMonoidAlgebra.single (3 : ℤ) (u : ZMod p) +
        AddMonoidAlgebra.single (1 : ℤ) (v : ZMod p)
    have hu_mod : (u : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact fun hd ↦ hu (Int.natCast_dvd.mp hd)
    have hg3 : g.coeff (3 : ℤ) = (u : ZMod p) := by
      dsimp only [g]
      rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by norm_num), add_zero]
    have hg1 : g.coeff (1 : ℤ) = (v : ZMod p) := by
      dsimp only [g]
      rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, add_apply,
        Finsupp.single_eq_of_ne (by norm_num), Finsupp.single_eq_same, zero_add]
    have hg_supp : g.coeff.support ⊆ ({(3 : ℤ), 1} : Finset ℤ) := by
      intro e he
      rcases Finset.mem_union.mp (Finsupp.support_add he) with h3 | h1
      · simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h3)]
      · simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
    have hbd : ∀ e ∈ g.coeff.support, -(0 : ℤ) ≤ e ∧ e ≤ 3 := fun e he ↦ by
      rcases Finset.mem_insert.mp (hg_supp he) with rfl | he1
      · norm_num
      · rw [Finset.mem_singleton.mp he1]; norm_num
    have hbw := norm_laurentExpSum_oneVar_prime_le g 0 3 (Or.inr (by norm_num))
      (fun e he ↦ (hbd e he).1) (fun e he ↦ (hbd e he).2) (fun h ↦ (Nat.not_lt_zero _ h).elim)
      (fun _ ↦ Finsupp.mem_support_iff.mpr
        (by change g.coeff (3 : ℤ) ≠ 0; rw [hg3]; exact hu_mod))
      (fun h ↦ (Nat.not_lt_zero _ h).elim)
      (fun _ ↦ Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega))
    have heval : ∀ w : (ZMod p)ˣ,
        (g.coeff.sum fun e c ↦ c * ((w ^ e : (ZMod p)ˣ) : ZMod p)) =
          (u : ZMod p) * (w : ZMod p) ^ 3 + (v : ZMod p) * (w : ZMod p) := fun w ↦ by
      rw [Finsupp.sum, Finset.sum_subset hg_supp (fun e _ he ↦ by
        simp [Finsupp.notMem_support_iff.mp he]), Finset.sum_pair (by norm_num)]
      change g.coeff (3 : ℤ) * ((w ^ (3 : ℤ) : (ZMod p)ˣ) : ZMod p) +
        g.coeff (1 : ℤ) * ((w ^ (1 : ℤ) : (ZMod p)ˣ) : ZMod p) = _
      rw [hg3, hg1, zpow_one, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
        Units.val_pow_eq_pow_val]
    have hsplit : cubicCompleteSum p u v = 1 + ∑ w : (ZMod p)ˣ,
        (ZMod.stdAddChar (g.coeff.sum fun e c ↦ c * ((w ^ e : (ZMod p)ˣ) : ZMod p)) : ℂ) := by
      rw [cubicCompleteSum_eq_sum_zmod, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
      congr 1; · simp
      refine (Finset.sum_bij (s := (Finset.univ : Finset (ZMod p)ˣ))
        (t := Finset.univ.erase (0 : ZMod p)) (fun w _ ↦ (w : ZMod p))
        (fun w _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero w, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Units.ext h)
        (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
        (fun w _ ↦ by rw [heval w])).symm
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt p := by
      simpa using Real.sqrt_le_sqrt (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ p)
    rw [hsplit]
    calc
      ‖1 + ∑ w : (ZMod p)ˣ, (ZMod.stdAddChar
          (g.coeff.sum fun e c ↦ c * ((w ^ e : (ZMod p)ˣ) : ZMod p)) : ℂ)‖
        ≤ 1 + ‖∑ w : (ZMod p)ˣ, (ZMod.stdAddChar
            (g.coeff.sum fun e c ↦ c * ((w ^ e : (ZMod p)ˣ) : ZMod p)) : ℂ)‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_one])
      _ ≤ 1 + ((0 + 3 : ℕ) : ℝ) * Real.sqrt p := add_le_add le_rfl hbw
      _ ≤ 4 * Real.sqrt p := by norm_num; linarith

/-- Quadratic Gauss sum norm-square identity modulo an odd prime $p$: for any $A, B \in
\mathbb{Z}/p\mathbb{Z}$ with $A \neq 0$,
$$
  \left\| \sum_{z \in \mathbb{Z}/p\mathbb{Z}} e_p(A z^2 + B z) \right\|^2 = p.
$$ -/
theorem norm_sq_sum_stdAddChar_quad {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A : ZMod p}
    (hA : A ≠ 0) (B : ZMod p) :
    ‖∑ z : ZMod p, (ZMod.stdAddChar (A * z ^ 2 + B * z) : ℂ)‖ ^ 2 = p := by
  have hp : p.Prime := Fact.out
  let S : ℂ := ∑ z : ZMod p, (ZMod.stdAddChar (A * z ^ 2 + B * z) : ℂ)
  have hstar : ∀ x : ZMod p,
      star (ZMod.stdAddChar x : ℂ) = (ZMod.stdAddChar (-x) : ℂ) := fun x ↦ by
    rw [ZMod.stdAddChar_apply, Complex.star_def, ← Circle.coe_inv_eq_conj,
      ← AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]
  have hnorm_sq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hprod : S * star S = (p : ℂ) := by
    dsimp only [S]; rw [star_sum, Finset.mul_sum]; simp_rw [hstar, Finset.sum_mul]
    have hshift : ∀ z₂ : ZMod p,
        ∑ z₁ : ZMod p, (ZMod.stdAddChar (A * z₁ ^ 2 + B * z₁) : ℂ) *
            (ZMod.stdAddChar (-(A * z₂ ^ 2 + B * z₂)) : ℂ) =
          ∑ h : ZMod p, (ZMod.stdAddChar (A * h ^ 2 + B * h) : ℂ) *
            (ZMod.stdAddChar (z₂ * (2 * A * h)) : ℂ) := fun z₂ ↦ by
      refine (Fintype.sum_equiv (Equiv.addLeft z₂) _ _ fun h ↦ ?_).symm
      rw [Equiv.coe_addLeft, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      exact congrArg (fun t : ZMod p ↦ (ZMod.stdAddChar t : ℂ)) (by ring)
    simp_rw [hshift]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
    have h2 : (2 : ZMod p) ≠ 0 := by
      have hp_gt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
      rw [ne_eq, ← Nat.cast_ofNat (n := 2), ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by norm_num) hp_gt
    have hzero : ∀ h : ZMod p, 2 * A * h = 0 ↔ h = 0 := fun h ↦
      ⟨fun hh ↦ (mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2 hA),
        fun hh ↦ by rw [hh, mul_zero]⟩
    simp_rw [hzero]; simp [ZMod.card p]
  exact Complex.ofReal_injective (hnorm_sq.trans (by simpa using hprod))

end PrimeAndQuadGauss

/-! ### 4. Prime-power splitting and quadratic congruence root bounds -/

section PrimePowerHelpers

private lemma not_dvd_three_mul {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {u : ℤ}
    (hu : ¬ p ∣ u.natAbs) : ¬ p ∣ (3 * u).natAbs := by
  rw [Int.natAbs_mul]
  exact hp.not_dvd_mul
    (fun hd ↦ hp3 ((Nat.dvd_prime Nat.prime_three).mp hd |>.resolve_left hp.ne_one)) hu

private lemma sum_range_mul_eq (a b : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.range (a * b), f n =
      ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, f (x + a * y) := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ p.1 + a * p.2)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2 ⊢
    have hmul : a * (p.2 + 1) ≤ a * b := Nat.mul_le_mul_left a hp2
    nlinarith
  · rcases Finset.mem_product.mp hp₁ with ⟨h11, _⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h21, _⟩
    rw [Finset.mem_range] at h11 h21
    have hmod : p₁.1 = p₂.1 := by
      have h := congrArg (· % a) heq
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h11, Nat.mod_eq_of_lt h21] at h
    exact Prod.ext hmod (Nat.mul_left_cancel (Nat.pos_of_ne_zero ha) (by omega))
  · rw [Finset.mem_range] at hn
    exact ⟨(n % a, n / a), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.mod_lt n (Nat.pos_of_ne_zero ha)), Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hn)⟩,
      Nat.mod_add_div n a⟩

private lemma sum_range_stdExp_mul_div (b : ℕ) [NeZero b] (A : ℤ) :
    ∑ y ∈ Finset.range b, CircleMethod.stdExp (((A * (y : ℤ) : ℤ) : ℝ) / b) =
      if (b : ℤ) ∣ A then (b : ℂ) else 0 := by
  have hrew : ∀ n ∈ Finset.range b,
      CircleMethod.stdExp (((A * (n : ℤ) : ℤ) : ℝ) / b) =
        (ZMod.stdAddChar ((n : ZMod b) * (A : ZMod b)) : ℂ) := fun n _ ↦ by
    rw [CircleMethod.stdExp_div_eq_stdAddChar]; congr 2; push_cast; ring
  rw [Finset.sum_congr rfl hrew, ← sum_zmod_eq_sum_range (q := b)
    (fun y ↦ (ZMod.stdAddChar (y * (A : ZMod b)) : ℂ)),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar b)]
  have hiff : (A : ZMod b) = 0 ↔ (b : ℤ) ∣ A := ZMod.intCast_zmod_eq_zero_iff_dvd A b
  by_cases hA : (b : ℤ) ∣ A
  · simp [hA, hiff.mpr hA, ZMod.card]
  · simp [hA, mt hiff.mp hA]

private lemma cubicCompleteSum_prime_pow_split {p l k : ℕ} (hp : p.Prime)
    (hkl : k ≤ l) (hk2 : l ≤ 2 * k) (u v : ℤ) :
    cubicCompleteSum (p ^ l) u v =
      (p ^ (l - k) : ℂ) *
        ∑ x ∈ (Finset.range (p ^ k)).filter
            (fun (x : ℕ) ↦ ((p ^ (l - k) : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v),
          CircleMethod.stdExp (((u * (x : ℤ) ^ 3 + v * (x : ℤ) : ℤ) : ℝ) / (p ^ l : ℕ)) := by
  have hk3 : l ≤ 3 * k := by omega
  have hpow_mul : p ^ l = p ^ k * p ^ (l - k) := by rw [← pow_add, Nat.add_sub_of_le hkl]
  have : NeZero (p ^ (l - k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpl_ne : (p : ℝ) ^ l ≠ 0 := pow_ne_zero l (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hpk_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [cubicCompleteSum_eq_sum_range, hpow_mul, sum_range_mul_eq (p ^ k) (p ^ (l - k)), ← hpow_mul]
  have hinner : ∀ x : ℕ,
      (∑ y ∈ Finset.range (p ^ (l - k)),
          CircleMethod.stdExp (((u * ((x + p ^ k * y : ℕ) : ℤ) ^ 3 +
            v * ((x + p ^ k * y : ℕ) : ℤ) : ℤ) : ℝ) / (p ^ l : ℕ))) =
        (if ((p ^ (l - k) : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v then (p : ℂ) ^ (l - k) else 0) *
          CircleMethod.stdExp
            (((u * (x : ℤ) ^ 3 + v * (x : ℤ) : ℤ) : ℝ) / (p ^ l : ℕ)) := fun x ↦ by
    have hterm : ∀ y : ℕ,
        CircleMethod.stdExp (((u * ((x + p ^ k * y : ℕ) : ℤ) ^ 3 +
          v * ((x + p ^ k * y : ℕ) : ℤ) : ℤ) : ℝ) / (p ^ l : ℕ)) =
        CircleMethod.stdExp (((u * (x : ℤ) ^ 3 + v * (x : ℤ) : ℤ) : ℝ) / (p ^ l : ℕ)) *
        CircleMethod.stdExp
          ((((3 * u * (x : ℤ) ^ 2 + v) * (y : ℤ) : ℤ) : ℝ) / (p ^ (l - k) : ℕ)) := fun y ↦ by
      set K : ℤ := 3 * u * (x : ℤ) * ((p ^ (2 * k - l) : ℕ) : ℤ) * (y : ℤ) ^ 2 +
        u * ((p ^ (3 * k - l) : ℕ) : ℤ) * (y : ℤ) ^ 3
      have hpow_l : (p : ℝ) ^ l = (p : ℝ) ^ k * (p : ℝ) ^ (l - k) := by exact_mod_cast hpow_mul
      have hpow_2k : (p : ℝ) ^ (2 * k - l) * (p : ℝ) ^ l = ((p : ℝ) ^ k) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hk2, ← pow_mul, mul_comm 2 k]
      have hpow_3k : (p : ℝ) ^ (3 * k - l) * (p : ℝ) ^ l = ((p : ℝ) ^ k) ^ 3 := by
        rw [← pow_add, Nat.sub_add_cancel hk3, ← pow_mul, mul_comm 3 k]
      have hnum : (u : ℝ) * ((x : ℝ) + (p : ℝ) ^ k * (y : ℝ)) ^ 3 +
          (v : ℝ) * ((x : ℝ) + (p : ℝ) ^ k * (y : ℝ)) =
          ((u : ℝ) * (x : ℝ) ^ 3 + (v : ℝ) * (x : ℝ)) +
            ((3 * (u : ℝ) * (x : ℝ) ^ 2 + (v : ℝ)) * (y : ℝ)) * (p : ℝ) ^ k +
            (3 * (u : ℝ) * (x : ℝ) * (p : ℝ) ^ (2 * k - l) * (y : ℝ) ^ 2 +
              (u : ℝ) * (p : ℝ) ^ (3 * k - l) * (y : ℝ) ^ 3) * (p : ℝ) ^ l := by
        linear_combination
          -3 * (u : ℝ) * (x : ℝ) * (y : ℝ) ^ 2 * hpow_2k - (u : ℝ) * (y : ℝ) ^ 3 * hpow_3k
      have hmid : ((3 * (u : ℝ) * (x : ℝ) ^ 2 + (v : ℝ)) * (y : ℝ)) * (p : ℝ) ^ k / (p : ℝ) ^ l =
          ((3 * (u : ℝ) * (x : ℝ) ^ 2 + (v : ℝ)) * (y : ℝ)) / (p : ℝ) ^ (l - k) := by
        rw [hpow_l, mul_comm ((p : ℝ) ^ k) _, mul_div_mul_right _ _ hpk_ne]
      have harg : ((u * ((x + p ^ k * y : ℕ) : ℤ) ^ 3 +
            v * ((x + p ^ k * y : ℕ) : ℤ) : ℤ) : ℝ) / (p ^ l : ℕ) =
          ((u * (x : ℤ) ^ 3 + v * (x : ℤ) : ℤ) : ℝ) / (p ^ l : ℕ) +
            (((3 * u * (x : ℤ) ^ 2 + v) * (y : ℤ) : ℤ) : ℝ) / (p ^ (l - k) : ℕ) + (K : ℝ) := by
        push_cast [K]; rw [hnum, add_div, add_div, mul_div_cancel_right₀ _ hpl_ne, hmid]
      rw [harg, CircleMethod.stdExp_add_intCast, CircleMethod.stdExp_add]
    simp_rw [hterm, ← Finset.mul_sum, sum_range_stdExp_mul_div (p ^ (l - k)), mul_comm]
    push_cast; rfl
  simp_rw [hinner]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

private lemma pow_ceil_half_dvd_of_pow_dvd_sq {p s x : ℕ} (hp : p.Prime) (hdvd : p ^ s ∣ x ^ 2) :
    p ^ ((s + 1) / 2) ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  · rw [hp.pow_dvd_iff_le_factorization hx]
    have hsq := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hx)).mp hdvd
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hsq; omega

private lemma card_filter_dvd_range_mul {a b : ℕ} :
    ((Finset.range (a * b)).filter (fun x ↦ a ∣ x)).card ≤ b := by
  conv_rhs => rw [← Finset.card_range b]
  refine Finset.card_le_card_of_injOn (· / a) (fun x hx ↦ Finset.mem_coe.mpr
    (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul
      (Finset.mem_range.mp (Finset.mem_filter.mp hx).1))))
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      dsimp only at heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx₁).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp hx₂).2, heq])

private lemma dvd_quad_mod {m x : ℕ} {a b : ℤ} (hx : (m : ℤ) ∣ a * (x : ℤ) ^ 2 + b) :
    (m : ℤ) ∣ a * ((x % m : ℕ) : ℤ) ^ 2 + b := by
  have hm_eq : ((x % m : ℕ) : ℤ) + (m : ℤ) * ((x / m : ℕ) : ℤ) = (x : ℤ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  have hmod : (m : ℤ) ∣ (x : ℤ) - ((x % m : ℕ) : ℤ) := ⟨(x / m : ℕ), by linarith⟩
  exact (dvd_sub_right hx).mp <|
    (show (a * (x : ℤ) ^ 2 + b) - (a * ((x % m : ℕ) : ℤ) ^ 2 + b) =
      a * ((x : ℤ) + ((x % m : ℕ) : ℤ)) * ((x : ℤ) - ((x % m : ℕ) : ℤ)) by ring) ▸
    dvd_mul_of_dvd_right hmod _

private lemma card_filter_quad_congr_lift {m k : ℕ} (hm : 0 < m) (_hk : 0 < k) (a b : ℤ) :
    ((Finset.range (m * k)).filter (fun (x : ℕ) ↦ (m : ℤ) ∣ a * (x : ℤ) ^ 2 + b)).card ≤
      ((Finset.range m).filter (fun (x : ℕ) ↦ (m : ℤ) ∣ a * (x : ℤ) ^ 2 + b)).card * k := by
  conv_rhs => rw [← Finset.card_range k, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun x ↦ (x % m, x / m)) (fun x hx ↦ ?_)
    (fun x₁ _ x₂ _ heq ↦ ?_)
  · rcases Finset.mem_filter.mp hx with ⟨hx_r, hx_d⟩
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt x hm), dvd_quad_mod hx_d⟩,
      Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (Finset.mem_range.mp hx_r))⟩)
  · have heq' := Prod.ext_iff.mp heq; dsimp only at heq'
    rw [← Nat.mod_add_div x₁ m, ← Nat.mod_add_div x₂ m, heq'.1, heq'.2]

private lemma two_pow_sub_one_dvd_of_dvd_mul_not_four_dvd {t : ℕ} (ht : 1 ≤ t) {a b : ℤ}
    (hdvd : ((2 ^ t : ℕ) : ℤ) ∣ a * b) (hb4 : ¬ (4 : ℤ) ∣ b) :
    ((2 ^ (t - 1) : ℕ) : ℤ) ∣ a := by
  set g1 := Nat.gcd (2 ^ t) b.natAbs
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left _ (pow_pos (by norm_num) t)
  have hg1_dvd : g1 ∣ 2 ^ t := Nat.gcd_dvd_left _ _
  obtain ⟨k, _, hgk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg1_dvd
  have hk_lt : k < 2 := by
    by_contra hk2
    have h4 : (2 ^ 2 : ℕ) ∣ b.natAbs :=
      ((Nat.pow_dvd_pow 2 (by omega)).trans hgk.symm.dvd).trans (Nat.gcd_dvd_right _ _)
    exact hb4 (by simpa using Int.natCast_dvd.mpr h4)
  have hg1_dvd2 : g1 ∣ 2 := by rw [hgk, ← pow_one 2]; exact Nat.pow_dvd_pow 2 (by omega)
  have hcop : Nat.Coprime (2 ^ t / g1) (b.natAbs / g1) := Nat.coprime_div_gcd_div_gcd hg1_pos
  have hnat_div : 2 ^ t / g1 ∣ a.natAbs * (b.natAbs / g1) := by
    refine (Nat.mul_dvd_mul_iff_left hg1_pos).mp ?_
    rw [Nat.mul_div_cancel' hg1_dvd, mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hdvd
  have h2t_sub : 2 ^ (t - 1) ∣ 2 ^ t / g1 := (Nat.dvd_div_iff_mul_dvd hg1_dvd).mpr <|
    (Nat.mul_dvd_mul_right hg1_dvd2 (2 ^ (t - 1))).trans
      (by rw [← pow_succ', Nat.sub_add_cancel ht])
  exact Int.natCast_dvd.mpr (h2t_sub.trans (hcop.dvd_of_dvd_mul_right hnat_div))

private lemma card_filter_quad_congr_prime_pow_base {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    {a : ℤ} (ha : ¬ p ∣ a.natAbs) {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    ((Finset.range (p ^ t)).filter
        (fun (x : ℕ) ↦ ((p ^ t : ℕ) : ℤ) ∣ a * (x : ℤ) ^ 2 + b)).card ≤
      if p = 2 then 4 else 2 := by
  classical
  set S := (Finset.range (p ^ t)).filter
    (fun (x : ℕ) ↦ ((p ^ t : ℕ) : ℤ) ∣ a * (x : ℤ) ^ 2 + b)
  rcases S.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
  · rw [hemp, Finset.card_empty]; split_ifs <;> norm_num
  · have hz₀_dvd : ((p ^ t : ℕ) : ℤ) ∣ a * (z₀ : ℤ) ^ 2 + b := (Finset.mem_filter.mp hz₀).2
    have hz₀_ndvd : ¬ p ∣ z₀ := fun hdz ↦ hb <| (Int.dvd_add_right
      (dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hdz) (by norm_num)) a)).mp
      (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))) hz₀_dvd)
    have hcop_a : IsCoprime a ((p ^ t : ℕ) : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr ((hp.coprime_iff_not_dvd.mpr ha).symm.pow_right t)
    have hmul_dvd : ∀ y ∈ S, ((p ^ t : ℕ) : ℤ) ∣ ((y : ℤ) - z₀) * ((y : ℤ) + z₀) := fun y hy ↦
      hcop_a.symm.dvd_of_dvd_mul_left <|
        (show a * (((y : ℤ) - z₀) * ((y : ℤ) + z₀)) =
          (a * (y : ℤ) ^ 2 + b) - (a * (z₀ : ℤ) ^ 2 + b) by ring) ▸
        dvd_sub (Finset.mem_filter.mp hy).2 hz₀_dvd
    have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
    split_ifs with hp2
    · subst hp2
      have hdvd_half : ∀ y ∈ S,
          ((2 ^ (t - 1) : ℕ) : ℤ) ∣ ((y : ℤ) - z₀) ∨
            ((2 ^ (t - 1) : ℕ) : ℤ) ∣ ((y : ℤ) + z₀) := fun y hy ↦ by
        by_cases h4 : (4 : ℤ) ∣ ((y : ℤ) - z₀)
        · have h4not : ¬ (4 : ℤ) ∣ ((y : ℤ) + z₀) := fun h4' ↦ by
            obtain ⟨k, hk⟩ := dvd_sub h4' h4
            exact hz₀_ndvd (Int.natCast_dvd_natCast.mp ⟨k, by omega⟩)
          exact Or.inl (two_pow_sub_one_dvd_of_dvd_mul_not_four_dvd ht (hmul_dvd y hy) h4not)
        · exact Or.inr (two_pow_sub_one_dvd_of_dvd_mul_not_four_dvd ht
            (mul_comm ((y : ℤ) - z₀) ((y : ℤ) + z₀) ▸ hmul_dvd y hy) h4)
      have hcard_c : ∀ c : ℤ,
          (S.filter (fun (y : ℕ) ↦ ((2 ^ (t - 1) : ℕ) : ℤ) ∣ (y : ℤ) - c)).card ≤ 2 := fun c ↦ by
        conv_rhs => rw [← Finset.card_range 2]
        refine Finset.card_le_card_of_injOn (· / 2 ^ (t - 1)) (fun y hy ↦
          Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul
            ((by rw [← pow_succ, Nat.sub_add_cancel ht] : 2 ^ t = 2 ^ (t - 1) * 2) ▸
              Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1))))
          (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
        have hsub : ((2 ^ (t - 1) : ℕ) : ℤ) ∣ (y₁ : ℤ) - (y₂ : ℤ) :=
          (show (y₁ : ℤ) - (y₂ : ℤ) = ((y₁ : ℤ) - c) - ((y₂ : ℤ) - c) by ring) ▸
            dvd_sub (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
        have hmod : y₁ % 2 ^ (t - 1) = y₂ % 2 ^ (t - 1) := by
          rw [← ZMod.natCast_eq_natCast_iff', ← sub_eq_zero,
            show (y₁ : ZMod (2 ^ (t - 1))) - (y₂ : ZMod (2 ^ (t - 1))) =
              (((y₁ : ℤ) - (y₂ : ℤ) : ℤ) : ZMod (2 ^ (t - 1))) by push_cast; rfl,
            ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hsub
        dsimp only at heq
        rw [← Nat.mod_add_div y₁ (2 ^ (t - 1)), ← Nat.mod_add_div y₂ (2 ^ (t - 1)), hmod, heq]
      refine (Finset.card_le_card (s := S)
        (t := S.filter (fun (y : ℕ) ↦ ((2 ^ (t - 1) : ℕ) : ℤ) ∣ (y : ℤ) - z₀) ∪
          S.filter (fun (y : ℕ) ↦ ((2 ^ (t - 1) : ℕ) : ℤ) ∣ (y : ℤ) + z₀)) fun y hy ↦
        (hdvd_half y hy).elim
          (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h⟩))
          (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h⟩))).trans
        ((Finset.card_union_le _ _).trans (by
          have h2 := hcard_c (-z₀); simp only [sub_neg_eq_add] at h2
          exact add_le_add (hcard_c z₀) h2))
    · set z := (z₀ : ZMod (p ^ t))
      have hcop_z : ∀ w : ℤ, ¬ (p : ℤ) ∣ w → IsCoprime w ((p ^ t : ℕ) : ℤ) := fun w hw ↦
        Int.isCoprime_iff_nat_coprime.mpr
          ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hw (Int.natCast_dvd.mpr hd)).symm.pow_right t)
      have hz_mem : ∀ y ∈ S,
          (y : ZMod (p ^ t)) ∈ ({z, -z} : Finset (ZMod (p ^ t))) := fun y hy ↦ by
        have hnot_both : ¬ (p : ℤ) ∣ ((y : ℤ) - z₀) ∨ ¬ (p : ℤ) ∣ ((y : ℤ) + z₀) := by
          by_contra! hall
          have hdiff : (p : ℤ) ∣ 2 * (z₀ : ℤ) :=
            (show 2 * (z₀ : ℤ) = ((y : ℤ) + z₀) - ((y : ℤ) - z₀) by ring) ▸
              dvd_sub hall.2 hall.1
          rcases (Int.prime_iff_natAbs_prime.mpr (by simpa)).dvd_mul.mp hdiff with hp2' | hpz
          · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp
              (Int.natCast_dvd_natCast.mp hp2') |>.resolve_left hp.ne_one)
          · exact hz₀_ndvd (Int.natCast_dvd_natCast.mp hpz)
        rcases hnot_both with hpsub | hpadd
        · have heq : (y : ZMod (p ^ t)) = -z := by
            rw [← sub_eq_zero, sub_neg_eq_add, show (y : ZMod (p ^ t)) + z =
              (((y : ℤ) + z₀ : ℤ) : ZMod (p ^ t)) by push_cast; rfl,
              ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact (hcop_z _ hpsub).symm.dvd_of_dvd_mul_left (hmul_dvd y hy)
          simp [heq]
        · have heq : (y : ZMod (p ^ t)) = z := by
            rw [← sub_eq_zero, show (y : ZMod (p ^ t)) - z =
              (((y : ℤ) - z₀ : ℤ) : ZMod (p ^ t)) by push_cast; rfl,
              ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact (hcop_z _ hpadd).symm.dvd_of_dvd_mul_right (hmul_dvd y hy)
          simp [heq]
      calc
        S.card ≤ ({z, -z} : Finset (ZMod (p ^ t))).card :=
          Finset.card_le_card_of_injOn (fun y : ℕ ↦ (y : ZMod (p ^ t))) hz_mem
            (fun y₁ hy₁ y₂ hy₂ heq ↦ by
              dsimp only at heq; have hv := congrArg ZMod.val heq
              rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy₁).1),
                ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy₂).1)] at hv)
        _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)

private lemma card_filter_quad_congr_sq_le {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    {a : ℤ} (ha : ¬ p ∣ a.natAbs) (b : ℤ) :
    ((Finset.range (p ^ s)).filter
        (fun (x : ℕ) ↦ ((p ^ s : ℕ) : ℤ) ∣ a * (x : ℤ) ^ 2 + b)).card ^ 2 ≤
      (if p = 2 then 16 else 4) * Nat.gcd (p ^ s) b.natAbs := by
  set S := (Finset.range (p ^ s)).filter
    (fun (x : ℕ) ↦ ((p ^ s : ℕ) : ℤ) ∣ a * (x : ℤ) ^ 2 + b)
  set g := Nat.gcd (p ^ s) b.natAbs
  obtain ⟨r, hr_le, hg⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ s) b.natAbs)
  rcases eq_or_lt_of_le hr_le with hrs | hr_lt
  · have hps_dvd_b : ((p ^ s : ℕ) : ℤ) ∣ b :=
      Int.natCast_dvd.mpr ((hrs ▸ hg) ▸ Nat.gcd_dvd_right (p ^ s) b.natAbs)
    have hsub : S ⊆ (Finset.range (p ^ ((s + 1) / 2) * p ^ (s - (s + 1) / 2))).filter
        (fun (x : ℕ) ↦ p ^ ((s + 1) / 2) ∣ x) := fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨by rw [← pow_add, Nat.add_sub_of_le (by omega)]; exact hx.1, ?_⟩
      have hnat : p ^ s ∣ a.natAbs * x ^ 2 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using
          Int.natCast_dvd.mp ((Int.dvd_add_left hps_dvd_b).mp hx.2)
      exact pow_ceil_half_dvd_of_pow_dvd_sq hp
        (((hp.coprime_iff_not_dvd.mpr ha).pow_left s).dvd_of_dvd_mul_left hnat)
    have hcard_le : S.card ≤ p ^ (s - (s + 1) / 2) :=
      (Finset.card_le_card hsub).trans card_filter_dvd_range_mul
    exact (calc
      S.card ^ 2 ≤ (p ^ (s - (s + 1) / 2)) ^ 2 := Nat.pow_le_pow_left hcard_le 2
      _ = p ^ (2 * (s - (s + 1) / 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos (by omega)
      _ = g := (hrs ▸ hg).symm).trans (Nat.le_mul_of_pos_left g (by split_ifs <;> norm_num))
  · have hpr_dvd_b : p ^ r ∣ b.natAbs := hg ▸ Nat.gcd_dvd_right (p ^ s) b.natAbs
    have hpr1_ndvd_b : ¬ p ^ (r + 1) ∣ b.natAbs := fun hd ↦ by
      have h1' : p ^ (r + 1) ∣ p ^ r := hg ▸ Nat.dvd_gcd (Nat.pow_dvd_pow p hr_lt) hd
      have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1'; omega
    obtain ⟨b₀, hb₀⟩ := Int.natCast_dvd.mpr hpr_dvd_b
    have hb₀_ndvd : ¬ (p : ℤ) ∣ b₀ := fun ⟨k, hk⟩ ↦ hpr1_ndvd_b <|
      Int.natCast_dvd.mp ⟨k, by rw [hb₀, hk]; push_cast [pow_succ]; ring⟩
    have hd_ceil : ∀ x ∈ S, p ^ ((r + 1) / 2) ∣ x := fun x hx ↦ by
      have hpr_dvd_ax2 : ((p ^ r : ℕ) : ℤ) ∣ a * (x : ℤ) ^ 2 := (Int.dvd_add_left ⟨b₀, hb₀⟩).mp
        (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hr_lt.le))
          (Finset.mem_filter.mp hx).2)
      have hnat : p ^ r ∣ a.natAbs * x ^ 2 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp hpr_dvd_ax2
      exact pow_ceil_half_dvd_of_pow_dvd_sq hp
        (((hp.coprime_iff_not_dvd.mpr ha).pow_left r).dvd_of_dvd_mul_left hnat)
    rcases Nat.even_or_odd r with ⟨e, he⟩ | ⟨e, he⟩
    · have hr2e : r = 2 * e := by omega
      have h2e_lt : 2 * e < s := hr2e ▸ hr_lt
      set t := s - 2 * e
      have ht : 1 ≤ t := by omega
      set S₀ := (Finset.range (p ^ t)).filter
        (fun (y : ℕ) ↦ ((p ^ t : ℕ) : ℤ) ∣ a * (y : ℤ) ^ 2 + b₀)
      have hcard_S0 := card_filter_quad_congr_prime_pow_base hp ht ha hb₀_ndvd
      have hpe_dvd : ∀ x ∈ S, p ^ e ∣ x := fun x hx ↦ (by omega : (r + 1) / 2 = e) ▸ hd_ceil x hx
      have hS_inj : S.card ≤ ((Finset.range (p ^ t * p ^ e)).filter
          (fun (y : ℕ) ↦ ((p ^ t : ℕ) : ℤ) ∣ a * (y : ℤ) ^ 2 + b₀)).card := by
        refine Finset.card_le_card_of_injOn (· / p ^ e) (fun x hx ↦ ?_)
          (fun x₁ hx₁ x₂ hx₂ heq ↦ by
            dsimp only at heq
            rw [← Nat.mul_div_cancel' (hpe_dvd x₁ hx₁), ← Nat.mul_div_cancel' (hpe_dvd x₂ hx₂),
              heq])
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
        · exact Nat.div_lt_of_lt_mul
            ((by rw [← pow_add, ← pow_add]; congr 1; dsimp only [t]; omega :
                p ^ s = p ^ e * (p ^ t * p ^ e)) ▸
              Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
        · have hpr_pos : ((p ^ r : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos r).ne'
          refine (mul_dvd_mul_iff_left hpr_pos).mp ?_
          have hmul_ps : ((p ^ r : ℕ) : ℤ) * ((p ^ t : ℕ) : ℤ) = ((p ^ s : ℕ) : ℤ) := by
            exact_mod_cast (by rw [← pow_add]; congr 1; dsimp only [t]; omega :
              p ^ r * p ^ t = p ^ s)
          have hx_eq : (x : ℤ) = (p ^ e : ℕ) * ((x / p ^ e : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' (hpe_dvd x hx)).symm
          have hpr_eq : ((p ^ r : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) ^ 2 := by
            exact_mod_cast (by rw [hr2e, mul_comm, pow_mul] : p ^ r = (p ^ e) ^ 2)
          rw [hmul_ps, show ((p ^ r : ℕ) : ℤ) * (a * ((x / p ^ e : ℕ) : ℤ) ^ 2 + b₀) =
            a * (x : ℤ) ^ 2 + b by rw [mul_add, ← hb₀, hx_eq, hpr_eq]; ring]
          exact (Finset.mem_filter.mp hx).2
      have hcard_S : S.card ≤ S₀.card * p ^ e :=
        hS_inj.trans (card_filter_quad_congr_lift (pow_pos hp.pos t) (pow_pos hp.pos e) a b₀)
      calc
        S.card ^ 2 ≤ (S₀.card * p ^ e) ^ 2 := Nat.pow_le_pow_left hcard_S 2
        _ = S₀.card ^ 2 * p ^ r := by rw [mul_pow, ← pow_mul, mul_comm e 2, ← hr2e]
        _ ≤ (if p = 2 then 16 else 4) * g := by
          rw [← hg]; refine Nat.mul_le_mul_right g ?_
          split_ifs at hcard_S0 ⊢ <;> exact (Nat.pow_le_pow_left hcard_S0 2).trans (by norm_num)
    · have hemp : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        have hdx : p ^ (e + 1) ∣ x := (by omega : (r + 1) / 2 = e + 1) ▸ hd_ceil x hx
        have hd_x2 : p ^ (r + 1) ∣ x ^ 2 :=
          (Nat.pow_dvd_pow p (by omega : r + 1 ≤ 2 * (e + 1))).trans
            (by rw [mul_comm 2 (e + 1), pow_mul]; exact pow_dvd_pow_of_dvd hdx 2)
        have hpr1_dvd_sum : ((p ^ (r + 1) : ℕ) : ℤ) ∣ a * (x : ℤ) ^ 2 + b :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hr_lt))
            (Finset.mem_filter.mp hx).2
        exact hpr1_ndvd_b (Int.natCast_dvd.mp ((Int.dvd_add_right
          (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hd_x2) a)).mp hpr1_dvd_sum))
      rw [hemp, Finset.card_empty, zero_pow (by norm_num)]; exact Nat.zero_le _

private lemma card_filter_quad_congr_real_le {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    {a : ℤ} (ha : ¬ p ∣ a.natAbs) (b : ℤ) :
    (((Finset.range (p ^ s)).filter
        (fun (x : ℕ) ↦ ((p ^ s : ℕ) : ℤ) ∣ a * (x : ℤ) ^ 2 + b)).card : ℝ) ≤
      (if p = 2 then 4 else 2) * Real.sqrt (Nat.gcd (p ^ s) b.natAbs) := by
  have hreal : (((Finset.range (p ^ s)).filter
      (fun (x : ℕ) ↦ ((p ^ s : ℕ) : ℤ) ∣ a * (x : ℤ) ^ 2 + b)).card : ℝ) ^ 2 ≤
      ((if p = 2 then (4 : ℝ) else 2) * Real.sqrt (Nat.gcd (p ^ s) b.natAbs)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hnatR : (((Finset.range (p ^ s)).filter
        (fun (x : ℕ) ↦ ((p ^ s : ℕ) : ℤ) ∣ a * (x : ℤ) ^ 2 + b)).card : ℝ) ^ 2 ≤
        (if p = 2 then (16 : ℝ) else 4) * (Nat.gcd (p ^ s) b.natAbs : ℝ) := by
      exact_mod_cast card_filter_quad_congr_sq_le hp hs ha b
    split_ifs at hnatR ⊢ <;> linarith
  exact le_of_pow_le_pow_left₀ (by norm_num)
    (mul_nonneg (by split_ifs <;> norm_num) (Real.sqrt_nonneg _)) hreal

end PrimePowerHelpers

/-! ### 5. Hua (1957) prime-power and general bounds -/

section Hua1957

private lemma norm_cubicCompleteSum_prime_pow_odd_coprime_le {p m : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hm : 1 ≤ m) {u v : ℤ} (hu : ¬ p ∣ u.natAbs) (hv : ¬ p ∣ v.natAbs) :
    ‖cubicCompleteSum (p ^ (2 * m + 1)) u v‖ ≤ 2 * (p : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hsplit := cubicCompleteSum_prime_pow_split hp (l := 2 * m + 1) (k := m + 1)
    (by omega) (by omega) u v
  rw [show 2 * m + 1 - (m + 1) = m by omega] at hsplit
  set S₀ := (Finset.range (p ^ m)).filter
    (fun (x₀ : ℕ) ↦ ((p ^ m : ℕ) : ℤ) ∣ 3 * u * (x₀ : ℤ) ^ 2 + v)
  have hsplit_inner :
      (∑ x ∈ (Finset.range (p ^ (m + 1))).filter
          (fun (x : ℕ) ↦ ((p ^ m : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v),
        CircleMethod.stdExp (((u * (x : ℤ) ^ 3 + v * (x : ℤ) : ℤ) : ℝ) / (p ^ (2 * m + 1) : ℕ))) =
      ∑ x₀ ∈ S₀, ∑ z ∈ Finset.range p,
        CircleMethod.stdExp (((u * ((x₀ + p ^ m * z : ℕ) : ℤ) ^ 3 +
          v * ((x₀ + p ^ m * z : ℕ) : ℤ) : ℤ) : ℝ) / (p ^ (2 * m + 1) : ℕ)) := by
    have hdvd_shift : ∀ x₀ z : ℕ,
        (((p ^ m : ℕ) : ℤ) ∣ 3 * u * ((x₀ + p ^ m * z : ℕ) : ℤ) ^ 2 + v) ↔
          ((p ^ m : ℕ) : ℤ) ∣ 3 * u * (x₀ : ℤ) ^ 2 + v := fun x₀ z ↦ by
      rw [show 3 * u * ((x₀ + p ^ m * z : ℕ) : ℤ) ^ 2 + v =
        (3 * u * (x₀ : ℤ) ^ 2 + v) + ((p ^ m : ℕ) : ℤ) * (3 * u *
          (2 * (x₀ : ℤ) * (z : ℤ) + ((p ^ m : ℕ) : ℤ) * (z : ℤ) ^ 2)) by push_cast; ring]
      exact dvd_add_left (dvd_mul_right _ _)
    rw [Finset.sum_filter, show p ^ (m + 1) = p ^ m * p from pow_succ _ _,
      sum_range_mul_eq (p ^ m) p]
    refine (Finset.sum_congr rfl fun x₀ _ ↦ ?_).trans (Finset.sum_filter _ _).symm
    simp_rw [hdvd_shift]; split_ifs <;> simp
  have hinner_norm : ∀ x₀ ∈ S₀,
      ‖∑ z ∈ Finset.range p,
        CircleMethod.stdExp (((u * ((x₀ + p ^ m * z : ℕ) : ℤ) ^ 3 +
          v * ((x₀ + p ^ m * z : ℕ) : ℤ) : ℤ) : ℝ) / (p ^ (2 * m + 1) : ℕ))‖ =
        Real.sqrt p := by
    intro x₀ hx₀
    obtain ⟨q₀, hq₀⟩ := (Finset.mem_filter.mp hx₀).2
    have hpm1 : (p : ℝ) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hpm2_ne : ((p : ℝ) ^ m) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero))
    have hterm_z : ∀ z : ℕ,
        CircleMethod.stdExp (((u * ((x₀ + p ^ m * z : ℕ) : ℤ) ^ 3 +
          v * ((x₀ + p ^ m * z : ℕ) : ℤ) : ℤ) : ℝ) / (p ^ (2 * m + 1) : ℕ)) =
        CircleMethod.stdExp
            (((u * (x₀ : ℤ) ^ 3 + v * (x₀ : ℤ) : ℤ) : ℝ) / (p ^ (2 * m + 1) : ℕ)) *
          CircleMethod.stdExp
            (((3 * u * (x₀ : ℤ) * (z : ℤ) ^ 2 + q₀ * (z : ℤ) : ℤ) : ℝ) / (p : ℝ)) := fun z ↦ by
      set K : ℤ := u * ((p ^ (m - 1) : ℕ) : ℤ) * (z : ℤ) ^ 3
      have hpow_2m1 : (p : ℝ) ^ (2 * m + 1) = ((p : ℝ) ^ m) ^ 2 * (p : ℝ) := by
        rw [← pow_mul, mul_comm m 2, ← pow_succ]
      have hpow_3m : (p : ℝ) ^ (m - 1) * (p : ℝ) ^ (2 * m + 1) = ((p : ℝ) ^ m) ^ 3 := by
        rw [← pow_add, ← pow_mul, mul_comm m 3]; congr 1; omega
      have hq₀_real : 3 * (u : ℝ) * (x₀ : ℝ) ^ 2 + (v : ℝ) = (p : ℝ) ^ m * (q₀ : ℝ) := by
        exact_mod_cast hq₀
      have hnum : (u : ℝ) * ((x₀ : ℝ) + (p : ℝ) ^ m * (z : ℝ)) ^ 3 +
          (v : ℝ) * ((x₀ : ℝ) + (p : ℝ) ^ m * (z : ℝ)) =
          ((u : ℝ) * (x₀ : ℝ) ^ 3 + (v : ℝ) * (x₀ : ℝ)) +
            (3 * (u : ℝ) * (x₀ : ℝ) * (z : ℝ) ^ 2 + (q₀ : ℝ) * (z : ℝ)) * ((p : ℝ) ^ m) ^ 2 +
            (u : ℝ) * (p : ℝ) ^ (m - 1) * (z : ℝ) ^ 3 * (p : ℝ) ^ (2 * m + 1) :=
        by linear_combination (z : ℝ) * (p : ℝ) ^ m * hq₀_real - (u : ℝ) * (z : ℝ) ^ 3 * hpow_3m
      have hmid :
          (3 * (u : ℝ) * (x₀ : ℝ) * (z : ℝ) ^ 2 + (q₀ : ℝ) * (z : ℝ)) * ((p : ℝ) ^ m) ^ 2 /
            (p : ℝ) ^ (2 * m + 1) =
          (3 * (u : ℝ) * (x₀ : ℝ) * (z : ℝ) ^ 2 + (q₀ : ℝ) * (z : ℝ)) / (p : ℝ) := by
        rw [hpow_2m1, mul_comm (((p : ℝ) ^ m) ^ 2) (p : ℝ), mul_div_mul_right _ _ hpm2_ne]
      have harg : ((u * ((x₀ + p ^ m * z : ℕ) : ℤ) ^ 3 +
            v * ((x₀ + p ^ m * z : ℕ) : ℤ) : ℤ) : ℝ) / (p ^ (2 * m + 1) : ℕ) =
          ((u * (x₀ : ℤ) ^ 3 + v * (x₀ : ℤ) : ℤ) : ℝ) / (p ^ (2 * m + 1) : ℕ) +
            ((3 * u * (x₀ : ℤ) * (z : ℤ) ^ 2 + q₀ * (z : ℤ) : ℤ) : ℝ) / (p : ℝ) + (K : ℝ) := by
        push_cast [K]; rw [hnum, add_div, add_div, mul_div_cancel_right₀ _ hpm1, hmid]
      rw [harg, CircleMethod.stdExp_add_intCast, CircleMethod.stdExp_add]
    simp_rw [hterm_z, ← Finset.mul_sum, norm_mul, CircleMethod.norm_stdExp, one_mul]
    have hrew : ∀ z ∈ Finset.range p,
        CircleMethod.stdExp
          (((3 * u * (x₀ : ℤ) * (z : ℤ) ^ 2 + q₀ * (z : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
        (ZMod.stdAddChar (((3 * u * (x₀ : ℤ) : ℤ) : ZMod p) * (z : ZMod p) ^ 2 +
          (q₀ : ZMod p) * (z : ZMod p)) : ℂ) := fun z _ ↦ by
      rw [CircleMethod.stdExp_div_eq_stdAddChar]; congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hrew, ← sum_zmod_eq_sum_range (q := p)
      (fun z ↦ (ZMod.stdAddChar
        (((3 * u * (x₀ : ℤ) : ℤ) : ZMod p) * z ^ 2 + (q₀ : ZMod p) * z) : ℂ))]
    have hA : ((3 * u * (x₀ : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; intro hdvd
      have hx₀_dvd_p : p ∣ x₀ :=
        (hp.dvd_mul.mp (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hdvd)).resolve_left
          (not_dvd_three_mul hp (by omega) hu)
      exact hv (Int.natCast_dvd.mp ((Int.dvd_add_right
        (dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hx₀_dvd_p) (by norm_num))
          _)).mp (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))) ⟨q₀, hq₀⟩)))
    have hsqrt := congrArg Real.sqrt (norm_sq_sum_stdAddChar_quad hp2 hA (q₀ : ZMod p))
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hcard_S0 : (S₀.card : ℝ) ≤ 2 := by
    have h := card_filter_quad_congr_real_le hp hm (not_dvd_three_mul hp (by omega) hu) v
    have hgcd1 : Nat.gcd (p ^ m) v.natAbs = 1 := (hp.coprime_iff_not_dvd.mpr hv).pow_left m
    dsimp only [S₀]; simpa [hp2, hgcd1] using h
  have hrpow : (p : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) = (p : ℝ) ^ m * Real.sqrt p := by
    rw [show (((2 * m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 / 2 by push_cast; ring,
      Real.rpow_add (Nat.cast_pos.mpr hp.pos), Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsum_norm : ‖∑ x₀ ∈ S₀, ∑ z ∈ Finset.range p,
      CircleMethod.stdExp (((u * ((x₀ + p ^ m * z : ℕ) : ℤ) ^ 3 +
        v * ((x₀ + p ^ m * z : ℕ) : ℤ) : ℤ) : ℝ) / (p ^ (2 * m + 1) : ℕ))‖ ≤
      (S₀.card : ℝ) * Real.sqrt p :=
    (norm_sum_le _ _).trans_eq
      (by rw [Finset.sum_congr rfl hinner_norm, Finset.sum_const, nsmul_eq_mul])
  rw [hsplit, hsplit_inner, norm_mul, norm_pow, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hsum_norm (by positivity)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_S0 (Real.sqrt_nonneg _))
      (by positivity)).trans_eq (by rw [hrpow]; ring))

private lemma pow_le_eight_rpow_half {p l : ℕ} (_hp : p.Prime) (h64 : p ^ l ≤ 64) :
    ((p ^ l : ℕ) : ℝ) ≤ 8 * (p : ℝ) ^ ((l : ℝ) / 2) := by
  have h1 : (p : ℝ) ^ l ≤ 64 := by exact_mod_cast h64
  have hsq : ((p ^ l : ℕ) : ℝ) ^ 2 ≤ (8 * (p : ℝ) ^ ((l : ℝ) / 2)) ^ 2 := by
    rw [Nat.cast_pow, sq, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((l : ℝ) / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg p),
      show ((l : ℝ) / 2) * (2 : ℕ) = (l : ℝ) by push_cast; ring, Real.rpow_natCast,
      show (8 : ℝ) ^ 2 = 64 by norm_num]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

private lemma card_filter_three_quad_congr_le {s l : ℕ} (hs : 2 ≤ s) (hsl : s ≤ l)
    {u v : ℤ} (hu : ¬ 3 ∣ u.natAbs) (hv : 3 ∣ v.natAbs) :
    (((Finset.range (3 ^ s)).filter
        (fun (x : ℕ) ↦ ((3 ^ s : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v)).card : ℝ) ≤
      2 * (Nat.gcd (3 ^ l) v.natAbs : ℝ) := by
  obtain ⟨v', hv'⟩ := Int.natCast_dvd.mpr hv
  have hs_mul : 3 ^ s = 3 ^ (s - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hfilt_eq :
      (Finset.range (3 ^ s)).filter
          (fun (x : ℕ) ↦ ((3 ^ s : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v) =
        (Finset.range (3 ^ s)).filter
          (fun (x : ℕ) ↦ ((3 ^ (s - 1) : ℕ) : ℤ) ∣ u * (x : ℤ) ^ 2 + v') := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]; intro _
    have h3s : ((3 ^ s : ℕ) : ℤ) = 3 * ((3 ^ (s - 1) : ℕ) : ℤ) := by
      exact_mod_cast hs_mul.trans (mul_comm _ 3)
    rw [h3s, show 3 * u * (x : ℤ) ^ 2 + v = 3 * (u * (x : ℤ) ^ 2 + v') by rw [hv']; ring]
    exact mul_dvd_mul_iff_left (by norm_num)
  have hlift : (((Finset.range (3 ^ s)).filter
      (fun (x : ℕ) ↦ ((3 ^ (s - 1) : ℕ) : ℤ) ∣ u * (x : ℤ) ^ 2 + v')).card : ℝ) ≤
      (((Finset.range (3 ^ (s - 1))).filter
        (fun (x : ℕ) ↦ ((3 ^ (s - 1) : ℕ) : ℤ) ∣ u * (x : ℤ) ^ 2 + v')).card : ℝ) * 3 := by
    rw [hs_mul]
    exact_mod_cast card_filter_quad_congr_lift (pow_pos (by norm_num) (s - 1)) (by norm_num) u v'
  have hS1 := card_filter_quad_congr_real_le Nat.prime_three (by omega : 1 ≤ s - 1) hu v'
  simp only [show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte] at hS1
  have h3s_eq : (3 : ℝ) * (Nat.gcd (3 ^ (s - 1)) v'.natAbs : ℝ) =
      (Nat.gcd (3 ^ s) v.natAbs : ℝ) := by
    exact_mod_cast show 3 * Nat.gcd (3 ^ (s - 1)) v'.natAbs = Nat.gcd (3 ^ s) v.natAbs by
      rw [show v.natAbs = 3 * v'.natAbs by rw [hv', Int.natAbs_mul]; norm_num,
        hs_mul, mul_comm (3 ^ (s - 1)) 3, Nat.gcd_mul_left]
  have hgcd_s_le : (Nat.gcd (3 ^ s) v.natAbs : ℝ) ≤ (Nat.gcd (3 ^ l) v.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos (by norm_num) l))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.pow_dvd_pow 3 hsl))
        (Nat.gcd_dvd_right _ _))
  have hg1_pos : (1 : ℝ) ≤ (Nat.gcd (3 ^ (s - 1)) v'.natAbs : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left v'.natAbs (pow_pos (by norm_num) _)
  have hsqrt_le : Real.sqrt (Nat.gcd (3 ^ (s - 1)) v'.natAbs) ≤
      (Nat.gcd (3 ^ (s - 1)) v'.natAbs : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
  rw [hfilt_eq]; linarith

/-- Hua's (1957) prime-power bound for complete cubic exponential sums: for every prime $p$,
$l \ge 1$, and $u, v \in \mathbb{Z}$ with $p \nmid u$,
$$
  \|S(p^l; u, v)\| \le 8 \, p^{l / 2} \gcd(p^l, v).
$$ -/
theorem norm_cubicCompleteSum_prime_pow_hua1957_le {p l : ℕ} (hp : p.Prime) (hl : 1 ≤ l)
    {u : ℤ} (hu : ¬ p ∣ u.natAbs) (v : ℤ) :
    ‖cubicCompleteSum (p ^ l) u v‖ ≤
      8 * (p : ℝ) ^ ((l : ℝ) / 2) * (Nat.gcd (p ^ l) v.natAbs : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hgcd_pos : (1 : ℝ) ≤ (Nat.gcd (p ^ l) v.natAbs : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left v.natAbs (pow_pos hp.pos l)
  by_cases hl1 : l = 1
  · subst hl1; simp only [pow_one, Nat.cast_one]
    have hgcd1 : (1 : ℝ) ≤ (Nat.gcd p v.natAbs : ℝ) := by simpa only [pow_one] using hgcd_pos
    calc
      ‖cubicCompleteSum p u v‖ ≤ 4 * Real.sqrt p := norm_cubicCompleteSum_prime_le hp hu v
      _ = 4 * (p : ℝ) ^ ((1 : ℝ) / 2) * 1 := by rw [Real.sqrt_eq_rpow, mul_one]
      _ ≤ 8 * (p : ℝ) ^ ((1 : ℝ) / 2) * (Nat.gcd p v.natAbs : ℝ) := by gcongr; norm_num
  by_cases hsmall : p < 5 ∧ l ≤ 3
  · rcases hsmall with ⟨hp5, hl3⟩
    have h64 : p ^ l ≤ 64 := by
      have hp2 := hp.two_le
      have hp23 : p = 2 ∨ p = 3 := hp.eq_two_or_odd.imp_right (fun h ↦ by omega)
      have hl23 : l = 2 ∨ l = 3 := by omega
      rcases hp23 with rfl | rfl <;> rcases hl23 with rfl | rfl <;> norm_num
    exact (norm_cubicCompleteSum_le (p ^ l) u v).trans
      ((pow_le_eight_rpow_half hp h64).trans (le_mul_of_one_le_right (by positivity) hgcd_pos))
  by_cases hodd5 : 5 ≤ p ∧ Odd l ∧ ¬ p ∣ v.natAbs
  · rcases hodd5 with ⟨hp5, ⟨m, rfl⟩, hv⟩
    exact ((norm_cubicCompleteSum_prime_pow_odd_coprime_le hp hp5 (by omega) hu hv).trans_eq
      (mul_one _).symm).trans (by gcongr; norm_num)
  set k := (l + 1) / 2
  set s := l - k
  have hs1 : 1 ≤ s := by omega
  have hsplit := cubicCompleteSum_prime_pow_split hp (by omega : k ≤ l) (by omega : l ≤ 2 * k) u v
  by_cases hp3_ndvd : p = 3 ∧ ¬ 3 ∣ v.natAbs
  · rcases hp3_ndvd with ⟨rfl, hv⟩
    have hemp : (Finset.range (3 ^ k)).filter
        (fun (x : ℕ) ↦ ((3 ^ s : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have h3_dvd : (3 : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self 3 (by omega)))
          (Finset.mem_filter.mp hx).2
      exact hv (Int.natCast_dvd.mp ((Int.dvd_add_right ⟨u * (x : ℤ) ^ 2, by ring⟩).mp h3_dvd))
    rw [hsplit, hemp, Finset.sum_empty, mul_zero, norm_zero]; positivity
  set C : ℝ := (((Finset.range (p ^ s)).filter
    (fun (x : ℕ) ↦ ((p ^ s : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v)).card : ℝ)
  have hnorm_split : ‖cubicCompleteSum (p ^ l) u v‖ ≤ (p : ℝ) ^ s * C * (p : ℝ) ^ (k - s) := by
    have hpow_k : p ^ k = p ^ s * p ^ (k - s) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hfilt_le :
        (((Finset.range (p ^ k)).filter
            (fun (x : ℕ) ↦ ((p ^ s : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v)).card : ℝ) ≤
          C * (p : ℝ) ^ (k - s) := by
      rw [hpow_k]; dsimp only [C]
      exact_mod_cast card_filter_quad_congr_lift (pow_pos hp.pos s) (pow_pos hp.pos (k - s))
        (3 * u) v
    have htri : ‖∑ x ∈ (Finset.range (p ^ k)).filter
        (fun (x : ℕ) ↦ ((p ^ s : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v),
        CircleMethod.stdExp (((u * (x : ℤ) ^ 3 + v * (x : ℤ) : ℤ) : ℝ) / (p ^ l : ℕ))‖ ≤
        C * (p : ℝ) ^ (k - s) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [CircleMethod.norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hfilt_le
    rw [hsplit, norm_mul, norm_pow, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)
  have hgcd_s_le : (Nat.gcd (p ^ s) v.natAbs : ℝ) ≤ (Nat.gcd (p ^ l) v.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos l))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.pow_dvd_pow p (by omega)))
        (Nat.gcd_dvd_right _ _))
  have hsqrt_g_le : Real.sqrt (Nat.gcd (p ^ s) v.natAbs) ≤ (Nat.gcd (p ^ l) v.natAbs : ℝ) := by
    have hg_ge1 : (1 : ℝ) ≤ (Nat.gcd (p ^ s) v.natAbs : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left v.natAbs (pow_pos hp.pos s)
    exact ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))).trans
      hgcd_s_le
  have hC_bound :
      (Even l → C ≤ 8 * (Nat.gcd (p ^ l) v.natAbs : ℝ)) ∧
      (Odd l → C * Real.sqrt p ≤ 8 * (Nat.gcd (p ^ l) v.natAbs : ℝ)) := by
    by_cases hp3 : p = 3
    · subst hp3
      have hC3 : C ≤ 2 * (Nat.gcd (3 ^ l) v.natAbs : ℝ) := card_filter_three_quad_congr_le
        (by omega) (by omega) hu (by by_contra h; exact hp3_ndvd ⟨rfl, h⟩)
      have h2sqrt3 : 2 * Real.sqrt 3 ≤ 8 := by
        linarith [Real.sqrt_le_iff.mpr ⟨by norm_num, (by norm_num : (3 : ℝ) ≤ 4 ^ 2)⟩]
      refine ⟨fun _ ↦ hC3.trans (by gcongr; norm_num), fun _ ↦ ?_⟩
      have h1 : C * Real.sqrt (3 : ℕ) ≤ 2 * (Nat.gcd (3 ^ l) v.natAbs : ℝ) * Real.sqrt 3 := by
        simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_right hC3 (Real.sqrt_nonneg 3)
      exact h1.trans (by rw [mul_right_comm]; gcongr)
    · have hcard : C ≤ (if p = 2 then 4 else 2) * Real.sqrt (Nat.gcd (p ^ s) v.natAbs) :=
        card_filter_quad_congr_real_le hp hs1 (not_dvd_three_mul hp hp3 hu) v
      by_cases hp2 : p = 2
      · subst hp2; simp only [↓reduceIte] at hcard
        have h4sqrt2 : 4 * Real.sqrt 2 ≤ 8 := by
          linarith [Real.sqrt_le_iff.mpr ⟨by norm_num, (by norm_num : (2 : ℝ) ≤ 2 ^ 2)⟩]
        refine ⟨fun _ ↦ hcard.trans (mul_le_mul (by norm_num) hsqrt_g_le (Real.sqrt_nonneg _)
          (by norm_num)), fun _ ↦ ?_⟩
        have h1 : C * Real.sqrt (2 : ℕ) ≤
            4 * Real.sqrt (Nat.gcd (2 ^ s) v.natAbs) * Real.sqrt 2 := by
          simpa only [Nat.cast_ofNat] using
            mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg 2)
        exact h1.trans (by
          rw [mul_right_comm]
          exact mul_le_mul h4sqrt2 hsqrt_g_le (Real.sqrt_nonneg _) (by norm_num))
      · have hp5 : 5 ≤ p := by
          have := hp.two_le; have := hp.eq_two_or_odd.resolve_left hp2; omega
        simp only [hp2, ↓reduceIte] at hcard
        refine ⟨fun _ ↦ hcard.trans (mul_le_mul (by norm_num) hsqrt_g_le (Real.sqrt_nonneg _)
          (by norm_num)), fun hl_odd ↦ ?_⟩
        have hv : p ∣ v.natAbs := by by_contra h; exact hodd5 ⟨hp5, hl_odd, h⟩
        have hp_dvd_g : p ≤ Nat.gcd (p ^ s) v.natAbs :=
          Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos s))
            (Nat.dvd_gcd (dvd_pow_self p (by omega)) hv)
        have hpg_le : Real.sqrt p * Real.sqrt (Nat.gcd (p ^ s) v.natAbs) ≤
            (Nat.gcd (p ^ l) v.natAbs : ℝ) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg p)]
          refine ((Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))).trans
            hgcd_s_le
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp_dvd_g) (Nat.cast_nonneg _)
        exact (mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _)).trans (by
          rw [mul_assoc, mul_comm (Real.sqrt (Nat.gcd (p ^ s) v.natAbs)) (Real.sqrt p)]
          exact mul_le_mul (by norm_num) hpg_le (by positivity) (by norm_num))
  rcases Nat.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hpow_even : (p : ℝ) ^ m = (p : ℝ) ^ ((l : ℝ) / 2) := by
      rw [← Real.rpow_natCast, hm]; congr 1; push_cast; ring
    have hC_ev := hC_bound.1 ⟨m, hm⟩
    calc ‖cubicCompleteSum (p ^ l) u v‖
      _ ≤ (p : ℝ) ^ s * C * (p : ℝ) ^ (k - s) := hnorm_split
      _ = C * (p : ℝ) ^ ((l : ℝ) / 2) := by
          rw [(by omega : k - s = 0), (by omega : s = m), pow_zero, mul_one,
            hpow_even, mul_comm]
      _ ≤ 8 * (p : ℝ) ^ ((l : ℝ) / 2) * (Nat.gcd (p ^ l) v.natAbs : ℝ) := by
          rw [mul_assoc 8, mul_comm ((p : ℝ) ^ ((l : ℝ) / 2)) _, ← mul_assoc]; gcongr
  · have hpow_odd : (p : ℝ) ^ m * Real.sqrt p = (p : ℝ) ^ ((l : ℝ) / 2) := by
      rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos, hm]
      congr 1; push_cast; ring
    have hp_sq : (p : ℝ) = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp_pos.le).symm
    have hC_od := hC_bound.2 ⟨m, hm⟩
    calc ‖cubicCompleteSum (p ^ l) u v‖
      _ ≤ (p : ℝ) ^ s * C * (p : ℝ) ^ (k - s) := hnorm_split
      _ = (C * Real.sqrt p) * (p : ℝ) ^ ((l : ℝ) / 2) := by
          rw [(by omega : k - s = 1), (by omega : s = m), pow_one, ← hpow_odd]
          nth_rw 2 [hp_sq]; ring
      _ ≤ 8 * (p : ℝ) ^ ((l : ℝ) / 2) * (Nat.gcd (p ^ l) v.natAbs : ℝ) := by
          rw [mul_assoc 8, mul_comm ((p : ℝ) ^ ((l : ℝ) / 2)) _, ← mul_assoc]; gcongr

/-- Shared composite factor bound:
$\prod_{p \mid q} 8 p^{\alpha v_p(q)} \le C_{\varepsilon/3}^3 q^{\alpha + \varepsilon}$. -/
private lemma prod_primeFactors_eight_rpow_le {q : ℕ} (hq : 1 ≤ q) (α : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    (∏ p ∈ q.primeFactors, 8 * (p : ℝ) ^ ((q.factorization p : ℝ) * α)) ≤
      Nat.divisorRpowBoundConst (ε / 3) ^ 3 * (q : ℝ) ^ (α + ε) := by
  have h2pow : (2 : ℝ) ^ q.primeFactors.card ≤ (q.divisors.card : ℝ) := by
    exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (by omega)
  have hdiv := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by linarith : 0 < ε / 3) q
  have h8 : (8 : ℝ) ^ q.primeFactors.card ≤ Nat.divisorRpowBoundConst (ε / 3) ^ 3 * (q : ℝ) ^ ε :=
    calc (8 : ℝ) ^ q.primeFactors.card
      _ = ((2 : ℝ) ^ q.primeFactors.card) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (Nat.divisorRpowBoundConst (ε / 3) * (q : ℝ) ^ (ε / 3)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (h2pow.trans hdiv) 3
      _ = Nat.divisorRpowBoundConst (ε / 3) ^ 3 * (q : ℝ) ^ ε := by
          rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (ε / 3)) 3,
            ← Real.rpow_mul (Nat.cast_nonneg q), show (ε / 3) * (3 : ℕ) = ε by push_cast; ring]
  have hprod_p : ∏ p ∈ q.primeFactors, (p : ℝ) ^ ((q.factorization p : ℝ) * α) = (q : ℝ) ^ α := by
    have hterm : ∀ p ∈ q.primeFactors,
        (p : ℝ) ^ ((q.factorization p : ℝ) * α) = ((p ^ q.factorization p : ℕ) : ℝ) ^ α :=
      fun p _ ↦ by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p)]
    rw [Finset.prod_congr rfl hterm, Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
    congr 1; exact_mod_cast (Nat.prod_primeFactors_pow_factorization (by omega)).symm
  rw [Finset.prod_mul_distrib, Finset.prod_const, hprod_p]
  exact (mul_le_mul_of_nonneg_right h8 (by positivity)).trans_eq
    (by rw [mul_assoc, mul_comm ((q : ℝ) ^ ε) _, ← Real.rpow_add (Nat.cast_pos.mpr hq)])

/-- Coprime-factor multiplicativity of `Nat.gcd`. -/
private lemma nat_gcd_mul_left_of_coprime {a b : ℕ} (hcop : a.Coprime b) (v : ℕ) :
    Nat.gcd (a * b) v = Nat.gcd a v * Nat.gcd b v := by
  have h := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr (Nat.gcd_dvd_right v (a * b))
  have hxa : Nat.gcd (Nat.gcd v (a * b)) a = Nat.gcd a v := by
    rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_right a b), Nat.gcd_comm]
  have hxb : Nat.gcd (Nat.gcd v (a * b)) b = Nat.gcd b v := by
    rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_left b a), Nat.gcd_comm]
  rw [Nat.gcd_comm (a * b) v, ← h, hxa, hxb]

/-- Multiplicativity of $\gcd(\cdot, v)$ over the prime-power factorization of $q \ge 1$. -/
private lemma prod_primeFactors_gcd_eq {q : ℕ} (hq : 1 ≤ q) (v : ℕ) :
    ∏ p ∈ q.primeFactors, Nat.gcd (p ^ q.factorization p) v = Nat.gcd q v := by
  have haux : ∀ n : ℕ, 1 ≤ n →
      ∏ p ∈ n.primeFactors, Nat.gcd (p ^ n.factorization p) v = Nat.gcd n v := by
    intro n
    induction n using Nat.recOnPrimeCoprime with
    | zero => intro h0; omega
    | prime_pow p l hp =>
      intro _; rcases eq_or_ne l 0 with rfl | hl0; · simp
      rw [Nat.primeFactors_pow p hl0, hp.primeFactors, Finset.prod_singleton,
        hp.factorization_pow, Finsupp.single_eq_same]
    | coprime a b ha hb hcop iha ihb =>
      intro _
      rw [Nat.primeFactors_mul (by omega) (by omega),
        Finset.prod_union hcop.disjoint_primeFactors]
      have hpa : ∏ p ∈ a.primeFactors, Nat.gcd (p ^ (a * b).factorization p) v =
          ∏ p ∈ a.primeFactors, Nat.gcd (p ^ a.factorization p) v :=
        Finset.prod_congr rfl fun p hm ↦ by
          rw [factorization_mul_eq_left_of_coprime (by omega) (by omega) hcop hm]
      have hpb : ∏ p ∈ b.primeFactors, Nat.gcd (p ^ (a * b).factorization p) v =
          ∏ p ∈ b.primeFactors, Nat.gcd (p ^ b.factorization p) v :=
        Finset.prod_congr rfl fun p hm ↦ by
          rw [mul_comm a b,
            factorization_mul_eq_left_of_coprime (by omega) (by omega) hcop.symm hm]
      rw [hpa, hpb, iha (by omega), ihb (by omega), nat_gcd_mul_left_of_coprime hcop v]
  exact haux q hq

private lemma not_dvd_twist_of_mem_primeFactors {q p : ℕ} {u : ℤ} (hu : Nat.Coprime q u.natAbs)
    (hp_mem : p ∈ q.primeFactors) :
    ¬ p ∣ (u * ((q / p ^ q.factorization p : ℕ) : ℤ) ^ 2).natAbs := by
  have hp := Nat.prime_of_mem_primeFactors hp_mem
  have hq_ne : q ≠ 0 := (Nat.mem_primeFactors.mp hp_mem).2.2
  have hqm : p ^ q.factorization p * (q / p ^ q.factorization p) = q :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd q p)
  have hp_ndvd_m : ¬ p ∣ q / p ^ q.factorization p := fun hd ↦ by
    have hl1 : p ^ (q.factorization p + 1) ∣ q := by
      rw [pow_succ]; conv_rhs => rw [← hqm]
      exact mul_dvd_mul_left (p ^ q.factorization p) hd
    have := (hp.pow_dvd_iff_le_factorization hq_ne).mp hl1; omega
  have hp_ndvd_u : ¬ p ∣ u.natAbs := fun hd ↦ hp.not_dvd_one <|
    hu.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp_mem) hd
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact hp.not_dvd_mul hp_ndvd_u (fun hd ↦ hp_ndvd_m (hp.dvd_of_dvd_pow hd))

/-- **Hua's (1957) explicit bound for complete cubic exponential sums**: for every $q \ge 1$,
$\gcd(q, |u|) = 1$, $v \in \mathbb{Z}$, and $\varepsilon > 0$,
$$
  \|S(q; u, v)\| \le C_{\varepsilon/3}^3 \, q^{1/2 + \varepsilon} \gcd(q, |v|).
$$ -/
theorem norm_cubicCompleteSum_hua1957_le {q : ℕ} (hq : 1 ≤ q) {u : ℤ}
    (hu : Nat.Coprime q u.natAbs) (v : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ‖cubicCompleteSum q u v‖ ≤
      Nat.divisorRpowBoundConst (ε / 3) ^ 3 * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) *
        (Nat.gcd q v.natAbs : ℝ) := by
  have hprod_le :
      ‖cubicCompleteSum q u v‖ ≤
        (∏ p ∈ q.primeFactors, 8 * (p : ℝ) ^ ((q.factorization p : ℝ) * (1 / 2 : ℝ))) *
          ∏ p ∈ q.primeFactors, (Nat.gcd (p ^ q.factorization p) v.natAbs : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine (norm_cubicCompleteSum_le_prod_primeFactors q u v).trans
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp_mem ↦ ?_)
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hl : 1 ≤ q.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp
      (Nat.dvd_of_mem_primeFactors hp_mem)
    rw [show (q.factorization p : ℝ) * (1 / 2 : ℝ) = (q.factorization p : ℝ) / 2 by ring]
    exact norm_cubicCompleteSum_prime_pow_hua1957_le hp hl
      (not_dvd_twist_of_mem_primeFactors hu hp_mem) v
  have hgcd_prod :
      ∏ p ∈ q.primeFactors, (Nat.gcd (p ^ q.factorization p) v.natAbs : ℝ) =
        (Nat.gcd q v.natAbs : ℝ) := by
    rw [← Nat.cast_prod, prod_primeFactors_gcd_eq hq v.natAbs]
  rw [hgcd_prod] at hprod_le
  exact hprod_le.trans (mul_le_mul_of_nonneg_right
    (prod_primeFactors_eight_rpow_le hq (1 / 2) hε) (Nat.cast_nonneg _))

/-- Existential form of Hua's (1957) bound for complete cubic exponential sums. -/
theorem exists_pos_norm_cubicCompleteSum_hua1957_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ}, 1 ≤ q → ∀ {u : ℤ}, Nat.Coprime q u.natAbs → ∀ v : ℤ,
      ‖cubicCompleteSum q u v‖ ≤ C * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) * (Nat.gcd q v.natAbs : ℝ) :=
  ⟨Nat.divisorRpowBoundConst (ε / 3) ^ 3,
    pow_pos (Nat.divisorRpowBoundConst_pos (by linarith)) 3,
    fun hq _ hu v ↦ norm_cubicCompleteSum_hua1957_le hq hu v hε⟩

end Hua1957

/-! ### 6. Hua (1940) prime-power and general bounds -/

section Hua1940

private lemma pow_le_eight_rpow_two_thirds {p l : ℕ} (_hp : p.Prime) (h512 : p ^ l ≤ 512) :
    ((p ^ l : ℕ) : ℝ) ≤ 8 * (p : ℝ) ^ (2 * (l : ℝ) / 3) := by
  have hcube : ((p ^ l : ℕ) : ℝ) ^ 3 ≤ (8 * (p : ℝ) ^ (2 * (l : ℝ) / 3)) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (2 * (l : ℝ) / 3)) 3,
      ← Real.rpow_mul (Nat.cast_nonneg p),
      show 2 * (l : ℝ) / 3 * (3 : ℕ) = ((2 * l : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, show (8 : ℝ) ^ 3 = 512 by norm_num, pow_succ',
      show ((p ^ l : ℕ) : ℝ) ^ 2 = (p : ℝ) ^ (2 * l) by rw [Nat.cast_pow, ← pow_mul, mul_comm]]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h512) (by positivity)
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

/-- Reduction of `cubicCompleteSum (p ^ l) u v` when `l ≥ 4`, `p ∤ u`, and `p ^ 2 ∣ v`. -/
private lemma cubicCompleteSum_prime_pow_reduction {p l : ℕ} (hp : p.Prime) (hl : 4 ≤ l)
    {u : ℤ} (hu : ¬ p ∣ u.natAbs) {v : ℤ} (hv2 : ((p ^ 2 : ℕ) : ℤ) ∣ v) :
    cubicCompleteSum (p ^ l) u v =
      (p : ℂ) ^ 2 * cubicCompleteSum (p ^ (l - 3)) u (v / (p ^ 2 : ℤ)) := by
  have hsplit := cubicCompleteSum_prime_pow_split hp (l := l) (k := l - 2)
    (by omega) (by omega) u v
  rw [show l - (l - 2) = 2 by omega] at hsplit
  obtain ⟨v', hv'⟩ := hv2
  have hv_div : v / (p ^ 2 : ℤ) = v' := by
    rw [show v = (p : ℤ) ^ 2 * v' by push_cast at hv'; exact hv',
      Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero))]
  have hfilt_iff : ∀ x : ℕ, ((p ^ 2 : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v ↔ p ∣ x := fun x ↦ by
    refine ⟨fun hd ↦ ?_, fun ⟨m, hx⟩ ↦ by
      rw [hx]; exact dvd_add ⟨3 * u * (m : ℤ) ^ 2, by push_cast; ring⟩ ⟨v', by simpa using hv'⟩⟩
    have hp2_ax2 : ((p ^ 2 : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 :=
      (Int.dvd_add_left ⟨v', by simpa using hv'⟩).mp hd
    by_cases hp3 : p = 3
    · subst hp3
      have h3_ux2 : (3 : ℤ) ∣ u * (x : ℤ) ^ 2 := by
        obtain ⟨k, hk⟩ := hp2_ax2; exact ⟨k, by norm_num at hk; linarith⟩
      have hnat : 3 ∣ u.natAbs * x ^ 2 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp h3_ux2
      exact Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hnat).resolve_left hu)
    · have hp_ax2 : (p : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by norm_num))) hp2_ax2
      have hnat : p ∣ (3 * u).natAbs * x ^ 2 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp hp_ax2
      exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hnat).resolve_left (not_dvd_three_mul hp hp3 hu))
  have hsum_eq :
      (∑ x ∈ (Finset.range (p ^ (l - 2))).filter
          (fun (x : ℕ) ↦ ((p ^ 2 : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v),
        CircleMethod.stdExp (((u * (x : ℤ) ^ 3 + v * (x : ℤ) : ℤ) : ℝ) / (p ^ l : ℕ))) =
      cubicCompleteSum (p ^ (l - 3)) u v' := by
    rw [cubicCompleteSum_eq_sum_range]
    refine (Finset.sum_bij (fun (m : ℕ) _ ↦ p * m) (fun m hm ↦ ?_)
      (fun _ _ _ _ heq ↦ mul_left_cancel₀ hp.ne_zero heq) (fun x hx ↦ ?_) (fun m _ ↦ ?_)).symm
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, (hfilt_iff (p * m)).mpr (dvd_mul_right p m)⟩
      rw [show p ^ (l - 2) = p * p ^ (l - 3) by rw [← pow_succ']; congr 1; omega]
      exact mul_lt_mul_of_pos_left (Finset.mem_range.mp hm) hp.pos
    · rcases Finset.mem_filter.mp hx with ⟨hx_r, hx_d⟩
      obtain ⟨m, rfl⟩ := (hfilt_iff x).mp hx_d
      rw [show p ^ (l - 2) = p * p ^ (l - 3) by rw [← pow_succ']; congr 1; omega] at hx_r
      exact ⟨m, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (Finset.mem_range.mp hx_r)), rfl⟩
    · have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hpow : ((p ^ l : ℕ) : ℝ) = (p : ℝ) ^ 3 * ((p ^ (l - 3) : ℕ) : ℝ) := by
        exact_mod_cast (by rw [← pow_add]; congr 1; omega : p ^ l = p ^ 3 * p ^ (l - 3))
      congr 1; rw [hv', hpow]; push_cast; field_simp [hp_ne]
  rw [hsplit, hsum_eq, hv_div]

/-- **Hua's (1940) prime-power bound for complete cubic exponential sums**: for every prime $p$,
$l \ge 1$, and $u, v \in \mathbb{Z}$ with $p \nmid u$,
$$
  \|S(p^l; u, v)\| \le 8 \, p^{2 l / 3}.
$$ -/
theorem norm_cubicCompleteSum_prime_pow_hua1940_le {p l : ℕ} (hp : p.Prime) (hl : 1 ≤ l)
    {u : ℤ} (hu : ¬ p ∣ u.natAbs) (v : ℤ) :
    ‖cubicCompleteSum (p ^ l) u v‖ ≤ 8 * (p : ℝ) ^ (2 * (l : ℝ) / 3) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hind : ∀ l : ℕ, 1 ≤ l → ∀ v : ℤ,
      ‖cubicCompleteSum (p ^ l) u v‖ ≤ 8 * (p : ℝ) ^ (2 * (l : ℝ) / 3) := by
    intro l
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      intro hl v
      by_cases hl1 : l = 1
      · subst hl1
        calc ‖cubicCompleteSum (p ^ 1) u v‖
          _ ≤ 4 * (p : ℝ) ^ ((1 : ℝ) / 2) := by
              simpa only [pow_one, Real.sqrt_eq_rpow] using norm_cubicCompleteSum_prime_le hp hu v
          _ ≤ 8 * (p : ℝ) ^ (2 * ((1 : ℕ) : ℝ) / 3) :=
              mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num))
                (by positivity) (by norm_num)
      by_cases hv1 : p ∣ v.natAbs
      swap
      · have h57 := norm_cubicCompleteSum_prime_pow_hua1957_le hp hl hu v
        rw [(hp.coprime_iff_not_dvd.mpr hv1).pow_left l, Nat.cast_one, mul_one] at h57
        exact h57.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp_ge1
          (by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith)) (by norm_num))
      by_cases hl23 : l = 2 ∨ l = 3
      · by_cases hp5 : 5 ≤ p
        · have hsplit := cubicCompleteSum_prime_pow_split hp (l := l) (k := l - 1)
            (by omega) (by omega) u v
          simp only [show l - (l - 1) = 1 by omega, pow_one] at hsplit
          have hfilt_sub : (Finset.range (p ^ (l - 1))).filter
              (fun (x : ℕ) ↦ ((p : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v) ⊆
              (Finset.range (p * p ^ (l - 2))).filter (fun (x : ℕ) ↦ p ∣ x) := by
            intro x hx; rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
            refine ⟨(by rw [← pow_succ']; congr 1; omega : p ^ (l - 1) = p * p ^ (l - 2)) ▸
              hx.1, ?_⟩
            have hnat : p ∣ (3 * u).natAbs * x ^ 2 := by
              simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp
                ((Int.dvd_add_left (Int.natCast_dvd.mpr hv1)).mp hx.2)
            exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hnat).resolve_left
              (not_dvd_three_mul hp (by omega) hu))
          have hcard := (Finset.card_le_card hfilt_sub).trans card_filter_dvd_range_mul
          have htri : ‖∑ x ∈ (Finset.range (p ^ (l - 1))).filter
              (fun (x : ℕ) ↦ ((p : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v),
              CircleMethod.stdExp (((u * (x : ℤ) ^ 3 + v * (x : ℤ) : ℤ) : ℝ) / (p ^ l : ℕ))‖ ≤
              (p : ℝ) ^ (l - 2) := by
            refine (norm_sum_le _ _).trans ?_
            simp only [CircleMethod.norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast hcard
          have hpow_le : (p : ℝ) * (p : ℝ) ^ (l - 2) ≤ (p : ℝ) ^ (2 * (l : ℝ) / 3) := by
            rw [← pow_succ', ← Real.rpow_natCast]
            refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
            rcases hl23 with rfl | rfl <;> norm_num
          rw [hsplit, norm_mul, Complex.norm_natCast]
          exact (mul_le_mul_of_nonneg_left htri hp_pos.le).trans
            (hpow_le.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
        · have h512 : p ^ l ≤ 512 := by
            have hp2 := hp.two_le
            have hp23 : p = 2 ∨ p = 3 := hp.eq_two_or_odd.imp_right (fun h ↦ by omega)
            rcases hp23 with rfl | rfl <;> rcases hl23 with rfl | rfl <;> norm_num
          exact (norm_cubicCompleteSum_le (p ^ l) u v).trans
            (pow_le_eight_rpow_two_thirds hp h512)
      have hl4 : 4 ≤ l := by omega
      by_cases hv2 : p ^ 2 ∣ v.natAbs
      · rw [cubicCompleteSum_prime_pow_reduction hp hl4 hu (Int.natCast_dvd.mpr hv2), norm_mul,
          norm_pow, Complex.norm_natCast]
        have hih := ih (l - 3) (by omega) (by omega) (v / (p ^ 2 : ℤ))
        have hpow_eq : (p : ℝ) ^ 2 * (8 * (p : ℝ) ^ (2 * ((l - 3 : ℕ) : ℝ) / 3)) =
            8 * (p : ℝ) ^ (2 * (l : ℝ) / 3) := by
          rw [show ((l - 3 : ℕ) : ℝ) = (l : ℝ) - 3 by exact_mod_cast Nat.cast_sub (by omega),
            ← Real.rpow_natCast (p : ℝ) 2, mul_left_comm, ← Real.rpow_add hp_pos]
          congr 2; ring
        exact (mul_le_mul_of_nonneg_left hih (by positivity)).trans_eq hpow_eq
      · by_cases hp3 : p = 3
        · subst hp3
          by_cases hl6 : 6 ≤ l
          · have hgcd_le : Nat.gcd (3 ^ l) v.natAbs ≤ 3 := by
              obtain ⟨r, -, hg⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
                (Nat.gcd_dvd_left (3 ^ l) v.natAbs)
              have hr_lt : r < 2 := by
                by_contra hr2
                exact hv2 (dvd_trans (Nat.pow_dvd_pow 3 (by omega))
                  (hg ▸ Nat.gcd_dvd_right (3 ^ l) v.natAbs))
              rw [hg]
              exact (Nat.pow_le_pow_right (by norm_num) (by omega : r ≤ 1)).trans_eq (pow_one 3)
            have h57 : ‖cubicCompleteSum (3 ^ l) u v‖ ≤
                8 * (3 : ℝ) ^ ((l : ℝ) / 2) * (Nat.gcd (3 ^ l) v.natAbs : ℝ) := by
              simpa only [Nat.cast_ofNat] using
                norm_cubicCompleteSum_prime_pow_hua1957_le Nat.prime_three hl hu v
            have hgcd_r : (Nat.gcd (3 ^ l) v.natAbs : ℝ) ≤ 3 := by exact_mod_cast hgcd_le
            have h57' : ‖cubicCompleteSum (3 ^ l) u v‖ ≤
                8 * ((3 : ℝ) ^ ((l : ℝ) / 2) * (3 : ℝ)) := by
              rw [← mul_assoc]
              exact h57.trans (mul_le_mul_of_nonneg_left hgcd_r (by positivity))
            have hpow_le : (3 : ℝ) ^ ((l : ℝ) / 2) * (3 : ℝ) ≤ (3 : ℝ) ^ (2 * (l : ℝ) / 3) := by
              nth_rw 2 [← Real.rpow_one (3 : ℝ)]; rw [← Real.rpow_add (by norm_num)]
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have : (6 : ℝ) ≤ l := by exact_mod_cast hl6
              linarith
            exact h57'.trans (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
          · have h512 : 3 ^ l ≤ 512 := by
              rcases (by omega : l = 4 ∨ l = 5) with rfl | rfl <;> norm_num
            exact (norm_cubicCompleteSum_le (3 ^ l) u v).trans
              (pow_le_eight_rpow_two_thirds Nat.prime_three h512)
        · have hsplit := cubicCompleteSum_prime_pow_split hp (l := l) (k := l - 2)
            (by omega) (by omega) u v
          rw [show l - (l - 2) = 2 by omega] at hsplit
          have hemp : (Finset.range (p ^ (l - 2))).filter
              (fun (x : ℕ) ↦ ((p ^ 2 : ℕ) : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 + v) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
            have hx_d := (Finset.mem_filter.mp hx).2
            have hp_ax2 : (p : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 := (Int.dvd_add_left
              (Int.natCast_dvd.mpr hv1)).mp
              (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by norm_num))) hx_d)
            have hnat : p ∣ (3 * u).natAbs * x ^ 2 := by
              simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp hp_ax2
            obtain ⟨m, rfl⟩ := hp.dvd_of_dvd_pow
              ((hp.dvd_mul.mp hnat).resolve_left (not_dvd_three_mul hp hp3 hu))
            exact hv2 (Int.natCast_dvd.mp ((Int.dvd_add_right
              ⟨3 * u * (m : ℤ) ^ 2, by push_cast; ring⟩).mp hx_d))
          rw [hsplit, hemp, Finset.sum_empty, mul_zero, norm_zero]; positivity
  exact hind l hl v

/-- **Hua's (1940) explicit bound for complete cubic exponential sums**: for every $q \ge 1$,
$\gcd(q, |u|) = 1$, $v \in \mathbb{Z}$, and $\varepsilon > 0$,
$$
  \|S(q; u, v)\| \le C_{\varepsilon/3}^3 \, q^{2/3 + \varepsilon}.
$$ -/
theorem norm_cubicCompleteSum_hua1940_le {q : ℕ} (hq : 1 ≤ q) {u : ℤ}
    (hu : Nat.Coprime q u.natAbs) (v : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ‖cubicCompleteSum q u v‖ ≤
      Nat.divisorRpowBoundConst (ε / 3) ^ 3 * (q : ℝ) ^ ((2 / 3 : ℝ) + ε) := by
  refine (norm_cubicCompleteSum_le_prod_primeFactors q u v).trans
    ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp_mem ↦ ?_).trans
      (prod_primeFactors_eight_rpow_le hq (2 / 3) hε))
  have hp := Nat.prime_of_mem_primeFactors hp_mem
  have hl : 1 ≤ q.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp
    (Nat.dvd_of_mem_primeFactors hp_mem)
  rw [show (q.factorization p : ℝ) * (2 / 3 : ℝ) = 2 * (q.factorization p : ℝ) / 3 by ring]
  exact norm_cubicCompleteSum_prime_pow_hua1940_le hp hl
    (not_dvd_twist_of_mem_primeFactors hu hp_mem) v

/-- Existential form of Hua's (1940) bound for complete cubic exponential sums. -/
theorem exists_pos_norm_cubicCompleteSum_hua1940_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ}, 1 ≤ q → ∀ {u : ℤ}, Nat.Coprime q u.natAbs → ∀ v : ℤ,
      ‖cubicCompleteSum q u v‖ ≤ C * (q : ℝ) ^ ((2 / 3 : ℝ) + ε) :=
  ⟨Nat.divisorRpowBoundConst (ε / 3) ^ 3,
    pow_pos (Nat.divisorRpowBoundConst_pos (by linarith)) 3,
    fun hq _ hu v ↦ norm_cubicCompleteSum_hua1940_le hq hu v hε⟩

end Hua1940

end ExponentialSum
