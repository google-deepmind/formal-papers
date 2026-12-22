module

public import PaperLib.NumberTheory.SmoothNumbers.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units

import PaperLib.NumberTheory.EulerProduct.PrimeSupport
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Smooth-Number Dirichlet Series, Okada Parameters, and the Ko--Sun Lemma

This module develops the finite-level and Dirichlet-series arithmetic machinery used in Okada's
criterion and Saradha--Tijdeman's reformulation for vanishing periodic harmonic sums:
* Euler's product ratio formula for `n.totient / d.totient` when `d ∣ n`, the divisor inequality
  `(n / d).totient ≤ n.totient / d.totient`, and the Ko--Sun lemma counting integers coprime to
  `n` in an arithmetic progression modulo `d`;
* Okada's smooth-number arithmetic parameters associated to a modulus `q`: `okadaUnits`,
  `okadaProperDivisors`, `okadaNonUnits`, `okadaFullValPrimes`, `okadaWeight`,
  `okadaReducedSmooth`, `okadaCongrInd`, `okadaSeriesFactor`, and `okadaCoeff`;
* unique smooth--coprime factorization via `Nat.radicalPart` and `Nat.radicalCoprimePart`,
  absolute summability and Euler products over `Nat.factoredNumbers F` for `0 < s.re`, exact
  evaluation of $q$-smooth congruence Dirichlet sums as `okadaSeriesFactor`, unit-sum
  simplification, normalization $\sum_{a \in J} A(r, a) = 1$, and derivative at `s = 1`.

## Main declarations

- `PaperLib.NumberTheory.totient_div_totient_eq_mul_prod`,
  `PaperLib.NumberTheory.totient_div_ge_totient_div`,
  `PaperLib.NumberTheory.card_filter_unitsMap_eq`,
  `PaperLib.NumberTheory.card_filter_coprime_add_mul_dvd`,
  `PaperLib.NumberTheory.card_filter_range_coprime_add_mul_dvd`,
  `PaperLib.NumberTheory.card_filter_Icc_coprime_modEq`: totient divisor ratios and Ko--Sun lemma.
- `PaperLib.NumberTheory.okadaUnits`, `PaperLib.NumberTheory.okadaProperDivisors`,
  `PaperLib.NumberTheory.okadaNonUnits`, `PaperLib.NumberTheory.okadaFullValPrimes`,
  `PaperLib.NumberTheory.okadaWeight`, `PaperLib.NumberTheory.okadaReducedSmooth`,
  `PaperLib.NumberTheory.okadaCongrInd`, `PaperLib.NumberTheory.okadaSeriesFactor`,
  `PaperLib.NumberTheory.okadaCoeff`: Okada's smooth-number parameters.
- `PaperLib.NumberTheory.existsUnique_smooth_coprime_factorization`,
  `PaperLib.NumberTheory.hasSum_factoredNumbers_cpow_neg`,
  `PaperLib.NumberTheory.hasSum_factoredNumbers_zmod_eq_okadaSeriesFactor`,
  `PaperLib.NumberTheory.okadaSeriesFactor_self`, `PaperLib.NumberTheory.okadaCoeff_self`,
  `PaperLib.NumberTheory.sum_okadaUnits_okadaSeriesFactor`,
  `PaperLib.NumberTheory.sum_okadaUnits_okadaCoeff`,
  `PaperLib.NumberTheory.hasDerivAt_sum_okadaUnits_okadaSeriesFactor_one`: smooth--coprime
  factorization, exact $q$-smooth Dirichlet series evaluations, unit sums, and derivative at $s=1$.

## References

* Pingzhi Yuan, Juan Li, *On the transcendence of some infinite sums*, arXiv:0909.2387 (2009)
  (source licensed under CC BY 3.0).
-/

public section

open Filter
open scoped Topology

namespace PaperLib.NumberTheory

/-! ### Private Arithmetic and Analytic Helpers -/

private lemma factorization_eq_zero_of_notMem_primeFactors {n p : ℕ} (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · by_cases hpp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd fun h ↦
        hp (Nat.mem_primeFactors.mpr ⟨hpp, h, hn0⟩)
    · exact Nat.factorization_eq_zero_of_not_prime n hpp

private lemma prod_factorization_pow_subset {n : ℕ} (hn : n ≠ 0) {F : Finset ℕ}
    (hsub : n.primeFactors ⊆ F) : ∏ p ∈ F, p ^ n.factorization p = n := by
  rw [← Finset.prod_subset hsub fun p _ hp ↦ by
    rw [factorization_eq_zero_of_notMem_primeFactors hp, pow_zero]]
  exact Nat.prod_factorization_pow_eq_self hn

private lemma prod_prime_pow_ne_zero (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) (e : ℕ → ℕ) :
    (∏ p ∈ F, p ^ e p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hF p hp).ne_zero

private lemma factorization_prod_prime_pow (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    (e : ℕ → ℕ) (q : ℕ) : (∏ p ∈ F, p ^ e p).factorization q = if q ∈ F then e q else 0 := by
  classical
  rw [Nat.factorization_prod_apply fun p hp ↦ pow_ne_zero _ (hF p hp).ne_zero]
  have hterm : ∀ p ∈ F, (p ^ e p).factorization q = if p = q then e q else 0 := fun p hp ↦ by
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      (hF p hp).factorization]
    split_ifs with h <;> [subst h; skip] <;> simp_all
  rw [Finset.sum_congr rfl hterm]; simp

private lemma norm_prime_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos) (-s), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

private lemma cpow_neg_nat_mul_eq_pow {p k : ℕ} {s : ℂ} :
    ((p ^ k : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ k := by
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, mul_comm (k : ℂ) (-s),
    Complex.cpow_mul_nat]

private lemma card_filter_range_eq_Icc_nat {M : ℕ} (hM : 0 < M) (P : ℕ → Prop)
    [DecidablePred P] (hP : P M ↔ P 0) :
    ((Finset.range M).filter P).card = ((Finset.Icc 1 M).filter P).card := by
  refine Finset.card_bij (fun t _ ↦ if t = 0 then M else t) ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_filter, Finset.mem_range] at ht
    rw [Finset.mem_filter, Finset.mem_Icc]
    split_ifs with h0 <;> [exact ⟨⟨hM, le_rfl⟩, hP.mpr (h0 ▸ ht.2)⟩;
      exact ⟨⟨by omega, by omega⟩, ht.2⟩]
  · intro t₁ ht₁ t₂ ht₂ h
    rw [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂; split_ifs at h <;> omega
  · intro t ht; rw [Finset.mem_filter, Finset.mem_Icc] at ht
    by_cases hMt : t = M
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM, hP.mp (hMt ▸ ht.2)⟩, by simp [hMt]⟩
    · exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht.2⟩,
        by simp [show t ≠ 0 by omega]⟩

/-! ### Ko--Sun Lemma and Totient Divisor Ratios -/

section KoSun

/-- Euler product ratio formula for Euler's totient function: if `0 < n` and `d ∣ n`, then
$\varphi(n) / \varphi(d) = (n / d) \prod_{p \in \mathcal{P}(n) \setminus \mathcal{P}(d)}
(1 - p^{-1})$. -/
theorem totient_div_totient_eq_mul_prod {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    (n.totient : ℚ) / (d.totient : ℚ) =
      ((n / d : ℕ) : ℚ) * ∏ p ∈ n.primeFactors \ d.primeFactors, (1 - (p : ℚ)⁻¹) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hprod_ne : (∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp hzero ↦ by
      have hp1 : 1 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      have : (p : ℚ) = 1 := inv_eq_one.mp (sub_eq_zero.mp hzero).symm; linarith
  rw [Nat.totient_eq_mul_prod_factors n, Nat.totient_eq_mul_prod_factors d,
    ← Finset.prod_sdiff (Nat.primeFactors_mono hd hn.ne'),
    Nat.cast_div hd (Nat.cast_ne_zero.mpr hd_pos.ne')]
  field_simp [Nat.cast_ne_zero.mpr hd_pos.ne', hprod_ne]

/-- Exact rational form of the integer totient ratio `n.totient / d.totient` when `0 < n` and
`d ∣ n`. -/
theorem cast_totient_div_eq_mul_prod {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    ((n.totient / d.totient : ℕ) : ℚ) =
      ((n / d : ℕ) : ℚ) * ∏ p ∈ n.primeFactors \ d.primeFactors, (1 - (p : ℚ)⁻¹) := by
  rw [Nat.cast_div (Nat.totient_dvd_of_dvd hd)
    (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hd hn)).ne')]
  exact totient_div_totient_eq_mul_prod hn hd

/-- **Totient divisor quotient inequality**: for any `n, d : ℕ` with `d ∣ n`,
$\varphi(n / d) \le \varphi(n) / \varphi(d)$. -/
theorem totient_div_ge_totient_div {n d : ℕ} (hd : d ∣ n) :
    (n / d).totient ≤ n.totient / d.totient := by
  rcases eq_or_ne d 0 with rfl | hd0
  · obtain rfl : n = 0 := zero_dvd_iff.mp hd; simp
  · exact (Nat.le_div_iff_mul_le (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0))).mpr
      ((Nat.totient_super_multiplicative (n / d) d).trans_eq (by rw [Nat.div_mul_cancel hd]))

/-- Every fiber of the reduction homomorphism `ZMod.unitsMap hd : (ZMod n)ˣ →* (ZMod d)ˣ` has
cardinality `n.totient / d.totient`. -/
theorem card_filter_unitsMap_eq {n d : ℕ} [NeZero n] (hd : d ∣ n) (u : (ZMod d)ˣ) :
    (Finset.univ.filter fun a : (ZMod n)ˣ ↦ ZMod.unitsMap hd a = u).card =
      n.totient / d.totient := by
  classical
  have : NeZero d := ⟨fun h ↦ NeZero.ne n (zero_dvd_iff.mp (h ▸ hd))⟩
  let fiber : (ZMod d)ˣ → Finset (ZMod n)ˣ :=
    fun v ↦ Finset.univ.filter fun a ↦ ZMod.unitsMap hd a = v
  have hsurj := ZMod.unitsMap_surjective hd
  have hfiber : ∀ v : (ZMod d)ˣ, (fiber v).card = (fiber u).card := fun v ↦ by
    obtain ⟨g₁, hg₁⟩ := hsurj u; obtain ⟨g₂, hg₂⟩ := hsurj v
    refine Finset.card_bij (fun a _ ↦ g₁ * g₂⁻¹ * a) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro a ha; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simp only [map_mul, map_inv, hg₁, hg₂, ha, mul_assoc, inv_mul_cancel, mul_one]
    · intro b hb; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨g₂ * g₁⁻¹ * b, by simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        map_mul, map_inv, hg₁, hg₂, hb, mul_assoc, inv_mul_cancel, mul_one], by simp [mul_assoc]⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod d)ˣ) : Set (ZMod d)ˣ) fiber :=
    fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ by
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      exact hne (ha₁.symm.trans ha₂)
  have hcard : n.totient = d.totient * (fiber u).card := by
    rw [← ZMod.card_units_eq_totient n, ← ZMod.card_units_eq_totient d, ← Finset.card_univ,
      ← Finset.card_univ, show (Finset.univ : Finset (ZMod n)ˣ) = Finset.univ.biUnion fiber from
        Finset.ext fun a ↦ by simp [fiber], Finset.card_biUnion hdisj]
    simp only [hfiber, Finset.sum_const, smul_eq_mul]
  exact Nat.eq_div_of_mul_eq_right (Nat.totient_pos.mpr (NeZero.pos d)).ne' hcard.symm

/-- **Ko--Sun lemma (`ℤ` form on `Icc 1 (n / d)`)**: if `n, d, r : ℤ` satisfy `0 < n`, `0 < d`,
`d ∣ n`, and `r.gcd d = 1`, then `{t ∈ Icc 1 (n / d) | (r + t * d).gcd n = 1}` has cardinality
`n.natAbs.totient / d.natAbs.totient`. -/
theorem card_filter_coprime_add_mul_dvd {n d r : ℤ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n)
    (hrd : r.gcd d = 1) :
    ((Finset.Icc (1 : ℤ) (n / d)).filter fun t ↦ (r + t * d).gcd n = 1).card =
      n.natAbs.totient / d.natAbs.totient := by
  classical
  let N := n.natAbs; let D := d.natAbs; let M := N / D
  have hN_cast : (N : ℤ) = n := Int.natAbs_of_nonneg hn.le
  have hD_cast : (D : ℤ) = d := Int.natAbs_of_nonneg hd.le
  have : NeZero N := ⟨by omega⟩; have : NeZero D := ⟨by omega⟩
  have hd_nat : D ∣ N := Int.natAbs_dvd_natAbs.mpr hdn
  have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd (by omega) hd_nat) (by omega)
  have hND : M * D = N := Nat.div_mul_cancel hd_nat
  have hdiv_cast : n / d = (M : ℤ) := by rw [← hN_cast, ← hD_cast, ← Int.natCast_div]
  let u : (ZMod D)ˣ :=
    ZMod.unitOfIsCoprime r (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [hD_cast] using hrd))
  have hgcd_iff : ∀ t : ℤ, (r + t * d).gcd n = 1 ↔ IsUnit ((r + t * d : ℤ) : ZMod N) := fun t ↦ by
    rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one, hN_cast]
  rw [← card_filter_unitsMap_eq hd_nat u]
  refine Finset.card_bij (fun t ht ↦ ZMod.unitOfIsCoprime (r + t * d) (isCoprime_comm.mp
      ((ZMod.isUnit_intCast_iff_isCoprime _ N).mp ((hgcd_iff t).mp (Finset.mem_filter.mp ht).2))))
    ?_ ?_ ?_
  · intro t _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; apply Units.ext
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfIsCoprime, ZMod.cast_intCast hd_nat]; simp [u, ← hD_cast]
  · intro t₁ ht₁ t₂ ht₂ h
    have ht₁_m := Finset.mem_Icc.mp (Finset.mem_filter.mp ht₁).1
    have ht₂_m := Finset.mem_Icc.mp (Finset.mem_filter.mp ht₂).1
    have hcast : ((r + t₁ * d : ℤ) : ZMod N) = ((r + t₂ * d : ℤ) : ZMod N) := by
      simpa [ZMod.coe_unitOfIsCoprime] using congrArg Units.val h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,
      show r + t₂ * d - (r + t₁ * d) = (t₂ - t₁) * d by ring] at hcast
    have hdvd : ((M : ℤ) * d) ∣ ((t₂ - t₁) * d) := by
      rwa [show (M : ℤ) * d = (N : ℤ) by rw [← hD_cast, ← Nat.cast_mul, hND]]
    obtain ⟨k, hk⟩ := Int.dvd_of_mul_dvd_mul_right hd.ne' hdvd
    rw [hdiv_cast] at ht₁_m ht₂_m; have hk0 : k = 0 := by nlinarith
    subst hk0; linarith
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have haD : (((a : ZMod N).val : ℤ) : ZMod D) = (r : ZMod D) := by
      have h1 := congrArg Units.val ha; rw [ZMod.unitsMap_val] at h1
      simpa [u, ZMod.cast_intCast hd_nat] using h1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at haD; obtain ⟨k, hk⟩ := haD
    have hk_eq : ((a : ZMod N).val : ℤ) = r + (-k) * d := by rw [hD_cast] at hk; linarith
    let m := (-k) % (M : ℤ); let t : ℤ := if m = 0 then (M : ℤ) else m
    have hM_pos_z : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM_pos
    have hm_nn := Int.emod_nonneg (-k) hM_pos_z.ne'
    have hm_lt := Int.emod_lt_of_pos (-k) hM_pos_z
    have ht_icc : t ∈ Finset.Icc (1 : ℤ) (n / d) := by
      rw [Finset.mem_Icc, hdiv_cast]; dsimp only [t]; split_ifs <;> omega
    have hM_dvd : (M : ℤ) ∣ (-k) - t := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]; dsimp only [t, m]; split_ifs with h0
      · rw [h0, Int.emod_self, sub_zero, Int.zero_emod]
      · rw [Int.emod_emod, sub_self, Int.zero_emod]
    have hcast_eq : ((r + t * d : ℤ) : ZMod N) = (a : ZMod N) := by
      obtain ⟨c, hc⟩ := hM_dvd
      have hMd : (M : ℤ) * d = (N : ℤ) := by rw [← hD_cast, ← Nat.cast_mul, hND]
      have h1 : ((r + t * d : ℤ) : ZMod N) = (((a : ZMod N).val : ℤ) : ZMod N) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hk_eq]
        exact ⟨c, by linear_combination d * hc + c * hMd⟩
      simpa using h1
    exact ⟨t, Finset.mem_filter.mpr ⟨ht_icc, (hgcd_iff t).mpr (hcast_eq ▸ a.isUnit)⟩,
      Units.ext (by simpa [ZMod.coe_unitOfIsCoprime] using hcast_eq)⟩

private lemma card_filter_Icc_nat_eq_int {M : ℕ} (P : ℤ → Prop) [DecidablePred P] :
    ((Finset.Icc (1 : ℕ) M).filter fun t : ℕ ↦ P t).card =
      ((Finset.Icc (1 : ℤ) M).filter P).card := by
  refine Finset.card_bij (fun t _ ↦ (t : ℤ)) ?_ (fun _ _ _ _ h ↦ Int.ofNat.inj h) ?_
  · intro t ht; rw [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    exact ⟨⟨by omega, by omega⟩, ht.2⟩
  · intro t ht; rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have hnat : (t.natAbs : ℤ) = t := Int.natAbs_of_nonneg (by omega)
    exact ⟨t.natAbs, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hnat]; exact ht.2⟩, hnat⟩

/-- **Ko--Sun lemma (`ℕ` form on `Icc 1 (n / d)`)**: if `0 < n`, `0 < d`, `d ∣ n`, and
`r.Coprime d`, then `{t ∈ Icc 1 (n / d) | (r + t * d).Coprime n}` has cardinality
`n.totient / d.totient`. -/
theorem card_filter_nat_coprime_add_mul_dvd {n d r : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n)
    (hrd : r.Coprime d) :
    ((Finset.Icc 1 (n / d)).filter fun t ↦ (r + t * d).Coprime n).card =
      n.totient / d.totient := by
  have hZ := card_filter_coprime_add_mul_dvd (n := (n : ℤ)) (d := (d : ℤ)) (r := (r : ℤ))
    (Int.natCast_pos.mpr hn) (Int.natCast_pos.mpr hd) (Int.natCast_dvd_natCast.mpr hdn)
    (by simpa using hrd)
  rw [← Int.natCast_div] at hZ; simp only [Int.natAbs_natCast] at hZ; rw [← hZ]
  rw [← card_filter_Icc_nat_eq_int (M := n / d) (fun t : ℤ ↦ ((r : ℤ) + t * d).gcd n = 1)]
  congr 1

/-- **Ko--Sun lemma (`ℕ` form on `range (n / d)`)**: if `0 < n`, `0 < d`, `d ∣ n`, and
`r.Coprime d`, then `{t ∈ range (n / d) | (r + t * d).Coprime n}` has cardinality
`n.totient / d.totient`. -/
theorem card_filter_range_coprime_add_mul_dvd {n d r : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n)
    (hrd : r.Coprime d) :
    ((Finset.range (n / d)).filter fun t ↦ (r + t * d).Coprime n).card =
      n.totient / d.totient := by
  rw [card_filter_range_eq_Icc_nat (Nat.div_pos (Nat.le_of_dvd hn hdn) hd) _ (by
    rw [Nat.div_mul_cancel hdn, zero_mul, add_zero]; exact Nat.coprime_add_self_left)]
  exact card_filter_nat_coprime_add_mul_dvd hn hd hdn hrd

/-- **Ko--Sun lemma (`ℤ` form on `range (n / d).natAbs`)**: if `n, d, r : ℤ` satisfy `0 < n`,
`0 < d`, `d ∣ n`, and `r.gcd d = 1`, then `{t ∈ range (n / d).natAbs | (r + t * d).gcd n = 1}`
has cardinality `n.natAbs.totient / d.natAbs.totient`. -/
theorem card_filter_range_int_coprime_add_mul_dvd {n d r : ℤ} (hn : 0 < n) (hd : 0 < d)
    (hdn : d ∣ n) (hrd : r.gcd d = 1) :
    ((Finset.range (n / d).natAbs).filter fun t : ℕ ↦ (r + (t : ℤ) * d).gcd n = 1).card =
      n.natAbs.totient / d.natAbs.totient := by
  let N := n.natAbs; let D := d.natAbs; let M := N / D
  have hN_cast : (N : ℤ) = n := Int.natAbs_of_nonneg hn.le
  have hD_cast : (D : ℤ) = d := Int.natAbs_of_nonneg hd.le
  have hdiv : n / d = (M : ℤ) := by rw [← hN_cast, ← hD_cast, ← Int.natCast_div]
  have hd_nat : D ∣ N := Int.natAbs_dvd_natAbs.mpr hdn
  have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd (by omega) hd_nat) (by omega)
  have hmul : (M : ℤ) * d = n := by
    rw [← hD_cast, ← Nat.cast_mul, Nat.div_mul_cancel hd_nat, hN_cast]
  have hper : (r + (M : ℤ) * d).gcd n = 1 ↔ (r + ((0 : ℕ) : ℤ) * d).gcd n = 1 := by
    rw [hmul, Nat.cast_zero, zero_mul, add_zero, Int.gcd_add_self_left]
  rw [hdiv, Int.natAbs_natCast, card_filter_range_eq_Icc_nat hM_pos _ hper,
    card_filter_Icc_nat_eq_int (fun t : ℤ ↦ (r + t * d).gcd n = 1), ← hdiv]
  exact card_filter_coprime_add_mul_dvd hn hd hdn hrd

end KoSun

/-! ### Okada's Smooth-Number Arithmetic Parameters -/

section OkadaParams

/-- The set $J$ of unit representatives $\{a \in \{1, \dots, q\} : \gcd(a, q) = 1\}$. -/
def okadaUnits (q : ℕ) : Finset ℕ := (Finset.Icc 1 q).filter fun a ↦ a.Coprime q

/-- Explicit definition of `PaperLib.NumberTheory.okadaUnits`. -/
theorem okadaUnits_def (q : ℕ) :
    okadaUnits q = (Finset.Icc 1 q).filter fun a ↦ a.Coprime q := by rfl

/-- Membership characterization for `PaperLib.NumberTheory.okadaUnits`. -/
@[simp, grind =]
theorem mem_okadaUnits {q a : ℕ} : a ∈ okadaUnits q ↔ 1 ≤ a ∧ a ≤ q ∧ a.Coprime q := by
  simp [okadaUnits_def, and_assoc]

/-- The set $L$ of proper non-unit representatives
$\{r \in \{1, \dots, q\} : 1 < \gcd(r, q) < q\}$. -/
def okadaProperDivisors (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 q).filter fun r ↦ 1 < r.gcd q ∧ r.gcd q < q

/-- Explicit definition of `PaperLib.NumberTheory.okadaProperDivisors`. -/
theorem okadaProperDivisors_def (q : ℕ) :
    okadaProperDivisors q = (Finset.Icc 1 q).filter fun r ↦ 1 < r.gcd q ∧ r.gcd q < q := by rfl

/-- Membership characterization for `PaperLib.NumberTheory.okadaProperDivisors`. -/
@[simp, grind =]
theorem mem_okadaProperDivisors {q r : ℕ} :
    r ∈ okadaProperDivisors q ↔ 1 ≤ r ∧ r ≤ q ∧ 1 < r.gcd q ∧ r.gcd q < q := by
  simp [okadaProperDivisors_def, and_assoc]

/-- The set $L' = L \cup \{q\}$ of non-unit representatives
$\{r \in \{1, \dots, q\} : 1 < \gcd(r, q)\}$. -/
def okadaNonUnits (q : ℕ) : Finset ℕ := (Finset.Icc 1 q).filter fun r ↦ 1 < r.gcd q

/-- Explicit definition of `PaperLib.NumberTheory.okadaNonUnits`. -/
theorem okadaNonUnits_def (q : ℕ) :
    okadaNonUnits q = (Finset.Icc 1 q).filter fun r ↦ 1 < r.gcd q := by rfl

/-- Membership characterization for `PaperLib.NumberTheory.okadaNonUnits`. -/
@[simp, grind =]
theorem mem_okadaNonUnits {q r : ℕ} :
    r ∈ okadaNonUnits q ↔ 1 ≤ r ∧ r ≤ q ∧ 1 < r.gcd q := by
  simp [okadaNonUnits_def, and_assoc]

/-- Every element of `okadaUnits q` is positive. -/
theorem pos_of_mem_okadaUnits {q a : ℕ} (ha : a ∈ okadaUnits q) : 0 < a :=
  (mem_okadaUnits.mp ha).1

/-- Every element of `okadaNonUnits q` is positive. -/
theorem pos_of_mem_okadaNonUnits {q r : ℕ} (hr : r ∈ okadaNonUnits q) : 0 < r :=
  (mem_okadaNonUnits.mp hr).1

/-- If `okadaNonUnits q` contains `r`, then `1 < q`. -/
theorem one_lt_of_mem_okadaNonUnits {q r : ℕ} (hr : r ∈ okadaNonUnits q) : 1 < q := by
  rcases mem_okadaNonUnits.mp hr with ⟨_, _, hgcd⟩
  rcases eq_or_ne q 0 with rfl | hq
  · omega
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.gcd_dvd_right r q); omega

/-- `okadaUnits q` and `okadaNonUnits q` are disjoint. -/
theorem disjoint_okadaUnits_okadaNonUnits (q : ℕ) :
    Disjoint (okadaUnits q) (okadaNonUnits q) := by
  rw [Finset.disjoint_left]; intro a ha₁ ha₂
  have h1 := (mem_okadaUnits.mp ha₁).2.2; have h2 := (mem_okadaNonUnits.mp ha₂).2.2
  rw [Nat.Coprime] at h1; omega

/-- `okadaUnits q` and `okadaNonUnits q` partition `Finset.Icc 1 q`. -/
theorem okadaUnits_union_okadaNonUnits (q : ℕ) :
    okadaUnits q ∪ okadaNonUnits q = Finset.Icc 1 q := by
  ext a
  simp only [Finset.mem_union, mem_okadaUnits, mem_okadaNonUnits, Finset.mem_Icc, Nat.Coprime]
  by_cases ha0 : a = 0
  · subst ha0; omega
  · have := Nat.gcd_pos_of_pos_left q (Nat.pos_of_ne_zero ha0); omega

/-- `q` does not belong to `okadaProperDivisors q`. -/
theorem self_notMem_okadaProperDivisors (q : ℕ) : q ∉ okadaProperDivisors q := by
  simp [Nat.gcd_self]

/-- For `1 < q`, `okadaNonUnits q = insert q (okadaProperDivisors q)`. -/
theorem okadaNonUnits_eq_insert_self {q : ℕ} (hq : 1 < q) :
    okadaNonUnits q = insert q (okadaProperDivisors q) := by
  ext r; simp only [mem_okadaNonUnits, Finset.mem_insert, mem_okadaProperDivisors]; constructor
  · rintro ⟨hr1, hrq, hgcd⟩
    by_cases hlt : r.gcd q < q
    · exact Or.inr ⟨hr1, hrq, hgcd, hlt⟩
    · have hle := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right r q)
      have hqdvd : q ∣ r := (show r.gcd q = q by omega) ▸ Nat.gcd_dvd_left r q
      exact Or.inl (le_antisymm hrq (Nat.le_of_dvd hr1 hqdvd))
  · rintro (rfl | ⟨hr1, hrq, hgcd, _⟩) <;>
      [exact ⟨by omega, le_rfl, by simpa using hq⟩; exact ⟨hr1, hrq, hgcd⟩]

/-- Canonical bijection between `okadaUnits q` and `(ZMod q)ˣ` for `0 < q`. -/
def okadaUnitsEquivZModUnits (q : ℕ) (hq : 0 < q) : okadaUnits q ≃ (ZMod q)ˣ :=
  let : NeZero q := ⟨hq.ne'⟩
  { toFun := fun a ↦ ZMod.unitOfCoprime a.val (mem_okadaUnits.mp a.property).2.2
    invFun := fun u ↦ ⟨if u.val.val = 0 then q else u.val.val, by
      rw [mem_okadaUnits]; have hcop := ZMod.val_coe_unit_coprime u
      split_ifs with h0
      · rw [h0] at hcop; obtain rfl : q = 1 := by simpa using hcop
        exact ⟨le_rfl, le_rfl, Nat.coprime_one_left 1⟩
      · exact ⟨Nat.one_le_iff_ne_zero.mpr h0, (ZMod.val_lt u.val).le, hcop⟩⟩
    left_inv := fun a ↦ by
      have ha := mem_okadaUnits.mp a.property; ext
      rcases eq_or_lt_of_le ha.2.1 with hq_eq | hq_lt
      · have hval : (a.val : ZMod q).val = 0 := by rw [hq_eq, ZMod.natCast_self, ZMod.val_zero]
        change (if (a.val : ZMod q).val = 0 then q else (a.val : ZMod q).val) = a.val
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hval h, hq_eq]
      · have hval : (a.val : ZMod q).val = a.val := ZMod.val_natCast_of_lt hq_lt
        have hne : (a.val : ZMod q).val ≠ 0 := by omega
        change (if (a.val : ZMod q).val = 0 then q else (a.val : ZMod q).val) = a.val
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hval]
    right_inv := fun u ↦ by
      ext; simp only [ZMod.coe_unitOfCoprime]; split_ifs with h0
      · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val u.val, h0, Nat.cast_zero]
      · exact ZMod.natCast_zmod_val u.val }

/-- Coercion of `okadaUnitsEquivZModUnits` agrees with the canonical cast into `ZMod q`. -/
@[simp]
theorem coe_okadaUnitsEquivZModUnits {q : ℕ} (hq : 0 < q) (a : okadaUnits q) :
    ((okadaUnitsEquivZModUnits q hq a : (ZMod q)ˣ) : ZMod q) = (a.val : ZMod q) := by rfl

/-- For `0 < q`, `okadaUnits q` has cardinality `q.totient`. -/
theorem card_okadaUnits {q : ℕ} (hq : 0 < q) : (okadaUnits q).card = q.totient := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [← Fintype.card_coe, Fintype.card_congr (okadaUnitsEquivZModUnits q hq),
    ZMod.card_units_eq_totient]

/-- **Ko--Sun lemma (`Icc 1 n` modular form in `ZMod`)**: for `0 < n`, `d ∣ n`, and any
`u : (ZMod d)ˣ`, the number of `a ∈ Finset.Icc 1 n` coprime to `n` with `(a : ZMod d) = u` equals
`n.totient / d.totient`. -/
theorem card_filter_Icc_coprime_zmod {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (u : (ZMod d)ˣ) :
    ((Finset.Icc 1 n).filter fun a : ℕ ↦ a.Coprime n ∧ (a : ZMod d) = (u : ZMod d)).card =
      n.totient / d.totient := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  rw [← card_filter_unitsMap_eq hd u]
  refine Finset.card_bij
    (fun a ha ↦ okadaUnitsEquivZModUnits n hn ⟨a, mem_okadaUnits.mpr
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1,
       (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2, (Finset.mem_filter.mp ha).2.1⟩⟩)
    ?_ (fun _ _ _ _ h ↦ congrArg Subtype.val ((okadaUnitsEquivZModUnits n hn).injective h)) ?_
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; ext
    rw [ZMod.unitsMap_val, coe_okadaUnitsEquivZModUnits, ZMod.cast_natCast hd]
    exact (Finset.mem_filter.mp ha).2.2
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    let a0 := (okadaUnitsEquivZModUnits n hn).symm b; have ha0 := mem_okadaUnits.mp a0.property
    have hmod : (a0.val : ZMod d) = (u : ZMod d) := by
      have hcast := coe_okadaUnitsEquivZModUnits hn a0
      rw [(okadaUnitsEquivZModUnits n hn).apply_symm_apply b] at hcast
      have hmap := congrArg Units.val hb
      rwa [ZMod.unitsMap_val, hcast, ZMod.cast_natCast hd] at hmap
    exact ⟨a0.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha0.1, ha0.2.1⟩, ha0.2.2, hmod⟩,
      by simp [a0]⟩

/-- **Ko--Sun lemma (`Icc 1 n` modular form with `Nat.ModEq`)**: for `0 < n`, `d ∣ n`, and
`r.Coprime d`, the number of `a ∈ Finset.Icc 1 n` coprime to `n` with `a ≡ r [MOD d]` equals
`n.totient / d.totient`. -/
theorem card_filter_Icc_coprime_modEq {n d r : ℕ} (hn : 0 < n) (hd : d ∣ n) (hrd : r.Coprime d) :
    ((Finset.Icc 1 n).filter fun a ↦ a.Coprime n ∧ a ≡ r [MOD d]).card =
      n.totient / d.totient := by
  simpa only [ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff] using
    card_filter_Icc_coprime_zmod hn hd (ZMod.unitOfCoprime r hrd)

/-- The set $P(r)$ of prime factors `p` of `q` at which `r` reaches full `q`-valuation:
$v_p(q) \le v_p(r)$. -/
def okadaFullValPrimes (q r : ℕ) : Finset ℕ :=
  q.primeFactors.filter fun p ↦ q.factorization p ≤ r.factorization p

/-- Explicit definition of `PaperLib.NumberTheory.okadaFullValPrimes`. -/
theorem okadaFullValPrimes_def (q r : ℕ) :
    okadaFullValPrimes q r =
      q.primeFactors.filter fun p ↦ q.factorization p ≤ r.factorization p := by rfl

/-- Membership characterization for `okadaFullValPrimes`. -/
@[simp, grind =]
theorem mem_okadaFullValPrimes {q r p : ℕ} :
    p ∈ okadaFullValPrimes q r ↔
      p.Prime ∧ p ∣ q ∧ q ≠ 0 ∧ q.factorization p ≤ r.factorization p := by
  simp [okadaFullValPrimes_def, and_assoc]

/-- Every element of `okadaFullValPrimes q r` belongs to `q.primeFactors`. -/
theorem okadaFullValPrimes_subset_primeFactors (q r : ℕ) :
    okadaFullValPrimes q r ⊆ q.primeFactors := by
  rw [okadaFullValPrimes_def]; exact Finset.filter_subset _ _

/-- Every element of `okadaFullValPrimes q r` is prime. -/
theorem prime_of_mem_okadaFullValPrimes {q r p : ℕ} (hp : p ∈ okadaFullValPrimes q r) :
    p.Prime := (mem_okadaFullValPrimes.mp hp).1

/-- At `r = q`, `okadaFullValPrimes q q = q.primeFactors`. -/
@[simp]
theorem okadaFullValPrimes_self (q : ℕ) : okadaFullValPrimes q q = q.primeFactors := by
  ext p; simp [okadaFullValPrimes_def]

/-- If `r` is coprime to `q`, then `okadaFullValPrimes q r = ∅`. -/
theorem okadaFullValPrimes_eq_empty_of_coprime {q r : ℕ} (hr : r.Coprime q) :
    okadaFullValPrimes q r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  rcases mem_okadaFullValPrimes.mp hp with ⟨hp_prime, hpq, hq0, hle⟩
  have hq_pos := hp_prime.factorization_pos_of_dvd hq0 hpq
  have hr0 := Nat.factorization_eq_zero_of_not_dvd fun h ↦
    hp_prime.not_dvd_one (hr ▸ Nat.dvd_gcd h hpq)
  omega

/-- Okada's rational logarithmic weight $\varepsilon(r, p)$ associated to modulus `q`, residue
`r`, and prime `p`: `q.factorization p + (p - 1)⁻¹` when `p ∈ okadaFullValPrimes q r`, and
`r.factorization p` otherwise. -/
def okadaWeight (q r p : ℕ) : ℚ :=
  if p ∈ okadaFullValPrimes q r then (q.factorization p : ℚ) + ((p : ℚ) - 1)⁻¹
  else (r.factorization p : ℚ)

/-- Explicit definition of `PaperLib.NumberTheory.okadaWeight`. -/
theorem okadaWeight_def (q r p : ℕ) :
    okadaWeight q r p = if p ∈ okadaFullValPrimes q r then
      (q.factorization p : ℚ) + ((p : ℚ) - 1)⁻¹ else (r.factorization p : ℚ) := by rfl

/-- Unfolded evaluation form of `PaperLib.NumberTheory.okadaWeight`. -/
@[simp, grind =]
theorem okadaWeight_apply (q r p : ℕ) :
    okadaWeight q r p =
      if p.Prime ∧ p ∣ q ∧ q ≠ 0 ∧ q.factorization p ≤ r.factorization p then
        (q.factorization p : ℚ) + ((p : ℚ) - 1)⁻¹
      else (r.factorization p : ℚ) := by simp [okadaWeight_def]

/-- Evaluation of `okadaWeight q r p` when `p ∈ okadaFullValPrimes q r`. -/
theorem okadaWeight_of_mem_fullValPrimes {q r p : ℕ} (hp : p ∈ okadaFullValPrimes q r) :
    okadaWeight q r p = (q.factorization p : ℚ) + ((p : ℚ) - 1)⁻¹ := by
  rw [okadaWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

/-- Evaluation of `okadaWeight q r p` when `p ∉ okadaFullValPrimes q r`. -/
theorem okadaWeight_of_notMem_fullValPrimes {q r p : ℕ} (hp : p ∉ okadaFullValPrimes q r) :
    okadaWeight q r p = (r.factorization p : ℚ) := by
  rw [okadaWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]

/-- `okadaWeight q r p` is always nonnegative. -/
theorem okadaWeight_nonneg (q r p : ℕ) : 0 ≤ okadaWeight q r p := by
  rw [okadaWeight_def]; split_ifs with hp
  · have hp_gt : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (prime_of_mem_okadaFullValPrimes hp).one_lt
    have : 0 ≤ ((p : ℚ) - 1)⁻¹ := inv_nonneg.mpr (by linarith); positivity
  · positivity

/-- For `0 < r` and `p ∈ q.primeFactors`, `0 < okadaWeight q r p` if and only if `p ∣ r`. -/
theorem okadaWeight_pos_iff {q r p : ℕ} (hr : 0 < r) (hp : p ∈ q.primeFactors) :
    0 < okadaWeight q r p ↔ p ∣ r := by
  rw [okadaWeight_def]; have hp_prime := (Nat.mem_primeFactors.mp hp).1; split_ifs with hfull
  · have hp_gt : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
    have : 0 < ((p : ℚ) - 1)⁻¹ := inv_pos.mpr (by linarith)
    have hq_pos := hp_prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
      (Nat.mem_primeFactors.mp hp).2.1
    exact iff_of_true (by positivity) (Nat.dvd_of_factorization_pos
      (lt_of_lt_of_le hq_pos (mem_okadaFullValPrimes.mp hfull).2.2.2).ne')
  · rw [show (0 : ℚ) < (r.factorization p : ℚ) ↔ 0 < r.factorization p by exact_mod_cast Iff.rfl]
    exact ⟨fun h ↦ Nat.dvd_of_factorization_pos h.ne',
      fun hdiv ↦ hp_prime.factorization_pos_of_dvd hr.ne' hdiv⟩

/-- At `r = q`, `okadaWeight q q p = q.factorization p + (p - 1)⁻¹` for `p ∈ q.primeFactors`. -/
theorem okadaWeight_self {q p : ℕ} (hp : p ∈ q.primeFactors) :
    okadaWeight q q p = (q.factorization p : ℚ) + ((p : ℚ) - 1)⁻¹ :=
  okadaWeight_of_mem_fullValPrimes (okadaFullValPrimes_self q ▸ hp)

/-- If `r` is coprime to `q`, then `okadaWeight q r p = 0` for every `p ∈ q.primeFactors`. -/
theorem okadaWeight_of_coprime {q r p : ℕ} (hr : r.Coprime q) (hp : p ∈ q.primeFactors) :
    okadaWeight q r p = 0 := by
  rw [okadaWeight_of_notMem_fullValPrimes (by
    rw [okadaFullValPrimes_eq_empty_of_coprime hr]; exact Finset.notMem_empty p)]
  simp [Nat.factorization_eq_zero_of_not_dvd fun hdiv ↦
    (Nat.mem_primeFactors.mp hp).1.not_dvd_one
      (hr ▸ Nat.dvd_gcd hdiv (Nat.mem_primeFactors.mp hp).2.1)]

/-- The finite set $S(r)$ of reduced $P(r)$-smooth integers
$\{\prod_{p \in P(r)} p^{\alpha(p)} : 0 \le \alpha(p) < \varphi(q)\}$, realized as the divisors
of $\prod_{p \in P(r)} p^{\varphi(q) - 1}$. -/
def okadaReducedSmooth (q r : ℕ) : Finset ℕ :=
  (∏ p ∈ okadaFullValPrimes q r, p ^ (q.totient - 1)).divisors

/-- Explicit definition of `PaperLib.NumberTheory.okadaReducedSmooth`. -/
theorem okadaReducedSmooth_def (q r : ℕ) : okadaReducedSmooth q r =
    (∏ p ∈ okadaFullValPrimes q r, p ^ (q.totient - 1)).divisors := by rfl

/-- Every element of `okadaReducedSmooth q r` is positive. -/
theorem pos_of_mem_okadaReducedSmooth {q r n : ℕ} (hn : n ∈ okadaReducedSmooth q r) :
    0 < n := by rw [okadaReducedSmooth_def] at hn; exact Nat.pos_of_mem_divisors hn

/-- Membership characterization for `okadaReducedSmooth q r` when `0 < q`: `n` belongs to
`okadaReducedSmooth q r` if and only if `n ∈ Nat.factoredNumbers (okadaFullValPrimes q r)` and
`n.factorization p < q.totient` for every `p ∈ okadaFullValPrimes q r`. -/
theorem mem_okadaReducedSmooth {q r n : ℕ} (hq : 0 < q) :
    n ∈ okadaReducedSmooth q r ↔
      n ∈ Nat.factoredNumbers (okadaFullValPrimes q r) ∧
        ∀ p ∈ okadaFullValPrimes q r, n.factorization p < q.totient := by
  let B := ∏ p ∈ okadaFullValPrimes q r, p ^ (q.totient - 1)
  have hF : ∀ p ∈ okadaFullValPrimes q r, p.Prime :=
    fun _ hp ↦ prime_of_mem_okadaFullValPrimes hp
  have hB0 : B ≠ 0 := prod_prime_pow_ne_zero _ hF _
  have htot := Nat.totient_pos.mpr hq
  rw [okadaReducedSmooth_def, Nat.mem_divisors]; constructor
  · rintro ⟨hdvd, _⟩
    have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero hB0 hdvd
    have hfac := (Nat.factorization_le_iff_dvd hn0 hB0).mpr hdvd
    refine ⟨Nat.mem_factoredNumbers_of_primeFactors_subset hn0 fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · by_contra hnot
      have hp_fac := (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd hn0
        (Nat.mem_primeFactors.mp hp).2.1
      have hle := hfac p
      rw [factorization_prod_prime_pow _ hF _ p,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hle; omega
    · have hle := hfac p
      rw [factorization_prod_prime_pow _ hF _ p,
        ite_eq_left_iff.mpr fun h ↦ absurd hp h] at hle; omega
  · rintro ⟨hn_fact, hlt⟩
    have hn0 := Nat.ne_zero_of_mem_factoredNumbers hn_fact
    have hn_sub := Nat.primeFactors_subset_of_mem_factoredNumbers hn_fact
    refine ⟨(Nat.factorization_le_iff_dvd hn0 hB0).mp fun p ↦ ?_, hB0⟩
    rw [factorization_prod_prime_pow _ hF _ p]; split_ifs with hp
    · have := hlt p hp; omega
    · rw [factorization_eq_zero_of_notMem_primeFactors fun hmem ↦ hp (hn_sub hmem)]

/-- Existence of exponents characterizing `okadaReducedSmooth q r`. -/
theorem mem_okadaReducedSmooth_iff_exists {q r n : ℕ} :
    n ∈ okadaReducedSmooth q r ↔
      ∃ α : ℕ → ℕ, (∀ p ∈ okadaFullValPrimes q r, α p < q.totient) ∧
        n = ∏ p ∈ okadaFullValPrimes q r, p ^ α p := by
  constructor
  · intro hn; rcases eq_or_ne q 0 with rfl | hq0
    · have hP : okadaFullValPrimes 0 r = ∅ := by simp [okadaFullValPrimes_def]
      rw [okadaReducedSmooth_def, hP, Finset.prod_empty, Nat.divisors_one,
        Finset.mem_singleton] at hn; subst hn
      exact ⟨fun _ ↦ 0, by simp [hP], by simp [hP]⟩
    · obtain ⟨hn_fact, hlt⟩ := (mem_okadaReducedSmooth (Nat.pos_of_ne_zero hq0)).mp hn
      exact ⟨n.factorization, hlt, (prod_factorization_pow_subset
        (Nat.ne_zero_of_mem_factoredNumbers hn_fact)
        (Nat.primeFactors_subset_of_mem_factoredNumbers hn_fact)).symm⟩
  · rintro ⟨α, hα, rfl⟩; rw [okadaReducedSmooth_def, Nat.mem_divisors]
    exact ⟨Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦
      Nat.pow_dvd_pow p (Nat.le_sub_one_of_lt (hα p hp)),
      prod_prime_pow_ne_zero _ (fun _ hp ↦ prime_of_mem_okadaFullValPrimes hp) _⟩

/-- `1` always belongs to `okadaReducedSmooth q r`. -/
@[simp]
theorem one_mem_okadaReducedSmooth (q r : ℕ) : 1 ∈ okadaReducedSmooth q r := by
  rw [okadaReducedSmooth_def]
  exact Nat.one_mem_divisors.mpr (prod_prime_pow_ne_zero _
    (fun _ hp ↦ prime_of_mem_okadaFullValPrimes hp) _)

/-- When `okadaFullValPrimes q r = ∅`, `okadaReducedSmooth q r = {1}`. -/
theorem okadaReducedSmooth_eq_singleton_one_of_fullValPrimes_empty {q r : ℕ}
    (h : okadaFullValPrimes q r = ∅) : okadaReducedSmooth q r = {1} := by
  simp [okadaReducedSmooth_def, h]

/-- The congruence indicator $\sigma(r, a, n) \in \{0, 1\} \subset \mathbb{Q}$ equal to `1`
when $r \equiv a n \gcd(r, q) \pmod{q}$ and `0` otherwise. -/
def okadaCongrInd (q r a n : ℕ) : ℚ :=
  if (r : ZMod q) = (a : ZMod q) * (n : ZMod q) * (r.gcd q : ZMod q) then 1 else 0

/-- Explicit definition of `PaperLib.NumberTheory.okadaCongrInd`. -/
theorem okadaCongrInd_def (q r a n : ℕ) : okadaCongrInd q r a n =
    if (r : ZMod q) = (a : ZMod q) * (n : ZMod q) * (r.gcd q : ZMod q) then 1 else 0 := by rfl

/-- Unfolded evaluation form of `PaperLib.NumberTheory.okadaCongrInd`. -/
@[grind =]
theorem okadaCongrInd_apply (q r a n : ℕ) : okadaCongrInd q r a n =
    if (r : ZMod q) = (a : ZMod q) * (n : ZMod q) * (r.gcd q : ZMod q) then 1 else 0 := by rfl

/-- `okadaCongrInd q r a n = 1` if and only if `(r : ZMod q) = a * n * r.gcd q`. -/
theorem okadaCongrInd_eq_one_iff {q r a n : ℕ} :
    okadaCongrInd q r a n = 1 ↔
      (r : ZMod q) = (a : ZMod q) * (n : ZMod q) * (r.gcd q : ZMod q) := by
  rw [okadaCongrInd_def]; split_ifs with h <;> simp [h]

/-- `okadaCongrInd q r a n = 0` if and only if `(r : ZMod q) ≠ a * n * r.gcd q`. -/
theorem okadaCongrInd_eq_zero_iff {q r a n : ℕ} :
    okadaCongrInd q r a n = 0 ↔
      (r : ZMod q) ≠ (a : ZMod q) * (n : ZMod q) * (r.gcd q : ZMod q) := by
  rw [okadaCongrInd_def]; split_ifs with h <;> simp [h]

/-- At `r = q`, `okadaCongrInd q q a n = 1` for all `a, n : ℕ`. -/
@[simp]
theorem okadaCongrInd_self (q a n : ℕ) : okadaCongrInd q q a n = 1 := by
  simp [okadaCongrInd_def, Nat.gcd_self]

/-- Okada's holomorphic Dirichlet factor $A_s(r, a)$:
$$A_s(r, a) = \gcd(r, q)^{-s} \prod_{p \in P(r)} (1 - p^{-s\varphi(q)})^{-1}
  \sum_{n \in S(r)} \sigma(r, a, n)\, n^{-s}.$$ -/
noncomputable def okadaSeriesFactor (q r a : ℕ) (s : ℂ) : ℂ :=
  ((r.gcd q : ℂ) ^ s)⁻¹ *
    (∏ p ∈ okadaFullValPrimes q r, (1 - (p : ℂ) ^ (-s * (q.totient : ℂ)))⁻¹) *
    ∑ n ∈ okadaReducedSmooth q r, (okadaCongrInd q r a n : ℂ) * (n : ℂ) ^ (-s)

/-- Explicit definition of `PaperLib.NumberTheory.okadaSeriesFactor`. -/
theorem okadaSeriesFactor_def (q r a : ℕ) (s : ℂ) : okadaSeriesFactor q r a s =
    ((r.gcd q : ℂ) ^ s)⁻¹ *
      (∏ p ∈ okadaFullValPrimes q r, (1 - (p : ℂ) ^ (-s * (q.totient : ℂ)))⁻¹) *
      ∑ n ∈ okadaReducedSmooth q r, (okadaCongrInd q r a n : ℂ) * (n : ℂ) ^ (-s) := by rfl

/-- Unfolded evaluation form of `PaperLib.NumberTheory.okadaSeriesFactor`. -/
@[grind =]
theorem okadaSeriesFactor_apply (q r a : ℕ) (s : ℂ) : okadaSeriesFactor q r a s =
    ((r.gcd q : ℂ) ^ s)⁻¹ *
      (∏ p ∈ okadaFullValPrimes q r, (1 - (p : ℂ) ^ (-s * (q.totient : ℂ)))⁻¹) *
      ∑ n ∈ okadaReducedSmooth q r, (okadaCongrInd q r a n : ℂ) * (n : ℂ) ^ (-s) := by rfl

/-- Okada's rational special value $A(r, a) = A_1(r, a) \in \mathbb{Q}$:
$$A(r, a) = \gcd(r, q)^{-1} \prod_{p \in P(r)} \left(1 - p^{-\varphi(q)}\right)^{-1}
  \sum_{n \in S(r)} \frac{\sigma(r, a, n)}{n}.$$ -/
def okadaCoeff (q r a : ℕ) : ℚ :=
  (r.gcd q : ℚ)⁻¹ *
    (∏ p ∈ okadaFullValPrimes q r, (1 - ((p : ℚ) ^ q.totient)⁻¹)⁻¹) *
    ∑ n ∈ okadaReducedSmooth q r, okadaCongrInd q r a n / (n : ℚ)

/-- Explicit definition of `PaperLib.NumberTheory.okadaCoeff`. -/
theorem okadaCoeff_def (q r a : ℕ) : okadaCoeff q r a =
    (r.gcd q : ℚ)⁻¹ * (∏ p ∈ okadaFullValPrimes q r, (1 - ((p : ℚ) ^ q.totient)⁻¹)⁻¹) *
      ∑ n ∈ okadaReducedSmooth q r, okadaCongrInd q r a n / (n : ℚ) := by rfl

/-- Unfolded evaluation form of `PaperLib.NumberTheory.okadaCoeff`. -/
@[grind =]
theorem okadaCoeff_apply (q r a : ℕ) : okadaCoeff q r a =
    (r.gcd q : ℚ)⁻¹ * (∏ p ∈ okadaFullValPrimes q r, (1 - ((p : ℚ) ^ q.totient)⁻¹)⁻¹) *
      ∑ n ∈ okadaReducedSmooth q r, okadaCongrInd q r a n / (n : ℚ) := by rfl

/-- At `s = 1`, `okadaSeriesFactor q r a 1` equals `(okadaCoeff q r a : ℂ)`. -/
@[simp]
theorem okadaSeriesFactor_one (q r a : ℕ) :
    okadaSeriesFactor q r a 1 = (okadaCoeff q r a : ℂ) := by
  rw [okadaSeriesFactor_def, okadaCoeff_def]; push_cast; rw [Complex.cpow_one]
  congr 1
  · congr 1; exact Finset.prod_congr rfl fun p _ ↦ by
      rw [neg_mul, one_mul, Complex.cpow_neg, Complex.cpow_natCast]
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [Complex.cpow_neg_one, div_eq_mul_inv]

end OkadaParams

/-! ### Smooth--Coprime Factorization and $q$-Smooth Dirichlet Sums -/

section SmoothDirichletSeries

/-- For `q ≠ 0`, `Nat.radicalPart q n` belongs to `Nat.factoredNumbers q.primeFactors`. -/
theorem radicalPart_mem_factoredNumbers {q n : ℕ} (hq : q ≠ 0) :
    Nat.radicalPart q n ∈ Nat.factoredNumbers q.primeFactors :=
  (Nat.isRadicalSmooth_iff_mem_factoredNumbers hq (Nat.radicalPart_pos q n).ne').mp
    (Nat.isRadicalSmooth_radicalPart q n)

/-- **Unique smooth--coprime factorization**: for `0 < q` and `0 < n`, there exists a unique pair
`(m, k) : ℕ × ℕ` with `m ∈ Nat.factoredNumbers q.primeFactors`, `0 < k`, `k.Coprime q`, and
`m * k = n`. -/
theorem existsUnique_smooth_coprime_factorization {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    ∃! mk : ℕ × ℕ,
      mk.1 ∈ Nat.factoredNumbers q.primeFactors ∧ 0 < mk.2 ∧ mk.2.Coprime q ∧ mk.1 * mk.2 = n :=
  by
  refine ⟨(Nat.radicalPart q n, Nat.radicalCoprimePart q n),
    ⟨radicalPart_mem_factoredNumbers hq.ne', Nat.radicalCoprimePart_pos q n,
      Nat.coprime_radicalCoprimePart q n, Nat.radicalPart_mul_radicalCoprimePart q hn.ne'⟩, ?_⟩
  rintro ⟨m, k⟩ ⟨hm, _, hk, hmk⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers hm)
  obtain ⟨hm_eq, hk_eq⟩ := Nat.eq_radicalPart_and_radicalCoprimePart_of_mul_eq hn.ne' hm_pos
    ((Nat.isRadicalSmooth_iff_mem_factoredNumbers hq.ne' hm_pos.ne').mpr hm) hk hmk
  exact Prod.ext hm_eq hk_eq

/-- Identification of any smooth--coprime factorization `m * k = n` with
`(Nat.radicalPart q n, Nat.radicalCoprimePart q n)`. -/
theorem eq_radicalPart_and_radicalCoprimePart_of_factoredNumbers_mul_eq {q n m k : ℕ}
    (hq : q ≠ 0) (hn : n ≠ 0) (hm : m ∈ Nat.factoredNumbers q.primeFactors) (hk : k.Coprime q)
    (hmk : m * k = n) :
    m = Nat.radicalPart q n ∧ k = Nat.radicalCoprimePart q n := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers hm)
  exact Nat.eq_radicalPart_and_radicalCoprimePart_of_mul_eq hn hm_pos
    ((Nat.isRadicalSmooth_iff_mem_factoredNumbers hq hm_pos.ne').mpr hm) hk hmk

private lemma factoredNumbers_cpow_neg_aux {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun m : Nat.factoredNumbers F ↦ ‖(m.val : ℂ) ^ (-s)‖) ∧
      HasSum (fun m : Nat.factoredNumbers F ↦ (m.val : ℂ) ^ (-s))
        (∏ p ∈ F, ∑' k : ℕ, ((p ^ k : ℕ) : ℂ) ^ (-s)) := by
  have hmul : ∀ {m n : ℕ}, m.Coprime n →
      ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) :=
    fun _ ↦ by rw [Nat.cast_mul, Complex.natCast_mul_cpow]
  have hp_sum : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ ↦ ‖((p ^ k : ℕ) : ℂ) ^ (-s)‖) :=
    fun hp ↦ (summable_geometric_of_norm_lt_one (norm_prime_cpow_neg_lt_one hp hs)).norm.congr
      fun k ↦ by rw [cpow_neg_nat_mul_eq_pow, norm_pow]
  have h := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fun m : ℕ ↦ (m : ℂ) ^ (-s)) (by simp) hmul hp_sum F
  rwa [Finset.filter_true_of_mem hF] at h

/-- Absolute summability of `m ↦ (m : ℂ) ^ (-s)` over `Nat.factoredNumbers F` for any finite
set of primes `F` and `0 < s.re`. -/
theorem summable_norm_factoredNumbers_cpow_neg {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun m : Nat.factoredNumbers F ↦ ‖(m.val : ℂ) ^ (-s)‖) :=
  (factoredNumbers_cpow_neg_aux hF hs).1

/-- Euler product `HasSum` over `Nat.factoredNumbers F` for `m ↦ (m : ℂ) ^ (-s)` when
`F` is a finite set of primes and `0 < s.re`. -/
theorem hasSum_factoredNumbers_cpow_neg {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime)
    {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun m : Nat.factoredNumbers F ↦ (m.val : ℂ) ^ (-s))
      (∏ p ∈ F, (1 - (p : ℂ) ^ (-s))⁻¹) := by
  have hmain := (factoredNumbers_cpow_neg_aux hF hs).2
  have hprod :
      (∏ p ∈ F, ∑' k : ℕ, ((p ^ k : ℕ) : ℂ) ^ (-s)) = ∏ p ∈ F, (1 - (p : ℂ) ^ (-s))⁻¹ := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← (hasSum_geometric_of_norm_lt_one (norm_prime_cpow_neg_lt_one (hF p hp) hs)).tsum_eq]
    exact tsum_congr fun k ↦ cpow_neg_nat_mul_eq_pow
  rwa [hprod] at hmain

/-- Euler product `tsum` evaluation over `Nat.factoredNumbers F` for `m ↦ (m : ℂ) ^ (-s)` when
`F` is a finite set of primes and `0 < s.re`. -/
theorem tsum_factoredNumbers_cpow_neg {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime)
    {s : ℂ} (hs : 0 < s.re) :
    (∑' m : Nat.factoredNumbers F, (m.val : ℂ) ^ (-s)) = ∏ p ∈ F, (1 - (p : ℂ) ^ (-s))⁻¹ :=
  (hasSum_factoredNumbers_cpow_neg hF hs).tsum_eq

/-- For `a, r ∈ okadaUnits q` and `m ∈ Nat.factoredNumbers q.primeFactors`, `(a * m : ZMod q) = r`
if and only if `m = 1` and `r = a`. -/
theorem mem_factoredNumbers_and_zmod_eq_iff_of_coprime {q a r m : ℕ} (hq : 0 < q)
    (ha : a ∈ okadaUnits q) (hr : r ∈ okadaUnits q)
    (hm : m ∈ Nat.factoredNumbers q.primeFactors) :
    ((a * m : ℕ) : ZMod q) = (r : ZMod q) ↔ m = 1 ∧ r = a := by
  have ha_mem := mem_okadaUnits.mp ha; have hr_mem := mem_okadaUnits.mp hr
  constructor
  · intro hcong
    have hcop_am : (a * m).Coprime q := by
      rw [ZMod.natCast_eq_natCast_iff] at hcong
      rw [Nat.Coprime, Nat.ModEq.gcd_eq hcong]; exact hr_mem.2.2
    have hcop_m := Nat.Coprime.coprime_mul_left hcop_am
    have hm_pf : m.primeFactors = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      (Nat.mem_primeFactors.mp hp).1.not_dvd_one (hcop_m ▸ Nat.dvd_gcd
        (Nat.mem_primeFactors.mp hp).2.1
        (Nat.mem_primeFactors.mp (Nat.primeFactors_subset_of_mem_factoredNumbers hm hp)).2.1)
    have hm1 : m = 1 :=
      (Nat.primeFactors_eq_empty.mp hm_pf).resolve_left (Nat.ne_zero_of_mem_factoredNumbers hm)
    subst hm1; rw [mul_one, ZMod.natCast_eq_natCast_iff] at hcong; refine ⟨rfl, ?_⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with rfl | hq1
    · omega
    · have hlt : ∀ x, 1 ≤ x → x ≤ q → x.Coprime q → x < q := fun x _ hxq hxc ↦
        lt_of_le_of_ne hxq fun heq ↦ by rw [heq, Nat.coprime_self] at hxc; omega
      have hmod : a % q = r % q := hcong
      rw [Nat.mod_eq_of_lt (hlt a ha_mem.1 ha_mem.2.1 ha_mem.2.2),
        Nat.mod_eq_of_lt (hlt r hr_mem.1 hr_mem.2.1 hr_mem.2.2)] at hmod; exact hmod.symm
  · rintro ⟨rfl, rfl⟩; simp

private lemma factorization_gcd_primeFactors {q r p : ℕ} (hq : 0 < q) (hr : 0 < r) :
    (r.gcd q).factorization p = min (r.factorization p) (q.factorization p) := by
  rw [Nat.factorization_gcd hr.ne' hq.ne', Finsupp.inf_apply]

private lemma zmod_eq_iff_primeFactors_pow {q x y : ℕ} (hq : 0 < q) :
    (x : ZMod q) = (y : ZMod q) ↔
      ∀ p ∈ q.primeFactors, x ≡ y [MOD p ^ q.factorization p] := by
  rw [ZMod.natCast_eq_natCast_iff]
  refine ⟨fun h p _ ↦ h.of_dvd (Nat.ordProj_dvd q p), fun h ↦ ?_⟩
  rw [Nat.modEq_iff_dvd, ← prod_factorization_pow_subset hq.ne' Finset.Subset.rfl, Nat.cast_prod]
  exact Finset.prod_dvd_of_coprime (fun p₁ hp₁ p₂ hp₂ hne ↦ Nat.isCoprime_iff_coprime.mpr
    (Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp₁).1
      (Nat.mem_primeFactors.mp hp₂).1).mpr hne))) fun p hp ↦ Nat.modEq_iff_dvd.mp (h p hp)

private lemma dvd_and_div_mem_factoredNumbers_of_zmod_eq {q r a m : ℕ} (hq : 0 < q) (hr : 0 < r)
    (ha : a.Coprime q) (hm : m ∈ Nat.factoredNumbers q.primeFactors)
    (hcong : ((a * m : ℕ) : ZMod q) = (r : ZMod q)) :
    r.gcd q ∣ m ∧ m / r.gcd q ∈ Nat.factoredNumbers (okadaFullValPrimes q r) := by
  let d := r.gcd q; have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r hq
  have hm0 : m ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hm
  have hmod := (zmod_eq_iff_primeFactors_pow hq).mp hcong
  have hfac_eq : ∀ p ∈ q.primeFactors,
      if p ∈ okadaFullValPrimes q r then q.factorization p ≤ m.factorization p
      else m.factorization p = r.factorization p := fun p hp ↦ by
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    have hpq := (Nat.mem_primeFactors.mp hp).2.1
    have hpa : ¬ p ∣ a := fun h ↦ hp_prime.not_dvd_one (ha ▸ Nat.dvd_gcd h hpq)
    have ha0 : a ≠ 0 := fun hz ↦ by
      subst hz; exact hp_prime.not_dvd_one ((by simpa using ha : q = 1) ▸ hpq)
    have ham_fac : (a * m).factorization p = m.factorization p := by
      rw [Nat.factorization_mul ha0 hm0, add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpa, zero_add]
    have hmod_p := Nat.modEq_iff_dvd.mp (hmod p hp)
    have hiff_dvd : ∀ k ≤ q.factorization p, p ^ k ∣ a * m ↔ p ^ k ∣ r := fun k hk ↦ by
      have hd_sub : ((p ^ k : ℕ) : ℤ) ∣ (r : ℤ) - (a * m : ℤ) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hk)) hmod_p
      exact ⟨fun h ↦ Int.natCast_dvd_natCast.mp
          (by simpa using dvd_add hd_sub (Int.natCast_dvd_natCast.mpr h)),
        fun h ↦ Int.natCast_dvd_natCast.mp
          (by simpa using dvd_sub (Int.natCast_dvd_natCast.mpr h) hd_sub)⟩
    split_ifs with hfull
    · rw [← ham_fac]; exact (hp_prime.pow_dvd_iff_le_factorization (mul_ne_zero ha0 hm0)).mp
        ((hiff_dvd _ le_rfl).mpr ((hp_prime.pow_dvd_iff_le_factorization hr.ne').mpr
          (mem_okadaFullValPrimes.mp hfull).2.2.2))
    · have hlt : r.factorization p + 1 ≤ q.factorization p := by
        by_contra hge
        exact hfull (mem_okadaFullValPrimes.mpr ⟨hp_prime, hpq, hq.ne', by omega⟩)
      have ham_ge := (hp_prime.pow_dvd_iff_le_factorization (mul_ne_zero ha0 hm0)).mp
        ((hiff_dvd _ (by omega)).mpr
          ((hp_prime.pow_dvd_iff_le_factorization hr.ne').mpr le_rfl))
      have ham_lt : (a * m).factorization p < r.factorization p + 1 := by
        by_contra hge
        have hr_div := (hiff_dvd _ hlt).mp
          ((hp_prime.pow_dvd_iff_le_factorization (mul_ne_zero ha0 hm0)).mpr (by omega))
        have := (hp_prime.pow_dvd_iff_le_factorization hr.ne').mp hr_div; omega
      omega
  have hdvd : d ∣ m := by
    rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hm0]; intro p
    rw [factorization_gcd_primeFactors hq hr]
    by_cases hp : p ∈ q.primeFactors
    · have hp_fac := hfac_eq p hp; split_ifs at hp_fac with hfull
      · rw [min_eq_right (mem_okadaFullValPrimes.mp hfull).2.2.2]; exact hp_fac
      · rw [hp_fac]; exact min_le_left _ _
    · simp [factorization_eq_zero_of_notMem_primeFactors hp]
  refine ⟨hdvd, Nat.mem_factoredNumbers_of_primeFactors_subset (Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd) hd_pos).ne' fun p hp ↦ ?_⟩
  have hp_prime := (Nat.mem_primeFactors.mp hp).1
  have hp_q := Nat.primeFactors_subset_of_mem_factoredNumbers hm
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) hm0 hp)
  by_contra hnot; have hfac := hfac_eq p hp_q
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hfac
  have hlt : r.factorization p < q.factorization p := by
    by_contra hge; exact hnot
      (mem_okadaFullValPrimes.mpr ⟨hp_prime, (Nat.mem_primeFactors.mp hp_q).2.1, hq.ne', by omega⟩)
  have hdiv_fac : (m / d).factorization p = m.factorization p - d.factorization p := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply]
  have hd_fac : d.factorization p = r.factorization p := by
    rw [factorization_gcd_primeFactors hq hr, min_eq_left hlt.le]
  have hp_pos := hp_prime.factorization_pos_of_dvd (Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd) hd_pos).ne' (Nat.mem_primeFactors.mp hp).2.1
  omega

private def equivReducedSmoothProdFactored (q r : ℕ) (hq : 0 < q) :
    okadaReducedSmooth q r × Nat.factoredNumbers (okadaFullValPrimes q r) ≃
      Nat.factoredNumbers (okadaFullValPrimes q r) where
  toFun := fun ⟨n, u⟩ ↦ ⟨n.val * u.val ^ q.totient, by
    refine Nat.mul_mem_factoredNumbers ((mem_okadaReducedSmooth hq).mp n.property).1
      (Nat.mem_factoredNumbers_of_primeFactors_subset
        (pow_ne_zero _ (Nat.ne_zero_of_mem_factoredNumbers u.property)) ?_)
    rw [Nat.primeFactors_pow _ (Nat.totient_pos.mpr hq).ne']
    exact Nat.primeFactors_subset_of_mem_factoredNumbers u.property⟩
  invFun := fun n' ↦
    let P_r := okadaFullValPrimes q r
    let hF : ∀ p ∈ P_r, p.Prime := fun _ hp ↦ prime_of_mem_okadaFullValPrimes hp
    let e : ℕ → ℕ := fun p ↦ n'.val.factorization p / q.totient
    (⟨_, mem_okadaReducedSmooth_iff_exists.mpr ⟨fun p ↦ n'.val.factorization p % q.totient,
        fun p _ ↦ Nat.mod_lt _ (Nat.totient_pos.mpr hq), rfl⟩⟩,
     ⟨_, Nat.mem_factoredNumbers_of_primeFactors_subset (prod_prime_pow_ne_zero P_r hF e)
        fun p hp ↦ by
          by_contra hnot
          have hp_pos := (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd
            (prod_prime_pow_ne_zero P_r hF e) (Nat.mem_primeFactors.mp hp).2.1
          rw [factorization_prod_prime_pow P_r hF e p,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hp_pos; omega⟩)
  left_inv := by
    rintro ⟨⟨n, hn⟩, ⟨u, hu⟩⟩
    have htot := Nat.totient_pos.mpr hq
    obtain ⟨hn_fact, hn_lt⟩ := (mem_okadaReducedSmooth hq).mp hn
    have hn0 := Nat.ne_zero_of_mem_factoredNumbers hn_fact
    have hu0 := Nat.ne_zero_of_mem_factoredNumbers hu
    have hfac : ∀ p ∈ okadaFullValPrimes q r,
        (n * u ^ q.totient).factorization p = n.factorization p + q.totient * u.factorization p :=
      fun p _ ↦ by rw [Nat.factorization_mul hn0 (pow_ne_zero _ hu0), add_apply,
        Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ext1 <;> ext1 <;> dsimp only
    · rw [Finset.prod_congr rfl fun p hp ↦ by
        rw [hfac p hp, add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hn_lt p hp)]]
      exact prod_factorization_pow_subset hn0
        (Nat.primeFactors_subset_of_mem_factoredNumbers hn_fact)
    · rw [Finset.prod_congr rfl fun p hp ↦ by
        rw [hfac p hp, add_comm, Nat.mul_add_div htot, Nat.div_eq_of_lt (hn_lt p hp), add_zero]]
      exact prod_factorization_pow_subset hu0 (Nat.primeFactors_subset_of_mem_factoredNumbers hu)
  right_inv := by
    rintro ⟨n', hn'⟩; ext1; dsimp only
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun p _ ↦ by
      rw [← pow_mul, mul_comm _ q.totient, ← pow_add, add_comm, Nat.div_add_mod]]
    exact prod_factorization_pow_subset (Nat.ne_zero_of_mem_factoredNumbers hn')
      (Nat.primeFactors_subset_of_mem_factoredNumbers hn')

private lemma equivReducedSmoothProdFactored_apply_mul {q r : ℕ} (hq : 0 < q)
    (p : okadaReducedSmooth q r × Nat.factoredNumbers (okadaFullValPrimes q r)) :
    ((equivReducedSmoothProdFactored q r hq) p).val = p.1.val * p.2.val ^ q.totient := rfl

private lemma equivReducedSmoothProdFactored_symm_mul {q r : ℕ} (hq : 0 < q)
    (x : Nat.factoredNumbers (okadaFullValPrimes q r)) :
    ((equivReducedSmoothProdFactored q r hq).symm x).1.val *
      ((equivReducedSmoothProdFactored q r hq).symm x).2.val ^ q.totient = x.val :=
  congrArg Subtype.val ((equivReducedSmoothProdFactored q r hq).apply_symm_apply x)

private lemma zmod_mul_pow_totient_eq {q r u : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hu : u ∈ Nat.factoredNumbers (okadaFullValPrimes q r)) :
    (u ^ q.totient : ZMod q) * (r.gcd q : ZMod q) = (r.gcd q : ZMod q) := by
  classical
  let P_r := okadaFullValPrimes q r; let d := r.gcd q
  let F₁ := q.primeFactors.filter (· ∈ P_r); let F₂ := q.primeFactors.filter (· ∉ P_r)
  let q₁ := ∏ p ∈ F₁, p ^ q.factorization p; let q₂ := ∏ p ∈ F₂, p ^ q.factorization p
  have hF : ∀ p ∈ q.primeFactors, p.Prime := fun _ hp ↦ (Nat.mem_primeFactors.mp hp).1
  have hq₁₂ : q₁ * q₂ = q := by
    dsimp only [q₁, q₂, F₁, F₂]; rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self hq.ne'
  have hq₁_ne : q₁ ≠ 0 :=
    prod_prime_pow_ne_zero F₁ (fun p hp ↦ hF p (Finset.mem_filter.mp hp).1) _
  have hq₂_ne : q₂ ≠ 0 :=
    prod_prime_pow_ne_zero F₂ (fun p hp ↦ hF p (Finset.mem_filter.mp hp).1) _
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r hq
  have hq₁_dvd : q₁ ∣ d := by
    rw [← Nat.factorization_le_iff_dvd hq₁_ne hd_pos.ne']; intro p
    rw [factorization_prod_prime_pow F₁ (fun p hp ↦ hF p (Finset.mem_filter.mp hp).1) _ p,
      factorization_gcd_primeFactors hq hr]
    split_ifs with hp
    · rw [min_eq_right (mem_okadaFullValPrimes.mp (Finset.mem_filter.mp hp).2).2.2.2]
    · exact Nat.zero_le _
  have hcop_u_q₂ : u.Coprime q₂ := Nat.coprime_of_dvd fun p hp hpu hpq₂ ↦ by
    have hp_Pr := Nat.primeFactors_subset_of_mem_factoredNumbers hu
      (Nat.mem_primeFactors.mpr ⟨hp, hpu, Nat.ne_zero_of_mem_factoredNumbers hu⟩)
    have hfac_pos := hp.factorization_pos_of_dvd hq₂_ne hpq₂
    rw [factorization_prod_prime_pow F₂ (fun p hp ↦ hF p (Finset.mem_filter.mp hp).1) _ p]
      at hfac_pos
    split_ifs at hfac_pos with hcond
    · exact (Finset.mem_filter.mp hcond).2 hp_Pr
    · omega
  have hpow_q₂ : u ^ q.totient ≡ 1 [MOD q₂] := by
    obtain ⟨k, hk⟩ := Nat.totient_dvd_of_dvd ⟨q₁, by rw [mul_comm, hq₁₂]⟩; rw [hk, pow_mul]
    simpa using (Nat.ModEq.pow_totient hcop_u_q₂).pow k
  have hu_pos : 1 ≤ u ^ q.totient :=
    Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers hu))
  have hq_dvd : q ∣ d * (u ^ q.totient - 1) := by
    conv_lhs => rw [← hq₁₂]
    exact mul_dvd_mul hq₁_dvd ((Nat.modEq_iff_dvd' hu_pos).mp hpow_q₂.symm)
  rw [Nat.mul_sub_left_distrib, mul_one] at hq_dvd
  have hmod : d * u ^ q.totient ≡ d [MOD q] :=
    ((Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_right d hu_pos)).mpr hq_dvd).symm
  rw [← ZMod.natCast_eq_natCast_iff] at hmod; push_cast at hmod; simpa [mul_comm] using hmod

/-- **Exact evaluation of $q$-smooth congruence sums (`HasSum` form)**: for `r ∈ okadaNonUnits q`,
`a ∈ okadaUnits q`, and `0 < s.re`, the Dirichlet series over `{m ∈ Nat.factoredNumbers
q.primeFactors | (a * m : ZMod q) = r}` sums to `okadaSeriesFactor q r a s`. -/
theorem hasSum_factoredNumbers_zmod_eq_okadaSeriesFactor {q r a : ℕ} (hr : r ∈ okadaNonUnits q)
    (ha : a ∈ okadaUnits q) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun m : {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
        ((a * m : ℕ) : ZMod q) = (r : ZMod q)} ↦ (m.val : ℂ) ^ (-s))
      (okadaSeriesFactor q r a s) := by
  classical
  have hq : 0 < q := lt_trans zero_lt_one (one_lt_of_mem_okadaNonUnits hr)
  have hr_pos := pos_of_mem_okadaNonUnits hr; have ha_cop := (mem_okadaUnits.mp ha).2.2
  let d := r.gcd q; let P_r := okadaFullValPrimes q r; let M_r := Nat.factoredNumbers P_r
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r hq
  have hd_mem : d ∈ Nat.factoredNumbers q.primeFactors := Nat.mem_factoredNumbers_of_dvd
    (Nat.mem_factoredNumbers_of_primeFactors_subset hq.ne' Finset.Subset.rfl)
    (Nat.gcd_dvd_right r q)
  have hF : ∀ p ∈ P_r, p.Prime := fun _ hp ↦ prime_of_mem_okadaFullValPrimes hp
  have hs_tot : 0 < (s * (q.totient : ℂ)).re := by
    simpa [Complex.mul_re] using mul_pos hs (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))
  have hT_sum' :
      HasSum (fun u : M_r ↦ (u.val : ℂ) ^ (-s * (q.totient : ℂ)))
        (∏ p ∈ P_r, (1 - (p : ℂ) ^ (-s * (q.totient : ℂ)))⁻¹) := by
    simpa only [neg_mul] using hasSum_factoredNumbers_cpow_neg hF hs_tot
  have hT_norm' : Summable (fun u : M_r ↦ ‖(u.val : ℂ) ^ (-s * (q.totient : ℂ))‖) := by
    simpa only [neg_mul] using summable_norm_factoredNumbers_cpow_neg hF hs_tot
  let fS : okadaReducedSmooth q r → ℂ :=
    fun n ↦ (okadaCongrInd q r a n.val : ℂ) * (n.val : ℂ) ^ (-s)
  have hfS_sum : HasSum fS
      (∑ n ∈ okadaReducedSmooth q r, (okadaCongrInd q r a n : ℂ) * (n : ℂ) ^ (-s)) := by
    convert hasSum_fintype fS
    rw [Finset.sum_coe_sort (okadaReducedSmooth q r)
      (fun n ↦ (okadaCongrInd q r a n : ℂ) * (n : ℂ) ^ (-s))]
  have hfS_norm : Summable (fun n : okadaReducedSmooth q r ↦ ‖fS n‖) :=
    (hasSum_fintype fun n : okadaReducedSmooth q r ↦ ‖fS n‖).summable
  have hscaled := (hfS_sum.mul hT_sum'
    (summable_mul_of_summable_norm hfS_norm hT_norm')).mul_left (((d : ℂ) ^ s)⁻¹)
  rw [show ((d : ℂ) ^ s)⁻¹ *
      ((∑ n ∈ okadaReducedSmooth q r, (okadaCongrInd q r a n : ℂ) * (n : ℂ) ^ (-s)) *
        ∏ p ∈ P_r, (1 - (p : ℂ) ^ (-s * (q.totient : ℂ)))⁻¹) =
      okadaSeriesFactor q r a s by rw [okadaSeriesFactor_def]; ring] at hscaled
  let pred : okadaReducedSmooth q r × M_r → Prop :=
    fun p ↦ (r : ZMod q) = (a : ZMod q) * (p.1.val : ZMod q) * (d : ZMod q)
  have hzero : ∀ p : okadaReducedSmooth q r × M_r,
      p ∉ Set.range (Subtype.val : {p : okadaReducedSmooth q r × M_r // pred p} → _) →
        ((d : ℂ) ^ s)⁻¹ * (fS p.1 * (p.2.val : ℂ) ^ (-s * (q.totient : ℂ))) = 0 := fun p hp ↦ by
    have hind := okadaCongrInd_eq_zero_iff.mpr fun hpred ↦ hp ⟨⟨p, hpred⟩, rfl⟩
    dsimp only [fS]; rw [hind, Rat.cast_zero, zero_mul, zero_mul, mul_zero]
  have hsub := (Subtype.val_injective.hasSum_iff (f := fun p : okadaReducedSmooth q r × M_r ↦
      ((d : ℂ) ^ s)⁻¹ * (fS p.1 * (p.2.val : ℂ) ^ (-s * (q.totient : ℂ)))) hzero).mpr hscaled
  have hzmod_prod : ∀ p : okadaReducedSmooth q r × M_r,
      ((a * (d * (p.1.val * p.2.val ^ q.totient)) : ℕ) : ZMod q) =
        (a : ZMod q) * (p.1.val : ZMod q) * (d : ZMod q) := fun p ↦ by
    push_cast
    rw [show (a : ZMod q) * ((d : ZMod q) * ((p.1.val : ZMod q) * (p.2.val : ZMod q) ^ q.totient)) =
        (a : ZMod q) * (p.1.val : ZMod q) * ((p.2.val ^ q.totient : ZMod q) * (d : ZMod q)) by ring,
      zmod_mul_pow_totient_eq hq hr_pos p.2.property]
  let equiv_sub : {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
      ((a * m : ℕ) : ZMod q) = (r : ZMod q)} ≃ {p : okadaReducedSmooth q r × M_r // pred p} :=
    { toFun := fun ⟨m, hm, hcong⟩ ↦
        let hd_div := dvd_and_div_mem_factoredNumbers_of_zmod_eq hq hr_pos ha_cop hm hcong
        let p := (equivReducedSmoothProdFactored q r hq).symm ⟨m / d, hd_div.2⟩
        ⟨p, by dsimp only [pred]; rw [← hzmod_prod p,
          equivReducedSmoothProdFactored_symm_mul hq ⟨m / d, hd_div.2⟩,
          Nat.mul_div_cancel' hd_div.1, hcong]⟩
      invFun := fun ⟨p, hp⟩ ↦
        ⟨d * ((equivReducedSmoothProdFactored q r hq) p).val,
          Nat.mul_mem_factoredNumbers hd_mem
            (Nat.factoredNumbers_mono (okadaFullValPrimes_subset_primeFactors q r)
              ((equivReducedSmoothProdFactored q r hq) p).property),
          (hzmod_prod p).trans hp.symm⟩
      left_inv := fun ⟨m, hm, hcong⟩ ↦ by
        ext; dsimp only
        have hd_div := dvd_and_div_mem_factoredNumbers_of_zmod_eq hq hr_pos ha_cop hm hcong
        rw [equivReducedSmoothProdFactored_apply_mul hq,
          equivReducedSmoothProdFactored_symm_mul hq ⟨m / d, hd_div.2⟩,
          Nat.mul_div_cancel' hd_div.1]
      right_inv := fun ⟨p, hp⟩ ↦ by
        ext1; dsimp only
        exact (Equiv.symm_apply_eq (equivReducedSmoothProdFactored q r hq)).mpr
          (Subtype.ext (Nat.mul_div_right _ hd_pos)) }
  rw [← equiv_sub.hasSum_iff] at hsub; refine hsub.congr_fun ?_
  rintro ⟨m, hm, hcong⟩
  have hd_div := dvd_and_div_mem_factoredNumbers_of_zmod_eq hq hr_pos ha_cop hm hcong
  let p := (equivReducedSmoothProdFactored q r hq).symm ⟨m / d, hd_div.2⟩
  change (m : ℂ) ^ (-s) = ((d : ℂ) ^ s)⁻¹ * (fS p.1 * (p.2.val : ℂ) ^ (-s * (q.totient : ℂ)))
  have hm_eq : m = d * (p.1.val * p.2.val ^ q.totient) := by
    rw [equivReducedSmoothProdFactored_symm_mul hq ⟨m / d, hd_div.2⟩, Nat.mul_div_cancel' hd_div.1]
  have hind : okadaCongrInd q r a p.1.val = 1 :=
    okadaCongrInd_eq_one_iff.mpr (by rw [← hzmod_prod p, ← hm_eq, hcong])
  have hpow_nat :
      ((p.2.val ^ q.totient : ℕ) : ℂ) ^ (-s) = (p.2.val : ℂ) ^ (-s * (q.totient : ℂ)) := by
    rw [cpow_neg_nat_mul_eq_pow, ← Complex.cpow_mul_nat]
  dsimp only [fS]
  rw [hind, Rat.cast_one, one_mul, ← hpow_nat, hm_eq, Nat.cast_mul,
    Complex.natCast_mul_cpow, Nat.cast_mul, Complex.natCast_mul_cpow,
    Complex.cpow_neg]

/-- **Exact evaluation of $q$-smooth congruence sums (`tsum` form)**: for `r ∈ okadaNonUnits q`,
`a ∈ okadaUnits q`, and `0 < s.re`,
$\sum_{m \in M,\, am \equiv r \pmod q} m^{-s} = A_s(r, a)$. -/
theorem tsum_factoredNumbers_zmod_eq_okadaSeriesFactor {q r a : ℕ} (hr : r ∈ okadaNonUnits q)
    (ha : a ∈ okadaUnits q) {s : ℂ} (hs : 0 < s.re) :
    (∑' m : {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
        ((a * m : ℕ) : ZMod q) = (r : ZMod q)}, (m.val : ℂ) ^ (-s)) =
      okadaSeriesFactor q r a s :=
  (hasSum_factoredNumbers_zmod_eq_okadaSeriesFactor hr ha hs).tsum_eq

/-- Specialization at `s = 1` of `tsum_factoredNumbers_zmod_eq_okadaSeriesFactor`. -/
theorem tsum_factoredNumbers_zmod_eq_okadaCoeff {q r a : ℕ} (hr : r ∈ okadaNonUnits q)
    (ha : a ∈ okadaUnits q) :
    (∑' m : {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧
        ((a * m : ℕ) : ZMod q) = (r : ZMod q)}, (m.val : ℂ)⁻¹) =
      (okadaCoeff q r a : ℂ) := by
  have h := tsum_factoredNumbers_zmod_eq_okadaSeriesFactor hr ha (s := 1) (by norm_num)
  simpa [Complex.cpow_neg_one, okadaSeriesFactor_one] using h

private lemma sum_okadaReducedSmooth_cpow_neg_eq_prod {q r : ℕ} (hq : 0 < q) {s : ℂ}
    (hs : 0 < s.re) :
    ∑ n ∈ okadaReducedSmooth q r, (n : ℂ) ^ (-s) =
      ∏ p ∈ okadaFullValPrimes q r,
        (1 - (p : ℂ) ^ (-s * (q.totient : ℂ))) / (1 - (p : ℂ) ^ (-s)) := by
  have hF : ∀ p ∈ okadaFullValPrimes q r, p.Prime :=
    fun _ hp ↦ prime_of_mem_okadaFullValPrimes hp
  have hmul : ∀ {m n : ℕ}, m.Coprime n →
      ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) :=
    fun _ ↦ by rw [Nat.cast_mul, Complex.natCast_mul_cpow]
  have hdiv := EulerProduct.sum_divisors_prod_pow_eq_prod_Iic
    (f := fun n : ℕ ↦ (n : ℂ) ^ (-s)) (by simp) hmul hF (fun _ ↦ q.totient - 1)
  rw [← okadaReducedSmooth_def] at hdiv; rw [hdiv]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hnorm := norm_prime_cpow_neg_lt_one (hF p hp) hs
  have hne1 : (p : ℂ) ^ (-s) ≠ 1 := fun heq ↦ lt_irrefl 1 (by simp [heq] at hnorm)
  have htot := Nat.totient_pos.mpr hq
  have hIic : Finset.Iic (q.totient - 1) = Finset.range q.totient := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_range]; omega
  rw [hIic, Finset.sum_congr rfl fun k _ ↦ cpow_neg_nat_mul_eq_pow, geom_sum_eq hne1,
    ← neg_div_neg_eq, neg_sub, neg_sub, ← Complex.cpow_mul_nat, mul_comm (-s) (q.totient : ℂ)]

private lemma one_sub_inv_prime_ne_zero {p : ℕ} (hp : p.Prime) : (1 - (p : ℂ)⁻¹) ≠ 0 := by
  intro hz; exact hp.ne_one (by exact_mod_cast inv_eq_one.mp (sub_eq_zero.mp hz).symm)

private lemma okadaSeriesFactor_nonvanishing {q r : ℕ} (hq : 0 < q) {s : ℂ} (hs : 0 < s.re)
    (p : ℕ) (hp : p ∈ okadaFullValPrimes q r) :
    1 - (p : ℂ) ^ (-s * (q.totient : ℂ)) ≠ 0 := by
  have hs_tot : 0 < (s * (q.totient : ℂ)).re := by
    simpa [Complex.mul_re] using mul_pos hs (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))
  have hnorm := norm_prime_cpow_neg_lt_one (prime_of_mem_okadaFullValPrimes hp) hs_tot
  intro heq
  have h1 : (p : ℂ) ^ (-(s * (q.totient : ℂ))) = 1 := by
    simpa [neg_mul] using (sub_eq_zero.mp heq).symm
  simp [h1] at hnorm

/-- At `r = q`, `okadaSeriesFactor q q a s` simplifies to
`q ^ (-s) * ∏ p ∈ q.primeFactors, (1 - p ^ (-s))⁻¹` for `0 < q` and `0 < s.re`. -/
theorem okadaSeriesFactor_self {q : ℕ} (hq : 0 < q) (a : ℕ) {s : ℂ} (hs : 0 < s.re) :
    okadaSeriesFactor q q a s =
      (q : ℂ) ^ (-s) * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [okadaSeriesFactor_def, Nat.gcd_self, okadaFullValPrimes_self, Complex.cpow_neg]
  simp_rw [okadaCongrInd_self, Rat.cast_one, one_mul]
  rw [sum_okadaReducedSmooth_cpow_neg_eq_prod hq hs, okadaFullValPrimes_self, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hne_tot := okadaSeriesFactor_nonvanishing hq hs p (okadaFullValPrimes_self q ▸ hp)
  rw [neg_mul] at hne_tot; field_simp [hne_tot]

/-- At `r = q`, `okadaCoeff q q a = (q.totient : ℚ)⁻¹` for `0 < q`. -/
theorem okadaCoeff_self {q : ℕ} (hq : 0 < q) (a : ℕ) :
    okadaCoeff q q a = (q.totient : ℚ)⁻¹ := by
  have hC : (okadaCoeff q q a : ℂ) = (((q.totient : ℚ)⁻¹ : ℚ) : ℂ) := by
    rw [← okadaSeriesFactor_one, okadaSeriesFactor_self hq a (by norm_num), Complex.cpow_neg_one]
    have htot := congrArg ((↑) : ℚ → ℂ) (Nat.totient_eq_mul_prod_factors q)
    push_cast at htot ⊢; rw [htot, mul_inv, ← Finset.prod_inv_distrib]
    congr 1; exact Finset.prod_congr rfl fun p _ ↦ by rw [Complex.cpow_neg_one]
  exact Rat.cast_injective hC

private lemma differentiableAt_finset_prod {ι : Type*} (u : Finset ι) {f : ι → ℂ → ℂ} {x : ℂ}
    (hf : ∀ i ∈ u, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun z ↦ ∏ i ∈ u, f i z) x := by
  classical
  induction u using Finset.induction with
  | empty => simp [differentiableAt_const]
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hf i (Finset.mem_insert_self i s)).fun_mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Each `s ↦ okadaSeriesFactor q r a s` is complex-differentiable on `{s : ℂ | 0 < s.re}` when
`0 < q`. -/
theorem differentiableOn_okadaSeriesFactor {q r a : ℕ} (hq : 0 < q) :
    DifferentiableOn ℂ (okadaSeriesFactor q r a) {s : ℂ | 0 < s.re} := fun s hs ↦ by
  have hd_ne : (r.gcd q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_right r hq).ne'
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ ((r.gcd q : ℂ) ^ z)⁻¹) s :=
    (differentiableAt_id.const_cpow (Or.inl hd_ne)).inv
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hd_ne))
  have h2 : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∏ p ∈ okadaFullValPrimes q r, (1 - (p : ℂ) ^ (-z * (q.totient : ℂ)))⁻¹) s :=
    differentiableAt_finset_prod _ fun p hp ↦
      ((differentiableAt_const _).sub ((differentiableAt_id.neg.mul_const _).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (prime_of_mem_okadaFullValPrimes hp).ne_zero)))).inv
        (okadaSeriesFactor_nonvanishing hq hs p hp)
  have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ ∑ n ∈ okadaReducedSmooth q r,
      (okadaCongrInd q r a n : ℂ) * (n : ℂ) ^ (-z)) s :=
    DifferentiableAt.fun_sum fun n hn ↦ (differentiableAt_const _).mul
      (differentiableAt_id.neg.const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (pos_of_mem_okadaReducedSmooth hn).ne')))
  exact ((h1.mul h2).mul h3).differentiableWithinAt

private lemma okada_primeFactors_sdiff_fullValPrimes {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    q.primeFactors \ (q / r.gcd q).primeFactors = okadaFullValPrimes q r := by
  let d := r.gcd q; have hd_dvd := Nat.gcd_dvd_right r q
  have hq'_pos := Nat.div_pos (Nat.le_of_dvd hq hd_dvd) (Nat.gcd_pos_of_pos_right r hq)
  ext p; simp only [Finset.mem_sdiff, Nat.mem_primeFactors, mem_okadaFullValPrimes]
  have hfac : (q / d).factorization p = q.factorization p - d.factorization p := by
    rw [Nat.factorization_div hd_dvd, Finsupp.tsub_apply]
  have hd_fac := factorization_gcd_primeFactors (p := p) hq hr
  constructor
  · rintro ⟨⟨hp, hpq, _⟩, hnot⟩; refine ⟨hp, hpq, hq.ne', ?_⟩; by_contra hlt
    exact hnot ⟨hp, Nat.dvd_of_factorization_pos (by rw [hfac, hd_fac]; omega), hq'_pos.ne'⟩
  · rintro ⟨hp, hpq, _, hle⟩; refine ⟨⟨hp, hpq, hq.ne'⟩, fun ⟨_, hpq', _⟩ ↦ ?_⟩
    have hpos := hp.factorization_pos_of_dvd hq'_pos.ne' hpq'; rw [hfac, hd_fac] at hpos; omega

/-- **Sum over units**: for `0 < q`, `0 < r`, and `0 < s.re`,
$$\sum_{a \in J} A_s(r, a)
  = \gcd(r, q)^{1 - s} \prod_{p \in P(r)} \frac{1 - p^{-1}}{1 - p^{-s}}.$$ -/
theorem sum_okadaUnits_okadaSeriesFactor {q r : ℕ} (hq : 0 < q) (hr : 0 < r) {s : ℂ}
    (hs : 0 < s.re) :
    ∑ a ∈ okadaUnits q, okadaSeriesFactor q r a s =
      (r.gcd q : ℂ) ^ (1 - s) *
        ∏ p ∈ okadaFullValPrimes q r, (1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-s)) := by
  let d := r.gcd q; let q' := q / d; let r' := r / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r hq
  have hd_dvd_q := Nat.gcd_dvd_right r q; have hd_dvd_r := Nat.gcd_dvd_left r q
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hd_dvd_q) hd_pos
  have hq'_dvd : q' ∣ q := ⟨d, (Nat.div_mul_cancel hd_dvd_q).symm⟩
  have hinner : ∀ n ∈ okadaReducedSmooth q r,
      ∑ a ∈ okadaUnits q, (okadaCongrInd q r a n : ℂ) = ((q.totient / q'.totient : ℕ) : ℂ) := by
    intro n hn; obtain ⟨hn_fact, _⟩ := (mem_okadaReducedSmooth hq).mp hn
    have hcop_nq' : n.Coprime q' := Nat.coprime_of_dvd fun p hp hpn hpq' ↦ by
      have hp_mem : p ∈ q.primeFactors \ q'.primeFactors :=
        (okada_primeFactors_sdiff_fullValPrimes hq hr).symm ▸
          Nat.primeFactors_subset_of_mem_factoredNumbers hn_fact
            (Nat.mem_primeFactors.mpr ⟨hp, hpn, Nat.ne_zero_of_mem_factoredNumbers hn_fact⟩)
      exact (Finset.mem_sdiff.mp hp_mem).2 (Nat.mem_primeFactors.mpr ⟨hp, hpq', hq'_pos.ne'⟩)
    have : NeZero q' := ⟨hq'_pos.ne'⟩
    let hn_unit := ZMod.unitOfCoprime n hcop_nq'
    let u := ZMod.unitOfCoprime r' (Nat.coprime_div_gcd_div_gcd hd_pos) * hn_unit⁻¹
    have hiff : ∀ a : ℕ, (r : ZMod q) = (a : ZMod q) * (n : ZMod q) * (d : ZMod q) ↔
        (a : ZMod q') = (u : ZMod q') := fun a ↦ by
      have hzmod : (r : ZMod q) = (a : ZMod q) * (n : ZMod q) * (d : ZMod q) ↔
          (a * n : ZMod q') = (r' : ZMod q') := by
        simp only [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
        rw [show r % q = (d * r') % (d * q') by
            rw [Nat.mul_div_cancel' hd_dvd_r, Nat.mul_div_cancel' hd_dvd_q],
          show a * n * d % q = (d * (a * n)) % (d * q') by
            rw [Nat.mul_div_cancel' hd_dvd_q, mul_comm _ d],
          Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_right_inj hd_pos.ne', eq_comm]
      rw [hzmod]; have hnu := ZMod.coe_unitOfCoprime n hcop_nq'; constructor
      · intro h1
        have h2 := congrArg (· * ((hn_unit⁻¹ : (ZMod q')ˣ) : ZMod q')) h1
        rw [mul_assoc, ← hnu, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h2
        simpa [u] using h2
      · intro h1; rw [h1, ← hnu]; dsimp only [u]
        rw [Units.val_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
          ZMod.coe_unitOfCoprime]
    have hite : ∀ a : ℕ,
        okadaCongrInd q r a n = if (a : ZMod q') = (u : ZMod q') then 1 else 0 := fun a ↦ by
      rw [okadaCongrInd_def]; exact if_congr (hiff a) rfl rfl
    have hsum_card : ∑ a ∈ okadaUnits q, okadaCongrInd q r a n =
        ((okadaUnits q).filter fun a : ℕ ↦ (a : ZMod q') = (u : ZMod q')).card := by
      rw [Finset.sum_congr rfl fun a _ ↦ hite a, Finset.sum_boole]
    have hcard := card_filter_Icc_coprime_zmod hq hq'_dvd u
    rw [show (Finset.Icc 1 q).filter (fun a : ℕ ↦ a.Coprime q ∧ (a : ZMod q') = (u : ZMod q')) =
      (okadaUnits q).filter fun a : ℕ ↦ (a : ZMod q') = (u : ZMod q') by ext a; simp [and_assoc]]
      at hcard
    exact_mod_cast (by rw [hsum_card, hcard] :
      ∑ a ∈ okadaUnits q, okadaCongrInd q r a n = ((q.totient / q'.totient : ℕ) : ℚ))
  have hratio : ((q.totient / q'.totient : ℕ) : ℂ) =
      (d : ℂ) * ∏ p ∈ okadaFullValPrimes q r, (1 - (p : ℂ)⁻¹) := by
    have hQ := cast_totient_div_eq_mul_prod hq hq'_dvd
    have hqq' : q / q' = d := by
      rw [(Nat.mul_div_cancel' hd_dvd_q).symm, Nat.mul_div_cancel _ hq'_pos]
    rw [hqq', okada_primeFactors_sdiff_fullValPrimes hq hr] at hQ
    have hC := congrArg ((↑) : ℚ → ℂ) hQ; push_cast at hC; exact hC
  calc
    ∑ a ∈ okadaUnits q, okadaSeriesFactor q r a s
      = ((d : ℂ) ^ s)⁻¹ *
          (∏ p ∈ okadaFullValPrimes q r, (1 - (p : ℂ) ^ (-s * (q.totient : ℂ)))⁻¹) *
          ∑ n ∈ okadaReducedSmooth q r,
            (∑ a ∈ okadaUnits q, (okadaCongrInd q r a n : ℂ)) * (n : ℂ) ^ (-s) := by
          simp_rw [okadaSeriesFactor_def, ← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n _ ↦ by rw [← Finset.sum_mul]
    _ = ((d : ℂ) ^ s)⁻¹ *
          (∏ p ∈ okadaFullValPrimes q r, (1 - (p : ℂ) ^ (-s * (q.totient : ℂ)))⁻¹) *
          (((q.totient / q'.totient : ℕ) : ℂ) * ∑ n ∈ okadaReducedSmooth q r, (n : ℂ) ^ (-s)) := by
          congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n hn ↦ by rw [hinner n hn]
    _ = (d : ℂ) * ((d : ℂ) ^ s)⁻¹ * (∏ p ∈ okadaFullValPrimes q r, (1 - (p : ℂ)⁻¹)) *
          ((∏ p ∈ okadaFullValPrimes q r, (1 - (p : ℂ) ^ (-s * (q.totient : ℂ)))⁻¹) *
            ∑ n ∈ okadaReducedSmooth q r, (n : ℂ) ^ (-s)) := by rw [hratio]; ring
    _ = (d : ℂ) ^ (1 - s) *
          ∏ p ∈ okadaFullValPrimes q r, (1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-s)) := by
          rw [show (d : ℂ) * ((d : ℂ) ^ s)⁻¹ = (d : ℂ) ^ (1 - s) by
            rw [sub_eq_add_neg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hd_pos.ne'),
              Complex.cpow_one, Complex.cpow_neg],
            sum_okadaReducedSmooth_cpow_neg_eq_prod hq hs, mul_assoc]
          congr 1; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hne := okadaSeriesFactor_nonvanishing hq hs p hp
          rw [neg_mul] at hne; field_simp [hne]

/-- Normalization at `s = 1`: $\sum_{a \in J} A(r, a) = 1$ for `0 < q` and `0 < r`. -/
theorem sum_okadaUnits_okadaCoeff {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    ∑ a ∈ okadaUnits q, okadaCoeff q r a = 1 := by
  have hC : ((∑ a ∈ okadaUnits q, okadaCoeff q r a : ℚ) : ℂ) = ((1 : ℚ) : ℂ) := by
    push_cast; simp_rw [← okadaSeriesFactor_one]
    rw [sum_okadaUnits_okadaSeriesFactor hq hr (s := 1) (by norm_num), sub_self,
      Complex.cpow_zero, one_mul]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    rw [Complex.cpow_neg_one,
      div_self (one_sub_inv_prime_ne_zero (prime_of_mem_okadaFullValPrimes hp))]
  exact Rat.cast_injective hC

/-- Holomorphicity of $s \mapsto \sum_{a \in J} A_s(r, a)$ on $\{s \in \mathbb{C} :
\mathrm{Re}(s) > 0\}$ for `0 < q`. -/
theorem differentiableOn_sum_okadaUnits_okadaSeriesFactor {q r : ℕ} (hq : 0 < q) :
    DifferentiableOn ℂ (fun s ↦ ∑ a ∈ okadaUnits q, okadaSeriesFactor q r a s)
      {s : ℂ | 0 < s.re} :=
  DifferentiableOn.fun_sum fun _ _ ↦ differentiableOn_okadaSeriesFactor hq

/-- **Derivative at `s = 1`**: for `0 < q` and `0 < r`,
$$\left.\frac{d}{ds} \sum_{a \in J} A_s(r, a)\right|_{s = 1}
  = -\sum_{p \in \mathcal{P}(q)} \varepsilon(r, p)\,\log p.$$ -/
theorem hasDerivAt_sum_okadaUnits_okadaSeriesFactor_one {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    HasDerivAt (fun s ↦ ∑ a ∈ okadaUnits q, okadaSeriesFactor q r a s)
      (-∑ p ∈ q.primeFactors, (okadaWeight q r p : ℂ) * (Real.log p : ℂ)) 1 := by
  let d := r.gcd q; have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r hq
  let h : ℂ → ℂ := fun s ↦
    (d : ℂ) ^ (1 - s) * ∏ p ∈ okadaFullValPrimes q r, (1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-s))
  have hev : (fun s ↦ ∑ a ∈ okadaUnits q, okadaSeriesFactor q r a s) =ᶠ[𝓝 (1 : ℂ)] h := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (0 : ℝ) < (1 : ℂ).re)] with s hs
    exact sum_okadaUnits_okadaSeriesFactor hq hr hs
  have hd_deriv : HasDerivAt (fun s : ℂ ↦ (d : ℂ) ^ (1 - s)) (-(Real.log d : ℂ)) 1 := by
    have hlin : HasDerivAt (fun s : ℂ ↦ 1 - s) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
    refine (hlin.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hd_pos.ne'))).congr_deriv ?_
    rw [sub_self, Complex.cpow_zero, one_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg d), mul_neg_one]
  have hfac_val : ∀ p ∈ okadaFullValPrimes q r,
      (1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-(1 : ℂ))) = 1 := fun p hp ↦ by
    rw [Complex.cpow_neg_one,
      div_self (one_sub_inv_prime_ne_zero (prime_of_mem_okadaFullValPrimes hp))]
  have hfac_deriv : ∀ p ∈ okadaFullValPrimes q r,
      HasDerivAt (fun s : ℂ ↦ (1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-s)))
        (-(((p : ℚ) - 1 : ℚ)⁻¹ : ℂ) * (Real.log p : ℂ)) 1 := fun p hp ↦ by
    have hp_prime := prime_of_mem_okadaFullValPrimes hp
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hp1_ne := one_sub_inv_prime_ne_zero hp_prime
    have hpow : HasDerivAt (fun s : ℂ ↦ 1 - (p : ℂ) ^ (-s)) ((p : ℂ)⁻¹ * (Real.log p : ℂ)) 1 := by
      refine (((hasDerivAt_neg (1 : ℂ)).const_cpow (Or.inl hp_ne)).const_sub
        (1 : ℂ)).congr_deriv ?_
      rw [Complex.cpow_neg_one, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (Nat.cast_nonneg p)]; ring
    refine ((hasDerivAt_const (1 : ℂ) (1 - (p : ℂ)⁻¹)).fun_div hpow
      (by simpa [Complex.cpow_neg_one] using hp1_ne)).congr_deriv ?_
    rw [Complex.cpow_neg_one, zero_mul, zero_sub]
    have hp_sub1_ne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp_prime.ne_one)
    push_cast; field_simp [hp_ne, hp1_ne, hp_sub1_ne]
  have hprod_deriv : HasDerivAt (fun s : ℂ ↦ ∏ p ∈ okadaFullValPrimes q r,
      (1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-s)))
      (-∑ p ∈ okadaFullValPrimes q r, (((p : ℚ) - 1 : ℚ)⁻¹ : ℂ) * (Real.log p : ℂ)) 1 := by
    refine (HasDerivAt.fun_finsetProd hfac_deriv).congr_deriv ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_eq_one fun j hj ↦ hfac_val j (Finset.mem_of_mem_erase hj),
      smul_eq_mul, one_mul, neg_mul]
  have h_deriv := hd_deriv.mul hprod_deriv
  rw [show (d : ℂ) ^ (1 - (1 : ℂ)) = 1 by rw [sub_self, Complex.cpow_zero],
    Finset.prod_eq_one hfac_val, one_mul, mul_one] at h_deriv
  have hlog_d : (Real.log d : ℂ) =
      ∑ p ∈ q.primeFactors, ((d.factorization p : ℚ) : ℂ) * (Real.log p : ℂ) := by
    have hd_prod : (d : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) ^ d.factorization p := by
      exact_mod_cast (prod_factorization_pow_subset hd_pos.ne'
        (Nat.primeFactors_mono (Nat.gcd_dvd_right r q) hq.ne')).symm
    have hlog_real : Real.log d = ∑ p ∈ q.primeFactors, (d.factorization p : ℝ) * Real.log p := by
      conv_lhs => rw [hd_prod]
      rw [Real.log_prod fun p hp ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr
        (Nat.mem_primeFactors.mp hp).1.ne_zero)]
      exact Finset.sum_congr rfl fun p _ ↦ Real.log_pow _ _
    have hlog_C : (Real.log d : ℂ) = ∑ p ∈ q.primeFactors,
        ((d.factorization p : ℝ) : ℂ) * (Real.log p : ℂ) := by exact_mod_cast hlog_real
    simpa only [Rat.cast_natCast, Complex.ofReal_natCast] using hlog_C
  have hsum_eq :
      (-(Real.log d : ℂ)) +
          (-∑ p ∈ okadaFullValPrimes q r, (((p : ℚ) - 1 : ℚ)⁻¹ : ℂ) * (Real.log p : ℂ)) =
        -∑ p ∈ q.primeFactors, (okadaWeight q r p : ℂ) * (Real.log p : ℂ) := by
    rw [hlog_d, ← neg_add]; congr 1
    have hite :
        ∑ p ∈ okadaFullValPrimes q r, (((p : ℚ) - 1 : ℚ)⁻¹ : ℂ) * (Real.log p : ℂ) =
          ∑ p ∈ q.primeFactors,
            (if q.factorization p ≤ r.factorization p then (((p : ℚ) - 1 : ℚ)⁻¹ : ℂ) else 0) *
              (Real.log p : ℂ) := by
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter, ← okadaFullValPrimes_def]
    rw [hite, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    by_cases hle : q.factorization p ≤ r.factorization p
    · have hmem : p ∈ okadaFullValPrimes q r :=
        mem_okadaFullValPrimes.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
          (Nat.mem_primeFactors.mp hp).2.1, hq.ne', hle⟩
      rw [okadaWeight_of_mem_fullValPrimes hmem, factorization_gcd_primeFactors hq hr,
        min_eq_right hle, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      push_cast; ring
    · have hnot : p ∉ okadaFullValPrimes q r :=
        fun hmem ↦ hle (mem_okadaFullValPrimes.mp hmem).2.2.2
      rw [okadaWeight_of_notMem_fullValPrimes hnot, factorization_gcd_primeFactors hq hr,
        min_eq_left (Nat.le_of_not_ge hle), ite_eq_right_iff.mpr fun h ↦ absurd h hle,
        zero_mul, add_zero]
  rw [hsum_eq] at h_deriv; exact h_deriv.congr_of_eventuallyEq hev

end SmoothDirichletSeries

end PaperLib.NumberTheory
