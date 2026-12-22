module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.Cyclotomic.Aut

/-!
# Algebraic Degree and Rational Linear Independence of Cyclotomic Cosines

For a positive integer $m \ge 3$ and an integer $k$ coprime to $m$, the real algebraic integer
$2\cos(2\pi k / m)$ generates the maximal real subfield $\mathbb{Q}(\zeta_m + \zeta_m^{-1})$ of the
$m$-th cyclotomic field $\mathbb{Q}(\zeta_m)$, where $\zeta_m = e^{2\pi i k / m}$. A classical
theorem of D. H. Lehmer (*Amer. Math. Monthly* **40** (1933), 165--166) states that the minimal
polynomial of $2\cos(2\pi k / m)$ over $\mathbb{Q}$ has degree $\varphi(m)/2$.

This module establishes Lehmer's degree theorem, complete low-totient classifications for degree
bounds, vanishing of equally spaced cosine shifts modulo $p$, and $\mathbb{Q}$-linear independence
and Galois parity-splitting theorems for dyadic, odd-prime, and $2^k p$-cyclotomic cosine families
under standard Lean axioms:

1. **Maximal real cyclotomic subfields** (`IsPrimitiveRoot.notMem_adjoin_add_inv_of_three_le`,
   `IsPrimitiveRoot.natDegree_minpoly_add_inv`, `IsPrimitiveRoot.finrank_adjoin_add_inv`): for any
   $m \ge 3$ and any primitive $m$-th root of unity $\zeta \in \mathbb{C}$, $\zeta \notin
   \mathbb{Q}(\zeta + \zeta^{-1})$ and $[\mathbb{Q}(\zeta + \zeta^{-1}) : \mathbb{Q}] =
   \varphi(m)/2$.
2. **Low-totient classification and Lehmer's degree theorem** (`Nat.totient_le_five_iff`,
   `Nat.totient_le_four_iff`, `Real.isIntegral_two_mul_cos_two_pi_nat_mul_div`,
   `Real.isIntegral_two_mul_cos_int_mul_pi_div`,
   `Real.natDegree_minpoly_two_mul_cos_two_pi_mul_div`,
   `Real.finrank_adjoin_two_mul_cos_two_pi_mul_div`,
   `Real.natDegree_minpoly_two_mul_cos_pi_div`, `Real.natDegree_minpoly_two_mul_cos_two_pi_div`,
   `Real.three_le_natDegree_minpoly_two_mul_cos_two_pi_div_of_odd`,
   `Real.three_le_natDegree_minpoly_two_mul_cos_two_pi_div_of_thirteen_le`): algebraic integrality
   over $\mathbb{Z}$, exact degree $\varphi(m)/2$, and sharp degree lower bounds $\ge 3$ whenever
   $m \ge 7$ is odd or $m \ge 13$ (in particular whenever $m \ge 14$ is even).
3. **Equally spaced cosine-shift vanishing** (`Real.sum_two_mul_cos_add_two_pi_mul_div`,
   `Real.sum_cos_add_two_pi_mul_div`): $\sum_{u=0}^{p-1} 2\cos(\theta + 2\pi u / p) = 0$ for all
   $p \ge 2$ and $\theta \in \mathbb{R}$.
4. **Rational linear independence and parity splitting of cosine families**
   (`Real.linearIndependent_two_mul_cos_pi_div_two_pow_fin`,
   `Real.linearIndependent_two_mul_cos_pi_div_two_pow`,
   `Real.linearIndependent_two_mul_cos_pi_div_odd_prime`,
   `Real.linearIndependent_two_mul_cos_not_dvd_two_pow_mul_prime`,
   `Real.linearIndependent_two_mul_cos_even_not_dvd_two_pow_mul_prime`,
   `Real.linearIndependent_two_mul_cos_even_subtype_two_pow_mul_prime`,
   `Real.sum_even_and_odd_two_mul_cos_pi_div_eq_zero_of_even`,
   `Real.sum_even_and_odd_two_mul_cos_pi_div_two_pow_mul_prime_eq_zero`): $\mathbb{Q}$-linear
   independence of dyadic, odd-prime, and $2^k p$ non-multiple-of-$p$ even-index cosine families,
   together with Galois parity splitting of even and odd cosine sums at even denominators.
5. **Concrete witnesses** (`Real.natDegree_minpoly_two_mul_cos_two_pi_div_five`,
   `Real.natDegree_minpoly_two_mul_cos_two_pi_div_seven`,
   `Real.natDegree_minpoly_two_mul_cos_two_pi_div_fourteen`): explicit minimal-polynomial degrees
   at $m = 5, 7, 14$.

## Main declarations

- **Maximal real cyclotomic degree**: `IsPrimitiveRoot.notMem_adjoin_add_inv_of_three_le`,
  `IsPrimitiveRoot.natDegree_minpoly_add_inv`, `IsPrimitiveRoot.finrank_adjoin_add_inv`.
- **Euler totient classification**: `Nat.totient_le_five_iff`, `Nat.totient_le_four_iff`,
  `Nat.totient_le_four_iff_of_three_le`, `Nat.six_le_totient_of_odd`,
  `Nat.six_le_totient_of_thirteen_le`.
- **Lehmer's degree theorem and corollaries**: `Real.ofReal_two_mul_cos_eq_exp_add_inv`,
  `Real.ofReal_two_mul_cos_two_pi_mul_div`, `Real.isIntegral_two_mul_cos_two_pi_nat_mul_div`,
  `Real.isIntegral_two_mul_cos_int_mul_pi_div`, `Real.isIntegral_two_mul_cos_nat_mul_pi_div`,
  `Real.natDegree_minpoly_two_mul_cos_two_pi_mul_div`,
  `Real.finrank_adjoin_two_mul_cos_two_pi_mul_div`,
  `Real.natDegree_minpoly_two_mul_cos_two_pi_div`, `Real.finrank_adjoin_two_mul_cos_two_pi_div`,
  `Real.natDegree_minpoly_two_mul_cos_pi_div`, `Real.finrank_adjoin_two_mul_cos_pi_div`,
  `Real.natDegree_minpoly_two_mul_cos_two_pi_div_le_two_iff`,
  `Real.three_le_natDegree_minpoly_two_mul_cos_two_pi_div_of_odd`,
  `Real.three_le_natDegree_minpoly_two_mul_cos_two_pi_div_of_thirteen_le`,
  `Real.three_le_natDegree_minpoly_two_mul_cos_two_pi_div_of_odd_or_fourteen_le`.
- **Cosine-shift vanishing**: `Real.sum_two_mul_cos_add_two_pi_mul_div`,
  `Real.sum_cos_add_two_pi_mul_div`.
- **Rational linear independence and parity splitting**:
  `Real.linearIndependent_two_mul_cos_pi_div_two_pow_fin`,
  `Real.linearIndependent_two_mul_cos_pi_div_two_pow`,
  `Real.linearIndependent_two_mul_cos_not_dvd_two_pow_mul_prime`,
  `Real.linearIndependent_two_mul_cos_pi_div_odd_prime`,
  `Real.linearIndependent_two_mul_cos_even_not_dvd_two_pow_mul_prime`,
  `Real.linearIndependent_two_mul_cos_even_subtype_two_pow_mul_prime`,
  `Real.sum_even_and_odd_two_mul_cos_pi_div_eq_zero_of_even`,
  `Real.sum_even_and_odd_two_mul_cos_pi_div_two_pow_mul_prime_eq_zero`.
- **Concrete witnesses**: `Real.natDegree_minpoly_two_mul_cos_two_pi_div_five`,
  `Real.natDegree_minpoly_two_mul_cos_two_pi_div_seven`,
  `Real.natDegree_minpoly_two_mul_cos_two_pi_div_fourteen`.
-/

public section

open IntermediateField Polynomial

/-! ### Maximal real cyclotomic subfields in `ℂ` -/

namespace IsPrimitiveRoot

private lemma star_eq_inv_complex {m : ℕ} (hm : m ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    star ζ = ζ⁻¹ := by
  have hnorm : ‖ζ‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg ζ) zero_le_one hm).mp
      (by rw [← norm_pow, hζ.pow_eq_one, norm_one, one_pow])
  have hnsq : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have hmul : ζ * star ζ = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, hnsq, Complex.ofReal_one]
  exact eq_inv_of_mul_eq_one_right hmul

private def complexRealSubfield : IntermediateField ℚ ℂ where
  carrier := {z : ℂ | star z = z}
  mul_mem' {a b} ha hb := by
    change star (a * b) = a * b
    rw [star_mul, ha, hb, mul_comm]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    change star (a + b) = a + b
    rw [star_add, ha, hb]
  zero_mem' := by simp
  inv_mem' {a} ha := by
    change star a⁻¹ = a⁻¹
    rw [star_inv₀, ha]
  algebraMap_mem' q := by
    change star (q : ℂ) = (q : ℂ)
    simp

/-- For $m \ge 3$ and any primitive $m$-th root of unity $\zeta \in \mathbb{C}$, the generator
$\zeta$ does not lie in the maximal real subfield $\mathbb{Q}(\zeta + \zeta^{-1})$. -/
theorem notMem_adjoin_add_inv_of_three_le {m : ℕ} (hm : 3 ≤ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) :
    ζ ∉ ℚ⟮ζ + ζ⁻¹⟯ := by
  have hm0 : m ≠ 0 := by omega
  have hstar : star ζ = ζ⁻¹ := star_eq_inv_complex hm0 hζ
  have hle : ℚ⟮ζ + ζ⁻¹⟯ ≤ complexRealSubfield := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y rfl
    change star (ζ + ζ⁻¹) = ζ + ζ⁻¹
    rw [star_add, hstar, star_inv₀, hstar, inv_inv, add_comm]
  intro hmem
  have hfix : star ζ = ζ := hle hmem
  rw [hstar] at hfix
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm0
  have hsq : ζ ^ 2 = 1 := by
    calc ζ ^ 2 = ζ * ζ := sq ζ
      _ = ζ * ζ⁻¹ := congrArg (ζ * ·) hfix.symm
      _ = 1 := mul_inv_cancel₀ hζ0
  have hdvd : m ∣ 2 := hζ.dvd_of_pow_eq_one 2 hsq
  have hle2 : m ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- For $m \ge 3$ and any primitive $m$-th root of unity $\zeta \in \mathbb{C}$, the minimal
polynomial of $\zeta + \zeta^{-1}$ over $\mathbb{Q}$ has degree $\varphi(m)/2$. -/
theorem natDegree_minpoly_add_inv {m : ℕ} (hm : 3 ≤ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) :
    (minpoly ℚ (ζ + ζ⁻¹)).natDegree = m.totient / 2 := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨hm0⟩
  let K : IntermediateField ℚ ℂ := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {m} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  let ζK : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζK0 : ζK ≠ 0 := by
    intro h0
    exact hζ.ne_zero hm0 (congrArg Subtype.val h0)
  let E : IntermediateField ℚ K := ℚ⟮ζK + ζK⁻¹⟯
  have hE_top : E⟮ζK⟯ = (⊤ : IntermediateField E K) := by
    rw [eq_top_iff]
    intro x _
    let F : IntermediateField ℚ K := (E⟮ζK⟯).restrictScalars ℚ
    have hζF : ζK ∈ F := IntermediateField.mem_adjoin_simple_self E ζK
    have hle : K ≤ F.map K.val := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨ζK, hζF, rfl⟩
    obtain ⟨y, hyF, hyx⟩ : ∃ y ∈ F, K.val y = (x : ℂ) := hle x.property
    have hy_eq : y = x := Subtype.ext hyx
    exact hy_eq ▸ hyF
  let ρE : E := ⟨ζK + ζK⁻¹, IntermediateField.mem_adjoin_simple_self ℚ (ζK + ζK⁻¹)⟩
  let P : E[X] := X ^ 2 - C ρE * X + 1
  have h1 : (C ρE * X : E[X]).degree < (X ^ 2 : E[X]).degree := by
    calc (C ρE * X : E[X]).degree ≤ (C ρE).degree + X.degree := degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
      _ < 2 := by decide
      _ = (X ^ 2 : E[X]).degree := by simp
  have hsub : (X ^ 2 - C ρE * X : E[X]).degree = (2 : WithBot ℕ) :=
    (degree_sub_eq_left_of_degree_lt h1).trans (by simp)
  have h2 : (1 : E[X]).degree < (X ^ 2 - C ρE * X : E[X]).degree := by
    rw [hsub]
    exact lt_of_le_of_lt degree_one_le (by decide)
  have hP_deg : P.degree = (2 : WithBot ℕ) := (degree_add_eq_left_of_degree_lt h2).trans hsub
  have hP_nat : P.natDegree = 2 := natDegree_eq_of_degree_eq_some hP_deg
  have hP_monic : P.Monic := ((monic_X_pow 2).sub_of_left h1).add_of_left h2
  have hP_aeval : aeval ζK P = 0 := by
    simp only [P, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_one]
    have hρ : algebraMap E K ρE = ζK + ζK⁻¹ := rfl
    rw [hρ, add_mul, sq, inv_mul_cancel₀ hζK0]
    ring
  have hζK_int : IsIntegral E ζK := ⟨P, hP_monic, hP_aeval⟩
  have hmin_le : (minpoly E ζK).natDegree ≤ 2 := by
    have hdvd := minpoly.dvd E ζK hP_aeval
    exact (natDegree_le_of_dvd hdvd hP_monic.ne_zero).trans_eq hP_nat
  have hmin_pos : 0 < (minpoly E ζK).natDegree := minpoly.natDegree_pos hζK_int
  have hmin_ne_one : (minpoly E ζK).natDegree ≠ 1 := by
    intro h1_deg
    have h_eq := eq_X_add_C_of_natDegree_le_one h1_deg.le
    have hlead : (minpoly E ζK).leadingCoeff = 1 := minpoly.monic hζK_int
    rw [leadingCoeff, h1_deg] at hlead
    rw [hlead, map_one, one_mul] at h_eq
    have hroot : aeval ζK (minpoly E ζK) = 0 := minpoly.aeval E ζK
    rw [h_eq, map_add, aeval_X, aeval_C] at hroot
    have hζ_mem_E : ζK ∈ E := by
      have h_eq_neg : ζK = algebraMap E K (-(minpoly E ζK).coeff 0) := by
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_left hroot
      rw [h_eq_neg]
      exact (-(minpoly E ζK).coeff 0).property
    have hmap : ζ ∈ E.map K.val := ⟨ζK, hζ_mem_E, rfl⟩
    have hmap_eq : E.map K.val = ℚ⟮ζ + ζ⁻¹⟯ := by
      dsimp [E]
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      rfl
    rw [hmap_eq] at hmap
    exact hζ.notMem_adjoin_add_inv_of_three_le hm hmap
  have hmin_two : (minpoly E ζK).natDegree = 2 := by omega
  have hfin_EK : Module.finrank E K = 2 := by
    have htop := (IntermediateField.topEquiv (F := E) (E := K)).toLinearEquiv.finrank_eq
    rw [← htop, ← hE_top, IntermediateField.adjoin.finrank hζK_int, hmin_two]
  have hmul := Module.finrank_mul_finrank ℚ E K
  have htot : Module.finrank ℚ K = m.totient :=
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hm_pos)
  rw [hfin_EK, htot] at hmul
  have hfin_QE : Module.finrank ℚ E = m.totient / 2 := by omega
  have hρK_int : IsIntegral ℚ (ζK + ζK⁻¹) := Algebra.IsIntegral.isIntegral _
  have hval_add : K.val (ζK + ζK⁻¹) = ζ + ζ⁻¹ := by simp [ζK]
  rw [← hval_add, minpoly.algHom_eq K.val K.val.injective (ζK + ζK⁻¹),
    ← IntermediateField.adjoin.finrank hρK_int]
  exact hfin_QE

/-- For $m \ge 3$ and any primitive $m$-th root of unity $\zeta \in \mathbb{C}$, the maximal real
subfield $\mathbb{Q}(\zeta + \zeta^{-1})$ has degree $\varphi(m)/2$ over $\mathbb{Q}$. -/
theorem finrank_adjoin_add_inv {m : ℕ} (hm : 3 ≤ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) :
    Module.finrank ℚ ℚ⟮ζ + ζ⁻¹⟯ = m.totient / 2 := by
  have hm_pos : 0 < m := by omega
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral hm_pos
  have hinv_eq : ζ⁻¹ = ζ ^ (m - 1) := by
    apply mul_left_cancel₀ (hζ.ne_zero (by omega))
    rw [mul_inv_cancel₀ (hζ.ne_zero (by omega)), ← pow_succ', Nat.sub_add_cancel hm_pos,
      hζ.pow_eq_one]
  have h_int_Z : IsIntegral ℤ (ζ + ζ⁻¹) := by
    rw [hinv_eq]
    exact hζ_int.add (hζ_int.pow _)
  have h_int_Q : IsIntegral ℚ (ζ + ζ⁻¹) := IsIntegral.tower_top h_int_Z
  rw [IntermediateField.adjoin.finrank h_int_Q, hζ.natDegree_minpoly_add_inv hm]

end IsPrimitiveRoot

/-! ### Low-totient classification in `ℕ` -/

namespace Nat

private lemma le_twelve_of_totient_le_five : ∀ m : ℕ, 1 ≤ m → m.totient ≤ 5 → m ≤ 12 := by
  have hall5 : ∀ x ∈ Finset.Icc 1 12,
      x.totient ≤ 5 → x ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12} : Finset ℕ) := by decide
  have hall2 : ∀ x ∈ Finset.Icc 1 12,
      x.totient ≤ 2 → x ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by decide
  have hall1 : ∀ x ∈ Finset.Icc 1 12,
      x.totient ≤ 1 → x ∈ ({1, 2} : Finset ℕ) := by decide
  have hprime6 : ∀ p ∈ Finset.Icc 2 6, p.Prime → p = 2 ∨ p = 3 ∨ p = 5 := by decide
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 htot
    by_cases hm12 : m ≤ 12
    · exact hm12
    · exfalso
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp2 : 2 ≤ p := hp.two_le
      let n := m / p
      have hpm : p * n = m := Nat.mul_div_cancel' m.minFac_dvd
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 ↦ by
        rw [hn0, mul_zero] at hpm
        omega
      have hnm : n < m := Nat.div_lt_self (by omega) hp.one_lt
      have hntot_pos : 1 ≤ n.totient := Nat.totient_pos.mpr hn1
      by_cases hpn : p ∣ n
      · have htot_eq : m.totient = p * n.totient := by
          rw [← hpm, Nat.totient_mul_of_dvd hpn]
        have hp_ntot : p * n.totient ≤ 5 := htot_eq ▸ htot
        have h2_ntot : 2 * n.totient ≤ p * n.totient := Nat.mul_le_mul_right _ hp2
        have hntot_le2 : n.totient ≤ 2 := by omega
        have hn12 : n ≤ 12 := ih n hnm hn1 (by omega)
        by_cases hp3 : 3 ≤ p
        · have h3_ntot : 3 * n.totient ≤ p * n.totient := Nat.mul_le_mul_right _ hp3
          have hn_mem := hall1 n (Finset.mem_Icc.mpr ⟨hn1, hn12⟩) (by omega)
          have hp_le_n : p ≤ n := Nat.le_of_dvd hn1 hpn
          simp only [Finset.mem_insert, Finset.mem_singleton] at hn_mem
          omega
        · have hp_eq2 : p = 2 := by omega
          rw [hp_eq2] at hpm
          have hn_mem := hall2 n (Finset.mem_Icc.mpr ⟨hn1, hn12⟩) hntot_le2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hn_mem
          omega
      · have htot_eq : m.totient = (p - 1) * n.totient := by
          rw [← hpm, Nat.totient_mul_of_prime_of_not_dvd hp hpn]
        have hle5 : (p - 1) * n.totient ≤ 5 := htot_eq ▸ htot
        have hp_le : p - 1 ≤ 5 := by
          calc p - 1 = (p - 1) * 1 := (mul_one _).symm
            _ ≤ (p - 1) * n.totient := Nat.mul_le_mul_left _ hntot_pos
            _ ≤ 5 := hle5
        have hntot_le : n.totient ≤ 5 := by
          calc n.totient = 1 * n.totient := (one_mul _).symm
            _ ≤ (p - 1) * n.totient := Nat.mul_le_mul_right _ (by omega)
            _ ≤ 5 := hle5
        have hn12 : n ≤ 12 := ih n hnm hn1 hntot_le
        have hp235 := hprime6 p (Finset.mem_Icc.mpr ⟨hp2, by omega⟩) hp
        rcases hp235 with hp_eq | hp_eq | hp_eq
        · have hn_mem := hall5 n (Finset.mem_Icc.mpr ⟨hn1, hn12⟩) hntot_le
          rw [hp_eq] at hpm hpn
          simp only [Finset.mem_insert, Finset.mem_singleton] at hn_mem
          omega
        · rw [hp_eq] at hpm hpn hle5
          have hn_mem := hall2 n (Finset.mem_Icc.mpr ⟨hn1, hn12⟩) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hn_mem
          omega
        · rw [hp_eq] at hpm hle5
          have hn_mem := hall1 n (Finset.mem_Icc.mpr ⟨hn1, hn12⟩) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hn_mem
          omega

/-- A positive integer $m \ge 1$ satisfies $\varphi(m) \le 5$ if and only if
$m \in \{1, 2, 3, 4, 5, 6, 8, 10, 12\}$. -/
theorem totient_le_five_iff {m : ℕ} (hm : 1 ≤ m) :
    m.totient ≤ 5 ↔ m ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12} : Finset ℕ) := by
  constructor
  · intro htot
    have hm12 : m ≤ 12 := le_twelve_of_totient_le_five m hm htot
    have hall12 : ∀ x ∈ Finset.Icc 1 12,
        x.totient ≤ 5 → x ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12} : Finset ℕ) := by decide
    exact hall12 m (Finset.mem_Icc.mpr ⟨hm, hm12⟩) htot
  · intro hmem
    have hall : ∀ x ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12} : Finset ℕ), x.totient ≤ 5 := by decide
    exact hall m hmem

/-- A positive integer $m \ge 1$ satisfies $\varphi(m) \le 4$ if and only if
$m \in \{1, 2, 3, 4, 5, 6, 8, 10, 12\}$. -/
theorem totient_le_four_iff {m : ℕ} (hm : 1 ≤ m) :
    m.totient ≤ 4 ↔ m ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12} : Finset ℕ) := by
  constructor
  · intro htot
    exact (totient_le_five_iff hm).mp (by omega)
  · intro hmem
    have hall : ∀ x ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12} : Finset ℕ), x.totient ≤ 4 := by decide
    exact hall m hmem

/-- An integer $m \ge 3$ satisfies $\varphi(m) \le 4$ if and only if
$m \in \{3, 4, 5, 6, 8, 10, 12\}$. -/
theorem totient_le_four_iff_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    m.totient ≤ 4 ↔ m ∈ ({3, 4, 5, 6, 8, 10, 12} : Finset ℕ) := by
  rw [totient_le_four_iff (by omega)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Every odd integer $m \ge 7$ satisfies $\varphi(m) \ge 6$. -/
theorem six_le_totient_of_odd {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) :
    6 ≤ m.totient := by
  by_contra hlt
  have hle5 : m.totient ≤ 5 := by omega
  have hmem := (totient_le_five_iff (by omega)).mp hle5
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  obtain ⟨r, rfl⟩ := hodd
  omega

/-- Every integer $m \ge 13$ satisfies $\varphi(m) \ge 6$. -/
theorem six_le_totient_of_thirteen_le {m : ℕ} (hm : 13 ≤ m) :
    6 ≤ m.totient := by
  by_contra hlt
  have hm12 := le_twelve_of_totient_le_five m (by omega) (by omega)
  omega

end Nat

/-! ### Lehmer's degree theorem and cosine-shift vanishing in `ℝ` -/

namespace Real

private def ofRealRatAlgHom : ℝ →ₐ[ℚ] ℂ :=
  { Complex.ofRealHom with
    commutes' := fun q ↦ by simp }

/-- Euler's identity in $\mathbb{C}$ expressing $2\cos\theta$ as $e^{i\theta} + (e^{i\theta})^{-1}$
for any real angle $\theta$. -/
theorem ofReal_two_mul_cos_eq_exp_add_inv (θ : ℝ) :
    ((2 * Real.cos θ : ℝ) : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg]
  have hneg : -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by ring
  rw [hneg]
  ring

/-- Euler's identity expressing $2\cos(2\pi k / m)$ in $\mathbb{C}$ as $\zeta + \zeta^{-1}$ for
$\zeta = e^{2\pi i k / m}$. -/
theorem ofReal_two_mul_cos_two_pi_mul_div (k m : ℕ) :
    ((2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) +
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)))⁻¹ := by
  rw [ofReal_two_mul_cos_eq_exp_add_inv]
  have harg : ((2 * Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ) := by
    push_cast
    ring
  rw [harg]

/-- For all natural numbers $k$ and $m$, $2\cos(2\pi k / m)$ is an algebraic integer over
$\mathbb{Z}$. -/
theorem isIntegral_two_mul_cos_two_pi_nat_mul_div (k m : ℕ) :
    IsIntegral ℤ (2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))) := by
  have hrew : 2 * Real.pi * (k : ℝ) / (m : ℝ) = (((2 * k / m : ℚ) : ℝ)) * Real.pi := by
    push_cast
    ring
  rw [hrew]
  exact isIntegral_two_mul_cos_rat_mul_pi _

/-- For every integer $a \in \mathbb{Z}$ and natural number $N \in \mathbb{N}$,
$2\cos(a\pi / N)$ is an algebraic integer over $\mathbb{Z}$. -/
theorem isIntegral_two_mul_cos_int_mul_pi_div (a : ℤ) (N : ℕ) :
    IsIntegral ℤ (2 * Real.cos ((a : ℝ) * Real.pi / (N : ℝ))) := by
  have hrew : (a : ℝ) * Real.pi / (N : ℝ) = (((a / N : ℚ) : ℝ)) * Real.pi := by
    push_cast
    ring
  rw [hrew]
  exact isIntegral_two_mul_cos_rat_mul_pi _

/-- For all natural numbers $j$ and $N$, $2\cos(j\pi / N)$ is an algebraic integer over
$\mathbb{Z}$. -/
theorem isIntegral_two_mul_cos_nat_mul_pi_div (j N : ℕ) :
    IsIntegral ℤ (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) := by
  simpa using isIntegral_two_mul_cos_int_mul_pi_div (j : ℤ) N

/-- **Lehmer's degree theorem** (minimal-polynomial form): for $m \ge 3$ and $\gcd(k, m) = 1$,
the minimal polynomial of $2\cos(2\pi k / m)$ over $\mathbb{Q}$ has degree $\varphi(m)/2$. -/
theorem natDegree_minpoly_two_mul_cos_two_pi_mul_div {k m : ℕ} (hm : 3 ≤ m)
    (hcop : Nat.Coprime k m) :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)))).natDegree =
      m.totient / 2 := by
  set x : ℝ := 2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))
  have hζ : IsPrimitiveRoot ζ m := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (m : ℂ) =
        2 * Real.pi * Complex.I * ((k : ℂ) / (m : ℂ)) := by ring
    dsimp [ζ]
    rw [harg]
    exact Complex.isPrimitiveRoot_exp_of_coprime k m (by omega) hcop
  have hx_coe : ofRealRatAlgHom x = ζ + ζ⁻¹ := ofReal_two_mul_cos_two_pi_mul_div k m
  rw [← minpoly.algHom_eq ofRealRatAlgHom Complex.ofReal_injective x, hx_coe]
  exact hζ.natDegree_minpoly_add_inv hm

/-- **Lehmer's degree theorem** (field-degree form): for $m \ge 3$ and $\gcd(k, m) = 1$,
$[\mathbb{Q}(2\cos(2\pi k / m)) : \mathbb{Q}] = \varphi(m)/2$. -/
theorem finrank_adjoin_two_mul_cos_two_pi_mul_div {k m : ℕ} (hm : 3 ≤ m)
    (hcop : Nat.Coprime k m) :
    Module.finrank ℚ ℚ⟮(2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)) : ℝ)⟯ =
      m.totient / 2 := by
  have hx_int : IsIntegral ℚ (2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))) :=
    IsIntegral.tower_top (isIntegral_two_mul_cos_two_pi_nat_mul_div k m)
  rw [IntermediateField.adjoin.finrank hx_int,
    natDegree_minpoly_two_mul_cos_two_pi_mul_div hm hcop]

/-- For every integer $n \ge 3$, the minimal polynomial of $2\cos(2\pi / n)$ over $\mathbb{Q}$ has
degree $\varphi(n)/2$. -/
theorem natDegree_minpoly_two_mul_cos_two_pi_div {n : ℕ} (hn : 3 ≤ n) :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi / (n : ℝ)))).natDegree = n.totient / 2 := by
  have harg : 2 * Real.pi / (n : ℝ) = 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) := by simp
  rw [harg]
  exact natDegree_minpoly_two_mul_cos_two_pi_mul_div hn (Nat.coprime_one_left n)

/-- For every integer $n \ge 3$, $[\mathbb{Q}(2\cos(2\pi / n)) : \mathbb{Q}] = \varphi(n)/2$. -/
theorem finrank_adjoin_two_mul_cos_two_pi_div {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℚ ℚ⟮(2 * Real.cos (2 * Real.pi / (n : ℝ)) : ℝ)⟯ = n.totient / 2 := by
  have harg : 2 * Real.pi / (n : ℝ) = 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) := by simp
  rw [harg]
  exact finrank_adjoin_two_mul_cos_two_pi_mul_div hn (Nat.coprime_one_left n)

/-- For every integer $n \ge 2$, the minimal polynomial of $2\cos(\pi / n)$ over $\mathbb{Q}$ has
degree $\varphi(2n)/2$. -/
theorem natDegree_minpoly_two_mul_cos_pi_div {n : ℕ} (hn : 2 ≤ n) :
    (minpoly ℚ (2 * Real.cos (Real.pi / (n : ℝ)))).natDegree = (2 * n).totient / 2 := by
  have harg : Real.pi / (n : ℝ) = 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [harg]
  exact natDegree_minpoly_two_mul_cos_two_pi_mul_div (by omega) (Nat.coprime_one_left (2 * n))

/-- For every integer $n \ge 2$, $[\mathbb{Q}(2\cos(\pi / n)) : \mathbb{Q}] = \varphi(2n)/2$. -/
theorem finrank_adjoin_two_mul_cos_pi_div {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℚ ℚ⟮(2 * Real.cos (Real.pi / (n : ℝ)) : ℝ)⟯ = (2 * n).totient / 2 := by
  have harg : Real.pi / (n : ℝ) = 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [harg]
  exact finrank_adjoin_two_mul_cos_two_pi_mul_div (by omega) (Nat.coprime_one_left (2 * n))

/-- For $m \ge 3$, $2\cos(2\pi / m)$ has degree at most $2$ over $\mathbb{Q}$ if and only if
$m \in \{3, 4, 5, 6, 8, 10, 12\}$. -/
theorem natDegree_minpoly_two_mul_cos_two_pi_div_le_two_iff {m : ℕ} (hm : 3 ≤ m) :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi / (m : ℝ)))).natDegree ≤ 2 ↔
      m ∈ ({3, 4, 5, 6, 8, 10, 12} : Finset ℕ) := by
  rw [natDegree_minpoly_two_mul_cos_two_pi_div hm]
  have hdiv : m.totient / 2 ≤ 2 ↔ m.totient ≤ 5 := by omega
  rw [hdiv, Nat.totient_le_five_iff (by omega)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Whenever $m \ge 7$ is odd, the minimal polynomial of $2\cos(2\pi / m)$ over $\mathbb{Q}$ has
degree at least $3$. -/
theorem three_le_natDegree_minpoly_two_mul_cos_two_pi_div_of_odd {m : ℕ} (hm : 7 ≤ m)
    (hodd : Odd m) :
    3 ≤ (minpoly ℚ (2 * Real.cos (2 * Real.pi / (m : ℝ)))).natDegree := by
  rw [natDegree_minpoly_two_mul_cos_two_pi_div (by omega)]
  have h6 := Nat.six_le_totient_of_odd hm hodd
  omega

/-- Whenever $m \ge 13$, the minimal polynomial of $2\cos(2\pi / m)$ over $\mathbb{Q}$ has degree
at least $3$. -/
theorem three_le_natDegree_minpoly_two_mul_cos_two_pi_div_of_thirteen_le {m : ℕ} (hm : 13 ≤ m) :
    3 ≤ (minpoly ℚ (2 * Real.cos (2 * Real.pi / (m : ℝ)))).natDegree := by
  rw [natDegree_minpoly_two_mul_cos_two_pi_div (by omega)]
  have h6 := Nat.six_le_totient_of_thirteen_le hm
  omega

/-- Whenever $m \ge 7$ is odd or $m \ge 14$, the minimal polynomial of $2\cos(2\pi / m)$ over
$\mathbb{Q}$ has degree at least $3$. -/
theorem three_le_natDegree_minpoly_two_mul_cos_two_pi_div_of_odd_or_fourteen_le {m : ℕ}
    (hm : (7 ≤ m ∧ Odd m) ∨ 14 ≤ m) :
    3 ≤ (minpoly ℚ (2 * Real.cos (2 * Real.pi / (m : ℝ)))).natDegree := by
  rcases hm with ⟨hm7, hodd⟩ | hm14
  · exact three_le_natDegree_minpoly_two_mul_cos_two_pi_div_of_odd hm7 hodd
  · exact three_le_natDegree_minpoly_two_mul_cos_two_pi_div_of_thirteen_le (by omega)

/-- For every integer $p \ge 2$ and every real shift $\theta \in \mathbb{R}$, the sum of the $p$
equally spaced cosines $\sum_{u=0}^{p-1} 2\cos(\theta + 2\pi u / p)$ vanishes. -/
theorem sum_two_mul_cos_add_two_pi_mul_div {p : ℕ} (hp : 2 ≤ p) (θ : ℝ) :
    ∑ u ∈ Finset.range p, 2 * Real.cos (θ + 2 * Real.pi * (u : ℝ) / (p : ℝ)) = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (by omega)
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have hgeom : ∑ u ∈ Finset.range p, ζ ^ u = 0 := by
    rw [geom_sum_eq hζ1, hζ.pow_eq_one, sub_self, zero_div]
  have hterm : ∀ u : ℕ,
      2 * Real.cos (θ + 2 * Real.pi * (u : ℝ) / (p : ℝ)) =
        (2 * Complex.exp ((θ : ℂ) * Complex.I) * ζ ^ u).re := by
    intro u
    have hpow : ζ ^ u = Complex.exp ((2 * Real.pi * (u : ℝ) / (p : ℝ) : ℝ) * Complex.I) := by
      dsimp [ζ]
      rw [← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) * ζ ^ u =
        Complex.exp (((θ + 2 * Real.pi * (u : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [hpow, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hmul : 2 * Complex.exp ((θ : ℂ) * Complex.I) * ζ ^ u =
        ((2 : ℝ) : ℂ) *
          Complex.exp (((θ + 2 * Real.pi * (u : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [mul_assoc, hexp, Complex.ofReal_ofNat]
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum, hgeom, mul_zero, Complex.zero_re]

/-- For every integer $p \ge 2$ and every real shift $\theta \in \mathbb{R}$,
$\sum_{u=0}^{p-1} \cos(\theta + 2\pi u / p) = 0$. -/
theorem sum_cos_add_two_pi_mul_div {p : ℕ} (hp : 2 ≤ p) (θ : ℝ) :
    ∑ u ∈ Finset.range p, Real.cos (θ + 2 * Real.pi * (u : ℝ) / (p : ℝ)) = 0 := by
  have h2 := sum_two_mul_cos_add_two_pi_mul_div hp θ
  rw [← Finset.mul_sum] at h2
  linarith

/-! ### Rational linear independence and Galois parity splitting of cosine families -/

private lemma exp_pi_I_div_pow_eq_neg_one {M : ℕ} (hM : 0 < M) :
    (Complex.exp (Real.pi * Complex.I / (M : ℂ))) ^ M = -1 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [← Complex.exp_natCast_mul]
  have harg : (M : ℂ) * (Real.pi * Complex.I / (M : ℂ)) = Real.pi * Complex.I := by
    field_simp [hM0]
  rw [harg, Complex.exp_pi_mul_I]

private lemma two_mul_cos_nat_mul_pi_div_coe {M : ℕ} (hM : 0 < M) {j : ℕ} (hj : j ≤ M) :
    ((2 * Real.cos ((j : ℝ) * Real.pi / (M : ℝ)) : ℝ) : ℂ) =
      (Complex.exp (Real.pi * Complex.I / (M : ℂ))) ^ j -
        (Complex.exp (Real.pi * Complex.I / (M : ℂ))) ^ (M - j) := by
  set ω : ℂ := Complex.exp (Real.pi * Complex.I / (M : ℂ))
  have hωM : ω ^ M = -1 := exp_pi_I_div_pow_eq_neg_one hM
  have hωj : Complex.exp ((((j : ℝ) * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I) = ω ^ j := by
    dsimp [ω]
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hinv : (ω ^ j)⁻¹ = -ω ^ (M - j) := by
    have hω0 : ω ^ j ≠ 0 := pow_ne_zero j (Complex.exp_ne_zero _)
    apply mul_left_cancel₀ hω0
    rw [mul_inv_cancel₀ hω0, mul_neg, ← pow_add, Nat.add_sub_of_le hj, hωM, neg_neg]
  rw [ofReal_two_mul_cos_eq_exp_add_inv, hωj, hinv, sub_eq_add_neg]

private lemma minpoly_exp_two_pi_I_div {n : ℕ} (hn : 0 < n) :
    minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) =
      Polynomial.cyclotomic n ℚ := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have : NeZero n := ⟨hn.ne'⟩
  exact (hζ.minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat hn)).symm

/-- **Dyadic cosine linear independence** (including $j = 0$): for every $k \ge 1$, the family
$\{2\cos(j\pi / 2^k) : 0 \le j < 2^{k-1}\}$ indexed by `Fin (2 ^ (k - 1))` is linearly independent
over $\mathbb{Q}$. -/
theorem linearIndependent_two_mul_cos_pi_div_two_pow_fin {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent ℚ
      (fun j : Fin (2 ^ (k - 1)) ↦
        2 * Real.cos ((j.val : ℝ) * Real.pi / (2 ^ k : ℝ))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set N := 2 ^ k
  have hN_pos : 0 < N := by positivity
  have h_half : 2 * 2 ^ (k - 1) = N := by
    dsimp [N]
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ']
  set ζ : ℂ := Complex.exp (Real.pi * Complex.I / (N : ℂ))
  have hζ_eq : ζ = Complex.exp (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ)) := by
    dsimp [ζ]
    congr 1
    push_cast
    ring
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic (2 * N) ℚ := by
    rw [hζ_eq]
    exact minpoly_exp_two_pi_I_div (by positivity)
  have hdeg_min : (minpoly ℚ ζ).natDegree = N := by
    rw [hmin, Polynomial.natDegree_cyclotomic]
    have h2N : 2 * N = 2 ^ (k + 1) := by dsimp [N]; ring
    rw [h2N, Nat.totient_prime_pow_succ Nat.prime_two k]
    simp [N]
  let a : ℕ → ℚ := fun t ↦
    if ht0 : t = 0 then 2 * c ⟨0, by positivity⟩
    else if ht1 : t < 2 ^ (k - 1) then c ⟨t, ht1⟩
    else if ht2 : 2 ^ (k - 1) < t ∧ t < N then -c ⟨N - t, by omega⟩
    else 0
  let P : ℚ[X] := ∑ t ∈ Finset.range N, monomial t (a t)
  have hP_aeval : aeval ζ P = 0 := by
    dsimp [P]
    rw [map_sum]
    simp only [aeval_monomial, eq_ratCast]
    have hc_C : ∑ j : Fin (2 ^ (k - 1)),
        (c j : ℂ) * ((2 * Real.cos ((j.val : ℝ) * Real.pi / (N : ℝ)) : ℝ) : ℂ) = 0 := by
      have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hc
      rw [Complex.ofReal_sum, Complex.ofReal_zero] at hcast
      rw [← hcast]
      have hN_cast : (N : ℝ) = (2 : ℝ) ^ k := by simp [N]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hN_cast, Rat.smul_def, Complex.ofReal_mul (c j : ℝ), Complex.ofReal_ratCast]
    rw [← hc_C]
    let term : Fin (2 ^ (k - 1)) → ℕ → ℂ := fun j t ↦
      if j.val = 0 then (if t = 0 then (2 * c j : ℚ) * ζ ^ t else 0)
      else (if t = j.val then (c j : ℂ) * ζ ^ t
            else if t = N - j.val then -(c j : ℂ) * ζ ^ t else 0)
    have h_col : ∀ t ∈ Finset.range N,
        (a t : ℂ) * ζ ^ t = ∑ j : Fin (2 ^ (k - 1)), term j t := by
      intro t ht
      rw [Finset.mem_range] at ht
      by_cases ht0 : t = 0
      · subst ht0
        rw [Finset.sum_eq_single ⟨0, by positivity⟩]
        · simp [a, term]
        · intro j _ hj0
          have hj_ne : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hN_ne : (0 : ℕ) ≠ N - j.val := by
            have := j.isLt
            omega
          simp only [term, hj_ne, hj_ne.symm, hN_ne, ↓reduceIte]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · by_cases ht1 : t < 2 ^ (k - 1)
        · rw [Finset.sum_eq_single ⟨t, ht1⟩]
          · simp [a, term, ht0, ht1]
          · intro j _ hjt
            by_cases hj0 : j.val = 0
            · simp only [term, hj0, ht0, ↓reduceIte]
            · have hne1 : t ≠ j.val := fun h ↦ hjt (Fin.ext h.symm)
              have hne2 : t ≠ N - j.val := by
                have := j.isLt
                omega
              simp only [term, hj0, hne1, hne2, ↓reduceIte]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · by_cases ht2 : 2 ^ (k - 1) < t
          · have htN : 2 ^ (k - 1) < t ∧ t < N := ⟨ht2, ht⟩
            rw [Finset.sum_eq_single ⟨N - t, by omega⟩]
            · have hsub_ne0 : N - t ≠ 0 := by omega
              have hne_self : t ≠ N - t := by omega
              have hsub_sub : t = N - (N - t) := by omega
              simp [a, term, ht0, ht1, htN, hsub_ne0, hne_self, ← hsub_sub]
            · intro j _ hjt
              by_cases hj0 : j.val = 0
              · simp only [term, hj0, ht0, ↓reduceIte]
              · have hne1 : t ≠ j.val := by
                  have := j.isLt
                  omega
                have hne2 : t ≠ N - j.val := by
                  intro heq
                  apply hjt
                  apply Fin.ext
                  dsimp
                  omega
                simp only [term, hj0, hne1, hne2, ↓reduceIte]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · have ht_mid : t = 2 ^ (k - 1) := by omega
            subst ht_mid
            have ha_zero : a (2 ^ (k - 1)) = 0 := by simp [a]
            rw [ha_zero, Rat.cast_zero, zero_mul]
            symm
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hj0 : j.val = 0
            · simp only [term, hj0, ht0, ↓reduceIte]
            · have hne1 : 2 ^ (k - 1) ≠ j.val := by have := j.isLt; omega
              have hne2 : 2 ^ (k - 1) ≠ N - j.val := by have := j.isLt; omega
              simp only [term, hj0, hne1, hne2, ↓reduceIte]
    rw [Finset.sum_congr rfl h_col, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj0 : j.val = 0
    · rw [Finset.sum_eq_single 0]
      · simp only [term, hj0, ↓reduceIte, pow_zero, mul_one, Rat.cast_mul, Rat.cast_ofNat,
          Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, Complex.ofReal_ofNat]
        ring
      · intro t _ ht0; simp only [term, hj0, ht0, ↓reduceIte]
      · intro h0; exact absurd (Finset.mem_range.mpr hN_pos) h0
    · have hj_lt : j.val < N := by have := j.isLt; omega
      have hNj_lt : N - j.val < N := by omega
      have hne_pair : j.val ≠ N - j.val := by have := j.isLt; omega
      have hpair_sub : ({j.val, N - j.val} : Finset ℕ) ⊆ Finset.range N := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact Finset.mem_range.mpr ‹_›
      rw [← Finset.sum_subset hpair_sub]
      · rw [Finset.sum_pair hne_pair]
        simp only [term, hj0, ↓reduceIte, hne_pair.symm]
        rw [two_mul_cos_nat_mul_pi_div_coe hN_pos hj_lt.le]
        dsimp [ζ]
        ring
      · intro t _ ht_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht_not
        simp only [term, hj0, ht_not.1, ht_not.2, ↓reduceIte]
  have hP_zero : P = 0 := by
    by_contra hP_ne
    have hdvd : minpoly ℚ ζ ∣ P := minpoly.dvd ℚ ζ hP_aeval
    have hdeg_le : (minpoly ℚ ζ).natDegree ≤ P.natDegree := natDegree_le_of_dvd hdvd hP_ne
    have hP_lt : P.natDegree < N := by
      refine (natDegree_lt_iff_degree_lt hP_ne).mpr ?_
      refine (degree_lt_iff_coeff_zero P N).mpr fun m hm ↦ ?_
      simp only [P, finsetSum_coeff, coeff_monomial]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      have hne : t ≠ m := by omega
      simp [hne]
    omega
  intro j
  have hcoeff : P.coeff j.val = 0 := by rw [hP_zero, coeff_zero]
  have hj_lt_N : j.val < N := by have := j.isLt; omega
  have hcoeff_eq : P.coeff j.val = a j.val := by
    simp only [P, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j.val]
    · simp
    · intro t _ htj; simp [htj]
    · intro hmem; exact absurd (Finset.mem_range.mpr hj_lt_N) hmem
  rw [hcoeff_eq] at hcoeff
  by_cases hj0 : j.val = 0
  · have hj_eq : j = ⟨0, by positivity⟩ := Fin.ext hj0
    subst hj_eq
    simp only [a, ↓reduceDIte] at hcoeff
    linarith
  · simp only [a, hj0, j.isLt, ↓reduceDIte] at hcoeff
    exact hcoeff

/-- **Dyadic cosine linear independence** (positive indices): for every $k \ge 1$, the family
$\{2\cos(j\pi / 2^k) : 1 \le j < 2^{k-1}\}$ is linearly independent over $\mathbb{Q}$. -/
theorem linearIndependent_two_mul_cos_pi_div_two_pow {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent ℚ
      (fun j : {j : ℕ // 1 ≤ j ∧ j < 2 ^ (k - 1)} ↦
        2 * Real.cos ((j.val : ℝ) * Real.pi / (2 ^ k : ℝ))) := by
  let emb : {j : ℕ // 1 ≤ j ∧ j < 2 ^ (k - 1)} → Fin (2 ^ (k - 1)) :=
    fun j ↦ ⟨j.val, j.property.2⟩
  have hemb : Function.Injective emb := fun x y h ↦ Subtype.ext (congrArg Fin.val h)
  exact (linearIndependent_two_mul_cos_pi_div_two_pow_fin hk).comp emb hemb

/-- **Linear independence of $2^m p$-cyclotomic cosines at non-multiples of $p$**: for every
$m \in \mathbb{N}$ and odd prime $p$, the family
$\{2\cos(j\pi / (2^m p)) : 1 \le j,\, 2j < 2^m p,\, p \nmid j\}$ is linearly independent over
$\mathbb{Q}$. -/
theorem linearIndependent_two_mul_cos_not_dvd_two_pow_mul_prime (m : ℕ) {p : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) :
    LinearIndependent ℚ
      (fun j : {j : ℕ // 1 ≤ j ∧ 2 * j < 2 ^ m * p ∧ ¬ p ∣ j} ↦
        2 * Real.cos ((j.val : ℝ) * Real.pi / ((2 ^ m * p : ℕ) : ℝ))) := by
  classical
  set M := 2 ^ m * p
  let E := {j : ℕ // 1 ≤ j ∧ 2 * j < M ∧ ¬ p ∣ j}
  have hE_fin : Finite E := Finite.of_injective
    (fun j : E ↦ (⟨j.val, by have := j.property.2.1; omega⟩ : Fin M))
    (fun x y h ↦ Subtype.ext (congrArg Fin.val h))
  obtain ⟨_⟩ := nonempty_fintype E
  change LinearIndependent ℚ (fun j : E ↦ 2 * Real.cos ((j.val : ℝ) * Real.pi / (M : ℝ)))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hp2 : 2 ≤ p := hp.two_le
  have hM_pos : 0 < M := Nat.mul_pos (by positivity) hp.pos
  set ω : ℂ := Complex.exp (Real.pi * Complex.I / (M : ℂ))
  have hω_eq : ω = Complex.exp (2 * Real.pi * Complex.I / ((2 * M : ℕ) : ℂ)) := by
    dsimp [ω]
    congr 1
    push_cast
    ring
  have hω : IsPrimitiveRoot ω (2 * M) := by
    rw [hω_eq]
    exact Complex.isPrimitiveRoot_exp (2 * M) (by positivity)
  have hmin : minpoly ℚ ω = Polynomial.cyclotomic (2 * M) ℚ := by
    rw [hω_eq]
    exact minpoly_exp_two_pi_I_div (by positivity)
  have hdeg_min : (minpoly ℚ ω).natDegree = 2 ^ m * (p - 1) := by
    rw [hmin, Polynomial.natDegree_cyclotomic]
    have h2M : 2 * M = 2 ^ (m + 1) * p := by dsimp [M]; ring
    have hcop : Nat.Coprime (2 ^ (m + 1)) p :=
      (Nat.coprime_two_left.mpr hp_odd).pow_left (m + 1)
    rw [h2M, Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two m,
      Nat.totient_prime hp]
    simp
  let Φ : ℚ[X] := ∑ r ∈ Finset.range p, monomial (2 ^ m * r) ((-1 : ℚ) ^ r)
  have hΦ_coeff_hi : ∀ t : ℕ, 2 ^ m * (p - 1) < t → Φ.coeff t = 0 := by
    intro t ht
    simp only [Φ, finsetSum_coeff, coeff_monomial_apply]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hle : 2 ^ m * r ≤ 2 ^ m * (p - 1) := Nat.mul_le_mul_left _ (by omega)
    have hne : t ≠ 2 ^ m * r := by omega
    simp [hne]
  have hΦ_coeff_top : Φ.coeff (2 ^ m * (p - 1)) = 1 := by
    simp only [Φ, finsetSum_coeff, coeff_monomial_apply]
    rw [Finset.sum_eq_single (p - 1)]
    · simp only [↓reduceIte]
      have heven : Even (p - 1) := by
        obtain ⟨u, rfl⟩ := hp_odd
        exact ⟨u, by omega⟩
      exact heven.neg_one_pow
    · intro r hr hne
      have hmul_ne : 2 ^ m * (p - 1) ≠ 2 ^ m * r :=
        fun h ↦ hne (Nat.eq_of_mul_eq_mul_left (by positivity) h.symm)
      simp [hmul_ne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hΦ_deg : Φ.natDegree = 2 ^ m * (p - 1) :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr hΦ_coeff_hi)
      (by rw [hΦ_coeff_top]; exact one_ne_zero)
  have hΦ_monic : Φ.Monic := by
    rw [Monic, leadingCoeff, hΦ_deg, hΦ_coeff_top]
  have hΦ_aeval : aeval ω Φ = 0 := by
    dsimp [Φ]
    rw [map_sum]
    simp only [aeval_monomial, eq_ratCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
    have hgeom_eq :
        (∑ r ∈ Finset.range p, ((-1 : ℂ) ^ r * ω ^ (2 ^ m * r))) * (-ω ^ (2 ^ m) - 1) = 0 := by
      have h_rw : (∑ r ∈ Finset.range p, ((-1 : ℂ) ^ r * ω ^ (2 ^ m * r))) =
          ∑ r ∈ Finset.range p, (-ω ^ (2 ^ m)) ^ r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [pow_mul, ← mul_pow, neg_one_mul]
      rw [h_rw, geom_sum_mul, hp_odd.neg_pow, ← pow_mul]
      have hmul_eq : 2 ^ m * p = M := rfl
      rw [hmul_eq, exp_pi_I_div_pow_eq_neg_one hM_pos]
      ring
    have h_ne : -ω ^ (2 ^ m) - 1 ≠ 0 := by
      intro h0
      have hneg1 : ω ^ (2 ^ m) = -1 := by linear_combination -h0
      have hsq : ω ^ (2 * 2 ^ m) = 1 := by
        calc ω ^ (2 * 2 ^ m) = (ω ^ (2 ^ m)) ^ 2 := by rw [← pow_mul, mul_comm]
          _ = (-1) ^ 2 := by rw [hneg1]
          _ = 1 := by norm_num
      have hdvd : 2 * M ∣ 2 * 2 ^ m := hω.dvd_of_pow_eq_one _ hsq
      have hle : 2 * M ≤ 2 * 2 ^ m := Nat.le_of_dvd (by positivity) hdvd
      have hM_ge : 2 * 2 ^ m * 2 ≤ 2 * M := by
        dsimp [M]
        calc 2 * 2 ^ m * 2 = 2 * (2 ^ m * 2) := by ring
          _ ≤ 2 * (2 ^ m * p) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hp2)
      have : 0 < 2 ^ m := by positivity
      omega
    exact (mul_eq_zero.mp hgeom_eq).resolve_right h_ne
  have hmin_eq_Φ : minpoly ℚ ω = Φ := by
    have hdvd : minpoly ℚ ω ∣ Φ := minpoly.dvd ℚ ω hΦ_aeval
    have hω_int : IsIntegral ℚ ω := ⟨Φ, hΦ_monic, hΦ_aeval⟩
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hω_int) hΦ_monic hdvd
      (by rw [hΦ_deg, hdeg_min])).symm
  let P : ℚ[X] := ∑ j : E, C (c j) * (monomial j.val 1 - monomial (M - j.val) 1)
  have hP_aeval : aeval ω P = 0 := by
    dsimp [P]
    rw [map_sum]
    have hc_C : ∑ j : E,
        (c j : ℂ) * ((2 * Real.cos ((j.val : ℝ) * Real.pi / (M : ℝ)) : ℝ) : ℂ) = 0 := by
      have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hc
      rw [Complex.ofReal_sum, Complex.ofReal_zero] at hcast
      rw [← hcast]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Rat.smul_def, Complex.ofReal_mul (c j : ℝ), Complex.ofReal_ratCast]
    rw [← hc_C]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_sub, aeval_C, eq_ratCast, aeval_monomial, map_one, one_mul]
    have hj_le : j.val ≤ M := by have := j.property.2.1; omega
    rw [two_mul_cos_nat_mul_pi_div_coe hM_pos hj_le]
  have hP_hi : ∀ t : ℕ, M ≤ t → P.coeff t = 0 := by
    intro t ht
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_sub, coeff_monomial]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj1 : j.val ≠ t := by have := j.property.2.1; omega
    have hj2 : M - j.val ≠ t := by have := j.property.1; omega
    simp [hj1, hj2]
  have hP_dvd_zero : ∀ t : ℕ, p ∣ t → P.coeff t = 0 := by
    intro t hpt
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_sub, coeff_monomial]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj1 : j.val ≠ t := fun h ↦ j.property.2.2 (h ▸ hpt)
    have hj2 : M - j.val ≠ t := by
      intro h
      apply j.property.2.2
      have hsub : j.val = M - t := by
        have := j.property.2.1
        omega
      rw [hsub]
      exact Nat.dvd_sub (dvd_mul_left p (2 ^ m)) hpt
    simp [hj1, hj2]
  have hdvd_Φ : Φ ∣ P := by
    rw [← hmin_eq_Φ]
    exact minpoly.dvd ℚ ω hP_aeval
  obtain ⟨Q, hPQ⟩ := hdvd_Φ
  have hQ_hi : ∀ s : ℕ, 2 ^ m ≤ s → Q.coeff s = 0 := by
    by_cases hQ0 : Q = 0
    · intro s _; simp [hQ0]
    · intro s hs
      have hP_ne : P ≠ 0 := by
        rw [hPQ]
        exact mul_ne_zero hΦ_monic.ne_zero hQ0
      have hP_deg_lt : P.natDegree < M := by
        refine (natDegree_lt_iff_degree_lt hP_ne).mpr ?_
        exact (degree_lt_iff_coeff_zero P M).mpr hP_hi
      have hdeg_add : P.natDegree = Φ.natDegree + Q.natDegree := by
        rw [hPQ, Polynomial.natDegree_mul hΦ_monic.ne_zero hQ0]
      have hQ_lt : Q.natDegree < 2 ^ m := by
        rw [hΦ_deg] at hdeg_add
        have hM_split : M = 2 ^ m * (p - 1) + 2 ^ m := by
          dsimp [M]
          cases p with
          | zero => omega
          | succ p' => simp [mul_add]
        omega
      exact coeff_eq_zero_of_natDegree_lt (hQ_lt.trans_le hs)
  have hQ_eq_sum : Q = ∑ s ∈ Finset.range (2 ^ m), monomial s (Q.coeff s) := by
    ext s
    simp only [finsetSum_coeff, coeff_monomial_apply]
    by_cases hs : s < 2 ^ m
    · rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hne; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_range.mpr hs) hmem
    · rw [hQ_hi s (by omega)]
      symm
      refine Finset.sum_eq_zero fun s' hs' ↦ ?_
      rw [Finset.mem_range] at hs'
      have hne : s ≠ s' := by omega
      simp [hne]
  have hP_coeff_prod : ∀ s < 2 ^ m, ∀ r < p,
      P.coeff (s + 2 ^ m * r) = (-1 : ℚ) ^ r * Q.coeff s := by
    intro s hs r hr
    rw [hPQ, hQ_eq_sum]
    dsimp [Φ]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, monomial_mul_monomial, finsetSum_coeff, coeff_monomial_apply]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · rw [add_comm (2 ^ m * r) s]
        simp [hs]
      · intro s' _ hne
        have hsum_ne : s + 2 ^ m * r ≠ 2 ^ m * r + s' := by omega
        simp [hsum_ne]
      · intro hmem; exact absurd (Finset.mem_range.mpr hs) hmem
    · intro r' hr' hne_r
      rw [Finset.mem_range] at hr'
      refine Finset.sum_eq_zero fun s' hs' ↦ ?_
      rw [Finset.mem_range] at hs'
      have hsum_ne : s + 2 ^ m * r ≠ 2 ^ m * r' + s' := by
        intro heq
        rcases lt_or_gt_of_ne hne_r with hlt | hgt
        · have h1 : 2 ^ m * (r' + 1) ≤ 2 ^ m * r := Nat.mul_le_mul_left _ hlt
          have h2 : 2 ^ m * r' + s' < 2 ^ m * (r' + 1) := by rw [mul_add, mul_one]; omega
          omega
        · have h1 : 2 ^ m * (r + 1) ≤ 2 ^ m * r' := Nat.mul_le_mul_left _ hgt
          have h2 : 2 ^ m * r + s < 2 ^ m * (r + 1) := by rw [mul_add, mul_one]; omega
          omega
      simp [hsum_ne]
    · intro hmem; exact absurd (Finset.mem_range.mpr hr) hmem
  have hQ_coeff_zero : ∀ s < 2 ^ m, Q.coeff s = 0 := by
    have : Fact p.Prime := ⟨hp⟩
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
      obtain ⟨u, rfl⟩ := hp_odd
      omega
    intro s hs
    let u : ZMod p := -(s : ZMod p) * (((2 ^ m : ℕ) : ZMod p))⁻¹
    let r₀ : ℕ := u.val
    have hr₀_lt : r₀ < p := u.val_lt
    have hdvd_t₀ : p ∣ s + 2 ^ m * r₀ := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      have hr₀_cast : (r₀ : ZMod p) = u := ZMod.natCast_zmod_val u
      rw [hr₀_cast]
      dsimp [u]
      have hmul : ((2 : ZMod p) ^ m) * (((2 ^ m : ℕ) : ZMod p))⁻¹ = 1 := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact mul_inv_cancel₀ (pow_ne_zero m h2_ne)
      calc (s : ZMod p) + (2 : ZMod p) ^ m * (-(s : ZMod p) * (((2 ^ m : ℕ) : ZMod p))⁻¹)
        _ = (s : ZMod p) - (s : ZMod p) * ((2 : ZMod p) ^ m * (((2 ^ m : ℕ) : ZMod p))⁻¹) := by
          ring
        _ = (s : ZMod p) - (s : ZMod p) * 1 := by rw [hmul]
        _ = 0 := by ring
    have h0 := hP_dvd_zero (s + 2 ^ m * r₀) hdvd_t₀
    rw [hP_coeff_prod s hs r₀ hr₀_lt] at h0
    have hsign_ne : (-1 : ℚ) ^ r₀ ≠ 0 := pow_ne_zero r₀ (by norm_num)
    exact (mul_eq_zero.mp h0).resolve_left hsign_ne
  have hQ_zero : Q = 0 := by
    rw [hQ_eq_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [hQ_coeff_zero s (Finset.mem_range.mp hs), monomial_zero_right]
  have hP_zero : P = 0 := by rw [hPQ, hQ_zero, mul_zero]
  intro j
  have hcoeff0 : P.coeff j.val = 0 := by rw [hP_zero, coeff_zero]
  have hcoeff_j : P.coeff j.val = c j := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_sub, coeff_monomial]
    rw [Finset.sum_eq_single j]
    · have hne_opp : M - j.val ≠ j.val := by have := j.property.2.1; omega
      simp [hne_opp]
    · intro j' _ hne_j
      have hne1 : j'.val ≠ j.val := fun h ↦ hne_j (Subtype.ext h)
      have hne2 : M - j'.val ≠ j.val := by
        have := j.property.2.1
        have := j'.property.2.1
        omega
      simp [hne1, hne2]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  exact hcoeff_j.symm.trans hcoeff0

/-- **Odd-prime cosine linear independence**: for every odd prime $p$, the family
$\{2\cos(j\pi / p) : 1 \le j \le (p - 1)/2\}$ is linearly independent over $\mathbb{Q}$. -/
theorem linearIndependent_two_mul_cos_pi_div_odd_prime {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) :
    LinearIndependent ℚ
      (fun j : {j : ℕ // 1 ≤ j ∧ j ≤ (p - 1) / 2} ↦
        2 * Real.cos ((j.val : ℝ) * Real.pi / (p : ℝ))) := by
  let emb : {j : ℕ // 1 ≤ j ∧ j ≤ (p - 1) / 2} →
      {j : ℕ // 1 ≤ j ∧ 2 * j < 2 ^ 0 * p ∧ ¬ p ∣ j} :=
    fun j ↦ ⟨j.val, j.property.1, by
      obtain ⟨u, rfl⟩ := hp_odd
      have := j.property.2
      omega, fun hdvd ↦ by
      have hle := Nat.le_of_dvd j.property.1 hdvd
      have := j.property.2
      have := hp.two_le
      omega⟩
  have hemb : Function.Injective emb := fun x y h ↦ Subtype.ext (congrArg (·.val) h)
  have hli := (linearIndependent_two_mul_cos_not_dvd_two_pow_mul_prime 0 hp hp_odd).comp emb hemb
  have h_eq :
      (fun j : {j : ℕ // 1 ≤ j ∧ j ≤ (p - 1) / 2} ↦
        2 * Real.cos ((j.val : ℝ) * Real.pi / (p : ℝ))) =
      ((fun j : {j : ℕ // 1 ≤ j ∧ 2 * j < 2 ^ 0 * p ∧ ¬ p ∣ j} ↦
        2 * Real.cos ((j.val : ℝ) * Real.pi / ((2 ^ 0 * p : ℕ) : ℝ))) ∘ emb) := by
    ext j
    simp [emb]
  rw [h_eq]
  exact hli

/-- **Even-index cosine linear independence for $N = 2^k p$** (half-index form): for $k \ge 1$ and
odd prime $p$, the family $\{2\cos(2j'\pi / (2^k p)) : 1 \le j',\, 2j' < 2^{k-1} p,\, p \nmid j'\}$
is linearly independent over $\mathbb{Q}$. -/
theorem linearIndependent_two_mul_cos_even_not_dvd_two_pow_mul_prime {k p : ℕ}
    (hk : 1 ≤ k) (hp : p.Prime) (hp_odd : Odd p) :
    LinearIndependent ℚ
      (fun j' : {j' : ℕ // 1 ≤ j' ∧ 2 * j' < 2 ^ (k - 1) * p ∧ ¬ p ∣ j'} ↦
        2 * Real.cos ((2 * j'.val : ℝ) * Real.pi / ((2 ^ k * p : ℕ) : ℝ))) := by
  have hli := linearIndependent_two_mul_cos_not_dvd_two_pow_mul_prime (k - 1) hp hp_odd
  have h_eq :
      (fun j' : {j' : ℕ // 1 ≤ j' ∧ 2 * j' < 2 ^ (k - 1) * p ∧ ¬ p ∣ j'} ↦
        2 * Real.cos ((2 * j'.val : ℝ) * Real.pi / ((2 ^ k * p : ℕ) : ℝ))) =
      (fun j' : {j' : ℕ // 1 ≤ j' ∧ 2 * j' < 2 ^ (k - 1) * p ∧ ¬ p ∣ j'} ↦
        2 * Real.cos ((j'.val : ℝ) * Real.pi / ((2 ^ (k - 1) * p : ℕ) : ℝ))) := by
    ext j'
    congr 2
    have hpow : (2 ^ k : ℕ) = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ']
    rw [hpow]
    push_cast
    ring
  rw [h_eq]
  exact hli

/-- **Even-index cosine linear independence for $N = 2^k p$** (direct even-subtype form): for
$k \ge 1$ and odd prime $p$, the family
$\{2\cos(j\pi / (2^k p)) : 1 \le j \le (2^k p)/2,\, 2 \mid j,\, 2p \nmid j\}$ is linearly
independent over $\mathbb{Q}$. -/
theorem linearIndependent_two_mul_cos_even_subtype_two_pow_mul_prime {k p : ℕ}
    (hk : 1 ≤ k) (hp : p.Prime) (hp_odd : Odd p) :
    LinearIndependent ℚ
      (fun j : {j : ℕ // 1 ≤ j ∧ j ≤ (2 ^ k * p) / 2 ∧ Even j ∧ ¬ (2 * p) ∣ j} ↦
        2 * Real.cos ((j.val : ℝ) * Real.pi / ((2 ^ k * p : ℕ) : ℝ))) := by
  have h_half : (2 ^ k * p) / 2 = 2 ^ (k - 1) * p := by
    cases k with
    | zero => omega
    | succ k' =>
      have : 2 ^ (k' + 1) * p = 2 * (2 ^ k' * p) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
      simp
  let emb : {j : ℕ // 1 ≤ j ∧ j ≤ (2 ^ k * p) / 2 ∧ Even j ∧ ¬ (2 * p) ∣ j} →
      {j' : ℕ // 1 ≤ j' ∧ 2 * j' < 2 ^ (k - 1) * p ∧ ¬ p ∣ j'} := fun j ↦
    ⟨j.val / 2, by
      obtain ⟨r, hr⟩ := j.property.2.2.1
      have := j.property.1
      omega, by
      obtain ⟨r, hr⟩ := j.property.2.2.1
      have hj_le : j.val ≤ 2 ^ (k - 1) * p := h_half ▸ j.property.2.1
      have hdiv2 : 2 * (j.val / 2) = j.val := by omega
      rw [hdiv2]
      by_contra hge
      have heq : j.val = 2 ^ (k - 1) * p := by omega
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp only [Nat.sub_self, pow_zero, one_mul] at heq
        obtain ⟨u, hu⟩ := hp_odd
        omega
      · apply j.property.2.2.2
        rw [heq]
        have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
          cases k with
          | zero => omega
          | succ k' =>
            cases k' with
            | zero => omega
            | succ k'' => simp [pow_succ']
        rw [hpow]
        exact ⟨2 ^ (k - 2), by ring⟩, fun hdvd ↦ by
      apply j.property.2.2.2
      obtain ⟨r, hr⟩ := j.property.2.2.1
      have hdiv2 : 2 * (j.val / 2) = j.val := by omega
      rw [← hdiv2]
      exact Nat.mul_dvd_mul_left 2 hdvd⟩
  have hemb : Function.Injective emb := by
    intro x y h
    have hval : (emb x).val = (emb y).val := congrArg (·.val) h
    dsimp [emb] at hval
    obtain ⟨rx, hrx⟩ := x.property.2.2.1
    obtain ⟨ry, hry⟩ := y.property.2.2.1
    apply Subtype.ext
    omega
  have hli :=
    (linearIndependent_two_mul_cos_even_not_dvd_two_pow_mul_prime hk hp hp_odd).comp emb hemb
  have h_eq :
      (fun j : {j : ℕ // 1 ≤ j ∧ j ≤ (2 ^ k * p) / 2 ∧ Even j ∧ ¬ (2 * p) ∣ j} ↦
        2 * Real.cos ((j.val : ℝ) * Real.pi / ((2 ^ k * p : ℕ) : ℝ))) =
      ((fun j' : {j' : ℕ // 1 ≤ j' ∧ 2 * j' < 2 ^ (k - 1) * p ∧ ¬ p ∣ j'} ↦
        2 * Real.cos ((2 * j'.val : ℝ) * Real.pi / ((2 ^ k * p : ℕ) : ℝ))) ∘ emb) := by
    ext j
    dsimp [emb]
    obtain ⟨r, hr⟩ := j.property.2.2.1
    have hdiv2 : 2 * (j.val / 2) = j.val := by omega
    have hcast : (2 * ((j.val / 2 : ℕ) : ℝ)) = (j.val : ℝ) := by exact_mod_cast hdiv2
    rw [hcast]
  rw [h_eq]
  exact hli

/-- **Galois parity-splitting theorem for even denominators**: for any positive even integer $N$,
any finite sets $S_{\mathrm{even}}, S_{\mathrm{odd}} \subseteq \mathbb{N}$ of even and odd indices
respectively, and any rational weights $c_{\mathrm{even}}, c_{\mathrm{odd}} : \mathbb{N} \to
\mathbb{Q}$, if the combined sum of $2\cos(j\pi / N)$ over $S_{\mathrm{even}}$ and
$S_{\mathrm{odd}}$ vanishes, then the even sum and the odd sum vanish individually. -/
theorem sum_even_and_odd_two_mul_cos_pi_div_eq_zero_of_even {N : ℕ} (hN : 0 < N)
    (heven : Even N) {S_even S_odd : Finset ℕ}
    (h_even : ∀ j ∈ S_even, Even j) (h_odd : ∀ j ∈ S_odd, Odd j)
    (c_even c_odd : ℕ → ℚ)
    (hsum : ∑ j ∈ S_even, (c_even j : ℝ) * (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) +
        ∑ j ∈ S_odd, (c_odd j : ℝ) * (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) = 0) :
    (∑ j ∈ S_even, (c_even j : ℝ) * (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) = 0) ∧
      (∑ j ∈ S_odd, (c_odd j : ℝ) * (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))) = 0) := by
  have h2N_pos : 0 < 2 * N := by omega
  have : NeZero (2 * N) := ⟨h2N_pos.ne'⟩
  set ζ : ℂ := Complex.exp (Real.pi * Complex.I / (N : ℂ))
  have hζ_eq : ζ = Complex.exp (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℂ)) := by
    dsimp [ζ]
    congr 1
    push_cast
    ring
  have hζ : IsPrimitiveRoot ζ (2 * N) := by
    rw [hζ_eq]
    exact Complex.isPrimitiveRoot_exp (2 * N) h2N_pos.ne'
  have hcop : Nat.Coprime (1 + N) (2 * N) := by
    have hcop2 : Nat.Coprime (1 + N) 2 := by
      rw [Nat.coprime_two_right]
      obtain ⟨r, rfl⟩ := heven
      exact ⟨r, by ring⟩
    have hcopN : Nat.Coprime (1 + N) N := by simp
    exact hcop2.mul_right hcopN
  have hneg_pow : ζ ^ (1 + N) = -ζ := by
    rw [pow_add, pow_one, exp_pi_I_div_pow_eq_neg_one hN]
    ring
  have hnegζ : IsPrimitiveRoot (-ζ) (2 * N) := by
    rw [← hneg_pow]
    exact hζ.pow_of_coprime (1 + N) hcop
  let K : IntermediateField ℚ ℂ := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {2 * N} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let ζK : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζK : IsPrimitiveRoot ζK (2 * N) := hζ.of_map_of_injective K.val.injective
  obtain ⟨τ, hτ, _⟩ := hζK.existsUnique_algHom_apply_eq
    (Polynomial.cyclotomic.irreducible_rat h2N_pos) hnegζ
  let cosK : ℕ → K := fun j ↦ ζK ^ j + (ζK⁻¹) ^ j
  have hcosK_val : ∀ j : ℕ,
      (cosK j : ℂ) = ((2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ)) : ℝ) : ℂ) := fun j ↦ by
    rw [ofReal_two_mul_cos_eq_exp_add_inv]
    have hpow : Complex.exp ((((j : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) = ζ ^ j := by
      dsimp [ζ]
      rw [← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hpow, ← inv_pow]
    simp [cosK, ζK]
  have hτ_cosK : ∀ j : ℕ, τ (cosK j) = (-1 : ℂ) ^ j * (cosK j : ℂ) := by
    intro j
    dsimp [cosK]
    rw [map_add, map_pow, map_pow, map_inv₀, hτ]
    have h1 : (-ζ) ^ j = (-1 : ℂ) ^ j * ζ ^ j := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have h2 : ((-ζ)⁻¹) ^ j = (-1 : ℂ) ^ j * (ζ⁻¹) ^ j := by
      rw [inv_neg, neg_eq_neg_one_mul, mul_pow]
    rw [h1, h2]
    ring
  let E_K : K := ∑ j ∈ S_even, algebraMap ℚ K (c_even j) * cosK j
  let O_K : K := ∑ j ∈ S_odd, algebraMap ℚ K (c_odd j) * cosK j
  set E_R : ℝ := ∑ j ∈ S_even, (c_even j : ℝ) * (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ)))
  set O_R : ℝ := ∑ j ∈ S_odd, (c_odd j : ℝ) * (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ)))
  have hE_val : (E_K : ℂ) = (E_R : ℂ) := by
    change K.val (∑ j ∈ S_even, algebraMap ℚ K (c_even j) * cosK j) =
      Complex.ofReal (∑ j ∈ S_even,
        (c_even j : ℝ) * (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))))
    rw [map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, AlgHom.commutes, eq_ratCast, Complex.ofReal_mul (c_even j : ℝ),
      Complex.ofReal_ratCast]
    exact congrArg ((c_even j : ℂ) * ·) (hcosK_val j)
  have hO_val : (O_K : ℂ) = (O_R : ℂ) := by
    change K.val (∑ j ∈ S_odd, algebraMap ℚ K (c_odd j) * cosK j) =
      Complex.ofReal (∑ j ∈ S_odd,
        (c_odd j : ℝ) * (2 * Real.cos ((j : ℝ) * Real.pi / (N : ℝ))))
    rw [map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, AlgHom.commutes, eq_ratCast, Complex.ofReal_mul (c_odd j : ℝ),
      Complex.ofReal_ratCast]
    exact congrArg ((c_odd j : ℂ) * ·) (hcosK_val j)
  have hEO_zero : E_K + O_K = 0 := by
    apply Subtype.ext
    change (E_K : ℂ) + (O_K : ℂ) = 0
    rw [hE_val, hO_val, ← Complex.ofReal_add, hsum, Complex.ofReal_zero]
  have hτ_E : τ E_K = (E_R : ℂ) := by
    rw [← hE_val]
    dsimp [E_K]
    rw [map_sum]
    push_cast
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_mul, AlgHom.commutes, eq_ratCast, hτ_cosK j, (h_even j hj).neg_one_pow, one_mul]
  have hτ_O : τ O_K = -(O_R : ℂ) := by
    rw [← hO_val]
    dsimp [O_K]
    rw [map_sum]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_mul, AlgHom.commutes, eq_ratCast, hτ_cosK j, (h_odd j hj).neg_one_pow]
    ring
  have hτ_sum : (E_R : ℂ) - (O_R : ℂ) = 0 := by
    have h0 := congrArg τ hEO_zero
    rw [map_add, map_zero, hτ_E, hτ_O, ← sub_eq_add_neg] at h0
    exact h0
  have hsub_R : E_R - O_R = 0 :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_sub] using hτ_sum)
  constructor <;> linarith

/-- **Galois parity-splitting theorem for $N = 2^k p$**: for $k \ge 1$, $p \ge 1$, finite sets
$S_{\mathrm{even}}, S_{\mathrm{odd}} \subseteq \mathbb{N}$ of even and odd indices, and rational
weights $c : \mathbb{N} \to \mathbb{Q}$, if the sum of $c_j \cdot 2\cos(j\pi / (2^k p))$ over
$S_{\mathrm{even}}$ plus that over $S_{\mathrm{odd}}$ equals $0$, then both sums vanish
separately. -/
theorem sum_even_and_odd_two_mul_cos_pi_div_two_pow_mul_prime_eq_zero {k p : ℕ}
    (hk : 1 ≤ k) (hp : 0 < p) {S_even S_odd : Finset ℕ}
    (h_even : ∀ j ∈ S_even, Even j) (h_odd : ∀ j ∈ S_odd, Odd j)
    (c : ℕ → ℚ)
    (hsum : ∑ j ∈ S_even,
          (c j : ℝ) * (2 * Real.cos ((j : ℝ) * Real.pi / ((2 ^ k * p : ℕ) : ℝ))) +
        ∑ j ∈ S_odd,
          (c j : ℝ) * (2 * Real.cos ((j : ℝ) * Real.pi / ((2 ^ k * p : ℕ) : ℝ))) = 0) :
    (∑ j ∈ S_even,
        (c j : ℝ) * (2 * Real.cos ((j : ℝ) * Real.pi / ((2 ^ k * p : ℕ) : ℝ))) = 0) ∧
      (∑ j ∈ S_odd,
        (c j : ℝ) * (2 * Real.cos ((j : ℝ) * Real.pi / ((2 ^ k * p : ℕ) : ℝ))) = 0) := by
  have hN_pos : 0 < 2 ^ k * p := Nat.mul_pos (by positivity) hp
  have hN_even : Even (2 ^ k * p) := by
    cases k with
    | zero => omega
    | succ k' => exact ⟨2 ^ k' * p, by ring⟩
  exact sum_even_and_odd_two_mul_cos_pi_div_eq_zero_of_even hN_pos hN_even h_even h_odd c c hsum

/-! ### Concrete minimal-polynomial degree witnesses -/

/-- The minimal polynomial of $2\cos(2\pi / 5)$ over $\mathbb{Q}$ has degree $2$. -/
theorem natDegree_minpoly_two_mul_cos_two_pi_div_five :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi / 5))).natDegree = 2 := by
  have h := natDegree_minpoly_two_mul_cos_two_pi_div (n := 5) (by omega)
  norm_num at h
  exact h

/-- The minimal polynomial of $2\cos(2\pi / 7)$ over $\mathbb{Q}$ has degree $3$. -/
theorem natDegree_minpoly_two_mul_cos_two_pi_div_seven :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi / 7))).natDegree = 3 := by
  have h := natDegree_minpoly_two_mul_cos_two_pi_div (n := 7) (by omega)
  norm_num at h
  exact h

/-- The minimal polynomial of $2\cos(2\pi / 14)$ over $\mathbb{Q}$ has degree $3$. -/
theorem natDegree_minpoly_two_mul_cos_two_pi_div_fourteen :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi / 14))).natDegree = 3 := by
  have h := natDegree_minpoly_two_mul_cos_two_pi_div (n := 14) (by omega)
  norm_num at h
  exact h

end Real
