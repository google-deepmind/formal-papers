module

public import PaperLib.RingTheory.HabiroRing.Cyclotomic
public import PaperLib.RingTheory.HabiroRing.QFallingFactorial
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Coordinate $q$-de Rham Complexes, $q$-Hodge Filtrations, and Regular-Sequence Localizations

Over an arbitrary commutative ring $R$ with a parameter $q \in R$, the multivariable coordinate
$q$-de Rham complex on $R[x_1, \dots, x_n]$ is built from characteristic-free Jackson $q$-partial
derivatives $\partial_{q, i}$ sending $c x^s \mapsto c [s_i]_q x^{s - e_i}$, intertwined with the
coordinate $q$-scaling endomorphisms $\sigma_{q, i}(x_j) = q^{\delta_{i, j}} x_j$. Because the
$q$-partial derivatives commute pairwise, the alternating exterior $q$-differential squares to zero
and yields an $\mathbb{N}$-indexed cochain complex `QAnalogue.qDeRhamComplex` in `ModuleCat R`
specializing at $q = 1$ to the classical coordinate de Rham complex.

This module also formalizes Raksit's descending coordinate $q$-Hodge filtration
$\mathrm{Fil}^i_{q\text{-}\mathrm{Hodge}} q\Omega^k = (q - 1)^{\max(i - k, 0)} q\Omega^k$, which
is preserved by the $q$-de Rham differential, exhaustive for $i \le 0$, and specializes at $q = 1$
to the classical Hodge truncation $\sigma_{\ge i} \Omega^*$; the rank-$1$ $q$-Poincaré homotopy
`QAnalogue.polyQAntideriv` when all positive $q$-integers $[d + 1]_q$ are units; and the
regular-sequence localization intersection theorem and Frobenius prime-power cyclotomic divisibility
induction underlying rank-$1$ $q$-divided power envelopes.

## Main declarations

- `QAnalogue.mvQScale`, `QAnalogue.mvQScale_comm`, `QAnalogue.mvQScale_one_param`: coordinate
  $q$-scaling endomorphism $\sigma_{q, i}$ on `MvPolynomial σ R`, pairwise commutativity, and
  specialization at $q = 1$.
- `QAnalogue.mvQDeriv`, `QAnalogue.mvQDeriv_mul_sub_one_mul_X`, `QAnalogue.mvQDeriv_mul`,
  `QAnalogue.mvQDeriv_comm`, `QAnalogue.mvQDeriv_one_param`: division-free multivariable Jackson
  $q$-partial derivatives on `MvPolynomial σ R`, difference equation, twisted $q$-Leibniz rule,
  pairwise commutativity, and $q = 1$ specialization to `MvPolynomial.pderiv`.
- `QAnalogue.qDeRhamForm`, `QAnalogue.qDeRhamDiff`, `QAnalogue.qDeRhamDiff_comp_qDeRhamDiff`,
  `QAnalogue.qDeRhamComplex`: coordinate $q$-de Rham $k$-forms, alternating $q$-differential
  satisfying $d^2 = 0$, and the bundled `CochainComplex (ModuleCat R) ℕ`.
- `QAnalogue.qHodgeFiltrationSubmodule`, `QAnalogue.qDeRhamDiff_mapsTo_qHodgeFiltration`,
  `QAnalogue.qHodgeFiltrationSubmodule_antitone`, `QAnalogue.qHodgeFiltrationSubmodule_of_nonpos`,
  `QAnalogue.qHodgeFiltrationSubmodule_one_param`, `QAnalogue.qHodgeFiltrationComplex`,
  `QAnalogue.qHodgeFiltrationIncl`: Raksit's coordinate $q$-Hodge filtration, its differential
  stability, antitonicity, exhaustiveness, classical Hodge specialization at $q = 1$, and bundled
  filtered subcomplexes.
- `QAnalogue.polyQAntideriv`, `QAnalogue.polyQDeriv_comp_polyQAntideriv`,
  `QAnalogue.polyQAntideriv_comp_polyQDeriv`, `QAnalogue.polyQDeriv_eq_zero_iff`: rank-$1$
  algebraic $q$-antiderivative and $q$-Poincaré lemma.
- `Localization.away_inter_eq_of_isRegular_quotient`,
  `Localization.range_awayToAwayRight_inter_range_awayToAwayLeft_eq_range_algebraMap`:
  regular-sequence localization intersection $R[a^{-1}] \cap R[b^{-1}] = R$ inside
  $R[(a b)^{-1}]$.
- `QAnalogue.polyQInt_prime_pow_eq_prod_range_cyclotomic`,
  `QAnalogue.qInt_dvd_qInt_pow_sub`, `QAnalogue.qInt_prime_pow_dvd_sub_pow_of_frobenius`,
  `QAnalogue.isRegular_quotient_C_of_monic`: range-indexed prime-power cyclotomic factorization
  and Frobenius prime-power $q$-integer divisibility induction.
-/

@[expose] public section

namespace QAnalogue

section MvQScale

variable {σ R : Type*} [CommSemiring R]

/-- The $i$-th coordinate $q$-scaling $R$-algebra endomorphism
$\sigma_{q, i} : R[(X_j)_{j \in \sigma}] \to_{\mathrm{Alg}} R[(X_j)_{j \in \sigma}]$ over a
commutative semiring `R`, sending $X_i \mapsto q X_i$ and fixing $X_j$ for $j \ne i$. -/
noncomputable def mvQScale (q : R) (i : σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := by
  classical
  exact MvPolynomial.aeval fun j ↦
    if j = i then MvPolynomial.C q * MvPolynomial.X j else MvPolynomial.X j

/-- Explicit unfolding of `QAnalogue.mvQScale` on variables via `MvPolynomial.aeval`. -/
lemma mvQScale_def [DecidableEq σ] (q : R) (i : σ) (f : MvPolynomial σ R) :
    mvQScale q i f = MvPolynomial.aeval
      (fun j ↦ if j = i then MvPolynomial.C q * MvPolynomial.X j else MvPolynomial.X j) f := by
  unfold mvQScale
  congr!

/-- Action of `QAnalogue.mvQScale q i` on the scaled indeterminate `MvPolynomial.X i`. -/
@[simp, grind =]
lemma mvQScale_X_self (q : R) (i : σ) :
    mvQScale q i (MvPolynomial.X i) = MvPolynomial.C q * MvPolynomial.X i := by
  classical
  simp [mvQScale_def]

/-- Action of `QAnalogue.mvQScale q i` on a distinct indeterminate `MvPolynomial.X j`
($j \ne i$). -/
@[simp, grind =]
lemma mvQScale_X_of_ne (q : R) {i j : σ} (h : j ≠ i) :
    mvQScale q i (MvPolynomial.X j) = MvPolynomial.X j := by
  classical
  simp [mvQScale_def, h]

/-- Action of `QAnalogue.mvQScale q i` on any indeterminate `MvPolynomial.X j`. -/
lemma mvQScale_X [DecidableEq σ] (q : R) (i j : σ) :
    mvQScale q i (MvPolynomial.X j) =
      if j = i then MvPolynomial.C q * MvPolynomial.X j else MvPolynomial.X j := by
  split_ifs with h
  · subst h
    exact mvQScale_X_self q j
  · exact mvQScale_X_of_ne q h

/-- Action of `QAnalogue.mvQScale q i` on constant polynomials `MvPolynomial.C c`. -/
@[grind =]
lemma mvQScale_C (q c : R) (i : σ) :
    mvQScale q i (MvPolynomial.C c) = MvPolynomial.C c := by
  simp

/-- Action of `QAnalogue.mvQScale q i` on monomials `MvPolynomial.monomial s c`. -/
@[simp, grind =]
lemma mvQScale_monomial (q : R) (i : σ) (s : σ →₀ ℕ) (c : R) :
    mvQScale q i (MvPolynomial.monomial s c) = MvPolynomial.monomial s (c * q ^ (s i)) := by
  classical
  rw [mvQScale_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod :
      (s.prod fun j k ↦
        (if j = i then MvPolynomial.C q * MvPolynomial.X j else MvPolynomial.X j) ^ k) =
      MvPolynomial.C (q ^ (s i)) *
        (s.prod fun j k ↦ (MvPolynomial.X j : MvPolynomial σ R) ^ k) := by
    rw [Finsupp.prod, Finsupp.prod]
    by_cases hi : i ∈ s.support
    · rw [← Finset.mul_prod_erase s.support _ hi, ← Finset.mul_prod_erase s.support _ hi]
      have hrest :
          ∏ j ∈ s.support.erase i,
              (if j = i then MvPolynomial.C q * MvPolynomial.X j else MvPolynomial.X j) ^ s j =
            ∏ j ∈ s.support.erase i, (MvPolynomial.X j : MvPolynomial σ R) ^ s j := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
      rw [ite_eq_left rfl, mul_pow, ← map_pow, hrest, mul_assoc]
    · have hsi : s i = 0 := Finsupp.notMem_support_iff.mp hi
      rw [hsi, pow_zero, map_one, one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
      rw [ite_eq_right hne]
  rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.monomial_eq, MvPolynomial.C_mul']

/-- Specialization of `QAnalogue.mvQScale` at $q = 1$ is the identity map. -/
@[simp, grind =]
lemma mvQScale_one_param (i : σ) (f : MvPolynomial σ R) : mvQScale (1 : R) i f = f := by
  induction f using MvPolynomial.induction_on' with
  | add g h ihg ihh => simp [ihg, ihh]
  | monomial s c => simp

/-- Coordinate $q$-scaling endomorphisms commute pairwise:
$\sigma_{q, i}(\sigma_{q, j}(f)) = \sigma_{q, j}(\sigma_{q, i}(f))$. -/
theorem mvQScale_comm (q : R) (i j : σ) (f : MvPolynomial σ R) :
    mvQScale q i (mvQScale q j f) = mvQScale q j (mvQScale q i f) := by
  induction f using MvPolynomial.induction_on' with
  | add g h ihg ihh => simp [ihg, ihh]
  | monomial s c => simp [mul_right_comm]

end MvQScale

section MvQDerivSemiring

variable {σ R : Type*} [CommSemiring R]

/-- The division-free $i$-th Jackson $q$-partial derivative
$\partial_{q, i} : R[(X_j)_{j \in \sigma}] \to_R R[(X_j)_{j \in \sigma}]$ over a commutative
semiring `R`, sending $c X^s \mapsto c [s_i]_q X^{s - e_i}$. At $s_i = 0$, the factor $[0]_q = 0$
annihilates the term regardless of truncated natural-number subtraction on `σ →₀ ℕ`. -/
noncomputable def mvQDeriv (q : R) (i : σ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  Finsupp.lsum R (fun s : σ →₀ ℕ ↦
    (LinearMap.ringLmapEquivSelf R R (MvPolynomial σ R)).symm
      (MvPolynomial.monomial (s - Finsupp.single i 1) (qInt q (s i))))
    ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Explicit `Finsupp.lsum` unfolding of `QAnalogue.mvQDeriv`. -/
lemma mvQDeriv_def (q : R) (i : σ) (f : MvPolynomial σ R) :
    mvQDeriv q i f =
      f.coeff.sum fun s c ↦ MvPolynomial.monomial (s - Finsupp.single i 1) (c * qInt q (s i)) := by
  change Finsupp.lsum R (fun s : σ →₀ ℕ ↦
    (LinearMap.ringLmapEquivSelf R R (MvPolynomial σ R)).symm
      (MvPolynomial.monomial (s - Finsupp.single i 1) (qInt q (s i)))) f.coeff = _
  rw [Finsupp.lsum_apply]
  congr 1
  ext s c
  simp [MvPolynomial.smul_monomial]

/-- Action of `QAnalogue.mvQDeriv q i` on monomials `MvPolynomial.monomial s c`. -/
@[simp, grind =]
lemma mvQDeriv_monomial (q : R) (i : σ) (s : σ →₀ ℕ) (c : R) :
    mvQDeriv q i (MvPolynomial.monomial s c) =
      MvPolynomial.monomial (s - Finsupp.single i 1) (c * qInt q (s i)) := by
  rw [mvQDeriv_def]
  change (Finsupp.single s c).sum
    (fun s c ↦ MvPolynomial.monomial (s - Finsupp.single i 1) (c * qInt q (s i))) = _
  rw [Finsupp.sum_single_index]
  simp

/-- Constant polynomials have zero multivariable Jackson $q$-partial derivative. -/
@[simp, grind =]
lemma mvQDeriv_C (q c : R) (i : σ) : mvQDeriv q i (MvPolynomial.C c) = 0 := by
  rw [MvPolynomial.C_apply, mvQDeriv_monomial, zero_apply, qInt_zero, mul_zero, map_zero]

/-- The multivariable Jackson $q$-partial derivative of `1` vanishes. -/
@[simp, grind =]
lemma mvQDeriv_one (q : R) (i : σ) : mvQDeriv q i (1 : MvPolynomial σ R) = 0 := by
  simpa using mvQDeriv_C q (1 : R) i

/-- The $i$-th Jackson $q$-partial derivative of `MvPolynomial.X i` is `1`. -/
@[simp, grind =]
lemma mvQDeriv_X_self (q : R) (i : σ) : mvQDeriv q i (MvPolynomial.X i) = 1 := by
  rw [MvPolynomial.X, mvQDeriv_monomial, Finsupp.single_eq_same, qInt_one_right, mul_one,
    tsub_self, MvPolynomial.monomial_zero']
  exact map_one _

/-- The $i$-th Jackson $q$-partial derivative of `MvPolynomial.X j` vanishes when $j \ne i$. -/
@[simp, grind =]
lemma mvQDeriv_X_of_ne (q : R) {i j : σ} (h : j ≠ i) : mvQDeriv q i (MvPolynomial.X j) = 0 := by
  rw [MvPolynomial.X, mvQDeriv_monomial, Finsupp.single_eq_of_ne h.symm, qInt_zero, mul_zero,
    map_zero]

/-- Action of `QAnalogue.mvQDeriv q i` on any indeterminate `MvPolynomial.X j`. -/
lemma mvQDeriv_X [DecidableEq σ] (q : R) (i j : σ) :
    mvQDeriv q i (MvPolynomial.X j) = if j = i then 1 else 0 := by
  split_ifs with h
  · subst h
    exact mvQDeriv_X_self q j
  · exact mvQDeriv_X_of_ne q h

/-- Monomial-coefficient formula for `QAnalogue.mvQDeriv`:
`(mvQDeriv q i f).coeff m = f.coeff (m + Finsupp.single i 1) * [m i + 1]_q`. -/
@[simp, grind =]
lemma coeff_mvQDeriv (q : R) (i : σ) (f : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (mvQDeriv q i f).coeff m = f.coeff (m + Finsupp.single i 1) * qInt q (m i + 1) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add g h ihg ihh =>
    simp [ihg, ihh, add_mul]
  | monomial s c =>
    rw [mvQDeriv_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : m + Finsupp.single i 1 = s
    · subst h
      simp
    · rw [ite_eq_right h, zero_mul]
      split_ifs with hsub
      · by_cases hsi : s i = 0
        · simp [hsi]
        · exfalso
          apply h
          rw [hsub, Finsupp.sub_add_single_one_cancel hsi]
      · rfl

/-- Specialization of `QAnalogue.mvQDeriv` at $q = 1$ recovers the classical formal partial
derivative `MvPolynomial.pderiv`. -/
@[simp, grind =]
lemma mvQDeriv_one_param (i : σ) (f : MvPolynomial σ R) :
    mvQDeriv (1 : R) i f = MvPolynomial.pderiv i f := by
  ext m
  rw [coeff_mvQDeriv, MvPolynomial.coeff_pderiv, qInt_one_left, Nat.cast_add, Nat.cast_one]

private lemma finsupp_add_sub_single_left {s t : σ →₀ ℕ} {i : σ} (hs : s i ≠ 0) :
    s + t - Finsupp.single i 1 = s - Finsupp.single i 1 + t := by
  classical
  ext j
  simp only [Finsupp.coe_tsub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h
    omega
  · simp

private lemma finsupp_add_sub_single_right {s t : σ →₀ ℕ} {i : σ} (ht : t i ≠ 0) :
    s + t - Finsupp.single i 1 = s + (t - Finsupp.single i 1) := by
  rw [add_comm s t, finsupp_add_sub_single_left ht, add_comm]

/-- Twisted multivariable $q$-Leibniz rule over a commutative semiring `R`:
$\partial_{q, i}(f g) = \partial_{q, i}(f)\,g + \sigma_{q, i}(f)\,\partial_{q, i}(g)$. -/
theorem mvQDeriv_mul (q : R) (i : σ) (f g : MvPolynomial σ R) :
    mvQDeriv q i (f * g) = mvQDeriv q i f * g + mvQScale q i f * mvQDeriv q i g := by
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, map_add, ih₁, ih₂]
    ring
  | monomial s a =>
    induction g using MvPolynomial.induction_on' with
    | add g₁ g₂ jh₁ jh₂ =>
      rw [mul_add, map_add, map_add, jh₁, jh₂]
      ring
    | monomial t b =>
      rw [MvPolynomial.monomial_mul_monomial, mvQDeriv_monomial, mvQDeriv_monomial,
        mvQScale_monomial, mvQDeriv_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, add_apply]
      by_cases hs : s i = 0
      · by_cases ht : t i = 0
        · simp [hs, ht]
        · rw [hs, qInt_zero, mul_zero, zero_mul, map_zero, zero_add, zero_add, pow_zero, mul_one,
            finsupp_add_sub_single_right ht, mul_assoc]
      · by_cases ht : t i = 0
        · rw [ht, qInt_zero, mul_zero, mul_zero, map_zero, add_zero, add_zero,
            finsupp_add_sub_single_left hs, mul_right_comm]
        · rw [finsupp_add_sub_single_left hs, ← finsupp_add_sub_single_left hs,
            finsupp_add_sub_single_right ht, ← finsupp_add_sub_single_right ht,
            ← map_add (MvPolynomial.monomial (s + t - Finsupp.single i 1)), qInt_add q (s i) (t i)]
          congr 1
          ring

/-- Symmetric twisted multivariable $q$-Leibniz rule over a commutative semiring `R`:
$\partial_{q, i}(f g) = f\,\partial_{q, i}(g) + \partial_{q, i}(f)\,\sigma_{q, i}(g)$. -/
theorem mvQDeriv_mul' (q : R) (i : σ) (f g : MvPolynomial σ R) :
    mvQDeriv q i (f * g) = f * mvQDeriv q i g + mvQDeriv q i f * mvQScale q i g := by
  rw [mul_comm f g, mvQDeriv_mul]
  ring

/-- Pairwise commutativity of multivariable Jackson $q$-partial derivatives over any commutative
semiring `R`: $\partial_{q, i}(\partial_{q, j}(f)) = \partial_{q, j}(\partial_{q, i}(f))$. -/
theorem mvQDeriv_comm (q : R) (i j : σ) (f : MvPolynomial σ R) :
    mvQDeriv q i (mvQDeriv q j f) = mvQDeriv q j (mvQDeriv q i f) := by
  classical
  by_cases hij : i = j
  · subst hij
    rfl
  · induction f using MvPolynomial.induction_on' with
    | add g h ihg ihh => simp [ihg, ihh]
    | monomial s c =>
      rw [mvQDeriv_monomial, mvQDeriv_monomial, mvQDeriv_monomial, mvQDeriv_monomial]
      have hsi : (s - Finsupp.single j (1 : ℕ)) i = s i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, Nat.sub_zero]
      have hsj : (s - Finsupp.single i (1 : ℕ)) j = s j := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hij), Nat.sub_zero]
      rw [hsi, hsj, mul_right_comm, tsub_right_comm]

end MvQDerivSemiring

section MvQDerivCommRing

variable {σ R : Type*} [CommRing R]

/-- Fundamental multivariable difference relation over a commutative ring `R`:
$(q - 1) X_i\,\partial_{q, i}(f) = \sigma_{q, i}(f) - f$. -/
theorem mvQDeriv_mul_sub_one_mul_X (q : R) (i : σ) (f : MvPolynomial σ R) :
    (MvPolynomial.C (q - 1) * MvPolynomial.X i) * mvQDeriv q i f = mvQScale q i f - f := by
  induction f using MvPolynomial.induction_on' with
  | add g h ihg ihh =>
    rw [map_add, map_add, mul_add, ihg, ihh]
    ring
  | monomial s c =>
    rw [mvQDeriv_monomial, mvQScale_monomial]
    by_cases hsi : s i = 0
    · simp [hsi]
    · rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.monomial_mul_monomial, add_comm (Finsupp.single i 1),
        Finsupp.sub_add_single_one_cancel hsi, ← map_sub (MvPolynomial.monomial s)]
      congr 1
      have hq : qInt q (s i) * (q - 1) = q ^ (s i) - 1 := qInt_mul_sub_one q (s i)
      linear_combination c * hq

end MvQDerivCommRing

section QDeRhamComplex

open CategoryTheory
open scoped Pointwise

/-- Coordinate $q$-de Rham $k$-forms on `MvPolynomial (Fin n) R`, represented as coefficient
functions indexed by $k$-element coordinate subsets $I \subseteq \mathrm{Fin}\, n$. -/
abbrev qDeRhamForm (R : Type*) [CommSemiring R] (n k : ℕ) : Type _ :=
  { s : Finset (Fin n) // s.card = k } → MvPolynomial (Fin n) R

private lemma card_filter_lt_erase_of_lt {n : ℕ} {K : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ K) (hab : a < b) :
    ((K.erase a).filter (· < b)).card + 1 = (K.filter (· < b)).card := by
  have ha_mem : a ∈ K.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
  have hfe : (K.erase a).filter (· < b) = (K.filter (· < b)).erase a := by
    ext x
    simp [and_assoc]
  rw [hfe, Finset.card_erase_add_one ha_mem]

private lemma card_filter_lt_erase_of_gt {n : ℕ} {K : Finset (Fin n)} {a b : Fin n}
    (hab : a < b) :
    ((K.erase b).filter (· < a)).card = (K.filter (· < a)).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hxK⟩, hxa⟩ ↦ ⟨hxK, hxa⟩,
    fun ⟨hxK, hxa⟩ ↦ ⟨⟨ne_of_lt (lt_trans hxa hab), hxK⟩, hxa⟩⟩

/-- The alternating coordinate $q$-de Rham differential
$d_q : q\Omega^k \to_R q\Omega^{k + 1}$ over a commutative ring `R`, sending a $k$-form $\omega$
at a $(k + 1)$-element subset $J \subseteq \mathrm{Fin}\, n$ to
$\sum_{j \in J} (-1)^{|\{a \in J \mid a < j\}|} \partial_{q, j}(\omega_{J \setminus \{j\}})$. -/
noncomputable def qDeRhamDiff (R : Type*) [CommRing R] (q : R) (n k : ℕ) :
    qDeRhamForm R n k →ₗ[R] qDeRhamForm R n (k + 1) where
  toFun ω s :=
    ∑ j : s.val,
      ((-1 : R) ^ (s.val.filter (· < j.val)).card) •
        mvQDeriv q j.val (ω ⟨s.val.erase j.val, by rw [Finset.card_erase_of_mem j.property,
          s.property,
          Nat.add_sub_cancel]⟩)
  map_add' ω₁ ω₂ := by
    ext s m
    simp [Finset.sum_add_distrib]
  map_smul' r ω := by
    ext s m
    simp only [Pi.smul_apply, RingHom.id_apply, LinearMap.map_smul, smul_comm _ r,
      ← Finset.smul_sum]

/-- Component evaluation of `QAnalogue.qDeRhamDiff` at a $(k + 1)$-element subset `s`. -/
lemma qDeRhamDiff_apply (R : Type*) [CommRing R] (q : R) (n k : ℕ)
    (ω : qDeRhamForm R n k) (s : { s : Finset (Fin n) // s.card = k + 1 }) :
    qDeRhamDiff R q n k ω s =
      ∑ j : s.val,
        ((-1 : R) ^ (s.val.filter (· < j.val)).card) •
          mvQDeriv q j.val (ω ⟨s.val.erase j.val, by rw [Finset.card_erase_of_mem j.property,
            s.property,
            Nat.add_sub_cancel]⟩) := rfl

/-- At $q = 1$, `QAnalogue.qDeRhamDiff` specializes to the classical exterior de Rham differential
computed with `MvPolynomial.pderiv`. -/
lemma qDeRhamDiff_one_param (R : Type*) [CommRing R] (n k : ℕ)
    (ω : qDeRhamForm R n k) (s : { s : Finset (Fin n) // s.card = k + 1 }) :
    qDeRhamDiff R (1 : R) n k ω s =
      ∑ j : s.val,
        ((-1 : R) ^ (s.val.filter (· < j.val)).card) •
          MvPolynomial.pderiv j.val (ω ⟨s.val.erase j.val,
            by rw [Finset.card_erase_of_mem j.property, s.property,
            Nat.add_sub_cancel]⟩) := by
  rw [qDeRhamDiff_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mvQDeriv_one_param]

/-- Pointwise vanishing $d_q(d_q(\omega)) = 0$ of the coordinate $q$-de Rham differential over any
commutative ring `R` (including characteristic $2$). -/
theorem qDeRhamDiff_qDeRhamDiff (R : Type*) [CommRing R] (q : R) (n k : ℕ)
    (ω : qDeRhamForm R n k) :
    qDeRhamDiff R q n (k + 1) (qDeRhamDiff R q n k ω) = 0 := by
  funext s
  change qDeRhamDiff R q n (k + 1) (qDeRhamDiff R q n k ω) s = 0
  let K : Finset (Fin n) := s.val
  let hcard : ∀ {a b : Fin n}, a ∈ K → b ∈ K.erase a → ((K.erase a).erase b).card = k :=
    fun ha hb ↦ by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, s.property, Nat.add_sub_cancel,
        Nat.add_sub_cancel]
  let T : Fin n × Fin n → MvPolynomial (Fin n) R := fun p ↦
    if h : p.1 ∈ K ∧ p.2 ∈ K.erase p.1 then
      ((-1 : R) ^ ((K.filter (· < p.1)).card + ((K.erase p.1).filter (· < p.2)).card)) •
        mvQDeriv q p.1 (mvQDeriv q p.2 (ω ⟨(K.erase p.1).erase p.2, hcard h.1 h.2⟩))
    else 0
  have hsum_eq :
      qDeRhamDiff R q n (k + 1) (qDeRhamDiff R q n k ω) s = ∑ p ∈ K.offDiag, T p := by
    rw [qDeRhamDiff_apply]
    have h1 :
        ∑ a : K,
            ((-1 : R) ^ (K.filter (· < a.val)).card) •
              mvQDeriv q a.val
                (qDeRhamDiff R q n k ω ⟨K.erase a.val, by
                  rw [Finset.card_erase_of_mem a.property, s.property, Nat.add_sub_cancel]⟩) =
        ∑ a ∈ K, ∑ b ∈ K.erase a, T (a, b) := by
      rw [← Finset.sum_attach K]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [qDeRhamDiff_apply, map_sum, Finset.smul_sum, ← Finset.sum_attach (K.erase a.val)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [LinearMap.map_smul, smul_smul, ← pow_add]
      simp only [T, dite_eq_left (And.intro a.property b.property)]
    rw [h1]
    have hsig :
        ∑ a ∈ K, ∑ b ∈ K.erase a, T (a, b) =
          ∑ x ∈ K.sigma (fun a ↦ K.erase a), T (x.1, x.2) :=
      (Finset.sum_sigma K (fun a ↦ K.erase a) fun x ↦ T (x.1, x.2)).symm
    rw [hsig]
    refine Finset.sum_nbij' (fun x ↦ (x.1, x.2)) (fun p ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_offDiag] at hx ⊢
      exact ⟨hx.1, hx.2.2, hx.2.1.symm⟩
    · intro p hp
      simp only [Finset.mem_offDiag, Finset.mem_sigma, Finset.mem_erase] at hp ⊢
      exact ⟨hp.1, hp.2.2.symm, hp.2.1⟩
    · intro _ _
      rfl
    · intro _ _
      rfl
    · intro _ _
      rfl
  rw [hsum_eq]
  let Slt : Finset (Fin n × Fin n) := K.offDiag.filter fun p ↦ p.1 < p.2
  let Sgt : Finset (Fin n × Fin n) := K.offDiag.filter fun p ↦ p.2 < p.1
  have hunion : K.offDiag = Slt ∪ Sgt := by
    ext ⟨a, b⟩
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨ha, hb, hab⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb, hab⟩, hlt⟩
      · exact Or.inr ⟨⟨ha, hb, hab⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Slt, Sgt, Finset.mem_filter] at hp₁ hp₂
    exact lt_asymm hp₁.2 hp₂.2
  have hswap : ∑ p ∈ Sgt, T p = ∑ p ∈ Slt, T (p.2, p.1) := by
    refine Finset.sum_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro _ _
      rfl
    · intro _ _
      rfl
    · intro _ _
      rfl
  rw [hunion, Finset.sum_union hdisj, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Slt, Finset.mem_filter, Finset.mem_offDiag] at hp
  rcases hp with ⟨⟨ha, hb, hab⟩, hlt⟩
  have h1 : p.1 ∈ K ∧ p.2 ∈ K.erase p.1 := ⟨ha, Finset.mem_erase.mpr ⟨hab.symm, hb⟩⟩
  have h2 : p.2 ∈ K ∧ p.1 ∈ K.erase p.2 := ⟨hb, Finset.mem_erase.mpr ⟨hab, ha⟩⟩
  simp only [T, dite_eq_left h1, dite_eq_left h2]
  have herase : (K.erase p.1).erase p.2 = (K.erase p.2).erase p.1 := Finset.erase_right_comm
  have hsub_eq :
      (⟨(K.erase p.1).erase p.2, hcard h1.1 h1.2⟩ : { t : Finset (Fin n) // t.card = k }) =
      ⟨(K.erase p.2).erase p.1, hcard h2.1 h2.2⟩ :=
    Subtype.ext herase
  have hderiv :
      mvQDeriv q p.2 (mvQDeriv q p.1 (ω ⟨(K.erase p.2).erase p.1, hcard h2.1 h2.2⟩)) =
      mvQDeriv q p.1 (mvQDeriv q p.2 (ω ⟨(K.erase p.1).erase p.2, hcard h1.1 h1.2⟩)) := by
    rw [← hsub_eq, mvQDeriv_comm]
  rw [hderiv, ← add_smul]
  have hexp :
      (K.filter (· < p.2)).card + ((K.erase p.2).filter (· < p.1)).card =
      ((K.filter (· < p.1)).card + ((K.erase p.1).filter (· < p.2)).card) + 1 := by
    rw [card_filter_lt_erase_of_gt hlt, ← card_filter_lt_erase_of_lt ha hlt]
    omega
  rw [hexp, pow_succ, mul_neg_one, add_neg_cancel, zero_smul]

/-- Composition identity $d_q^{k + 1} \circ d_q^k = 0$ for `QAnalogue.qDeRhamDiff` over any
commutative ring `R`. -/
theorem qDeRhamDiff_comp_qDeRhamDiff (R : Type*) [CommRing R] (q : R) (n k : ℕ) :
    (qDeRhamDiff R q n (k + 1)).comp (qDeRhamDiff R q n k) = 0 := by
  ext ω s m
  simp [qDeRhamDiff_qDeRhamDiff]

/-- The coordinate $q$-de Rham cochain complex $q\Omega^*_{R[x_1, \dots, x_n]/R}$ bundled as an
$\mathbb{N}$-indexed cochain complex in `ModuleCat R`. -/
noncomputable def qDeRhamComplex (R : Type*) [CommRing R] (q : R) (n : ℕ) :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of R (qDeRhamForm R n k))
    (fun k ↦ ModuleCat.ofHom (qDeRhamDiff R q n k))
    (fun k ↦ by
      apply ModuleCat.hom_ext
      exact qDeRhamDiff_comp_qDeRhamDiff R q n k)

/-- Degree-$k$ module of `QAnalogue.qDeRhamComplex`. -/
@[simp]
lemma qDeRhamComplex_X (R : Type*) [CommRing R] (q : R) (n k : ℕ) :
    (qDeRhamComplex R q n).X k = ModuleCat.of R (qDeRhamForm R n k) := rfl

/-- Degree-$k$ differential of `QAnalogue.qDeRhamComplex`. -/
@[simp]
lemma qDeRhamComplex_d (R : Type*) [CommRing R] (q : R) (n k : ℕ) :
    (qDeRhamComplex R q n).d k (k + 1) = ModuleCat.ofHom (qDeRhamDiff R q n k) := by
  simp [qDeRhamComplex]

/-- Raksit's coordinate $q$-Hodge filtration in filtration degree $i \in \mathbb{Z}$ and
cohomological degree $k \in \mathbb{N}$:
$\mathrm{Fil}^i_{q\text{-}\mathrm{Hodge}} q\Omega^k = (q - 1)^{\max(i - k, 0)} q\Omega^k$.
For $i \le k$, `(i - k).toNat = 0` so the submodule is `⊤`; for $k \le m$ with $i = m$, it is
`((q - 1) ^ (m - k)) • ⊤`. -/
noncomputable def qHodgeFiltrationSubmodule (R : Type*) [CommRing R] (q : R) (n : ℕ)
    (i : ℤ) (k : ℕ) : Submodule R (qDeRhamForm R n k) :=
  ((q - 1) ^ (i - (k : ℤ)).toNat) • (⊤ : Submodule R (qDeRhamForm R n k))

/-- Explicit unfolding of `QAnalogue.qHodgeFiltrationSubmodule`. -/
lemma qHodgeFiltrationSubmodule_def (R : Type*) [CommRing R] (q : R) (n : ℕ)
    (i : ℤ) (k : ℕ) :
    qHodgeFiltrationSubmodule R q n i k =
      ((q - 1) ^ (i - (k : ℤ)).toNat) • (⊤ : Submodule R (qDeRhamForm R n k)) := rfl

/-- Membership characterization for `QAnalogue.qHodgeFiltrationSubmodule`. -/
lemma mem_qHodgeFiltrationSubmodule_iff (R : Type*) [CommRing R] (q : R) (n : ℕ)
    (i : ℤ) (k : ℕ) (ω : qDeRhamForm R n k) :
    ω ∈ qHodgeFiltrationSubmodule R q n i k ↔
      ∃ η : qDeRhamForm R n k, ((q - 1) ^ (i - (k : ℤ)).toNat) • η = ω := by
  simp [qHodgeFiltrationSubmodule_def, Submodule.mem_smul_pointwise_iff_exists]

/-- Whenever $i \le k$, Raksit's $q$-Hodge filtration coincides with the full space of $k$-forms. -/
@[simp, grind =]
lemma qHodgeFiltrationSubmodule_of_le (R : Type*) [CommRing R] (q : R) (n : ℕ)
    {i : ℤ} {k : ℕ} (h : i ≤ (k : ℤ)) :
    qHodgeFiltrationSubmodule R q n i k = ⊤ := by
  have htoNat : (i - (k : ℤ)).toNat = 0 := Int.toNat_eq_zero.mpr (sub_nonpos.mpr h)
  rw [qHodgeFiltrationSubmodule_def, htoNat, pow_zero, one_smul]

/-- Exhaustiveness of Raksit's $q$-Hodge filtration in non-positive filtration degrees $i \le 0$. -/
theorem qHodgeFiltrationSubmodule_of_nonpos (R : Type*) [CommRing R] (q : R) (n : ℕ)
    {i : ℤ} (hi : i ≤ 0) (k : ℕ) :
    qHodgeFiltrationSubmodule R q n i k = ⊤ :=
  qHodgeFiltrationSubmodule_of_le R q n (hi.trans (Int.natCast_nonneg k))

/-- Explicit natural-number power formula for `QAnalogue.qHodgeFiltrationSubmodule` when $k \le m$
and $i = m$. -/
lemma qHodgeFiltrationSubmodule_of_nat (R : Type*) [CommRing R] (q : R) (n : ℕ)
    {m k : ℕ} (h : k ≤ m) :
    qHodgeFiltrationSubmodule R q n (m : ℤ) k =
      ((q - 1) ^ (m - k)) • (⊤ : Submodule R (qDeRhamForm R n k)) := by
  have htoNat : ((m : ℤ) - (k : ℤ)).toNat = m - k := by omega
  rw [qHodgeFiltrationSubmodule_def, htoNat]

/-- Raksit's $q$-Hodge filtration is descending in the filtration index $i \in \mathbb{Z}$:
$i_1 \le i_2 \implies \mathrm{Fil}^{i_2} \subseteq \mathrm{Fil}^{i_1}$. -/
theorem qHodgeFiltrationSubmodule_antitone (R : Type*) [CommRing R] (q : R) (n k : ℕ) :
    Antitone (fun i : ℤ ↦ qHodgeFiltrationSubmodule R q n i k) := by
  intro i₁ i₂ hle
  dsimp only
  have hnat : (i₁ - (k : ℤ)).toNat ≤ (i₂ - (k : ℤ)).toNat :=
    Int.toNat_le_toNat (sub_le_sub_right hle _)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnat
  rw [qHodgeFiltrationSubmodule_def, qHodgeFiltrationSubmodule_def, hd, pow_add, mul_smul]
  exact smul_mono_right _ (Submodule.smul_le_self_of_tower _ ⊤)

/-- Stability of Raksit's $q$-Hodge filtration under the coordinate $q$-de Rham differential:
$d_q(\mathrm{Fil}^i_{q\text{-}\mathrm{Hodge}} q\Omega^k) \subseteq
\mathrm{Fil}^i_{q\text{-}\mathrm{Hodge}} q\Omega^{k + 1}$. -/
theorem qDeRhamDiff_mapsTo_qHodgeFiltration (R : Type*) [CommRing R] (q : R) (n : ℕ)
    (i : ℤ) (k : ℕ) {ω : qDeRhamForm R n k}
    (hω : ω ∈ qHodgeFiltrationSubmodule R q n i k) :
    qDeRhamDiff R q n k ω ∈ qHodgeFiltrationSubmodule R q n i (k + 1) := by
  rw [mem_qHodgeFiltrationSubmodule_iff] at hω ⊢
  rcases hω with ⟨η, rfl⟩
  rw [LinearMap.map_smul]
  have hle : (i - ((k + 1 : ℕ) : ℤ)).toNat ≤ (i - (k : ℤ)).toNat :=
    Int.toNat_le_toNat (by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨((q - 1) ^ d) • qDeRhamDiff R q n k η, ?_⟩
  rw [hd, pow_add, mul_smul]

/-- Submodule-image form of `QAnalogue.qDeRhamDiff_mapsTo_qHodgeFiltration`. -/
lemma map_qDeRhamDiff_qHodgeFiltrationSubmodule_le (R : Type*) [CommRing R] (q : R) (n : ℕ)
    (i : ℤ) (k : ℕ) :
    (qHodgeFiltrationSubmodule R q n i k).map (qDeRhamDiff R q n k) ≤
      qHodgeFiltrationSubmodule R q n i (k + 1) := by
  rintro _ ⟨ω, hω, rfl⟩
  exact qDeRhamDiff_mapsTo_qHodgeFiltration R q n i k hω

/-- At $q = 1$, Raksit's $q$-Hodge filtration vanishes strictly below cohomological degree $i$. -/
@[simp, grind =]
lemma qHodgeFiltrationSubmodule_one_param_of_lt (R : Type*) [CommRing R] (n : ℕ)
    {i : ℤ} {k : ℕ} (h : (k : ℤ) < i) :
    qHodgeFiltrationSubmodule R (1 : R) n i k = ⊥ := by
  have hpos : 0 < (i - (k : ℤ)).toNat := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [qHodgeFiltrationSubmodule_def, sub_self, hd, zero_pow (Nat.succ_ne_zero d), zero_smul,
    Submodule.zero_eq_bot]

/-- Classical Hodge filtration specialization at $q = 1$: Raksit's $q$-Hodge filtration becomes
the stupid truncation $\sigma_{\ge i} \Omega^*$ (zero for $k < i$ and full $\Omega^k$ for
$k \ge i$). -/
theorem qHodgeFiltrationSubmodule_one_param (R : Type*) [CommRing R] (n : ℕ) (i : ℤ) (k : ℕ) :
    qHodgeFiltrationSubmodule R (1 : R) n i k = if (k : ℤ) < i then ⊥ else ⊤ := by
  split_ifs with h
  · exact qHodgeFiltrationSubmodule_one_param_of_lt R n h
  · exact qHodgeFiltrationSubmodule_of_le R (1 : R) n (not_lt.mp h)

/-- Restricted $q$-de Rham differential on filtration level $i \in \mathbb{Z}$. -/
noncomputable def qHodgeFiltrationDiff (R : Type*) [CommRing R] (q : R) (n : ℕ) (i : ℤ) (k : ℕ) :
    qHodgeFiltrationSubmodule R q n i k →ₗ[R] qHodgeFiltrationSubmodule R q n i (k + 1) :=
  (qDeRhamDiff R q n k).restrict fun _ hω ↦
    qDeRhamDiff_mapsTo_qHodgeFiltration R q n i k hω

/-- Evaluation of `QAnalogue.qHodgeFiltrationDiff` on underlying forms. -/
@[simp]
lemma qHodgeFiltrationDiff_coe (R : Type*) [CommRing R] (q : R) (n : ℕ) (i : ℤ) (k : ℕ)
    (ω : qHodgeFiltrationSubmodule R q n i k) :
    ((qHodgeFiltrationDiff R q n i k ω : qHodgeFiltrationSubmodule R q n i (k + 1)) :
      qDeRhamForm R n (k + 1)) = qDeRhamDiff R q n k ω.val := rfl

/-- The $i$-th step of Raksit's $q$-Hodge filtration bundled as a
`CochainComplex (ModuleCat R) ℕ`. -/
noncomputable def qHodgeFiltrationComplex (R : Type*) [CommRing R] (q : R) (n : ℕ) (i : ℤ) :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of R (qHodgeFiltrationSubmodule R q n i k))
    (fun k ↦ ModuleCat.ofHom (qHodgeFiltrationDiff R q n i k))
    (fun k ↦ by
      apply ModuleCat.hom_ext
      ext ⟨ω, hω⟩ s m
      simpa using congrArg (fun f : qDeRhamForm R n (k + 2) ↦ (f s).coeff m)
        (qDeRhamDiff_qDeRhamDiff R q n k ω))

/-- Degree-$k$ differential of `QAnalogue.qHodgeFiltrationComplex`. -/
@[simp]
lemma qHodgeFiltrationComplex_d (R : Type*) [CommRing R] (q : R) (n : ℕ) (i : ℤ) (k : ℕ) :
    (qHodgeFiltrationComplex R q n i).d k (k + 1) =
      ModuleCat.ofHom (qHodgeFiltrationDiff R q n i k) := by
  simp [qHodgeFiltrationComplex]

/-- Canonical inclusion of the $i$-th $q$-Hodge filtration subcomplex into
`QAnalogue.qDeRhamComplex`. -/
noncomputable def qHodgeFiltrationIncl (R : Type*) [CommRing R] (q : R) (n : ℕ) (i : ℤ) :
    qHodgeFiltrationComplex R q n i ⟶ qDeRhamComplex R q n :=
  CochainComplex.ofHom
    (fun k ↦ ModuleCat.ofHom (qHodgeFiltrationSubmodule R q n i k).subtype)
    (fun k ↦ by
      rw [qDeRhamComplex_d, qHodgeFiltrationComplex_d]
      apply ModuleCat.hom_ext
      ext ⟨ω, hω⟩
      rfl)

end QDeRhamComplex

section RankOneQPoincare

open scoped Polynomial

/-- The rank-$1$ algebraic Jackson $q$-antiderivative
$\int_q : R[X] \to_R R[X]$ over a semiring `R`, sending $a X^n \mapsto a [n + 1]_q^{-1} X^{n + 1}$
via `Ring.inverse`. Because `Ring.inverse` totalizes non-units to $0$, the $q$-Poincaré homotopy
identities require explicit invertibility `∀ d : ℕ, IsUnit (qInt q (d + 1))`. -/
noncomputable def polyQAntideriv {R : Type*} [Semiring R] (q : R) : R[X] →ₗ[R] R[X] where
  toFun f := f.sum fun n a ↦ Polynomial.monomial (n + 1) (a * Ring.inverse (qInt q (n + 1)))
  map_add' f g := by
    rw [Polynomial.sum_add_index] <;>
      simp only [zero_mul, map_zero, add_mul, map_add, forall_const]
  map_smul' r f := by
    dsimp
    rw [Polynomial.sum_smul_index]
    · simp only [Polynomial.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Polynomial.smul_monomial, smul_eq_mul, mul_assoc]
    · intro n
      simp

/-- Explicit `Polynomial.sum` unfolding of `QAnalogue.polyQAntideriv`. -/
lemma polyQAntideriv_def {R : Type*} [Semiring R] (q : R) (f : R[X]) :
    polyQAntideriv q f =
      f.sum fun n a ↦ Polynomial.monomial (n + 1) (a * Ring.inverse (qInt q (n + 1))) := rfl

/-- Action of `QAnalogue.polyQAntideriv` on monomials `Polynomial.monomial n a`. -/
@[simp, grind =]
lemma polyQAntideriv_monomial {R : Type*} [Semiring R] (q : R) (n : ℕ) (a : R) :
    polyQAntideriv q (Polynomial.monomial n a) =
      Polynomial.monomial (n + 1) (a * Ring.inverse (qInt q (n + 1))) := by
  rw [polyQAntideriv_def, Polynomial.sum_monomial_index]
  simp

/-- The constant coefficient of `QAnalogue.polyQAntideriv q f` vanishes. -/
@[simp, grind =]
lemma coeff_polyQAntideriv_zero {R : Type*} [Semiring R] (q : R) (f : R[X]) :
    (polyQAntideriv q f).coeff 0 = 0 := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh => simp [ihg, ihh]
  | monomial n a => simp [Polynomial.coeff_monomial]

/-- Coefficient formula `(polyQAntideriv q f).coeff (n + 1) = f.coeff n * ([n + 1]_q)⁻¹`. -/
@[simp, grind =]
lemma coeff_polyQAntideriv_succ {R : Type*} [Semiring R] (q : R) (f : R[X]) (n : ℕ) :
    (polyQAntideriv q f).coeff (n + 1) = f.coeff n * Ring.inverse (qInt q (n + 1)) := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [LinearMap.map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihg, ihh, add_mul]
  | monomial m a =>
    rw [polyQAntideriv_monomial, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    simp only [Nat.succ.injEq]
    split_ifs with h
    · subst h
      rfl
    · simp

/-- Rank-$1$ $q$-Poincaré right-inverse identity: when every positive $q$-integer $[d + 1]_q$ is a
unit in a semiring `R`, $\partial_{q, X}(\int_q f) = f$ for all $f \in R[X]$. -/
theorem polyQDeriv_comp_polyQAntideriv {R : Type*} [Semiring R] {q : R}
    (hu : ∀ d : ℕ, IsUnit (qInt q (d + 1))) (f : R[X]) :
    polyQDeriv q (polyQAntideriv q f) = f := by
  ext n
  rw [coeff_polyQDeriv, coeff_polyQAntideriv_succ, mul_assoc, Ring.inverse_mul_cancel _ (hu n),
    mul_one]

/-- Surjectivity of `QAnalogue.polyQDeriv` when every positive $q$-integer $[d + 1]_q$ is a unit
in a semiring `R`. -/
theorem surjective_polyQDeriv {R : Type*} [Semiring R] {q : R}
    (hu : ∀ d : ℕ, IsUnit (qInt q (d + 1))) :
    Function.Surjective (polyQDeriv q) :=
  fun f ↦ ⟨polyQAntideriv q f, polyQDeriv_comp_polyQAntideriv hu f⟩

/-- Rank-$1$ $q$-Poincaré contracting homotopy identity: when every positive $q$-integer
$[d + 1]_q$ is a unit in a ring `R`, $\int_q(\partial_{q, X} f) = f - f(0)$ for all
$f \in R[X]$. -/
theorem polyQAntideriv_comp_polyQDeriv {R : Type*} [Ring R] {q : R}
    (hu : ∀ d : ℕ, IsUnit (qInt q (d + 1))) (f : R[X]) :
    polyQAntideriv q (polyQDeriv q f) = f - Polynomial.C (f.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_polyQAntideriv_succ, coeff_polyQDeriv, mul_assoc, Ring.mul_inverse_cancel _ (hu n),
      mul_one, Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero]

/-- Kernel characterization for `QAnalogue.polyQDeriv` (degree-$0$ $q$-Poincaré lemma): when every
positive $q$-integer $[d + 1]_q$ is regular in a semiring `R`, $\partial_{q, X} f = 0$ if and only
if $f$ is constant. -/
theorem polyQDeriv_eq_zero_iff {R : Type*} [Semiring R] {q : R}
    (hreg : ∀ d : ℕ, IsRegular (qInt q (d + 1))) (f : R[X]) :
    polyQDeriv q f = 0 ↔ f = Polynomial.C (f.coeff 0) := by
  constructor
  · intro hf
    ext n
    cases n with
    | zero => simp
    | succ n =>
      have hcoeff : f.coeff (n + 1) * qInt q (n + 1) = 0 := by
        simpa [coeff_polyQDeriv] using congrArg (fun p : R[X] ↦ p.coeff n) hf
      rw [Polynomial.coeff_C_succ]
      exact (hreg n).right (by simpa using hcoeff)
  · intro hf
    rw [hf, polyQDeriv_C]

end RankOneQPoincare

section PrimePowerFrobenius

open scoped Polynomial

/-- Range-indexed prime-power cyclotomic factorization
$[p^\alpha]_X = \prod_{i = 0}^{\alpha - 1} \Phi_{p^{i + 1}}(X)$ in $R[X]$ over any commutative
ring `R` for prime $p$ and $\alpha \in \mathbb{N}$. -/
theorem polyQInt_prime_pow_eq_prod_range_cyclotomic (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime)
    (α : ℕ) :
    polyQInt R (p ^ α) = ∏ i ∈ Finset.range α, Polynomial.cyclotomic (p ^ (i + 1)) R := by
  rw [polyQInt_prime_pow_eq_prod_cyclotomic R hp α]
  refine Finset.prod_nbij' (fun k ↦ k - 1) (fun i ↦ i + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro i _
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [Nat.sub_add_cancel hk.1]

/-- Evaluated range-indexed prime-power cyclotomic factorization
$[p^\alpha]_q = \prod_{i = 0}^{\alpha - 1} \Phi_{p^{i + 1}}(q)$ in any commutative ring `A` for
prime $p$ and $\alpha \in \mathbb{N}$. -/
theorem qInt_prime_pow_eq_prod_range_eval_cyclotomic {A : Type*} [CommRing A] (q : A) {p : ℕ}
    (hp : p.Prime) (α : ℕ) :
    qInt q (p ^ α) = ∏ i ∈ Finset.range α, (Polynomial.cyclotomic (p ^ (i + 1)) A).eval q := by
  rw [← eval_polyQInt, polyQInt_prime_pow_eq_prod_range_cyclotomic A hp α, Polynomial.eval_prod]

/-- Congruence divisibility $[m]_q \mid [n]_{q^m} - n$ in any commutative ring `R`, specializing
for $m = p^k$ and $n = p$ to $[p^k]_q \mid \Phi_{p^{k + 1}}(q) - p$. -/
theorem qInt_dvd_qInt_pow_sub {R : Type*} [CommRing R] (q : R) (m n : ℕ) :
    qInt q m ∣ qInt (q ^ m) n - (n : R) := by
  have hqm : qInt q m ∣ q ^ m - 1 := ⟨q - 1, (qInt_mul_sub_one q m).symm⟩
  have hsum : qInt (q ^ m) n - (n : R) = ∑ i ∈ Finset.range n, ((q ^ m) ^ i - 1) := by
    rw [qInt_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  rw [hsum]
  refine Finset.dvd_sum fun i _ ↦ dvd_trans hqm ?_
  simpa using sub_dvd_pow_sub_pow (q ^ m) (1 : R) i

private lemma dvd_mul_of_dvd_of_isRegular_quotient {R : Type*} [CommRing R] {a b z : R}
    (ha : a ∣ z) (hb : b ∣ z) (hab : IsRegular (Ideal.Quotient.mk (Ideal.span {a}) b)) :
    a * b ∣ z := by
  rcases hb with ⟨v, rfl⟩
  have hv0 : Ideal.Quotient.mk (Ideal.span {a}) b * Ideal.Quotient.mk (Ideal.span {a}) v = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ha
  have hv : Ideal.Quotient.mk (Ideal.span {a}) v = 0 := hab.left (by simpa using hv0)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hv
  rcases hv with ⟨w, rfl⟩
  exact ⟨w, by ring⟩

private lemma ringHom_pow_apply {R : Type*} [CommRing R] (φ : R →+* R) (k : ℕ) (z : R) :
    (φ ^ k) z = φ^[k] z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    exact congrArg φ ih

private lemma iterate_ringHom_pow {R : Type*} [CommRing R] {φ : R →+* R} {p : ℕ} {z : R}
    (hφz : φ z = z ^ p) (k : ℕ) :
    φ^[k] z = z ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_pow, hφz, ← pow_mul, mul_comm, ← pow_succ]

/-- Prime-power divisibility induction via a Frobenius lift: if $\varphi : R \to R$ is a ring
endomorphism satisfying $\varphi(q) = q^p$, $\varphi(x) = x^p$, $\varphi(y) = y^p$, if
$[p]_q \mid x^p - y^p$ in $R$, and if $p$ is regular modulo $[p^k]_q$ for every $k < \alpha$,
then $[p^\alpha]_q \mid x^{p^\alpha} - y^{p^\alpha}$ in $R$. -/
theorem qInt_prime_pow_dvd_sub_pow_of_frobenius {R : Type*} [CommRing R] {p : ℕ} {q x y : R}
    (φ : R →+* R) (hφq : φ q = q ^ p) (hφx : φ x = x ^ p) (hφy : φ y = y ^ p)
    (hbase : qInt q p ∣ x ^ p - y ^ p) {α : ℕ}
    (hreg : ∀ k < α, IsRegular (Ideal.Quotient.mk (Ideal.span {qInt q (p ^ k)}) (p : R))) :
    qInt q (p ^ α) ∣ x ^ (p ^ α) - y ^ (p ^ α) := by
  induction α with
  | zero => simp
  | succ α ih =>
    have hih : qInt q (p ^ α) ∣ x ^ (p ^ α) - y ^ (p ^ α) :=
      ih fun k hk ↦ hreg k (Nat.lt_succ_of_lt hk)
    have hdvd_left : qInt q (p ^ α) ∣ x ^ (p ^ (α + 1)) - y ^ (p ^ (α + 1)) := by
      refine dvd_trans hih ?_
      rw [pow_succ, pow_mul, pow_mul]
      exact sub_dvd_pow_sub_pow (x ^ (p ^ α)) (y ^ (p ^ α)) p
    have hdvd_right : qInt (q ^ (p ^ α)) p ∣ x ^ (p ^ (α + 1)) - y ^ (p ^ (α + 1)) := by
      have hmap : (φ ^ α) (qInt q p) ∣ (φ ^ α) (x ^ p - y ^ p) := map_dvd (φ ^ α) hbase
      rw [map_qInt, map_sub, map_pow, map_pow, ringHom_pow_apply, ringHom_pow_apply,
        ringHom_pow_apply, iterate_ringHom_pow hφq α, iterate_ringHom_pow hφx α,
        iterate_ringHom_pow hφy α, ← pow_mul, ← pow_mul, ← pow_succ] at hmap
      exact hmap
    have hmk_eq :
        Ideal.Quotient.mk (Ideal.span {qInt q (p ^ α)}) (qInt (q ^ (p ^ α)) p) =
          Ideal.Quotient.mk (Ideal.span {qInt q (p ^ α)}) (p : R) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact qInt_dvd_qInt_pow_sub q (p ^ α) p
    have hreg_step :
        IsRegular (Ideal.Quotient.mk (Ideal.span {qInt q (p ^ α)}) (qInt (q ^ (p ^ α)) p)) := by
      rw [hmk_eq]
      exact hreg α (Nat.lt_succ_self α)
    rw [pow_succ, qInt_mul]
    exact dvd_mul_of_dvd_of_isRegular_quotient hdvd_left hdvd_right hreg_step

/-- Over any commutative ring `R`, if $g \in R[X]$ is monic and $c \in R$ is regular, then the
constant polynomial $C(c)$ is regular in the quotient ring $R[X] / (g)$. -/
theorem isRegular_quotient_C_of_monic {R : Type*} [CommRing R] {g : R[X]} (hg : g.Monic)
    {c : R} (hc : IsRegular c) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {g}) (Polynomial.C c)) := by
  have hleft : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {g}) (Polynomial.C c)) := by
    intro u v huv
    induction u using Quotient.inductionOn with
    | h f₁ =>
      induction v using Quotient.inductionOn with
      | h f₂ =>
        change Ideal.Quotient.mk (Ideal.span {g}) (Polynomial.C c) *
            Ideal.Quotient.mk (Ideal.span {g}) f₁ =
          Ideal.Quotient.mk (Ideal.span {g}) (Polynomial.C c) *
            Ideal.Quotient.mk (Ideal.span {g}) f₂ at huv
        change Ideal.Quotient.mk (Ideal.span {g}) f₁ = Ideal.Quotient.mk (Ideal.span {g}) f₂
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        have hsub : g ∣ Polynomial.C c * (f₁ - f₂) := by
          rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub,
            mul_sub, sub_eq_zero]
          exact huv
        let r : R[X] := (f₁ - f₂) %ₘ g
        let q' : R[X] := (f₁ - f₂) /ₘ g
        have hr_dvd : g ∣ Polynomial.C c * r := by
          have hdiv : r + g * q' = f₁ - f₂ := Polynomial.modByMonic_add_div (f₁ - f₂) g
          have hmul : Polynomial.C c * r =
              Polynomial.C c * (f₁ - f₂) - g * (Polynomial.C c * q') := by
            rw [← hdiv]
            ring
          rw [hmul]
          exact dvd_sub hsub (dvd_mul_right g _)
        have hcr_zero : Polynomial.C c * r = 0 := by
          by_cases hnt : Nontrivial R
          · have hdeg_le : (Polynomial.C c * r).degree ≤ r.degree := by
              rw [← Polynomial.smul_eq_C_mul]
              exact Polynomial.degree_smul_le c r
            have hdeg_lt : (Polynomial.C c * r).degree < g.degree :=
              lt_of_le_of_lt hdeg_le (Polynomial.degree_modByMonic_lt _ hg)
            have hmod_self : (Polynomial.C c * r) %ₘ g = Polynomial.C c * r :=
              (Polynomial.modByMonic_eq_self_iff hg).mpr hdeg_lt
            rw [← hmod_self, (Polynomial.modByMonic_eq_zero_iff_dvd hg).mpr hr_dvd]
          · rw [not_nontrivial_iff_subsingleton] at hnt
            exact Subsingleton.elim _ _
        have hr_zero : r = 0 := by
          ext n
          have hn : c * r.coeff n = 0 := by
            simpa [Polynomial.coeff_C_mul] using congrArg (fun p : R[X] ↦ p.coeff n) hcr_zero
          exact hc.left (by simpa using hn)
        exact (Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hr_zero
  exact ⟨hleft, fun u v h ↦ hleft (by simpa [mul_comm] using h)⟩

end PrimePowerFrobenius

end QAnalogue

namespace Localization

private lemma dvd_pow_of_mul_pow_eq_mul_pow {R : Type*} [CommRing R] {a b : R}
    (ha : IsRegular a) (hab : IsRegular (Ideal.Quotient.mk (Ideal.span {a}) b))
    {m n : ℕ} {r s : R} (heq : r * b ^ n = s * a ^ m) :
    a ^ m ∣ r := by
  have hdvd_of_mul_pow : ∀ (k : ℕ) (c : R), a ∣ c * b ^ k → a ∣ c := by
    intro k
    induction k with
    | zero =>
      intro c hc
      simpa using hc
    | succ k ih =>
      intro c hc
      apply ih
      rw [pow_succ, ← mul_assoc] at hc
      have hmk :
          Ideal.Quotient.mk (Ideal.span {a}) (c * b ^ k) *
            Ideal.Quotient.mk (Ideal.span {a}) b = 0 := by
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact hc
      have h0 : Ideal.Quotient.mk (Ideal.span {a}) (c * b ^ k) = 0 :=
        hab.right (by simpa using hmk)
      rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    have ha_rb : a ∣ r * b ^ n := ⟨s * a ^ m, by rw [heq, pow_succ]; ring⟩
    obtain ⟨r', rfl⟩ := hdvd_of_mul_pow n r ha_rb
    have hstep : r' * b ^ n = s * a ^ m := by
      refine ha.left ?_
      calc
        a * (r' * b ^ n) = a * r' * b ^ n := by ring
        _ = s * a ^ (m + 1) := heq
        _ = a * (s * a ^ m) := by rw [pow_succ]; ring
    obtain ⟨t, rfl⟩ := ih hstep
    exact ⟨t, by rw [pow_succ]; ring⟩

/-- General element-clearing form of regular-sequence localization intersection: in any
localization `S` away from `a * b` where `(a, b)` is a regular sequence (`IsRegular a`,
`IsRegular b`, and `IsRegular (mk (span {a}) b)`), any `x : S` cleared by both a power of `a` and
a power of `b` lies in the image of `algebraMap R S`. -/
theorem mem_range_algebraMap_of_mul_pow_eq_of_isRegular_quotient {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] {a b : R} [IsLocalization.Away (a * b) S]
    (ha : IsRegular a) (hb : IsRegular b)
    (hab : IsRegular (Ideal.Quotient.mk (Ideal.span {a}) b))
    {x : S} {m n : ℕ} {r s : R}
    (hxa : x * algebraMap R S (a ^ m) = algebraMap R S r)
    (hxb : x * algebraMap R S (b ^ n) = algebraMap R S s) :
    x ∈ Set.range (algebraMap R S) := by
  have hreg_pow : ∀ y ∈ Submonoid.powers (a * b), IsRegular y := by
    rintro _ ⟨k, rfl⟩
    exact (ha.mul hb).pow k
  have hinj : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S fun y hy ↦ (hreg_pow y hy).mem_nonZeroDivisors
  have heqS : algebraMap R S (r * b ^ n) = algebraMap R S (s * a ^ m) := by
    calc
      algebraMap R S (r * b ^ n)
        = algebraMap R S r * algebraMap R S (b ^ n) := map_mul _ _ _
      _ = (x * algebraMap R S (a ^ m)) * algebraMap R S (b ^ n) := by rw [hxa]
      _ = (x * algebraMap R S (b ^ n)) * algebraMap R S (a ^ m) := by ring
      _ = algebraMap R S s * algebraMap R S (a ^ m) := by rw [hxb]
      _ = algebraMap R S (s * a ^ m) := (map_mul _ _ _).symm
  obtain ⟨t, ht⟩ := dvd_pow_of_mul_pow_eq_mul_pow ha hab (hinj heqS)
  refine ⟨t, ?_⟩
  have hu_a : IsUnit (algebraMap R S (a ^ m)) := by
    rw [map_pow]
    exact (IsLocalization.Away.isUnit_of_dvd (a * b) (dvd_mul_right a b)).pow m
  refine hu_a.mul_right_cancel ?_
  calc
    algebraMap R S t * algebraMap R S (a ^ m)
      = algebraMap R S (a ^ m * t) := by rw [← map_mul, mul_comm]
    _ = algebraMap R S r := by rw [← ht]
    _ = x * algebraMap R S (a ^ m) := hxa.symm

/-- Regular-sequence localization intersection: if `a` and `b` are regular in a commutative ring
`R` and `b` is regular in `R / (a)`, then any element of `Localization.Away (a * b)` lying in the
images of both `Localization.Away a` and `Localization.Away b` lies in the image of `R`. -/
theorem away_inter_eq_of_isRegular_quotient {R : Type*} [CommRing R] {a b : R}
    (ha : IsRegular a) (hb : IsRegular b)
    (hab : IsRegular (Ideal.Quotient.mk (Ideal.span {a}) b))
    {x : Localization.Away (a * b)}
    (hx_a : x ∈ Set.range
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away a)
        (P := Localization.Away (a * b)) a b))
    (hx_b : x ∈ Set.range
      (IsLocalization.Away.awayToAwayLeft (S := Localization.Away b)
        (P := Localization.Away (a * b)) b a)) :
    x ∈ Set.range (algebraMap R (Localization.Away (a * b))) := by
  rcases hx_a with ⟨ya, rfl⟩
  rcases hx_b with ⟨yb, hyb⟩
  obtain ⟨m, r, hma⟩ := IsLocalization.Away.surj a ya
  obtain ⟨n, s, hnb⟩ := IsLocalization.Away.surj b yb
  have hxa :
      IsLocalization.Away.awayToAwayRight (S := Localization.Away a)
          (P := Localization.Away (a * b)) a b ya *
        algebraMap R (Localization.Away (a * b)) (a ^ m) =
      algebraMap R (Localization.Away (a * b)) r := by
    have hmap := congrArg
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away a)
        (P := Localization.Away (a * b)) a b) hma
    simpa only [map_mul, map_pow, IsLocalization.Away.awayToAwayRight_eq] using hmap
  have hxb :
      IsLocalization.Away.awayToAwayRight (S := Localization.Away a)
          (P := Localization.Away (a * b)) a b ya *
        algebraMap R (Localization.Away (a * b)) (b ^ n) =
      algebraMap R (Localization.Away (a * b)) s := by
    have hmap := congrArg
      (IsLocalization.Away.awayToAwayLeft (S := Localization.Away b)
        (P := Localization.Away (a * b)) b a) hnb
    rw [← hyb]
    simpa only [map_mul, map_pow, IsLocalization.Away.awayToAwayLeft_eq] using hmap
  exact mem_range_algebraMap_of_mul_pow_eq_of_isRegular_quotient ha hb hab hxa hxb

/-- Set-equality form of `Localization.away_inter_eq_of_isRegular_quotient`:
$R[a^{-1}] \cap R[b^{-1}] = R$ inside $R[(a b)^{-1}]$ whenever $(a, b)$ is a regular sequence. -/
theorem range_awayToAwayRight_inter_range_awayToAwayLeft_eq_range_algebraMap
    {R : Type*} [CommRing R] {a b : R}
    (ha : IsRegular a) (hb : IsRegular b)
    (hab : IsRegular (Ideal.Quotient.mk (Ideal.span {a}) b)) :
    Set.range (IsLocalization.Away.awayToAwayRight (S := Localization.Away a)
        (P := Localization.Away (a * b)) a b) ∩
      Set.range (IsLocalization.Away.awayToAwayLeft (S := Localization.Away b)
        (P := Localization.Away (a * b)) b a) =
      Set.range (algebraMap R (Localization.Away (a * b))) := by
  ext x
  constructor
  · rintro ⟨hxa, hxb⟩
    exact away_inter_eq_of_isRegular_quotient ha hb hab hxa hxb
  · rintro ⟨r, rfl⟩
    exact ⟨⟨algebraMap R (Localization.Away a) r, IsLocalization.Away.awayToAwayRight_eq a b r⟩,
      ⟨algebraMap R (Localization.Away b) r, IsLocalization.Away.awayToAwayLeft_eq b a r⟩⟩

end Localization

namespace QAnalogue

section NonVacuityAndSharpnessWitnesses

open scoped Polynomial

/-- Positive nontriviality witness for `QAnalogue.qHodgeFiltrationSubmodule`: over `ℤ` with
`q = 3` and `n = 2`, the `1`-st $q$-Hodge filtration in degree `0` is a proper submodule of `⊤`
(the constant form `1` is not divisible by `3 - 1 = 2`). -/
theorem qHodgeFiltrationSubmodule_strict_lt_top_witness :
    qHodgeFiltrationSubmodule ℤ 3 2 1 0 < ⊤ := by
  refine lt_of_le_of_ne le_top ?_
  intro htop
  let ω : qDeRhamForm ℤ 2 0 := fun _ ↦ 1
  have hmem : ω ∈ qHodgeFiltrationSubmodule ℤ 3 2 1 0 := by
    rw [htop]
    trivial
  rw [mem_qHodgeFiltrationSubmodule_iff] at hmem
  rcases hmem with ⟨η, hη⟩
  have heval := congrArg (fun f : qDeRhamForm ℤ 2 0 ↦ (f ⟨∅, rfl⟩).coeff 0) hη
  have h2 : (2 : ℤ) * (η ⟨∅, rfl⟩).coeff 0 = 1 := by
    simp only [Pi.smul_apply, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, ω,
      MvPolynomial.coeff_one] at heval
    norm_num at heval
    exact heval
  omega

/-- Positive active witness for the rank-$1$ $q$-Poincaré lemma (`QAnalogue.polyQAntideriv`) over
`ℚ` at $q = 1$: every positive $q$-integer $[d + 1]_1$ is a unit, and `polyQDeriv 1` is
surjective. -/
theorem exists_nontrivial_polyQAntideriv_witness :
    (∀ d : ℕ, IsUnit (qInt (1 : ℚ) (d + 1))) ∧ Function.Surjective (polyQDeriv (1 : ℚ)) := by
  have hu : ∀ d : ℕ, IsUnit (qInt (1 : ℚ) (d + 1)) := fun d ↦ by
    rw [qInt_one_left]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero d)
  exact ⟨hu, surjective_polyQDeriv hu⟩

/-- Sharpness (negative) witness for `QAnalogue.polyQDeriv_comp_polyQAntideriv` over `ℤ` at
$q = 1$: `[2]_1 = 2` is not a unit in `ℤ`, and `Polynomial.X` has no antiderivative in `ℤ[X]`. -/
theorem not_surjective_polyQDeriv_int_witness :
    ¬ IsUnit (qInt (1 : ℤ) 2) ∧ Polynomial.X ∉ Set.range (polyQDeriv (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [qInt_one_left]
    intro hu
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  · rintro ⟨f, hf⟩
    have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff 1) hf
    rw [coeff_polyQDeriv, qInt_one_left, Polynomial.coeff_X_one] at hcoeff
    norm_num at hcoeff
    omega

/-- Positive active witness for `Localization.away_inter_eq_of_isRegular_quotient`: `(2, 3)` is a
regular sequence in `ℤ`, so `ℤ[1/2] ∩ ℤ[1/3] = ℤ` inside `ℤ[1/6]`. -/
theorem regular_sequence_two_three_int_witness :
    IsRegular (2 : ℤ) ∧ IsRegular (3 : ℤ) ∧
      IsRegular (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (3 : ℤ)) := by
  refine ⟨isRegular_iff_ne_zero.mpr (by decide), isRegular_iff_ne_zero.mpr (by decide), ?_⟩
  have hmk : Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (3 : ℤ) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨1, by decide⟩
  rw [hmk]
  exact isRegular_one

/-- Sharpness (negative) witness for `Localization.away_inter_eq_of_isRegular_quotient`: in `ℤ`,
both `a = 2` and `b = 2` are regular, yet `2` fails to be regular modulo `(2)` and `1/2` lies in
both localization ranges inside `Localization.Away (2 * 2)` without lying in `ℤ`. -/
theorem away_inter_counterexample_two_two_int :
    IsRegular (2 : ℤ) ∧
      ¬ IsRegular (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (2 : ℤ)) ∧
      ∃ x : Localization.Away ((2 : ℤ) * 2),
        x ∈ Set.range (IsLocalization.Away.awayToAwayRight (R := ℤ)
          (S := Localization.Away (2 : ℤ)) (P := Localization.Away ((2 : ℤ) * 2)) 2 2) ∧
        x ∈ Set.range (IsLocalization.Away.awayToAwayLeft (R := ℤ)
          (S := Localization.Away (2 : ℤ)) (P := Localization.Away ((2 : ℤ) * 2)) 2 2) ∧
        x ∉ Set.range (algebraMap ℤ (Localization.Away ((2 : ℤ) * 2))) := by
  have hreg2 : IsRegular (2 : ℤ) := isRegular_iff_ne_zero.mpr (by decide)
  have hnotreg : ¬ IsRegular (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (2 : ℤ)) := by
    intro hreg
    have h0 : Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (2 : ℤ) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0] at hreg
    have h10 : (1 : ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0 := hreg.left (by simp)
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at h10
    rcases h10 with ⟨k, hk⟩
    omega
  refine ⟨hreg2, hnotreg, IsLocalization.Away.awayToAwayRight (R := ℤ)
    (S := Localization.Away (2 : ℤ)) (P := Localization.Away ((2 : ℤ) * 2)) 2 2
    (IsLocalization.Away.invSelf (2 : ℤ)),
    ⟨IsLocalization.Away.invSelf (2 : ℤ), rfl⟩, ?_, ?_⟩
  · refine ⟨IsLocalization.Away.invSelf (2 : ℤ), ?_⟩
    have hright_eq_left :
        IsLocalization.Away.awayToAwayLeft (R := ℤ) (S := Localization.Away (2 : ℤ))
            (P := Localization.Away ((2 : ℤ) * 2)) 2 2 =
          IsLocalization.Away.awayToAwayRight (R := ℤ) (S := Localization.Away (2 : ℤ))
            (P := Localization.Away ((2 : ℤ) * 2)) 2 2 := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ)) ?_
      ext z
      simp only [RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq,
        IsLocalization.Away.awayToAwayRight_eq]
    rw [hright_eq_left]
  · rintro ⟨m, hm⟩
    have hmul :
        algebraMap ℤ (Localization.Away ((2 : ℤ) * 2)) (2 * m) =
          algebraMap ℤ (Localization.Away ((2 : ℤ) * 2)) 1 := by
      rw [map_mul, hm]
      have hinv := congrArg
        (IsLocalization.Away.awayToAwayRight (R := ℤ) (S := Localization.Away (2 : ℤ))
          (P := Localization.Away ((2 : ℤ) * 2)) 2 2)
        (IsLocalization.Away.mul_invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ))
      simpa only [map_mul, map_one, IsLocalization.Away.awayToAwayRight_eq] using hinv
    have hinj : Function.Injective (algebraMap ℤ (Localization.Away ((2 : ℤ) * 2))) :=
      IsLocalization.injective (M := Submonoid.powers ((2 : ℤ) * 2))
        (Localization.Away ((2 : ℤ) * 2)) fun y hy ↦ by
          rcases hy with ⟨k, rfl⟩
          exact ((hreg2.mul hreg2).pow k).mem_nonZeroDivisors
    have h2m : (2 : ℤ) * m = 1 := hinj hmul
    omega

/-- Positive active witness for `QAnalogue.qInt_prime_pow_dvd_sub_pow_of_frobenius` over `ℤ[X]`
with the Frobenius lift `Polynomial.expand ℤ p`, $q = x = X$, and $y = 1$. -/
theorem frobenius_prime_pow_dvd_int_poly_witness {p : ℕ} (hp : 0 < p) (α : ℕ) :
    polyQInt ℤ (p ^ α) ∣ (Polynomial.X : ℤ[X]) ^ (p ^ α) - 1 := by
  have hbase : qInt (Polynomial.X : ℤ[X]) p ∣ Polynomial.X ^ p - (1 : ℤ[X]) ^ p := by
    rw [one_pow]
    exact ⟨Polynomial.X - 1, by rw [qInt_mul_sub_one]⟩
  have hreg : ∀ k < α,
      IsRegular (Ideal.Quotient.mk (Ideal.span {qInt (Polynomial.X : ℤ[X]) (p ^ k)})
        (p : ℤ[X])) := by
    intro k _
    have hpk : 0 < p ^ k := Nat.pow_pos hp
    have hmon : (polyQInt ℤ (p ^ k)).Monic := monic_polyQInt ℤ hpk
    have hregp : IsRegular (p : ℤ) := isRegular_iff_ne_zero.mpr (by exact_mod_cast Nat.ne_of_gt hp)
    rw [← polyQInt_def, ← Polynomial.C_eq_natCast]
    exact isRegular_quotient_C_of_monic hmon hregp
  simpa [polyQInt_def, one_pow] using
    qInt_prime_pow_dvd_sub_pow_of_frobenius (Polynomial.expand ℤ p).toRingHom
      (Polynomial.expand_X (R := ℤ) p) (Polynomial.expand_X (R := ℤ) p)
      (by simp) hbase hreg

end NonVacuityAndSharpnessWitnesses

end QAnalogue
