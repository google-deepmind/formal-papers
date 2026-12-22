/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.DimensionTwo

import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Two-Dimensional Central Multiarrangements: Unbalanced Exponent Formula

Develops coordinate dehomogenization and homogenization for bivariate polynomials over a field `K`
together with the Wakefield–Yuzvinsky unbalanced multiarrangement theorem
(`multiExponents_of_half_le`): over an arbitrary field `K`, if `(A, k)` is a central
multiarrangement in a `2`-dimensional space `V` and some hyperplane `H₀ ∈ A` satisfies
`∑ J ∈ A, k J ≤ 2 * k H₀`, then `multiExponents A k = {k H₀, (∑ J ∈ A, k J) - k H₀}`.

## Main declarations

* `dehomogY`, `dehomogY_C`, `dehomogY_X_zero`, `dehomogY_X_one`.
* `homogOfPoly`, `isHomogeneous_homogOfPoly`, `dehomogY_homogOfPoly`, `homogOfPoly_dehomogY`,
  `natDegree_dehomogY_le`.
* `prod_dvd_of_pairwise_coprime`, `isCoprime_X_sub_C_of_ne`, `line_coord_of_ne_zero`.
* `multiExponents_of_half_le`.

## References

* Shota Maehara, *On an exponent-preserving duality for Coxeter multiarrangements of type
  $B_2$*, arXiv:2610.36547 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open MvPolynomial (C X pderiv)
open PaperLib.Projectivization (hyperplane hyperplane_injective mem_hyperplane_iff_rep)

section PolynomialHelpers

/-- Dehomogenizes a bivariate polynomial `P ∈ K[x₀, x₁]` at `x₀ = 1, x₁ = t`. -/
noncomputable def dehomogY (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 ↦ if i = 0 then 1 else Polynomial.X)

@[simp] lemma dehomogY_C (K : Type*) [Field K] (c : K) :
    dehomogY K (C c) = Polynomial.C c := by
  simp [dehomogY]

@[simp] lemma dehomogY_X_zero (K : Type*) [Field K] :
    dehomogY K (X 0) = 1 := by
  simp [dehomogY]

@[simp] lemma dehomogY_X_one (K : Type*) [Field K] :
    dehomogY K (X 1) = Polynomial.X := by
  simp [dehomogY]

/-- Homogenizes a univariate polynomial `p ∈ K[t]` to degree `d` in `K[x₀, x₁]`. -/
noncomputable def homogOfPoly {K : Type*} [Field K] (d : ℕ) (p : Polynomial K) :
    MvPolynomial (Fin 2) K :=
  ∑ i ∈ Finset.range (d + 1), (C (p.coeff i) : MvPolynomial (Fin 2) K) * X 1 ^ i * X 0 ^ (d - i)

@[simp] lemma homogOfPoly_zero (K : Type*) [Field K] (d : ℕ) :
    homogOfPoly d (0 : Polynomial K) = 0 := by
  simp [homogOfPoly]

/-- `homogOfPoly d p` is homogeneous of degree `d`. -/
lemma isHomogeneous_homogOfPoly {K : Type*} [Field K] (d : ℕ) (p : Polynomial K) :
    (homogOfPoly d p).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ d fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have h1 : ((C (p.coeff i) : MvPolynomial (Fin 2) K) * X 1 ^ i).IsHomogeneous (0 + i) :=
    (MvPolynomial.isHomogeneous_C (Fin 2) (p.coeff i)).mul
      (by simpa only [one_mul] using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).pow i)
  have h2 := h1.mul ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow (d - i))
  simpa only [one_mul, show 0 + i + (d - i) = d by omega] using h2

/-- Dehomogenizing `homogOfPoly d p` recovers `p` whenever `p.natDegree ≤ d`. -/
lemma dehomogY_homogOfPoly {K : Type*} [Field K] {d : ℕ} {p : Polynomial K}
    (hdeg : p.natDegree ≤ d) :
    dehomogY K (homogOfPoly d p) = p := by
  rw [homogOfPoly, map_sum]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      dehomogY K ((C (p.coeff i) : MvPolynomial (Fin 2) K) * X 1 ^ i * X 0 ^ (d - i)) =
        Polynomial.C (p.coeff i) * Polynomial.X ^ i := fun i _ ↦ by
    simp [map_mul, map_pow]
  rw [Finset.sum_congr rfl hterm]
  have hp : p = ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    ext n
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < d + 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hin
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hin
      · intro hni; exact (hni (Finset.mem_range.mpr hn)).elim
    · have hlt : p.natDegree < n := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
      rw [Finset.mem_range] at hi
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) hn
  exact hp.symm

/-- Homogenizing `dehomogY K P` at degree `d` recovers `P` whenever `P.IsHomogeneous d`. -/
lemma homogOfPoly_dehomogY {K : Type*} [Field K] {d : ℕ} {P : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous d) :
    homogOfPoly d (dehomogY K P) = P := by
  classical
  have hP_sum : P = ∑ i ∈ Finset.range (d + 1),
      (C (P.coeff (Finsupp.single 1 i + Finsupp.single 0 (d - i))) : MvPolynomial (Fin 2) K) *
        X 1 ^ i * X 0 ^ (d - i) := by
    ext μ
    rw [MvPolynomial.coeff_sum]
    by_cases hμ : μ ∈ P.support
    · have h01 := hP (MvPolynomial.mem_support_iff.mp hμ)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at h01
      have hdeg : μ 0 + μ 1 = d := by simpa using h01
      have hlt : μ 1 < d + 1 := by omega
      have hμ_eq : Finsupp.single (1 : Fin 2) (μ 1) + Finsupp.single 0 (d - μ 1) = μ := by
        ext j
        fin_cases j <;> simp [show d - μ 1 = μ 0 by omega]
      rw [Finset.sum_eq_single (μ 1)]
      · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
          hμ_eq]
        simp
      · intro i _ hi
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (1 : Fin 2) i + Finsupp.single 0 (d - i) ≠ μ := fun heq ↦ by
          have h1 := DFunLike.congr_fun heq 1
          simp only [add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
            Fin.isValue, one_ne_zero, ↓reduceIte, add_zero] at h1
          exact hi h1
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
      · intro hni
        exact (hni (Finset.mem_range.mpr hlt)).elim
    · rw [MvPolynomial.notMem_support_iff.mp hμ]
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      split_ifs with heq
      · rw [← heq, MvPolynomial.notMem_support_iff.mp hμ]
      · rfl
  have hdeh : dehomogY K P =
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C (P.coeff (Finsupp.single 1 i + Finsupp.single 0 (d - i))) *
          Polynomial.X ^ i := by
    conv_lhs => rw [hP_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [map_mul, map_pow]
  have hcoeff : ∀ i ∈ Finset.range (d + 1),
      (dehomogY K P).coeff i = P.coeff (Finsupp.single 1 i + Finsupp.single 0 (d - i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hdeh, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji
    · intro hni
      exact (hni (Finset.mem_range.mpr hi)).elim
  rw [homogOfPoly, Finset.sum_congr rfl fun i hi ↦ by rw [hcoeff i hi]]
  exact hP_sum.symm

/-- For `P.IsHomogeneous d`, `(dehomogY K P).natDegree ≤ d`. -/
lemma natDegree_dehomogY_le {K : Type*} [Field K] {d : ℕ} {P : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous d) :
    (dehomogY K P).natDegree ≤ d := by
  have hP_sum := (homogOfPoly_dehomogY hP).symm
  dsimp only [homogOfPoly] at hP_sum
  have hdeh : dehomogY K P =
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C ((dehomogY K P).coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [hP_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [map_mul, map_pow]
  rw [hdeh]
  refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma exists_crt_finset {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (m : ι → Polynomial K) (v : ι → Polynomial K)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (m i) (m j)) :
    ∃ r : Polynomial K, ∀ i ∈ s, m i ∣ r - v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun i hi ↦ by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨r₀, hr₀⟩ := ih (fun i hi j hj hij ↦
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have hcop_prod : IsCoprime (∏ j ∈ s, m j) (m a) :=
      IsCoprime.prod_left fun j hj ↦
        hcop j (Finset.mem_insert_of_mem hj) a (Finset.mem_insert_self a s)
          (fun heq ↦ ha (heq ▸ hj))
    obtain ⟨u, w, huw⟩ := hcop_prod
    refine ⟨r₀ + (v a - r₀) * u * ∏ j ∈ s, m j, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with hia | his
    · subst hia
      have hsub : (r₀ + (v i - r₀) * u * ∏ j ∈ s, m j) - v i =
          (v i - r₀) * (u * (∏ j ∈ s, m j) - 1) := by ring
      have hdvd : m i ∣ u * (∏ j ∈ s, m j) - 1 := by
        refine ⟨-w, ?_⟩
        calc u * (∏ j ∈ s, m j) - 1 = (u * (∏ j ∈ s, m j) + w * m i - 1) - m i * w := by ring
          _ = m i * -w := by rw [huw]; ring
      rw [hsub]
      exact dvd_mul_of_dvd_right hdvd (v i - r₀)
    · have hdvd_prod : m i ∣ ∏ j ∈ s, m j := Finset.dvd_prod_of_mem m his
      have hsub : (r₀ + (v a - r₀) * u * ∏ j ∈ s, m j) - v i =
          (r₀ - v i) + (v a - r₀) * u * ∏ j ∈ s, m j := by ring
      rw [hsub]
      exact dvd_add (hr₀ i his) (dvd_mul_of_dvd_right hdvd_prod ((v a - r₀) * u))

/-- A finite product of pairwise coprime elements dividing `z` also divides `z`. -/
lemma prod_dvd_of_pairwise_coprime {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R) (z : R) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ z) : (∏ i ∈ s, f i) ∣ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine IsCoprime.mul_dvd ?_ (hdvd a (Finset.mem_insert_self a s))
      (ih (fun i hi j hj hij ↦ hcop i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi)))
    exact IsCoprime.prod_right fun j hj ↦
      hcop a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun heq ↦ ha (heq ▸ hj))

/-- Distinct linear polynomials `X - C a` and `X - C b` over a field `K` are coprime. -/
lemma isCoprime_X_sub_C_of_ne {K : Type*} [Field K] {a b : K} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨-Polynomial.C (a - b)⁻¹, Polynomial.C (a - b)⁻¹, ?_⟩
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  calc -Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C a) +
        Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b)
      = Polynomial.C ((a - b)⁻¹ * (a - b)) := by
        rw [map_mul, map_sub]
        ring
    _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]

/-- Normalizes any line `H` in `ℙ K (Dual K (Fin 2 → K))` distinct from `ker (proj 0)` into the
monic form `b * (X 1 - c * X 0)` with `b : Kˣ` and `c : K` uniquely determining `H`. -/
lemma line_coord_of_ne_zero {K : Type*} [Field K] {H : ℙ K (Dual K (Fin 2 → K))}
    (hH0 : hyperplane H ≠ LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2))) :
    ∃ (b : Kˣ) (c : K),
      linearPoly H.rep = C (b : K) * (X 1 - C c * X 0) ∧
        ∀ H' : ℙ K (Dual K (Fin 2 → K)),
          hyperplane H' ≠ LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2)) →
          ∀ (b' : Kˣ) (c' : K),
            linearPoly H'.rep = C (b' : K) * (X 1 - C c' * X 0) →
            (H = H' ↔ c = c') := by
  set a : K := H.rep (Pi.single 0 1)
  set b0 : K := H.rep (Pi.single 1 1)
  have hb0 : b0 ≠ 0 := by
    intro hb
    apply hH0
    have hrep : H.rep = a • (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) := by
      refine LinearMap.ext fun v ↦ ?_
      have hv : v = v 0 • Pi.single 0 (1 : K) + v 1 • Pi.single 1 (1 : K) :=
        funext fun j ↦ by fin_cases j <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
      simp [a, b0, hb, mul_comm]
    have ha : a ≠ 0 := fun h0 ↦ H.rep_ne_zero (by rw [hrep, h0, zero_smul])
    ext v
    rw [mem_hyperplane_iff_rep, hrep]
    simp [ha]
  let b : Kˣ := Units.mk0 b0 hb0
  let c : K := -(a / b0)
  have hab : a = -(b0 * c) := by
    simp only [c, mul_neg, neg_neg]
    exact (mul_div_cancel₀ a hb0).symm
  have hlin : linearPoly H.rep = C (b : K) * (X 1 - C c * X 0) := by
    rw [linearPoly_def, Fin.sum_univ_two]
    change C a * X 0 + C b0 * X 1 = C b0 * (X 1 - C c * X 0)
    rw [hab, map_neg, map_mul]
    ring
  refine ⟨b, c, hlin, fun H' _ b' c' hlin' ↦ ?_⟩
  constructor
  · rintro rfl
    have hpol : (C (b : K) : MvPolynomial (Fin 2) K) * (X 1 - C c * X 0) =
        C (b' : K) * (X 1 - C c' * X 0) := hlin.symm.trans hlin'
    have h1 := congrArg (MvPolynomial.eval (Pi.single (1 : Fin 2) (1 : K))) hpol
    have h0 := congrArg (MvPolynomial.eval (Pi.single (0 : Fin 2) (1 : K))) hpol
    simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero, mul_one,
      zero_sub] at h1 h0
    rw [h1] at h0
    exact neg_inj.mp (mul_left_cancel₀ b'.ne_zero h0)
  · rintro rfl
    let u : Kˣ := b * b'⁻¹
    have hrep : H.rep = (u : K) • H'.rep := by
      apply linearPoly_injective
      rw [linearPoly_smul, hlin, hlin']
      have hu_eq : (C (u : K) : MvPolynomial (Fin 2) K) * C (b' : K) = C (b : K) := by
        rw [← map_mul C]
        congr 1
        simp [u]
      calc (C (b : K) : MvPolynomial (Fin 2) K) * (X 1 - C c * X 0)
          = (C (u : K) * C (b' : K)) * (X 1 - C c * X 0) := by rw [hu_eq]
        _ = C (u : K) * (C (b' : K) * (X 1 - C c * X 0)) := by ring
    have hmk := (Projectivization.mk_eq_mk_iff K H.rep H'.rep H.rep_ne_zero H'.rep_ne_zero).mpr
      ⟨u, by simpa [Units.smul_def] using hrep.symm⟩
    exact H.mk_rep.symm.trans (hmk.trans H'.mk_rep)

private lemma C_unit_pow_mul_dvd {K : Type*} [Field K] (u : Kˣ) (k : ℕ)
    {a b : MvPolynomial (Fin 2) K} (hab : a ∣ b) :
    C (u : K) ^ k * a ∣ C (u : K) * b := by
  obtain ⟨q, rfl⟩ := hab
  have hinv : (C ((u⁻¹ : Kˣ) : K) : MvPolynomial (Fin 2) K) ^ k * C (u : K) ^ k = 1 := by
    rw [← mul_pow, ← map_mul C, Units.inv_mul, map_one, one_pow]
  refine ⟨C ((u⁻¹ : Kˣ) : K) ^ k * C (u : K) * q, ?_⟩
  calc C (u : K) * (a * q)
      = (C ((u⁻¹ : Kˣ) : K) ^ k * C (u : K) ^ k) * (C (u : K) * (a * q)) := by
        rw [hinv, one_mul]
    _ = (C (u : K) ^ k * a) * (C ((u⁻¹ : Kˣ) : K) ^ k * C (u : K) * q) := by ring

end PolynomialHelpers

section WakefieldYuzvinsky

/-- **Wakefield–Yuzvinsky unbalanced `2`-multiarrangement theorem**: over an arbitrary field `K`,
if `(A, k)` is a central multiarrangement in a `2`-dimensional space `V` and `H₀ ∈ A` satisfies
`∑ J ∈ A, k J ≤ 2 * k H₀`, then `multiExponents A k = {k H₀, (∑ J ∈ A, k J) - k H₀}`. -/
theorem multiExponents_of_half_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (hdim : finrank K V = 2)
    {A : Finset (ℙ K (Dual K V))} (k : ℙ K (Dual K V) → ℕ) {H₀ : ℙ K (Dual K V)}
    (hH₀ : H₀ ∈ A) (hhalf : ∑ J ∈ A, k J ≤ 2 * k H₀) :
    multiExponents A k = {k H₀, (∑ J ∈ A, k J) - k H₀} := by
  classical
  let e₀ : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  obtain ⟨e₁, he₁⟩ := normalize_line_to_zero (K := K) (mapDual e₀ H₀)
  let e : V ≃ₗ[K] (Fin 2 → K) := e₀.trans e₁
  set B : Finset (ℙ K (Dual K (Fin 2 → K))) := mapCentral e A
  set m : ℙ K (Dual K (Fin 2 → K)) → ℕ := k ∘ mapDual e.symm
  set H₀' : ℙ K (Dual K (Fin 2 → K)) := mapDual e H₀
  have hH₀'_ker : hyperplane H₀' = LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2)) := by
    simpa [H₀', e, mapDual_trans] using he₁
  have hH₀'_mem : H₀' ∈ B := (mem_mapCentral_iff_exists e).mpr ⟨H₀, hH₀, rfl⟩
  have hm₀ : m H₀' = k H₀ := by simp [m, H₀', ← mapDual_symm]
  have hsum_eq : ∑ H' ∈ B, m H' = ∑ J ∈ A, k J := by
    dsimp only [B, m]
    rw [mapCentral_def, Finset.sum_map]
    exact Finset.sum_congr rfl fun J _ ↦ by
      change k (mapDual e.symm (mapDual e J)) = k J
      rw [← mapDual_symm, Equiv.symm_apply_apply]
  have hN_le : ∑ H' ∈ B.erase H₀', m H' ≤ k H₀ := by
    have hadd := Finset.add_sum_erase B m hH₀'_mem
    omega
  set N' : ℕ := ∑ H' ∈ B.erase H₀', m H'
  have hN'_eq : N' = (∑ J ∈ A, k J) - k H₀ := by
    have hadd := Finset.add_sum_erase B m hH₀'_mem
    omega
  have hne0 : ∀ H' ∈ B.erase H₀',
      hyperplane H' ≠ LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2)) := by
    intro H' hH' heq
    exact Finset.ne_of_mem_erase hH'
      (hyperplane_injective (heq.trans hH₀'_ker.symm))
  choose b c hbch using fun H' : ↥(B.erase H₀') ↦ line_coord_of_ne_zero (hne0 H'.val H'.property)
  set Q' : MvPolynomial (Fin 2) K :=
    ∏ H' : ↥(B.erase H₀'), (X 1 - C (c H') * X 0) ^ m H'.val
  have hQ'_hom : Q'.IsHomogeneous N' := by
    have h1 : ∀ H' : ↥(B.erase H₀'),
        ((X 1 - C (c H') * X 0 : MvPolynomial (Fin 2) K) ^ m H'.val).IsHomogeneous (m H'.val) :=
      fun H' ↦ by
        have hlin : (X 1 - C (c H') * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
          (MvPolynomial.isHomogeneous_X K 1).sub
            (by simpa only [one_mul] using
              (MvPolynomial.isHomogeneous_X K 0).C_mul (c H'))
        simpa using hlin.pow (m H'.val)
    have hprod := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun H' : ↥(B.erase H₀') ↦ (X 1 - C (c H') * X 0 : MvPolynomial (Fin 2) K) ^ m H'.val)
      (fun H' ↦ m H'.val) (fun H' _ ↦ h1 H')
    have hsum_coe : (∑ H' : ↥(B.erase H₀'), m H'.val) = N' :=
      Finset.sum_coe_sort (B.erase H₀') m
    rwa [hsum_coe] at hprod
  set M : Polynomial K :=
    ∏ H' : ↥(B.erase H₀'), (Polynomial.X - Polynomial.C (c H')) ^ m H'.val
  have hM_monic : M.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun H' _ ↦
      (Polynomial.monic_X_sub_C (c H')).pow (m H'.val)
  have hM_deg : M.natDegree = N' := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun H' _ ↦
      (Polynomial.monic_X_sub_C (c H')).pow (m H'.val)]
    have hterm : ∀ H' : ↥(B.erase H₀'),
        ((Polynomial.X - Polynomial.C (c H')) ^ m H'.val).natDegree = m H'.val := fun H' ↦
      (Polynomial.natDegree_pow _ _).trans (by simp)
    rw [Finset.sum_congr rfl fun H' _ ↦ hterm H']
    exact Finset.sum_coe_sort (B.erase H₀') m
  have hex_h : ∃ h : MvPolynomial (Fin 2) K,
      h.IsHomogeneous (k H₀) ∧
        ∀ H' : ↥(B.erase H₀'),
          (X 1 - C (c H') * X 0) ^ m H'.val ∣ h - C (c H') * X 0 ^ (k H₀) := by
    by_cases hM1 : M = 1
    · have hMdeg0 : N' = 0 := by rw [← hM_deg, hM1, Polynomial.natDegree_one]
      have hm0_all : ∀ H' : ↥(B.erase H₀'), m H'.val = 0 := fun H' ↦ by
        have h1 : m H'.val ≤ ∑ J : ↥(B.erase H₀'), m J.val :=
          Finset.single_le_sum (f := fun J : ↥(B.erase H₀') ↦ m J.val)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ H')
        rw [Finset.sum_coe_sort (B.erase H₀') m] at h1
        omega
      refine ⟨0, MvPolynomial.isHomogeneous_zero (Fin 2) K (k H₀), fun H' ↦ ?_⟩
      rw [hm0_all H', pow_zero]
      exact one_dvd _
    · have hM_pos : 0 < M.natDegree := by
        by_contra h0
        have hdeg0 : M.natDegree = 0 := by omega
        exact hM1 (Polynomial.eq_one_of_monic_natDegree_zero hM_monic hdeg0)
      have hcop : ∀ H₁ ∈ (Finset.univ : Finset ↥(B.erase H₀')),
          ∀ H₂ ∈ (Finset.univ : Finset ↥(B.erase H₀')), H₁ ≠ H₂ →
            IsCoprime ((Polynomial.X - Polynomial.C (c H₁)) ^ m H₁.val)
              ((Polynomial.X - Polynomial.C (c H₂)) ^ m H₂.val) := by
        intro H₁ _ H₂ _ h12
        have hc12 : c H₁ ≠ c H₂ := fun heq ↦ h12 <| Subtype.ext <|
          ((hbch H₁).2 H₂.val (hne0 H₂.val H₂.property) (b H₂) (c H₂) (hbch H₂).1).mpr heq
        exact (isCoprime_X_sub_C_of_ne hc12).pow
      obtain ⟨r, hr⟩ := exists_crt_finset Finset.univ
        (fun H' : ↥(B.erase H₀') ↦ (Polynomial.X - Polynomial.C (c H')) ^ m H'.val)
        (fun H' : ↥(B.erase H₀') ↦ Polynomial.C (c H')) hcop
      let h₀ : Polynomial K := r %ₘ M
      have hh₀_deg : h₀.natDegree < N' := by
        rw [← hM_deg]
        exact Polynomial.natDegree_modByMonic_lt r hM_monic hM1
      refine ⟨homogOfPoly (k H₀) h₀, isHomogeneous_homogOfPoly (k H₀) h₀, fun H' ↦ ?_⟩
      have hdvd_M : (Polynomial.X - Polynomial.C (c H')) ^ m H'.val ∣ M :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ H')
      have hdvd_sub : (Polynomial.X - Polynomial.C (c H')) ^ m H'.val ∣
          (h₀ - Polynomial.C (c H')) := by
        have hrem : h₀ = r - M * (r /ₘ M) :=
          eq_sub_of_add_eq (Polynomial.modByMonic_add_div r M)
        rw [hrem, show (r - M * (r /ₘ M)) - Polynomial.C (c H') =
          (r - Polynomial.C (c H')) - M * (r /ₘ M) by ring]
        exact dvd_sub (hr H' (Finset.mem_univ H')) (dvd_mul_of_dvd_left hdvd_M _)
      obtain ⟨q₁, hq₁⟩ := hdvd_sub
      have hdeg_lhs : (h₀ - Polynomial.C (c H')).natDegree ≤ k H₀ :=
        (Polynomial.natDegree_sub_le _ _).trans (by
          rw [Polynomial.natDegree_C]
          omega)
      have hm_le_k : m H'.val ≤ k H₀ := by
        have h1 : m H'.val ≤ ∑ J : ↥(B.erase H₀'), m J.val :=
          Finset.single_le_sum (f := fun J : ↥(B.erase H₀') ↦ m J.val)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ H')
        rw [Finset.sum_coe_sort (B.erase H₀') m] at h1
        omega
      have hdeg_q₁ : q₁.natDegree ≤ k H₀ - m H'.val := by
        by_cases hq0 : q₁ = 0
        · simp [hq0]
        · have hmon₁ : ((Polynomial.X - Polynomial.C (c H')) ^ m H'.val).Monic :=
            (Polynomial.monic_X_sub_C (c H')).pow (m H'.val)
          have hdeg_prod := Polynomial.natDegree_mul hmon₁.ne_zero hq0
          rw [← hq₁] at hdeg_prod
          have hdeg_fac : ((Polynomial.X - Polynomial.C (c H')) ^ m H'.val).natDegree = m H'.val :=
            (Polynomial.natDegree_pow _ _).trans (by simp)
          omega
      refine ⟨homogOfPoly (k H₀ - m H'.val) q₁, ?_⟩
      set L : MvPolynomial (Fin 2) K := X 1 - C (c H') * X 0
      have hL_hom : L.IsHomogeneous 1 :=
        (MvPolynomial.isHomogeneous_X K 1).sub
          (by simpa only [one_mul] using (MvPolynomial.isHomogeneous_X K 0).C_mul (c H'))
      have hhom_lhs : (homogOfPoly (k H₀) h₀ - C (c H') * X 0 ^ (k H₀)).IsHomogeneous (k H₀) :=
        (isHomogeneous_homogOfPoly (k H₀) h₀).sub
          (by simpa only [one_mul] using
            ((MvPolynomial.isHomogeneous_X K 0).pow (k H₀)).C_mul (c H'))
      have hhom_rhs : (L ^ m H'.val * homogOfPoly (k H₀ - m H'.val) q₁).IsHomogeneous (k H₀) := by
        have h := (hL_hom.pow (m H'.val)).mul (isHomogeneous_homogOfPoly (k H₀ - m H'.val) q₁)
        rw [show 1 * m H'.val + (k H₀ - m H'.val) = k H₀ by omega] at h
        exact h
      rw [← homogOfPoly_dehomogY hhom_lhs, ← homogOfPoly_dehomogY hhom_rhs]
      congr 1
      rw [map_sub, map_mul, map_pow, dehomogY_homogOfPoly (by omega),
        dehomogY_C, dehomogY_X_zero, one_pow, mul_one,
        map_mul, map_pow, map_sub, dehomogY_X_one, map_mul, dehomogY_C, dehomogY_X_zero,
        mul_one, dehomogY_homogOfPoly hdeg_q₁, hq₁]
  obtain ⟨h, hh_hom, hh_dvd⟩ := hex_h
  let θ₀ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    Q' • pderiv (R := K) (1 : Fin 2)
  let θ₁ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    ((X 0 : MvPolynomial (Fin 2) K) ^ (k H₀)) • pderiv (R := K) (0 : Fin 2) +
      h • pderiv (R := K) (1 : Fin 2)
  have hθ₀_hom : IsHomogeneousDeriv θ₀ N' := by
    simpa [θ₀] using isHomogeneousDeriv_smul hQ'_hom (isHomogeneousDeriv_pderiv (1 : Fin 2))
  have hθ₁_hom : IsHomogeneousDeriv θ₁ (k H₀) := by
    rw [isHomogeneousDeriv_iff]
    intro i
    have h1 : (((X 0 : MvPolynomial (Fin 2) K) ^ (k H₀) • pderiv (R := K) (0 : Fin 2))
        (X i)).IsHomogeneous (k H₀ + 0) := by
      simpa only [one_mul] using isHomogeneousDeriv_iff.mp (isHomogeneousDeriv_smul
        ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow (k H₀))
        (isHomogeneousDeriv_pderiv (0 : Fin 2))) i
    have h2 : ((h • pderiv (R := K) (1 : Fin 2)) (X i)).IsHomogeneous (k H₀ + 0) :=
      isHomogeneousDeriv_iff.mp (isHomogeneousDeriv_smul
        hh_hom (isHomogeneousDeriv_pderiv (1 : Fin 2))) i
    simpa [θ₁] using h1.add h2
  have hθ₀_mem : θ₀ ∈ logDerMultiSubmodule B m := by
    rw [mem_logDerMultiSubmodule_iff]
    intro H' hH'
    by_cases hH : H' = H₀'
    · subst hH
      obtain ⟨u, hu⟩ := linearPoly_eq_C_mul_X_zero_of_hyperplane_eq hH₀'_ker
      rw [hu]
      simp [θ₀]
    · have hH_er : H' ∈ B.erase H₀' := Finset.mem_erase.mpr ⟨hH, hH'⟩
      let H'' : ↥(B.erase H₀') := ⟨H', hH_er⟩
      have hlin := (hbch H'').1
      rw [hlin, mul_pow]
      have hderiv : θ₀ (C ((b H'') : K) * (X 1 - C (c H'') * X 0)) =
          C ((b H'') : K) * Q' := by
        dsimp only [θ₀]
        simp
        ring
      rw [hderiv]
      exact C_unit_pow_mul_dvd (b H'') (m H')
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ H''))
  have hθ₁_mem : θ₁ ∈ logDerMultiSubmodule B m := by
    rw [mem_logDerMultiSubmodule_iff]
    intro H' hH'
    by_cases hH : H' = H₀'
    · subst hH
      obtain ⟨u, hu⟩ := linearPoly_eq_C_mul_X_zero_of_hyperplane_eq hH₀'_ker
      rw [hu, mul_pow, hm₀]
      have hderiv : θ₁ (C (u : K) * X 0) = C (u : K) * X 0 ^ (k H₀) := by
        simp [θ₁]
        ring
      rw [hderiv]
      exact C_unit_pow_mul_dvd u (k H₀) dvd_rfl
    · have hH_er : H' ∈ B.erase H₀' := Finset.mem_erase.mpr ⟨hH, hH'⟩
      let H'' : ↥(B.erase H₀') := ⟨H', hH_er⟩
      have hlin := (hbch H'').1
      rw [hlin, mul_pow]
      have hderiv : θ₁ (C ((b H'') : K) * (X 1 - C (c H'') * X 0)) =
          C ((b H'') : K) * (h - C (c H'') * X 0 ^ (k H₀)) := by
        dsimp only [θ₁]
        simp
        ring
      rw [hderiv]
      exact C_unit_pow_mul_dvd (b H'') (m H') (hh_dvd H'')
  have hdet_eq : (saitoMatrix ![θ₀, θ₁]).det = - (X 0 ^ (k H₀) * Q') := by
    rw [det_saitoMatrix_fin_two]
    simp only [θ₀, θ₁, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
    ring
  have hassoc_mul : ∀ {x₁ y₁ x₂ y₂ : MvPolynomial (Fin 2) K},
      Associated x₁ y₁ → Associated x₂ y₂ → Associated (x₁ * x₂) (y₁ * y₂) := by
    rintro x₁ y₁ x₂ y₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    exact ⟨u₁ * u₂, by rw [Units.val_mul, ← hu₁, ← hu₂]; ring⟩
  have hQ_eq : Associated (- (X 0 ^ (k H₀) * Q')) (multiDefiningPoly B m) := by
    rw [multiDefiningPoly_def, ← Finset.mul_prod_erase B _ hH₀'_mem, hm₀]
    obtain ⟨u, hu⟩ := linearPoly_eq_C_mul_X_zero_of_hyperplane_eq hH₀'_ker
    have hhead : Associated (- X 0 ^ (k H₀)) (linearPoly H₀'.rep ^ (k H₀)) := by
      rw [hu, mul_pow, ← map_pow]
      exact ⟨Units.map (C : K →+* MvPolynomial (Fin 2) K).toMonoidHom (-(u ^ k H₀)), by
        simp [mul_comm]⟩
    have htail_gen : ∀ s : Finset ↥(B.erase H₀'),
        Associated (∏ H' ∈ s, (X 1 - C (c H') * X 0) ^ m H'.val)
          (∏ H' ∈ s, linearPoly H'.val.rep ^ m H'.val) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        refine hassoc_mul ?_ ih
        rw [(hbch a).1, mul_pow, ← map_pow]
        exact ⟨Units.map (C : K →+* MvPolynomial (Fin 2) K).toMonoidHom ((b a) ^ m a.val), by
          simp [mul_comm]⟩
    have htail : Associated Q' (∏ H' ∈ B.erase H₀', linearPoly H'.rep ^ m H') := by
      rw [← Finset.prod_coe_sort (B.erase H₀') (fun H' ↦ linearPoly H'.rep ^ m H')]
      exact htail_gen Finset.univ
    rw [show - (X 0 ^ (k H₀) * Q') = (- X 0 ^ (k H₀)) * Q' by ring]
    exact hassoc_mul hhead htail
  have hdet_assoc : Associated (saitoMatrix ![θ₀, θ₁]).det (multiDefiningPoly B m) :=
    hdet_eq ▸ hQ_eq
  rw [multiExponents_eq_of_saitoBasis e (θ := ![θ₀, θ₁]) (d := ![N', k H₀])
    (fun j ↦ by fin_cases j <;> exact ⟨‹_›, ‹_›⟩) hdet_assoc]
  rw [show (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} by decide]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, hN'_eq]
  exact Multiset.cons_swap _ _ _

end WakefieldYuzvinsky

end HyperplaneArrangement
