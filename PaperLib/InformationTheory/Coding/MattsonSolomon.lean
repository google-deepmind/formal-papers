module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.InformationTheory.Coding.ParityExtension

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Mattson–Solomon Polynomials, Conjugacy Constraints, and Exponent Sets

Algebraic theory of the Mattson–Solomon (discrete Fourier) polynomial transform over a field
extension `K / F` equipped with a primitive `n`-th root of unity `α : K`:

1. **Characteristic and coprimality guards**:
   `InformationTheory.Coding.natCast_ne_zero_of_isPrimitiveRoot` and
   `InformationTheory.Coding.coprime_card_of_isPrimitiveRoot`.
2. **Mattson–Solomon polynomial `InformationTheory.Coding.mattsonSolomonPoly`**: `F`-linear map
   `(Fin n → F) →ₗ[F] K[X]` sending `a` to `∑ j : Fin n, a(α⁻ʲ) zʲ`, degree bounds, inverse
   evaluation `eval_pow_mattsonSolomonPoly` (`A(αⁱ) = n * aᵢ`, and `= aᵢ` when `(n : F) = 1`),
   evaluation at zero (relating `A(0)` to `TauCeti.parityExtend a none`), injectivity, and cyclic
   shift compatibility `A(α z)` and `A(αᵇ z)`.
3. **Conjugacy constraint and inverse transform**: over a finite field `F` of cardinality `q`,
   coefficients satisfy `A_{(q·j) mod n} = Aⱼ^q`, and any `A : K[X]` of degree `< n` satisfying
   the conjugacy constraint comes from a unique word `a : Fin n → F`.
4. **Exponent sets and generator polynomials**: `InformationTheory.Coding.exponentSet` and
   `InformationTheory.Coding.cyclicCodeOfExponentSet`, equality with `TauCeti.cyclicCodeOfGenPoly`,
   cyclotomic-coset closure, dimension `#S`, and lattice order-embedding on `q`-closed subsets.
5. **Concrete non-vacuity witness** over `ZMod 2` in `GaloisField 2 2` at length `n = 3`.

## Main declarations

* `InformationTheory.Coding.natCast_ne_zero_of_isPrimitiveRoot`,
  `InformationTheory.Coding.coprime_card_of_isPrimitiveRoot`.
* `InformationTheory.Coding.mattsonSolomonPoly`,
  `InformationTheory.Coding.coeff_mattsonSolomonPoly`,
  `InformationTheory.Coding.degree_mattsonSolomonPoly_lt`,
  `InformationTheory.Coding.eval_pow_mattsonSolomonPoly`,
  `InformationTheory.Coding.eval_pow_mattsonSolomonPoly_of_natCast_eq_one`,
  `InformationTheory.Coding.eval_zero_mattsonSolomonPoly`,
  `InformationTheory.Coding.eval_zero_mattsonSolomonPoly_zmod_two`,
  `InformationTheory.Coding.mattsonSolomonPoly_injective`,
  `InformationTheory.Coding.mattsonSolomonPoly_symm_cyclicShift`,
  `InformationTheory.Coding.mattsonSolomonPoly_symm_cyclicShift_pow`,
  `InformationTheory.Coding.mattsonSolomonPoly_cyclicShift`.
* `InformationTheory.Coding.evalCodeword`,
  `InformationTheory.Coding.evalCodeword_mattsonSolomonPoly`,
  `InformationTheory.Coding.coeff_mattsonSolomonPoly_mul_card`,
  `InformationTheory.Coding.mem_range_algebraMap_evalCodeword_of_conjugacy`,
  `InformationTheory.Coding.existsUnique_codeword_of_conjugacy`.
* `InformationTheory.Coding.exponentSet`, `InformationTheory.Coding.mem_exponentSet_iff`,
  `InformationTheory.Coding.cyclicCodeOfExponentSet`,
  `InformationTheory.Coding.isCyclicCode_cyclicCodeOfExponentSet`,
  `InformationTheory.Coding.cyclicCodeOfGenPoly_eq_cyclicCodeOfExponentSet`,
  `InformationTheory.Coding.card_exponentSet_eq_finrank_cyclicCodeOfGenPoly`,
  `InformationTheory.Coding.exponentSet_subset_of_mem_cyclotomicCoset`,
  `InformationTheory.Coding.exists_genPoly_of_cyclotomicCoset_closed`,
  `InformationTheory.Coding.finrank_cyclicCodeOfExponentSet`,
  `InformationTheory.Coding.cyclicCodeOfExponentSet_le_iff`.
* `InformationTheory.Coding.mattsonSolomon_witness_zmod_two_three`.

## References

* Bin Zhang, Qin Huang, *Derivative Descendants and Ascendants of Binary Cyclic Codes, and
  Derivative Decoding*, arXiv:2209.09051 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace InformationTheory.Coding

/-! ### 1. Characteristic and coprimality from primitive roots of unity -/

section PrimitiveRootChar

/-- If `K` is a field containing a primitive `n`-th root of unity (`n ≠ 0`), then `(n : K) ≠ 0`.
-/
theorem natCast_ne_zero_of_isPrimitiveRoot_right {K : Type*} [Field K] {n : ℕ} [NeZero n]
    {α : K} (hα : IsPrimitiveRoot α n) : (n : K) ≠ 0 := by
  intro hn
  set p : ℕ := ringChar K
  rcases CharP.char_is_prime_or_zero K p with hp | hp0
  · have hdvd : p ∣ n := (CharP.cast_eq_zero_iff K p n).mp hn
    have _ : Fact p.Prime := ⟨hp⟩
    have _ : ExpChar K p := ExpChar.prime hp
    have hpow : (α ^ (n / p) - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, ← pow_mul, Nat.div_mul_cancel hdvd, hα.pow_eq_one, sub_self]
    have h1 : α ^ (n / p) = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
    have hdvd_n : n ∣ n / p := (hα.pow_eq_one_iff_dvd (n / p)).mp h1
    have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hdvd) hp.pos
    have hle : n ≤ n / p := Nat.le_of_dvd hpos hdvd_n
    have hlt : n / p < n := Nat.div_lt_self (NeZero.pos n) hp.one_lt
    omega
  · have hcp0 : CharP K 0 := hp0 ▸ (inferInstance : CharP K p)
    exact NeZero.ne n (zero_dvd_iff.mp ((CharP.cast_eq_zero_iff K 0 n).mp hn))

/-- If `K` is a field over `F` containing a primitive `n`-th root of unity (`n ≠ 0`), then
`(n : F) ≠ 0`. -/
theorem natCast_ne_zero_of_isPrimitiveRoot {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) : (n : F) ≠ 0 := by
  intro hn
  have hK : (n : K) = 0 := by
    rw [← map_natCast (algebraMap F K) n, hn, map_zero]
  exact natCast_ne_zero_of_isPrimitiveRoot_right hα hK

/-- If `F` is a finite field and `K / F` contains a primitive `n`-th root of unity (`n ≠ 0`), then
`Fintype.card F` is coprime to `n`. -/
theorem coprime_card_of_isPrimitiveRoot {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) : (Fintype.card F).Coprime n := by
  obtain ⟨p, _, k, hp, hcard⟩ := FiniteField.card' F
  have hnF : (n : F) ≠ 0 := natCast_ne_zero_of_isPrimitiveRoot hα
  have hndvd : ¬ p ∣ n := fun h ↦ hnF ((CharP.cast_eq_zero_iff F p n).mpr h)
  rw [hcard]
  exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (k : ℕ)

end PrimitiveRootChar

/-! ### 2. Mattson–Solomon polynomial and Fourier inversion -/

noncomputable section MattsonSolomonDef

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The **Mattson–Solomon polynomial** `F`-linear map `(Fin n → F) →ₗ[F] K[X]` associated to
`α : K`, mapping `a` to `∑ j : Fin n, a(α⁻ʲ) zʲ`. -/
def mattsonSolomonPoly {n : ℕ} (α : K) : (Fin n → F) →ₗ[F] K[X] where
  toFun a := ∑ j : Fin n,
    Polynomial.monomial (j : ℕ) (Polynomial.aeval (α⁻¹ ^ (j : ℕ)) (TauCeti.codewordToPoly a))
  map_add' a b := by
    simp only [map_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [map_smul, RingHom.id_apply, Polynomial.smul_monomial, Finset.smul_sum]

/-- Definitional expansion of `InformationTheory.Coding.mattsonSolomonPoly`. -/
theorem mattsonSolomonPoly_def {n : ℕ} (α : K) (a : Fin n → F) :
    mattsonSolomonPoly (F := F) α a = ∑ j : Fin n,
      Polynomial.monomial (j : ℕ) (Polynomial.aeval (α⁻¹ ^ (j : ℕ)) (TauCeti.codewordToPoly a)) :=
  (rfl)

private lemma coeff_mattsonSolomonPoly_eq_ite {n : ℕ} (α : K) (a : Fin n → F) (k : ℕ) :
    (mattsonSolomonPoly (F := F) α a).coeff k =
      if k < n then
        Polynomial.aeval (α⁻¹ ^ k) (TauCeti.codewordToPoly a)
      else 0 := by
  classical
  change (Polynomial.lcoeff K k) (mattsonSolomonPoly (F := F) α a) = _
  rw [mattsonSolomonPoly_def, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro j _ hj
      have hne : (j : ℕ) ≠ k := fun hval ↦ hj (Fin.ext hval)
      simp [hne]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (j : ℕ) ≠ k := fun hval ↦ h (hval ▸ j.isLt)
    simp [hne]

/-- For `j : Fin n`, the `j`-th coefficient of `mattsonSolomonPoly α a` equals `a(α⁻ʲ)`. -/
@[simp, grind =]
theorem coeff_mattsonSolomonPoly {n : ℕ} (α : K) (a : Fin n → F) (j : Fin n) :
    (mattsonSolomonPoly (F := F) α a).coeff (j : ℕ) =
      Polynomial.aeval (α⁻¹ ^ (j : ℕ)) (TauCeti.codewordToPoly a) := by
  rw [coeff_mattsonSolomonPoly_eq_ite]; simp [j.isLt]

/-- Coefficients of `mattsonSolomonPoly α a` at index `k ≥ n` vanish. -/
theorem coeff_mattsonSolomonPoly_of_ge {n : ℕ} (α : K) (a : Fin n → F) {k : ℕ} (hk : n ≤ k) :
    (mattsonSolomonPoly (F := F) α a).coeff k = 0 := by
  rw [coeff_mattsonSolomonPoly_eq_ite]; simp [Nat.not_lt.mpr hk]

/-- The degree of `mattsonSolomonPoly α a` is strictly less than `n`. -/
theorem degree_mattsonSolomonPoly_lt {n : ℕ} (α : K) (a : Fin n → F) :
    (mattsonSolomonPoly (F := F) α a).degree < (n : WithBot ℕ) :=
  (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun _ hm ↦ coeff_mattsonSolomonPoly_of_ge α a hm

/-- When `n ≠ 0`, `natDegree (mattsonSolomonPoly α a) < n`. -/
theorem natDegree_mattsonSolomonPoly_lt {n : ℕ} [NeZero n] (α : K) (a : Fin n → F) :
    (mattsonSolomonPoly (F := F) α a).natDegree < n := by
  by_cases h0 : mattsonSolomonPoly (F := F) α a = 0
  · rw [h0, Polynomial.natDegree_zero]; exact NeZero.pos n
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (degree_mattsonSolomonPoly_lt α a)

/-- Explicit sum expansion of the `j`-th Mattson–Solomon coefficient. -/
theorem coeff_mattsonSolomonPoly_eq_sum {n : ℕ} (α : K) (a : Fin n → F) (j : Fin n) :
    (mattsonSolomonPoly (F := F) α a).coeff (j : ℕ) =
      ∑ i : Fin n, algebraMap F K (a i) * (α⁻¹ ^ (j : ℕ)) ^ (i : ℕ) := by
  rw [coeff_mattsonSolomonPoly, TauCeti.aeval_codewordToPoly]

/-- At `z : ZMod n` (`n ≠ 0`), `(mattsonSolomonPoly α a).coeff z.val` equals
`Polynomial.aeval ((α ^ z.val)⁻¹) (TauCeti.codewordToPoly a)`. -/
theorem coeff_mattsonSolomonPoly_zmod {n : ℕ} [NeZero n] (α : K) (a : Fin n → F) (z : ZMod n) :
    (mattsonSolomonPoly (F := F) α a).coeff z.val =
      Polynomial.aeval ((α ^ z.val)⁻¹) (TauCeti.codewordToPoly a) := by
  have h := coeff_mattsonSolomonPoly (F := F) α a ⟨z.val, z.val_lt⟩
  simpa only [inv_pow] using h

private lemma sum_fin_pow_eq_ite [DecidableEq K] {n : ℕ} {w : K} (hw : w ^ n = 1) :
    ∑ j : Fin n, w ^ (j : ℕ) = if w = 1 then (n : K) else 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  split_ifs with h1
  · simp [h1]
  · have hmul := geom_sum_mul w n
    rw [hw, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h1)

/-- **Mattson–Solomon inversion formula**: for a primitive `n`-th root of unity `α : K`, evaluating
`mattsonSolomonPoly α a` at `α ^ i` recovers `(n : K) * algebraMap F K (a i)`. -/
theorem eval_pow_mattsonSolomonPoly {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    (a : Fin n → F) (i : Fin n) :
    (mattsonSolomonPoly (F := F) α a).eval (α ^ (i : ℕ)) = (n : K) * algebraMap F K (a i) := by
  classical
  rw [Polynomial.eval_eq_sum_range' (natDegree_mattsonSolomonPoly_lt α a),
    ← Fin.sum_univ_eq_sum_range]
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have hterm : ∀ j : Fin n,
      (mattsonSolomonPoly (F := F) α a).coeff (j : ℕ) * (α ^ (i : ℕ)) ^ (j : ℕ) =
        ∑ r : Fin n, algebraMap F K (a r) * (α⁻¹ ^ (r : ℕ) * α ^ (i : ℕ)) ^ (j : ℕ) := by
    intro j
    rw [coeff_mattsonSolomonPoly_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : (α⁻¹ ^ (j : ℕ)) ^ (r : ℕ) = (α⁻¹ ^ (r : ℕ)) ^ (j : ℕ) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [mul_assoc, mul_pow, hexp]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have horth : ∀ r : Fin n,
      ∑ j : Fin n, algebraMap F K (a r) * (α⁻¹ ^ (r : ℕ) * α ^ (i : ℕ)) ^ (j : ℕ) =
        if r = i then (n : K) * algebraMap F K (a i) else 0 := by
    intro r
    rw [← Finset.mul_sum]
    have hwn : (α⁻¹ ^ (r : ℕ) * α ^ (i : ℕ)) ^ n = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm (r : ℕ) n, pow_mul, inv_pow, hα.pow_eq_one, inv_one,
        one_pow, one_mul, ← pow_mul, mul_comm (i : ℕ) n, pow_mul, hα.pow_eq_one, one_pow]
    have hiff : α⁻¹ ^ (r : ℕ) * α ^ (i : ℕ) = 1 ↔ r = i := by
      rw [inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ hα0)]
      exact ⟨fun h ↦ Fin.ext (hα.pow_inj r.isLt i.isLt h), fun h ↦ h ▸ rfl⟩
    rw [sum_fin_pow_eq_ite hwn]
    simp only [hiff]
    split_ifs with hri
    · subst hri; ring
    · simp
  simp_rw [horth]
  rw [Finset.sum_ite_eq']
  simp

/-- When `(n : F) = 1` (for example in characteristic `2` with odd `n`), evaluating
`mattsonSolomonPoly α a` at `α ^ i` recovers `algebraMap F K (a i)` directly. -/
theorem eval_pow_mattsonSolomonPoly_of_natCast_eq_one {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) (hn : (n : F) = 1) (a : Fin n → F) (i : Fin n) :
    (mattsonSolomonPoly (F := F) α a).eval (α ^ (i : ℕ)) = algebraMap F K (a i) := by
  have hnK : (n : K) = 1 := by
    rw [← map_natCast (algebraMap F K) n, hn, map_one]
  rw [eval_pow_mattsonSolomonPoly hα a i, hnK, one_mul]

/-- Evaluating `mattsonSolomonPoly α a` at `0` equals the coordinate sum
`∑ i : Fin n, algebraMap F K (a i)` when `n ≠ 0`. -/
theorem eval_zero_mattsonSolomonPoly {n : ℕ} [NeZero n] (α : K) (a : Fin n → F) :
    (mattsonSolomonPoly (F := F) α a).eval 0 = ∑ i : Fin n, algebraMap F K (a i) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  have h := coeff_mattsonSolomonPoly_eq_sum (F := F) α a ⟨0, NeZero.pos n⟩
  simpa using h

/-- Evaluating `mattsonSolomonPoly α a` at `0` recovers
`-algebraMap F K (TauCeti.parityExtend a none)`. -/
theorem eval_zero_mattsonSolomonPoly_eq_neg_parityExtend {n : ℕ} [NeZero n] (α : K)
    (a : Fin n → F) :
    (mattsonSolomonPoly (F := F) α a).eval 0 =
      -algebraMap F K (TauCeti.parityExtend a none) := by
  rw [eval_zero_mattsonSolomonPoly, TauCeti.parityExtend_none, map_neg, neg_neg, map_sum]

/-- For a primitive `n`-th root of unity `α` (`n ≠ 0`), `mattsonSolomonPoly α` is injective. -/
theorem mattsonSolomonPoly_injective {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) :
    Function.Injective (mattsonSolomonPoly (F := F) (n := n) α) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  ext i
  have hev := congrArg (Polynomial.eval (α ^ (i : ℕ))) ha
  rw [eval_pow_mattsonSolomonPoly hα a i, Polynomial.eval_zero] at hev
  have hnK : (n : K) ≠ 0 := natCast_ne_zero_of_isPrimitiveRoot_right hα
  exact (algebraMap F K).injective (by
    simpa [map_zero] using (mul_eq_zero.mp hev).resolve_left hnK)

private lemma coeff_comp_C_mul_X (p : K[X]) (c : K) (k : ℕ) :
    (p.comp (C c * X)).coeff k = p.coeff k * c ^ k := by
  classical
  conv_lhs => rw [p.as_sum_range]
  rw [Polynomial.sum_comp]
  change (Polynomial.lcoeff K k) (∑ i ∈ Finset.range (p.natDegree + 1),
    (Polynomial.monomial i (p.coeff i)).comp (C c * X)) = _
  rw [map_sum]
  have hterm : ∀ i : ℕ,
      (Polynomial.lcoeff K k) ((Polynomial.monomial i (p.coeff i)).comp (C c * X)) =
        if i = k then p.coeff k * c ^ k else 0 := fun i ↦ by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← map_mul, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.lcoeff_apply,
      Polynomial.coeff_monomial_apply]
    simp only [eq_comm (a := k) (b := i)]
    split_ifs with hik
    · subst hik; rfl
    · rfl
  simp_rw [hterm]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_ite_eq']; simp [hk]
  · have hpk : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Finset.sum_ite_eq']
    simp [hk, hpk]

/-- Left cyclic shifting a word `a` by one position sends its Mattson–Solomon polynomial `A(z)`
to `A(α z)`. -/
theorem mattsonSolomonPoly_symm_cyclicShift {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    (a : Fin n → F) :
    mattsonSolomonPoly (F := F) α ((TauCeti.cyclicShiftEquiv F n).symm a) =
      (mattsonSolomonPoly (F := F) α a).comp (C α * X) := by
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  ext k
  by_cases hk : k < n
  · let j : Fin n := ⟨k, hk⟩
    change (mattsonSolomonPoly (F := F) α ((TauCeti.cyclicShiftEquiv F n).symm a)).coeff j.val =
      ((mattsonSolomonPoly (F := F) α a).comp (C α * X)).coeff j.val
    rw [coeff_comp_C_mul_X, coeff_mattsonSolomonPoly_eq_sum, coeff_mattsonSolomonPoly_eq_sum,
      Finset.sum_mul]
    simp_rw [TauCeti.cyclicShiftEquiv_symm_apply]
    let f : Fin n → K := fun i ↦ algebraMap F K (a i) * (α⁻¹ ^ (j : ℕ)) ^ (i : ℕ) * α ^ (j : ℕ)
    have heq : ∑ x : Fin n, algebraMap F K (a (TauCeti.cyclicShiftPerm n x)) *
          (α⁻¹ ^ (j : ℕ)) ^ (x : ℕ) =
        ∑ x : Fin n, f (TauCeti.cyclicShiftPerm n x) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [f]
      rw [mul_assoc]
      congr 1
      have hmod : (TauCeti.cyclicShiftPerm n i : ℕ) = ((i : ℕ) + 1) % n :=
        TauCeti.cyclicShiftPerm_apply_val i
      have hpow_n : (α⁻¹ ^ (j : ℕ)) ^ n = 1 := by
        rw [← pow_mul, mul_comm (j : ℕ) n, pow_mul, inv_pow, hα.pow_eq_one, inv_one, one_pow]
      have hpow_eq : (α⁻¹ ^ (j : ℕ)) ^ (TauCeti.cyclicShiftPerm n i : ℕ) =
          (α⁻¹ ^ (j : ℕ)) ^ ((i : ℕ) + 1) := by
        rw [hmod]
        conv_rhs =>
          rw [← Nat.div_add_mod ((i : ℕ) + 1) n, pow_add, pow_mul, hpow_n, one_pow, one_mul]
      rw [hpow_eq, pow_succ, mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hα0), mul_one]
    exact heq.trans (Equiv.sum_comp (TauCeti.cyclicShiftPerm n) f)
  · have hge : n ≤ k := Nat.not_lt.mp hk
    rw [coeff_mattsonSolomonPoly_of_ge α _ hge, coeff_comp_C_mul_X,
      coeff_mattsonSolomonPoly_of_ge α a hge, zero_mul]

/-- Iterating the left cyclic shift `b` times sends `A(z)` to `A(αᵇ z)`. -/
theorem mattsonSolomonPoly_symm_cyclicShift_pow {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) (b : ℕ) (a : Fin n → F) :
    mattsonSolomonPoly (F := F) α (((TauCeti.cyclicShiftEquiv F n).symm ^ b) a) =
      (mattsonSolomonPoly (F := F) α a).comp (C (α ^ b) * X) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_apply_eq_comp, mattsonSolomonPoly_symm_cyclicShift hα, ih,
      Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, ← map_mul, pow_succ', mul_comm (α ^ b) α]

/-- Right cyclic shifting a word `a` by one position sends its Mattson–Solomon polynomial `A(z)`
to `A(α⁻¹ z)`. -/
theorem mattsonSolomonPoly_cyclicShift {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    (a : Fin n → F) :
    mattsonSolomonPoly (F := F) α (TauCeti.cyclicShift F n a) =
      (mattsonSolomonPoly (F := F) α a).comp (C α⁻¹ * X) := by
  let a' := TauCeti.cyclicShift F n a
  have ha : a = (TauCeti.cyclicShiftEquiv F n).symm a' :=
    ((TauCeti.cyclicShiftEquiv F n).symm_apply_apply a).symm
  have hleft := mattsonSolomonPoly_symm_cyclicShift hα a'
  rw [← ha] at hleft
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have hcomp := congrArg (fun p : K[X] ↦ p.comp (C α⁻¹ * X)) hleft
  rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα0, map_one, one_mul, Polynomial.comp_X] at hcomp
  exact hcomp.symm

/-- Inverse evaluation vector `i ↦ n⁻¹ * A(αⁱ)` in `K`. -/
def evalCodeword (n : ℕ) (α : K) (A : K[X]) : Fin n → K :=
  fun i : Fin n ↦ (n : K)⁻¹ * A.eval (α ^ (i : ℕ))

/-- Definitional formula for `InformationTheory.Coding.evalCodeword`. -/
theorem evalCodeword_def (n : ℕ) (α : K) (A : K[X]) :
    evalCodeword n α A = fun i : Fin n ↦ (n : K)⁻¹ * A.eval (α ^ (i : ℕ)) := (rfl)

@[simp, grind =]
theorem evalCodeword_apply (n : ℕ) (α : K) (A : K[X]) (i : Fin n) :
    evalCodeword n α A i = (n : K)⁻¹ * A.eval (α ^ (i : ℕ)) := (rfl)

/-- Evaluating `evalCodeword` on `mattsonSolomonPoly α a` recovers `algebraMap F K (a i)`. -/
theorem evalCodeword_mattsonSolomonPoly {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    (a : Fin n → F) (i : Fin n) :
    evalCodeword n α (mattsonSolomonPoly (F := F) α a) i = algebraMap F K (a i) := by
  have hnK : (n : K) ≠ 0 := natCast_ne_zero_of_isPrimitiveRoot_right hα
  rw [evalCodeword_apply, eval_pow_mattsonSolomonPoly hα a i, ← mul_assoc, inv_mul_cancel₀ hnK,
    one_mul]

end MattsonSolomonDef

/-- Over `ZMod 2`, evaluating `mattsonSolomonPoly α a` at `0` equals the parity-extension bit
`algebraMap (ZMod 2) K (TauCeti.parityExtend a none)`. -/
theorem eval_zero_mattsonSolomonPoly_zmod_two {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] (α : K) (a : Fin n → ZMod 2) :
    (mattsonSolomonPoly (F := ZMod 2) α a).eval 0 =
      algebraMap (ZMod 2) K (TauCeti.parityExtend a none) := by
  rw [eval_zero_mattsonSolomonPoly, TauCeti.parityExtend_none, ZMod.neg_eq_self_mod_two, map_sum]

/-! ### 3. Conjugacy constraint and inverse Mattson–Solomon transform -/

noncomputable section Conjugacy

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma pow_mod_eq_self_of_isPrimitiveRoot {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n)
    (u : ℕ) : α ^ (u % n) = α ^ u := by
  conv_rhs => rw [← Nat.div_add_mod u n]
  rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]

/-- **Conjugacy constraint** for Mattson–Solomon polynomials over a finite field `F` of cardinality
`q = Fintype.card F`: `A_{(q·j) mod n} = (Aⱼ)^q`. -/
theorem coeff_mattsonSolomonPoly_mul_card {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    (a : Fin n → F) (j : ZMod n) :
    (mattsonSolomonPoly (F := F) α a).coeff ((Fintype.card F : ZMod n) * j).val =
      ((mattsonSolomonPoly (F := F) α a).coeff j.val) ^ Fintype.card F := by
  set q : ℕ := Fintype.card F
  let φ := FiniteField.frobeniusAlgHom F K
  have hφ : ∀ x : K, φ x = x ^ q := fun x ↦ congrFun (FiniteField.coe_frobeniusAlgHom F K) x
  rw [coeff_mattsonSolomonPoly_zmod, coeff_mattsonSolomonPoly_zmod]
  rw [← hφ, TauCeti.aeval_codewordToPoly, TauCeti.aeval_codewordToPoly, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, AlgHom.commutes, map_pow, hφ, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul,
    ← pow_mul]
  congr 1
  rw [inv_pow, inv_pow]
  congr 1
  rw [← pow_mod_eq_self_of_isPrimitiveRoot hα ((↑q * j).val * (i : ℕ)),
    ← pow_mod_eq_self_of_isPrimitiveRoot hα (j.val * (q * (i : ℕ)))]
  congr 1
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, Nat.mul_assoc (q % n), Nat.mod_mul_mod,
    mul_left_comm q j.val]

/-- If `A : K[X]` has degree `< n` and satisfies the conjugacy constraint `A_{(q·j) mod n} = Aⱼ^q`,
then every inverse-transform value `evalCodeword n α A i` lies in the base field `F`. -/
theorem mem_range_algebraMap_evalCodeword_of_conjugacy {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {A : K[X]} (hdeg : A.degree < (n : WithBot ℕ))
    (hconj : ∀ j : ZMod n,
      A.coeff ((Fintype.card F : ZMod n) * j).val = (A.coeff j.val) ^ Fintype.card F)
    (i : Fin n) :
    evalCodeword n α A i ∈ Set.range (algebraMap F K) := by
  set q : ℕ := Fintype.card F
  have hcop : q.Coprime n := coprime_card_of_isPrimitiveRoot hα
  let φ := FiniteField.frobeniusAlgHom F K
  have hφ : ∀ x : K, φ x = x ^ q := fun x ↦ congrFun (FiniteField.coe_frobeniusAlgHom F K) x
  have hnatDeg : A.natDegree < n := by
    by_cases h0 : A = 0
    · rw [h0, Polynomial.natDegree_zero]; exact NeZero.pos n
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg
  have heval_pow : (A.eval (α ^ (i : ℕ))) ^ q = A.eval (α ^ (i : ℕ)) := by
    rw [Polynomial.eval_eq_sum_range' hnatDeg, ← Fin.sum_univ_eq_sum_range]
    let e : ZMod n ≃ Fin n :=
      ⟨fun z ↦ ⟨z.val, z.val_lt⟩, fun j ↦ (j.val : ZMod n),
       ZMod.natCast_zmod_val, fun j ↦ Fin.ext (ZMod.val_natCast_of_lt j.isLt)⟩
    have hsum_eq : ∑ j : Fin n, A.coeff (j : ℕ) * (α ^ (i : ℕ)) ^ (j : ℕ) =
        ∑ z : ZMod n, A.coeff z.val * (α ^ (i : ℕ)) ^ z.val :=
      (Fintype.sum_equiv e (fun z ↦ A.coeff z.val * (α ^ (i : ℕ)) ^ z.val)
        (fun j ↦ A.coeff (j : ℕ) * (α ^ (i : ℕ)) ^ (j : ℕ)) fun _ ↦ rfl).symm
    rw [hsum_eq, ← hφ, map_sum]
    have hterm : ∑ z : ZMod n, φ (A.coeff z.val * (α ^ (i : ℕ)) ^ z.val) =
        ∑ z : ZMod n,
          A.coeff ((q : ZMod n) * z).val * (α ^ (i : ℕ)) ^ ((q : ZMod n) * z).val := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [map_mul, hφ, hφ, ← hconj z]
      congr 1
      rw [← pow_mul, ← pow_mul, ← pow_mul,
        ← pow_mod_eq_self_of_isPrimitiveRoot hα ((i : ℕ) * (z.val * q)),
        ← pow_mod_eq_self_of_isPrimitiveRoot hα ((i : ℕ) * ((q : ZMod n) * z).val)]
      congr 1
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod, mul_comm z.val q]
    have hbi : Function.Bijective (fun z : ZMod n ↦ (q : ZMod n) * z) :=
      Finite.injective_iff_bijective.mp
        (((ZMod.isUnit_iff_coprime q n).mpr hcop).mul_right_injective)
    exact hterm.trans (Fintype.sum_bijective (fun z : ZMod n ↦ (q : ZMod n) * z) hbi
      (fun z : ZMod n ↦ A.coeff ((q : ZMod n) * z).val * (α ^ (i : ℕ)) ^ ((q : ZMod n) * z).val)
      (fun z : ZMod n ↦ A.coeff z.val * (α ^ (i : ℕ)) ^ z.val) fun _ ↦ rfl)
  have hn_mem : (n : K)⁻¹ ∈ Set.range (algebraMap F K) := by
    refine ⟨(n : F)⁻¹, ?_⟩
    rw [map_inv₀, map_natCast]
  have hev_mem : A.eval (α ^ (i : ℕ)) ∈ Set.range (algebraMap F K) :=
    (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp heval_pow
  rw [evalCodeword_apply]
  obtain ⟨c₁, hc₁⟩ := hn_mem
  obtain ⟨c₂, hc₂⟩ := hev_mem
  exact ⟨c₁ * c₂, by rw [map_mul, hc₁, hc₂]⟩

/-- **Inverse Mattson–Solomon theorem**: over a finite field `F`, any polynomial `A : K[X]` of
degree `< n` satisfying the conjugacy constraint `A_{(q·j) mod n} = Aⱼ^q` is the Mattson–Solomon
polynomial of a unique word `a : Fin n → F`. -/
theorem existsUnique_codeword_of_conjugacy {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {A : K[X]} (hdeg : A.degree < (n : WithBot ℕ))
    (hconj : ∀ j : ZMod n,
      A.coeff ((Fintype.card F : ZMod n) * j).val = (A.coeff j.val) ^ Fintype.card F) :
    ∃! a : Fin n → F, mattsonSolomonPoly (F := F) α a = A := by
  classical
  have hmem := mem_range_algebraMap_evalCodeword_of_conjugacy hα hdeg hconj
  let a : Fin n → F := fun i ↦ (hmem i).choose
  have ha_spec : ∀ i : Fin n, algebraMap F K (a i) = evalCodeword n α A i :=
    fun i ↦ (hmem i).choose_spec
  have ha_eq : mattsonSolomonPoly (F := F) α a = A := by
    have hnK : (n : K) ≠ 0 := natCast_ne_zero_of_isPrimitiveRoot_right hα
    have hagree : ∀ i : Fin n, (mattsonSolomonPoly (F := F) α a).eval (α ^ (i : ℕ)) =
        A.eval (α ^ (i : ℕ)) := fun i ↦ by
      rw [eval_pow_mattsonSolomonPoly hα a i, ha_spec i, evalCodeword_apply, ← mul_assoc,
        mul_inv_cancel₀ hnK, one_mul]
    by_contra hne
    set D : K[X] := mattsonSolomonPoly (F := F) α a - A
    have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
    have hD_deg : D.degree < (n : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt (degree_mattsonSolomonPoly_lt α a) hdeg)
    have hD_natDeg : D.natDegree < n :=
      (Polynomial.natDegree_lt_iff_degree_lt hD0).mpr hD_deg
    have hsub : Finset.univ.image (fun i : Fin n ↦ α ^ (i : ℕ)) ⊆ D.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hD0]
      simp [D, hagree i]
    have hcard_img : (Finset.univ.image fun i : Fin n ↦ α ^ (i : ℕ)).card = n := by
      rw [Finset.card_image_of_injective _ fun i j hij ↦ Fin.ext (hα.pow_inj i.isLt j.isLt hij),
        Finset.card_univ, Fintype.card_fin]
    have hle1 : n ≤ D.roots.toFinset.card := hcard_img ▸ Finset.card_le_card hsub
    have hle2 : D.roots.toFinset.card ≤ Multiset.card D.roots := Multiset.toFinset_card_le _
    have hle3 : Multiset.card D.roots ≤ D.natDegree := Polynomial.card_roots' D
    omega
  exact ⟨a, ha_eq, fun b hb ↦ mattsonSolomonPoly_injective hα (hb.trans ha_eq.symm)⟩

end Conjugacy

/-! ### 4. Exponent sets and generator polynomials -/

noncomputable section ExponentSets

/-- The cyclic linear code of length `n` over `F` consisting of all words whose Mattson–Solomon
polynomial has support contained in `S : Finset (ZMod n)`. -/
def cyclicCodeOfExponentSet (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} (α : K) (S : Finset (ZMod n)) : TauCeti.LinearCode F (Fin n) where
  carrier := { a : Fin n → F |
    ∀ j : ZMod n, j ∉ S → (mattsonSolomonPoly (F := F) α a).coeff j.val = 0 }
  zero_mem' := by simp
  add_mem' {a b} ha hb j hj := by
    rw [map_add, Polynomial.coeff_add, ha j hj, hb j hj, add_zero]
  smul_mem' c {a} ha j hj := by
    rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, ha j hj, smul_zero]

/-- Definitional carrier formula for `InformationTheory.Coding.cyclicCodeOfExponentSet`. -/
theorem cyclicCodeOfExponentSet_def (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} (α : K) (S : Finset (ZMod n)) :
    (cyclicCodeOfExponentSet F α S : Set (Fin n → F)) =
      { a : Fin n → F | ∀ j : ZMod n, j ∉ S → (mattsonSolomonPoly (F := F) α a).coeff j.val = 0 } :=
  (rfl)

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The **exponent set** of a generator polynomial `g : F[X]` with respect to a primitive `n`-th
root of unity `α : K`: `{ j : ZMod n | g(α⁻ʲ) ≠ 0 }`. -/
def exponentSet (n : ℕ) [NeZero n] (α : K) (g : F[X]) : Finset (ZMod n) :=
  @Finset.filter (ZMod n) (fun j ↦ Polynomial.aeval ((α ^ j.val)⁻¹) g ≠ 0)
    (Classical.decPred _) Finset.univ

/-- Definitional formula for `InformationTheory.Coding.exponentSet`. -/
theorem exponentSet_def (n : ℕ) [NeZero n] (α : K) (g : F[X]) :
    exponentSet n α g = @Finset.filter (ZMod n) (fun j ↦ Polynomial.aeval ((α ^ j.val)⁻¹) g ≠ 0)
      (Classical.decPred _) Finset.univ := (rfl)

/-- Membership in `exponentSet n α g` means `g(α⁻ʲ) ≠ 0`. -/
@[simp, grind =]
theorem mem_exponentSet_iff {n : ℕ} [NeZero n] {α : K} {g : F[X]} {j : ZMod n} :
    j ∈ exponentSet n α g ↔ Polynomial.aeval ((α ^ j.val)⁻¹) g ≠ 0 := by
  classical
  simp [exponentSet]

/-- A word belongs to `cyclicCodeOfExponentSet F α S` iff its Mattson–Solomon coefficients outside
`S` vanish. -/
@[simp, grind =]
theorem mem_cyclicCodeOfExponentSet_iff {n : ℕ} {α : K} {S : Finset (ZMod n)}
    {a : Fin n → F} :
    a ∈ cyclicCodeOfExponentSet F α S ↔
      ∀ j : ZMod n, j ∉ S → (mattsonSolomonPoly (F := F) α a).coeff j.val = 0 :=
  Iff.rfl

/-- Every `cyclicCodeOfExponentSet F α S` is a cyclic code when `α` is a primitive `n`-th root of
unity. -/
theorem isCyclicCode_cyclicCodeOfExponentSet {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) :
    TauCeti.IsCyclicCode (cyclicCodeOfExponentSet F α S) := by
  intro a ha j hj
  rw [mattsonSolomonPoly_cyclicShift hα, coeff_comp_C_mul_X, ha j hj, zero_mul]

private lemma isCoprime_X_sub_C_inv_pow {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    (a b : ZMod n) (hab : a ≠ b) :
    IsCoprime (X - C ((α ^ a.val)⁻¹)) (X - C ((α ^ b.val)⁻¹)) := by
  have hinj : Function.Injective (fun j : ZMod n ↦ (α ^ j.val)⁻¹) := fun x y h ↦
    ZMod.pow_val_injective hα (inv_injective h)
  exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hinj.ne hab)))

private lemma X_pow_sub_one_eq_prod_inv_roots {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) :
    (X ^ n - 1 : K[X]) = ∏ j : ZMod n, (X - C ((α ^ j.val)⁻¹)) := by
  have hmon : (∏ j : ZMod n, (X - C ((α ^ j.val)⁻¹))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg : (∏ j : ZMod n, (X - C ((α ^ j.val)⁻¹))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]; simp
  have hcop : ∀ a ∈ (Finset.univ : Finset (ZMod n)), ∀ b ∈ (Finset.univ : Finset (ZMod n)),
      a ≠ b → IsCoprime (X - C ((α ^ a.val)⁻¹)) (X - C ((α ^ b.val)⁻¹)) := fun a _ b _ hab ↦
    isCoprime_X_sub_C_inv_pow hα a b hab
  obtain ⟨q, hq⟩ : (∏ j : ZMod n, (X - C ((α ^ j.val)⁻¹))) ∣ (X ^ n - 1 : K[X]) := by
    refine Finset.prod_dvd_of_coprime hcop fun j _ ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, inv_pow, ← pow_mul,
      mul_comm, pow_mul, hα.pow_eq_one, one_pow, inv_one, sub_self]
  have hXn0 : (X ^ n - 1 : K[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_pow_sub_C (1 : K) (NeZero.ne n)).ne_zero
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [← C_1, natDegree_X_pow_sub_C,
      natDegree_mul hmon.ne_zero (fun h ↦ hXn0 (by simpa [h] using hq)), hdeg] at hd
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg leadingCoeff hq
    have hXn_mon : (X ^ n - 1 : K[X]).Monic := by
      simpa only [C_1] using monic_X_pow_sub_C (1 : K) (NeZero.ne n)
    rw [hXn_mon.leadingCoeff, leadingCoeff_mul, hmon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq1 : C (q.coeff 0) = (1 : K[X]) := by
    simpa [Polynomial.leadingCoeff, hq_deg] using congrArg C hq_lc
  rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hq1, mul_one]

private lemma dvd_mul_C_of_isUnit {R : Type*} [CommRing R] {x y : R[X]} {c : R} (hc : IsUnit c) :
    x * C c ∣ y ↔ x ∣ y := by
  rcases hc with ⟨u, rfl⟩
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨C (u : R) * q, by rw [hq]; ring⟩,
    fun ⟨q, hq⟩ ↦ ⟨C (↑u⁻¹ : R) * q, by
      rw [hq, mul_assoc, mul_left_comm (C (u : R)), ← mul_assoc (C (↑u⁻¹ : R)), ← map_mul,
        Units.inv_mul, map_one, one_mul]⟩⟩

omit [Algebra F K] in
private lemma map_dvd_map_of_ne_zero (f : F →+* K) {x y : F[X]} (hx : x ≠ 0) :
    x.map f ∣ y.map f ↔ x ∣ y := by
  have hx1 : (x * C x.leadingCoeff⁻¹).Monic := Polynomial.monic_mul_leadingCoeff_inv hx
  have hc0 : x.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hx)
  have huF : IsUnit x.leadingCoeff⁻¹ := isUnit_iff_ne_zero.mpr hc0
  have huK : IsUnit (f x.leadingCoeff⁻¹) := isUnit_iff_ne_zero.mpr ((map_ne_zero f).mpr hc0)
  have hL : x.map f ∣ y.map f ↔ (x * C x.leadingCoeff⁻¹).map f ∣ y.map f := by
    rw [Polynomial.map_mul, Polynomial.map_C, dvd_mul_C_of_isUnit huK]
  have hR : x ∣ y ↔ x * C x.leadingCoeff⁻¹ ∣ y := (dvd_mul_C_of_isUnit huF).symm
  rw [hL, Polynomial.map_dvd_map f (RingHom.injective f) hx1, ← hR]

private lemma associated_map_of_dvd_X_pow_sub_one {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    Associated (g.map (algebraMap F K))
      (∏ j ∈ (exponentSet n α g)ᶜ, (X - C ((α ^ j.val)⁻¹))) := by
  classical
  set Z : Finset (ZMod n) := (exponentSet n α g)ᶜ
  have hZ : ∀ j : ZMod n, j ∈ Z ↔ aeval ((α ^ j.val)⁻¹) g = 0 := fun j ↦ by simp [Z]
  have hcop : ∀ a ∈ (Finset.univ : Finset (ZMod n)), ∀ b ∈ (Finset.univ : Finset (ZMod n)),
      a ≠ b → IsCoprime (X - C ((α ^ a.val)⁻¹)) (X - C ((α ^ b.val)⁻¹)) := fun a _ b _ hab ↦
    isCoprime_X_sub_C_inv_pow hα a b hab
  let P_Z : K[X] := ∏ j ∈ Z, (X - C ((α ^ j.val)⁻¹))
  let P_S : K[X] := ∏ j ∈ exponentSet n α g, (X - C ((α ^ j.val)⁻¹))
  have hprod_split : P_Z * P_S = X ^ n - 1 := by
    dsimp [P_Z, P_S, Z]
    have huniv : (exponentSet n α g)ᶜ ∪ exponentSet n α g = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
      tauto
    rw [← Finset.prod_union disjoint_compl_left, huniv, ← X_pow_sub_one_eq_prod_inv_roots hα]
  have hPZ_dvd : P_Z ∣ g.map (algebraMap F K) := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ hcop a (Finset.mem_univ a) b
      (Finset.mem_univ b) hab) fun j hj ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
    exact (hZ j).mp hj
  have hg_dvd_PZ : g.map (algebraMap F K) ∣ P_Z := by
    have hg_dvd_prod : g.map (algebraMap F K) ∣ P_Z * P_S := by
      rw [hprod_split,
        ← show (X ^ n - 1 : F[X]).map (algebraMap F K) = (X ^ n - 1 : K[X]) by simp]
      exact Polynomial.map_dvd (algebraMap F K) hg
    have hcop_PS : IsCoprime (g.map (algebraMap F K)) P_S := by
      refine IsCoprime.prod_right fun j hj ↦ ?_
      have hndvd : ¬ (X - C ((α ^ j.val)⁻¹)) ∣ g.map (algebraMap F K) := fun h ↦
        (mem_exponentSet_iff.mp hj) (by
          rw [aeval_def, ← eval_map, ← IsRoot.def, ← dvd_iff_isRoot]; exact h)
      exact ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr hndvd).symm
    exact hcop_PS.dvd_of_dvd_mul_right hg_dvd_prod
  exact associated_of_dvd_dvd hg_dvd_PZ hPZ_dvd

/-- If `g ∣ X ^ n - 1` (`n ≠ 0`) and `α : K` is a primitive `n`-th root of unity, then
`TauCeti.cyclicCodeOfGenPoly n g` coincides with `cyclicCodeOfExponentSet F α (exponentSet n α g)`.
-/
theorem cyclicCodeOfGenPoly_eq_cyclicCodeOfExponentSet {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    TauCeti.cyclicCodeOfGenPoly n g = cyclicCodeOfExponentSet F α (exponentSet n α g) := by
  classical
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg
  have hassoc := associated_map_of_dvd_X_pow_sub_one hα hg
  have hcop : ∀ a ∈ (Finset.univ : Finset (ZMod n)), ∀ b ∈ (Finset.univ : Finset (ZMod n)),
      a ≠ b → IsCoprime (X - C ((α ^ a.val)⁻¹)) (X - C ((α ^ b.val)⁻¹)) := fun a _ b _ hab ↦
    isCoprime_X_sub_C_inv_pow hα a b hab
  ext a
  rw [TauCeti.mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfExponentSet_iff,
    ← map_dvd_map_of_ne_zero (algebraMap F K) hg0, hassoc.dvd_iff_dvd_left]
  constructor
  · intro hdvd j hj
    rw [coeff_mattsonSolomonPoly_zmod, aeval_def, ← eval_map, ← IsRoot.def, ← dvd_iff_isRoot]
    exact dvd_trans (Finset.dvd_prod_of_mem (fun j : ZMod n ↦ X - C ((α ^ j.val)⁻¹))
      (Finset.mem_compl.mpr hj)) hdvd
  · intro ha
    refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy ↦ hcop x (Finset.mem_univ x) y
      (Finset.mem_univ y) hxy) fun j hj ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def, ← coeff_mattsonSolomonPoly_zmod]
    exact ha j (Finset.mem_compl.mp hj)

/-- When `g ∣ X ^ n - 1` (`n ≠ 0`), `#(exponentSet n α g)` equals the `F`-dimension of
`TauCeti.cyclicCodeOfGenPoly n g`. -/
theorem card_exponentSet_eq_finrank_cyclicCodeOfGenPoly {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    #(exponentSet n α g) = Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) := by
  classical
  have hassoc := associated_map_of_dvd_X_pow_sub_one hα hg
  let P_Z : K[X] := ∏ j ∈ (exponentSet n α g)ᶜ, (X - C ((α ^ j.val)⁻¹))
  have hP0 : P_Z ≠ 0 := (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).ne_zero
  have hgK0 : g.map (algebraMap F K) ≠ 0 :=
    Polynomial.map_ne_zero (TauCeti.ne_zero_of_dvd_X_pow_sub_one hg)
  have hnat_eq : (g.map (algebraMap F K)).natDegree = P_Z.natDegree :=
    le_antisymm (Polynomial.natDegree_le_of_dvd hassoc.dvd hP0)
      (Polynomial.natDegree_le_of_dvd hassoc.symm.dvd hgK0)
  have hdeg : g.natDegree = #((exponentSet n α g)ᶜ) := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hnat_eq]
    dsimp [P_Z]
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]; simp
  rw [TauCeti.finrank_cyclicCodeOfGenPoly hg, hdeg, Finset.card_compl, ZMod.card]
  have hle : #(exponentSet n α g) ≤ n := by
    simpa [ZMod.card] using Finset.card_le_univ (exponentSet n α g)
  omega

/-- Over a finite field `F` of cardinality `q`, the exponent set of any `g : F[X]` is closed under
`q`-cyclotomic cosets. -/
theorem exponentSet_subset_of_mem_cyclotomicCoset [Fintype F] {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) (g : F[X]) {s : ZMod n} (hs : s ∈ exponentSet n α g) :
    ZMod.cyclotomicCoset n (Fintype.card F) s ⊆ exponentSet n α g := by
  set q : ℕ := Fintype.card F
  let φ := FiniteField.frobeniusAlgHom F K
  have hφ : ∀ x : K, φ x = x ^ q := fun x ↦ congrFun (FiniteField.coe_frobeniusAlgHom F K) x
  have hpow_step : ∀ x : K, aeval x g = 0 ↔ aeval (x ^ q) g = 0 := fun x ↦ by
    have hmap : φ (aeval x g) = aeval (x ^ q) g := by
      rw [← hφ, aeval_def, eval₂_eq_sum_range, map_sum, aeval_def, eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, AlgHom.commutes, map_pow]
    exact ⟨fun h ↦ by rw [← hmap, h, map_zero],
      fun h ↦ by rw [← hmap] at h; exact (map_eq_zero φ).mp h⟩
  have hpow_iter : ∀ (k : ℕ) (x : K), aeval x g = 0 ↔ aeval (x ^ q ^ k) g = 0 := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [ih x, pow_succ, pow_mul, hpow_step]
  intro y hy
  rcases ZMod.mem_cyclotomicCoset.mp hy with ⟨k, rfl⟩
  rw [mem_exponentSet_iff] at hs ⊢
  have hpow_eq : ((α ^ s.val)⁻¹) ^ q ^ k = (α ^ (s * (q : ZMod n) ^ k).val)⁻¹ := by
    rw [inv_pow, ← pow_mul]
    congr 1
    rw [ZMod.val_mul, ← Nat.cast_pow, ZMod.val_natCast, Nat.mul_mod_mod]
    exact (pow_mod_eq_self_of_isPrimitiveRoot hα (s.val * q ^ k)).symm
  intro hy0
  exact hs ((hpow_iter k _).mpr (by rwa [hpow_eq]))

/-- **Realizability of `q`-closed exponent sets**: if `S : Finset (ZMod n)` is closed under
`j ↦ q * j`, then there exists a monic `g : F[X]` dividing `X ^ n - 1` with `exponentSet n α g = S`
and `cyclicCodeOfExponentSet F α S = TauCeti.cyclicCodeOfGenPoly n g`. -/
theorem exists_genPoly_of_cyclotomicCoset_closed [Fintype F] {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (Fintype.card F : ZMod n) * s ∈ S) :
    ∃ g : F[X], g.Monic ∧ g ∣ X ^ n - 1 ∧ exponentSet n α g = S ∧
      cyclicCodeOfExponentSet F α S = TauCeti.cyclicCodeOfGenPoly n g := by
  classical
  set q : ℕ := Fintype.card F
  have hcop : q.Coprime n := coprime_card_of_isPrimitiveRoot hα
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime q hcop
  have hu : (u : ZMod n) = (q : ZMod n) := ZMod.coe_unitOfCoprime q hcop
  let P : K[X] := ∏ j ∈ Sᶜ, (X - C ((α ^ j.val)⁻¹))
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  let φ := FiniteField.frobeniusAlgHom F K
  have hφ : ∀ x : K, φ x = x ^ q := fun x ↦ congrFun (FiniteField.coe_frobeniusAlgHom F K) x
  have hSc_closed : ∀ j ∈ Sᶜ, (q : ZMod n) * j ∈ Sᶜ := fun j hj ↦ by
    rw [Finset.mem_compl] at hj ⊢
    intro hmem
    have hpow : ∀ k : ℕ, (q : ZMod n) ^ (k + 1) * j ∈ S := fun k ↦ by
      induction k with
      | zero => simpa using hmem
      | succ k ih =>
        rw [pow_succ', mul_assoc]
        exact hS _ ih
    have hord : 0 < orderOf u := (isOfFinOrder_of_finite u).orderOf_pos
    have h1 : (q : ZMod n) ^ orderOf u = 1 := by
      rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    have hj_mem := hpow (orderOf u - 1)
    rw [Nat.sub_add_cancel hord, h1, one_mul] at hj_mem
    exact hj hj_mem
  have hSc_bij : Sᶜ.image (fun j : ZMod n ↦ (q : ZMod n) * j) = Sᶜ := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩; exact hSc_closed j hj
    · have hinj_mul := ((ZMod.isUnit_iff_coprime q n).mpr hcop).mul_right_injective
      rw [Finset.card_image_of_injective _ hinj_mul]
  have hP_fixed : P.map (φ : K →+* K) = P := by
    dsimp [P]
    rw [Polynomial.map_prod]
    have hstep : ∏ j ∈ Sᶜ, (X - C ((α ^ j.val)⁻¹)).map (φ : K →+* K) =
        ∏ j ∈ Sᶜ, (X - C ((α ^ ((q : ZMod n) * j).val)⁻¹)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      change φ ((α ^ j.val)⁻¹) = _
      rw [hφ, inv_pow, ← pow_mul]
      congr 1
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, mul_comm j.val q]
      exact (pow_mod_eq_self_of_isPrimitiveRoot hα (q * j.val)).symm
    have himg :
        ∏ j ∈ Sᶜ.image (fun j : ZMod n ↦ (q : ZMod n) * j), (X - C ((α ^ j.val)⁻¹)) =
          ∏ j ∈ Sᶜ, (X - C ((α ^ ((q : ZMod n) * j).val)⁻¹)) :=
      Finset.prod_image fun a _ b _ hab ↦
        ((ZMod.isUnit_iff_coprime q n).mpr hcop).mul_right_injective hab
    rw [hSc_bij] at himg
    exact hstep.trans himg.symm
  have hcoeff_mem : ∀ k : ℕ, P.coeff k ∈ Set.range (algebraMap F K) := fun k ↦ by
    rw [← TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]
    have hk := congrArg (fun p : K[X] ↦ p.coeff k) hP_fixed
    rw [Polynomial.coeff_map] at hk
    exact (hφ _).symm.trans hk
  let g : F[X] := ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.monomial k (hcoeff_mem k).choose
  have hg_map : g.map (algebraMap F K) = P := by
    ext k
    rw [Polynomial.coeff_map]
    change (algebraMap F K) ((Polynomial.lcoeff F k) g) = P.coeff k
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hk : k < P.natDegree + 1
    · rw [Finset.sum_eq_single k (fun i _ hne ↦ by simp [hne])
        (fun hm ↦ absurd (Finset.mem_range.mpr hk) hm)]
      simp [(hcoeff_mem k).choose_spec]
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        simp [ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.not_lt.mp hk))]]
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hg_monic : g.Monic := Polynomial.monic_map_iff.mp (hg_map ▸ hP_monic)
  have hg_dvd : g ∣ X ^ n - 1 := by
    rw [← Polynomial.map_dvd_map (algebraMap F K) (algebraMap F K).injective hg_monic, hg_map,
      show (X ^ n - 1 : F[X]).map (algebraMap F K) = (X ^ n - 1 : K[X]) by simp,
      X_pow_sub_one_eq_prod_inv_roots hα]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have hg_exp : exponentSet n α g = S := by
    ext j
    rw [mem_exponentSet_iff, aeval_def, ← eval_map, hg_map, eval_prod, Finset.prod_ne_zero_iff]
    constructor
    · intro h
      by_contra hjS
      have h0 := h j (Finset.mem_compl.mpr hjS)
      simp only [eval_sub, eval_X, eval_C, sub_self, ne_eq, not_true_eq_false] at h0
    · intro hjS k hk
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      intro heq
      have hjk : k = j := ZMod.pow_val_injective hα (inv_injective heq.symm)
      subst hjk
      exact (Finset.mem_compl.mp hk) hjS
  refine ⟨g, hg_monic, hg_dvd, hg_exp, ?_⟩
  rw [cyclicCodeOfGenPoly_eq_cyclicCodeOfExponentSet hα hg_dvd, hg_exp]

/-- Dimension of `cyclicCodeOfExponentSet F α S` for any `q`-closed subset `S : Finset (ZMod n)`.
-/
theorem finrank_cyclicCodeOfExponentSet [Fintype F] {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (Fintype.card F : ZMod n) * s ∈ S) :
    Module.finrank F (cyclicCodeOfExponentSet F α S) = #S := by
  obtain ⟨g, _, hg_dvd, hg_exp, hcode⟩ := exists_genPoly_of_cyclotomicCoset_closed hα hS
  rw [hcode, ← card_exponentSet_eq_finrank_cyclicCodeOfGenPoly hα hg_dvd, hg_exp]

/-- Inclusion of `q`-closed exponent sets corresponds bijectively to inclusion of cyclic codes. -/
theorem cyclicCodeOfExponentSet_le_iff [Fintype F] {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {S₁ S₂ : Finset (ZMod n)}
    (hS₁ : ∀ s ∈ S₁, (Fintype.card F : ZMod n) * s ∈ S₁)
    (hS₂ : ∀ s ∈ S₂, (Fintype.card F : ZMod n) * s ∈ S₂) :
    cyclicCodeOfExponentSet F α S₁ ≤ cyclicCodeOfExponentSet F α S₂ ↔ S₁ ⊆ S₂ := by
  refine ⟨fun hle ↦ ?_, fun hsub a ha j hj ↦ ha j fun h1 ↦ hj (hsub h1)⟩
  have hinter_closed : ∀ s ∈ S₁ ∩ S₂, (Fintype.card F : ZMod n) * s ∈ S₁ ∩ S₂ := fun s hs ↦
    Finset.mem_inter.mpr ⟨hS₁ s (Finset.mem_inter.mp hs).1, hS₂ s (Finset.mem_inter.mp hs).2⟩
  have hinf_eq : cyclicCodeOfExponentSet F α (S₁ ∩ S₂) =
      cyclicCodeOfExponentSet F α S₁ ⊓ cyclicCodeOfExponentSet F α S₂ := by
    ext a
    simp only [Submodule.mem_inf, mem_cyclicCodeOfExponentSet_iff, Finset.mem_inter, not_and_or]
    exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Or.inl hj), fun j hj ↦ h j (Or.inr hj)⟩,
      fun ⟨h1, h2⟩ j hj ↦ hj.elim (h1 j) (h2 j)⟩
  have hcode_eq : cyclicCodeOfExponentSet F α (S₁ ∩ S₂) = cyclicCodeOfExponentSet F α S₁ := by
    rw [hinf_eq, inf_eq_left.mpr hle]
  have hcard_eq : #(S₁ ∩ S₂) = #S₁ := by
    rw [← finrank_cyclicCodeOfExponentSet hα hinter_closed, hcode_eq,
      finrank_cyclicCodeOfExponentSet hα hS₁]
  have heq : S₁ ∩ S₂ = S₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_eq.ge
  intro s hs
  exact (Finset.mem_inter.mp (heq ▸ hs)).2

end ExponentSets

/-! ### 5. Concrete non-vacuity witness on `ZMod 2` in `GaloisField 2 2` -/

section ConcreteWitness

/-- Over `ZMod 2` at length `3` inside `GaloisField 2 2`, there is a primitive `3`-rd root of
unity `α` for which `singleParityCheckCode (ZMod 2) (Fin 3)` equals `cyclicCodeOfGenPoly 3 (X - 1)`
with exponent set `{1, 2}`, dimension `2`, and nonzero word `![1, 1, 0]` satisfying both Fourier
inversion and the binary conjugacy constraint. -/
theorem mattsonSolomon_witness_zmod_two_three :
    ∃ α : GaloisField 2 2, IsPrimitiveRoot α 3 ∧
      exponentSet (F := ZMod 2) 3 α (X - 1) = ({1, 2} : Finset (ZMod 3)) ∧
      Module.finrank (ZMod 2)
        (cyclicCodeOfExponentSet (ZMod 2) α ({1, 2} : Finset (ZMod 3))) = 2 ∧
      (![1, 1, 0] : Fin 3 → ZMod 2) ∈
        cyclicCodeOfExponentSet (ZMod 2) α ({1, 2} : Finset (ZMod 3)) ∧
      (mattsonSolomonPoly (F := ZMod 2) α (![1, 1, 0] : Fin 3 → ZMod 2)).eval 0 = 0 ∧
      (mattsonSolomonPoly (F := ZMod 2) α (![1, 1, 0] : Fin 3 → ZMod 2)).coeff 2 =
        ((mattsonSolomonPoly (F := ZMod 2) α (![1, 1, 0] : Fin 3 → ZMod 2)).coeff 1) ^ 2 := by
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2)ˣ = 3 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
    norm_num
  have hnt : Nontrivial (GaloisField 2 2)ˣ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu⟩ := exists_ne (1 : (GaloisField 2 2)ˣ)
  have hord : orderOf u = 3 := by
    have hdvd : orderOf u ∣ 3 := hcard ▸ orderOf_dvd_card
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hu
    · exact h3
  have hord_coe : orderOf (u : GaloisField 2 2) = 3 :=
    (orderOf_units (y := u)).trans hord
  have hα : IsPrimitiveRoot (u : GaloisField 2 2) 3 := by
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨by rw [← hord_coe, pow_orderOf_eq_one],
      fun l hl ↦ hord_coe ▸ orderOf_dvd_of_pow_eq_one hl⟩
  have hα_ne : (u : GaloisField 2 2) ≠ 1 := fun h ↦ hu (Units.ext h)
  have hα_sq_ne : (u : GaloisField 2 2) ^ 2 ≠ 1 := fun h ↦
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((hα.pow_eq_one_iff_dvd 2).mp h)
  have hexp_eq :
      exponentSet (F := ZMod 2) 3 (u : GaloisField 2 2) (X - 1) = ({1, 2} : Finset (ZMod 3)) := by
    ext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    rcases hj with rfl | rfl | rfl
    · simp [mem_exponentSet_iff, h02]
    · have hv : (1 : ZMod 3).val = 1 := rfl
      simp [mem_exponentSet_iff, hv, sub_eq_zero, inv_eq_one, hα_ne]
    · have hv : (2 : ZMod 3).val = 2 := rfl
      simp [mem_exponentSet_iff, hv, sub_eq_zero, inv_eq_one, hα_sq_ne]
  refine ⟨(u : GaloisField 2 2), hα, hexp_eq, ?_, ?_, ?_, ?_⟩
  · have hclosed : ∀ s ∈ ({1, 2} : Finset (ZMod 3)), (Fintype.card (ZMod 2) : ZMod 3) * s ∈
        ({1, 2} : Finset (ZMod 3)) := by
      rw [ZMod.card]; decide
    rw [finrank_cyclicCodeOfExponentSet hα hclosed]
    decide
  · have hg_dvd : (X - 1 : (ZMod 2)[X]) ∣ X ^ 3 - 1 := ⟨X ^ 2 + X + 1, by ring⟩
    have heq := cyclicCodeOfGenPoly_eq_cyclicCodeOfExponentSet (F := ZMod 2) hα hg_dvd
    rw [← hexp_eq, ← heq, TauCeti.cyclicCodeOfGenPoly_X_sub_one, TauCeti.mem_singleParityCheckCode]
    decide
  · rw [eval_zero_mattsonSolomonPoly, ← map_sum]
    have hs : ∑ i : Fin 3, (![1, 1, 0] : Fin 3 → ZMod 2) i = 0 := by
      rw [Fin.sum_univ_three]
      simp
      rfl
    rw [hs, map_zero]
  · have hconj := coeff_mattsonSolomonPoly_mul_card hα (![1, 1, 0] : Fin 3 → ZMod 2) (1 : ZMod 3)
    have hv1 : (1 : ZMod 3).val = 1 := rfl
    have hv2 : (((2 : ℕ) : ZMod 3) * 1).val = 2 := rfl
    rw [ZMod.card, hv1, hv2] at hconj
    exact hconj

end ConcreteWitness

end InformationTheory.Coding
