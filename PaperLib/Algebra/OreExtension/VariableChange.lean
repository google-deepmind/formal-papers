module

public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import Mathlib.Data.Matrix.Basis
public import TauCeti.Algebra.OreExtension.Degree

/-!
# Affine Changes of Variable and Gauge Trivialization of Inner Skew Derivations

This module develops degree-preserving variable changes for an Ore extension `R[X; σ, δ]`
(`TauCeti.OreExtension σ δ`) over a `k`-algebra `R` and proves that every inner `σ`-derivation can
be untwisted to the zero derivation:

1. **Variable translations and gauge trivialization of inner skew derivations
   (`translateAlgEquiv`, `innerTrivializeAlgEquiv`, `exists_algEquiv_zero_of_isInner`)**:
   over any `k`-algebra ring `R` and `x : R`, there is a unique `k`-algebra equivalence
   `OreExtension σ (δ - SigmaDerivation.inner σ x) ≃ₐ[k] OreExtension σ δ` fixing `C a` and sending
   `X ↦ X - C x` (with inverse `X ↦ X + C x`). Without any domain or injectivity assumption on `R`
   or `σ`, it preserves both `natDegree` and `leadingCoeff`. Specializing to
   `δ = SigmaDerivation.inner σ x` produces a degree- and leading-coefficient-preserving
   `k`-algebra equivalence `OreExtension σ 0 ≃ₐ[k] OreExtension σ (SigmaDerivation.inner σ x)`, so
   every inner `σ`-derivation is gauge-equivalent to `0`.
2. **Unit variable scalings over a semiring (`conjTwist`, `scaleSigmaDerivation`,
   `scaleAlgEquiv`)**:
   over any `k`-algebra semiring `R` and unit `u : Rˣ`, conjugating `σ` by `u` (`conjTwist u σ`)
   and left-multiplying `δ` by `u` (`scaleSigmaDerivation u δ`) produces a `k`-algebra equivalence
   `OreExtension (conjTwist u σ) (scaleSigmaDerivation u δ) ≃ₐ[k] OreExtension σ δ` fixing `C a`,
   sending `X ↦ C ↑u * X` (inverse `X ↦ C ↑u⁻¹ * X`), and preserving `natDegree`.
3. **General affine variable changes over a ring and concrete matrix gauge witness
   (`affineSigmaDerivation`, `affineChangeAlgEquiv`,
   `exists_nontrivial_affine_gauge_matrix_int`)**:
   combining translation by `-v` with scaling by `u : Rˣ` yields the unique degree-preserving
   `k`-algebra equivalence
   `OreExtension (conjTwist u σ) (affineSigmaDerivation u v δ) ≃ₐ[k] OreExtension σ δ` fixing `C a`
   and sending `X ↦ C ↑u * X + C v` (inverse `X ↦ C ↑u⁻¹ * X - C (↑u⁻¹ * v)`). On
   `Matrix (Fin 2) (Fin 2) ℤ`, setting `↑u = 1 + E₀₁` and `v = E₁₀` exhibits a nontrivial gauge
   equivalence with `OreExtension (AlgHom.id ℤ _) 0` where both `conjTwist u σ₀ ≠ σ₀` and
   `affineSigmaDerivation u v δ₀ ≠ 0`.

## Main declarations

- `TauCeti.OreExtension.translateAlgEquiv`: degree- and leading-coefficient-preserving `k`-algebra
  equivalence `OreExtension σ (δ - SigmaDerivation.inner σ x) ≃ₐ[k] OreExtension σ δ` sending
  `X ↦ X - C x`.
- `TauCeti.OreExtension.algHom_eq_translateAlgEquiv`: uniqueness of `k`-algebra homomorphisms
  fixing `C a` and sending `X ↦ X - C x`.
- `TauCeti.OreExtension.natDegree_translateAlgEquiv`,
  `TauCeti.OreExtension.leadingCoeff_translateAlgEquiv`: preservation of `natDegree` and
  `leadingCoeff` under `translateAlgEquiv`.
- `TauCeti.OreExtension.innerTrivializeAlgEquiv`,
  `TauCeti.OreExtension.exists_algEquiv_zero_of_isInner`: gauge trivialization
  `OreExtension σ 0 ≃ₐ[k] OreExtension σ (SigmaDerivation.inner σ x)` of inner skew derivations.
- `TauCeti.OreExtension.conjTwist`, `TauCeti.OreExtension.scaleSigmaDerivation`,
  `TauCeti.OreExtension.scaleAlgEquiv`, `TauCeti.OreExtension.algHom_eq_scaleAlgEquiv`,
  `TauCeti.OreExtension.natDegree_scaleAlgEquiv`: unit conjugation of twists, left unit scaling of
  skew derivations, and the resulting degree-preserving `k`-algebra equivalence `X ↦ C ↑u * X`.
- `TauCeti.OreExtension.affineSigmaDerivation`, `TauCeti.OreExtension.affineChangeAlgEquiv`,
  `TauCeti.OreExtension.algHom_eq_affineChangeAlgEquiv`,
  `TauCeti.OreExtension.natDegree_affineChangeAlgEquiv`: general affine variable change
  `X ↦ C ↑u * X + C v`.
- `TauCeti.OreExtension.exists_nontrivial_affine_gauge_matrix_int`: concrete gauge witness over
  `Matrix (Fin 2) (Fin 2) ℤ` with nontrivial twist and nontrivial skew derivation isomorphic to the
  untwisted Ore extension.

## References

* Jooyoung Shin, *Jacobson radicals of Ore extensions*, arXiv:2405.16342 (2026) (source licensed
  under CC BY 4.0).
-/

noncomputable section

namespace TauCeti.OreExtension

/-! ### 1. Variable translation and inner skew derivation trivialization -/

section Translation

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}

private lemma sub_C_comm_C (δ : SigmaDerivation σ) (x a : R) :
    (X (σ := σ) (δ := δ) - C x) * C a =
      C (σ a) * (X - C x) + C ((δ - SigmaDerivation.inner σ x) a) := by
  rw [sub_mul, mul_sub, X_mul_C, ← C_mul, ← C_mul, SigmaDerivation.sub_apply,
    SigmaDerivation.inner_apply, map_sub, map_sub]
  abel

private lemma add_C_comm_C (δ : SigmaDerivation σ) (x a : R) :
    (X (σ := σ) (δ := δ - SigmaDerivation.inner σ x) + C x) * C a =
      C (σ a) * (X + C x) + C (δ a) := by
  rw [add_mul, mul_add, X_mul_C, ← C_mul, ← C_mul, SigmaDerivation.sub_apply,
    SigmaDerivation.inner_apply, map_sub, map_sub]
  abel

/-- The `k`-algebra isomorphism `R[X; σ, δ - δ_x] ≃ₐ[k] R[X; σ, δ]` fixing every constant `C a`
and translating the variable via `X ↦ X - C x`, with explicit inverse `X ↦ X + C x`. -/
public def translateAlgEquiv (δ : SigmaDerivation σ) (x : R) :
    OreExtension σ (δ - SigmaDerivation.inner σ x) ≃ₐ[k] OreExtension σ δ :=
  let fwd : OreExtension σ (δ - SigmaDerivation.inner σ x) →ₐ[k] OreExtension σ δ :=
    liftAlgHom CAlgHom (X - C x) fun a ↦ by
      simpa only [CAlgHom_eq_C] using sub_C_comm_C δ x a
  let bwd : OreExtension σ δ →ₐ[k] OreExtension σ (δ - SigmaDerivation.inner σ x) :=
    liftAlgHom CAlgHom (X + C x) fun a ↦ by
      simpa only [CAlgHom_eq_C] using add_C_comm_C δ x a
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext (fun a ↦ by simp [fwd, bwd]) (by simp [fwd, bwd]))
    (algHom_ext (fun a ↦ by simp [fwd, bwd]) (by simp [fwd, bwd]))

/-- `translateAlgEquiv δ x` fixes every constant `C a`. -/
@[simp, grind =]
public theorem translateAlgEquiv_C (δ : SigmaDerivation σ) (x a : R) :
    translateAlgEquiv δ x (C a) = C a := by
  simp [translateAlgEquiv]

/-- `translateAlgEquiv δ x` sends the indeterminate `X` to `X - C x`. -/
@[simp, grind =]
public theorem translateAlgEquiv_X (δ : SigmaDerivation σ) (x : R) :
    translateAlgEquiv δ x X = X - C x := by
  simp [translateAlgEquiv]

/-- The inverse of `translateAlgEquiv δ x` fixes every constant `C a`. -/
@[simp, grind =]
public theorem translateAlgEquiv_symm_C (δ : SigmaDerivation σ) (x a : R) :
    (translateAlgEquiv δ x).symm (C a) = C a := by
  simp [translateAlgEquiv]

/-- The inverse of `translateAlgEquiv δ x` sends the indeterminate `X` to `X + C x`. -/
@[simp, grind =]
public theorem translateAlgEquiv_symm_X (δ : SigmaDerivation σ) (x : R) :
    (translateAlgEquiv δ x).symm X = X + C x := by
  simp [translateAlgEquiv]

/-- `translateAlgEquiv δ x` sends `monomial n a` to `C a * (X - C x) ^ n`. -/
@[simp, grind =]
public theorem translateAlgEquiv_monomial (δ : SigmaDerivation σ) (x : R) (n : ℕ) (a : R) :
    translateAlgEquiv δ x (monomial n a) = C a * (X - C x) ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, translateAlgEquiv_C, translateAlgEquiv_X]

/-- The inverse of `translateAlgEquiv δ x` sends `monomial n a` to `C a * (X + C x) ^ n`. -/
@[simp, grind =]
public theorem translateAlgEquiv_symm_monomial (δ : SigmaDerivation σ) (x : R) (n : ℕ) (a : R) :
    (translateAlgEquiv δ x).symm (monomial n a) = C a * (X + C x) ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, translateAlgEquiv_symm_C,
    translateAlgEquiv_symm_X]

/-- Explicit evaluation formula for `translateAlgEquiv` at `X - C x`. -/
public theorem translateAlgEquiv_def (δ : SigmaDerivation σ) (x : R)
    (p : OreExtension σ (δ - SigmaDerivation.inner σ x)) :
    translateAlgEquiv δ x p = eval₂ CRingHom (X - C x) p := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [map_add, map_add, ih, translateAlgEquiv_monomial, eval₂_monomial, CRingHom_eq_C]

/-- Uniqueness of the variable-translation homomorphism: any `k`-algebra homomorphism
`OreExtension σ (δ - SigmaDerivation.inner σ x) →ₐ[k] OreExtension σ δ` fixing `C a` for all `a`
and sending `X ↦ X - C x` equals `(translateAlgEquiv δ x).toAlgHom`. -/
public theorem algHom_eq_translateAlgEquiv (δ : SigmaDerivation σ) (x : R)
    {f : OreExtension σ (δ - SigmaDerivation.inner σ x) →ₐ[k] OreExtension σ δ}
    (hC : ∀ a, f (C a) = C a) (hX : f X = X - C x) :
    f = (translateAlgEquiv δ x).toAlgHom :=
  algHom_ext
    (fun a ↦ (hC a).trans (translateAlgEquiv_C δ x a).symm)
    (hX.trans (translateAlgEquiv_X δ x).symm)

private lemma natDegree_X_add_C_le (δ : SigmaDerivation σ) (c : R) :
    natDegree (X (σ := σ) (δ := δ) + C c) ≤ 1 := by
  refine (natDegree_add_le X (C c)).trans ?_
  rw [natDegree_C, max_eq_left (Nat.zero_le _), X_eq_monomial]
  exact natDegree_monomial_le 1 1

private lemma coeff_X_add_C_one (δ : SigmaDerivation σ) (c : R) :
    coeff (X (σ := σ) (δ := δ) + C c) 1 = 1 := by
  simp

private lemma natDegree_X_add_C_pow_le_and_coeff (δ : SigmaDerivation σ) (c : R) (n : ℕ) :
    natDegree ((X (σ := σ) (δ := δ) + C c) ^ n) ≤ n ∧
      coeff ((X (σ := σ) (δ := δ) + C c) ^ n) n = 1 := by
  induction n with
  | zero =>
    rw [pow_zero, natDegree_one, ← C_one, coeff_C]
    exact ⟨le_rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨hdeg, hcoeff⟩
    refine ⟨?_, ?_⟩
    · rw [pow_succ]
      exact (natDegree_mul_le _ _).trans (Nat.add_le_add hdeg (natDegree_X_add_C_le δ c))
    · rw [pow_succ, coeff_mul_add_eq_of_natDegree_le hdeg (natDegree_X_add_C_le δ c), hcoeff,
        coeff_X_add_C_one, iterate_map_one, mul_one]

private lemma natDegree_eval_X_add_C_le {δ₁ δ₂ : SigmaDerivation σ}
    (f : OreExtension σ δ₁ →ₐ[k] OreExtension σ δ₂) (c : R)
    (hC : ∀ a, f (C a) = C a) (hX : f X = X + C c) (p : OreExtension σ δ₁) :
    (f p).natDegree ≤ p.natDegree := by
  refine natDegree_le_iff.mpr fun j hj ↦ ?_
  conv_lhs => rw [← sum_monomial_eq p]
  rw [map_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_deg : i ≤ p.natDegree :=
    le_natDegree_of_ne_zero (by simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi)
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hC, hX, coeff_C_mul]
  have hpow_le : natDegree ((X (σ := σ) (δ := δ₂) + C c) ^ i) ≤ i :=
    (natDegree_X_add_C_pow_le_and_coeff δ₂ c i).1
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpow_le (lt_of_le_of_lt hi_deg hj)), mul_zero]

private lemma coeff_eval_X_add_C_natDegree {δ₁ δ₂ : SigmaDerivation σ}
    (f : OreExtension σ δ₁ →ₐ[k] OreExtension σ δ₂) (c : R)
    (hC : ∀ a, f (C a) = C a) (hX : f X = X + C c) (p : OreExtension σ δ₁) :
    coeff (f p) p.natDegree = coeff p p.natDegree := by
  let m := p.natDegree
  change coeff (f p) m = coeff p m
  conv_lhs => rw [← sum_monomial_eq p]
  rw [map_sum, finsetSum_coeff]
  calc
    (∑ i ∈ p.toFinsupp.support, coeff (f (monomial i (coeff p i))) m) =
        coeff (f (monomial m (coeff p m))) m := by
      refine Finset.sum_eq_single m (fun i hi hne ↦ ?_) fun hmem ↦ ?_
      · have hi_deg : i ≤ m :=
          le_natDegree_of_ne_zero (by simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi)
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hC, hX, coeff_C_mul]
        have hpow_le : natDegree ((X (σ := σ) (δ := δ₂) + C c) ^ i) ≤ i :=
          (natDegree_X_add_C_pow_le_and_coeff δ₂ c i).1
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpow_le (lt_of_le_of_ne hi_deg hne)),
          mul_zero]
      · have hzero : coeff p m = 0 := by
          simpa only [coeff_def] using Finsupp.notMem_support_iff.mp hmem
        rw [hzero, map_zero, map_zero, coeff_zero]
    _ = coeff p m := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hC, hX, coeff_C_mul,
        (natDegree_X_add_C_pow_le_and_coeff δ₂ c m).2, mul_one]

/-- Variable translation `translateAlgEquiv` preserves `natDegree` without any domain or
injectivity hypothesis on `R` or `σ`. -/
@[simp, grind =]
theorem natDegree_translateAlgEquiv (δ : SigmaDerivation σ) (x : R)
    (p : OreExtension σ (δ - SigmaDerivation.inner σ x)) :
    (translateAlgEquiv δ x p).natDegree = p.natDegree := by
  have hfwd : (translateAlgEquiv δ x).toAlgHom X = X + C (-x) := by
    rw [AlgEquiv.coe_toAlgHom, translateAlgEquiv_X, map_neg, sub_eq_add_neg]
  refine le_antisymm
    (natDegree_eval_X_add_C_le (translateAlgEquiv δ x).toAlgHom (-x)
      (translateAlgEquiv_C δ x) hfwd p) ?_
  calc
    p.natDegree = ((translateAlgEquiv δ x).symm (translateAlgEquiv δ x p)).natDegree := by
      rw [AlgEquiv.symm_apply_apply]
    _ ≤ (translateAlgEquiv δ x p).natDegree :=
      natDegree_eval_X_add_C_le (translateAlgEquiv δ x).symm.toAlgHom x
        (translateAlgEquiv_symm_C δ x) (translateAlgEquiv_symm_X δ x) (translateAlgEquiv δ x p)

/-- The inverse of `translateAlgEquiv` preserves `natDegree`. -/
@[simp, grind =]
theorem natDegree_translateAlgEquiv_symm (δ : SigmaDerivation σ) (x : R)
    (q : OreExtension σ δ) :
    ((translateAlgEquiv δ x).symm q).natDegree = q.natDegree := by
  rw [← natDegree_translateAlgEquiv δ x, AlgEquiv.apply_symm_apply]

/-- Variable translation `translateAlgEquiv` preserves `leadingCoeff` without any domain or
injectivity hypothesis on `R` or `σ`. -/
@[simp, grind =]
theorem leadingCoeff_translateAlgEquiv (δ : SigmaDerivation σ) (x : R)
    (p : OreExtension σ (δ - SigmaDerivation.inner σ x)) :
    (translateAlgEquiv δ x p).leadingCoeff = p.leadingCoeff := by
  have hfwd : (translateAlgEquiv δ x).toAlgHom X = X + C (-x) := by
    rw [AlgEquiv.coe_toAlgHom, translateAlgEquiv_X, map_neg, sub_eq_add_neg]
  rw [leadingCoeff_def, leadingCoeff_def, natDegree_translateAlgEquiv]
  exact coeff_eval_X_add_C_natDegree (translateAlgEquiv δ x).toAlgHom (-x)
    (translateAlgEquiv_C δ x) hfwd p

/-- The inverse of `translateAlgEquiv` preserves `leadingCoeff`. -/
@[simp, grind =]
theorem leadingCoeff_translateAlgEquiv_symm (δ : SigmaDerivation σ) (x : R)
    (q : OreExtension σ δ) :
    ((translateAlgEquiv δ x).symm q).leadingCoeff = q.leadingCoeff := by
  rw [← leadingCoeff_translateAlgEquiv δ x, AlgEquiv.apply_symm_apply]

end Translation

section InnerTrivialization

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- Gauge trivialization of an inner skew derivation: the `k`-algebra isomorphism
`R[X; σ, 0] ≃ₐ[k] R[X; σ, δ_x]` fixing `C a` and sending `X ↦ X - C x` (with inverse
`X ↦ X + C x`). -/
noncomputable def innerTrivializeAlgEquiv (σ : R →ₐ[k] R) (x : R) :
    OreExtension σ 0 ≃ₐ[k] OreExtension σ (SigmaDerivation.inner σ x) :=
  let fwd : OreExtension σ 0 →ₐ[k] OreExtension σ (SigmaDerivation.inner σ x) :=
    liftAlgHom CAlgHom (X - C x) fun a ↦ by
      simp only [CAlgHom_eq_C]
      rw [sub_mul, mul_sub, X_mul_C, ← C_mul, ← C_mul, SigmaDerivation.inner_apply, map_sub]
      simp only [SigmaDerivation.zero_apply, map_zero, add_zero]
      abel
  let bwd : OreExtension σ (SigmaDerivation.inner σ x) →ₐ[k] OreExtension σ 0 :=
    liftAlgHom CAlgHom (X + C x) fun a ↦ by
      simp only [CAlgHom_eq_C]
      rw [add_mul, mul_add, X_mul_C, ← C_mul, ← C_mul, SigmaDerivation.inner_apply, map_sub]
      simp only [SigmaDerivation.zero_apply, map_zero, add_zero]
      abel
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext (fun a ↦ by simp [fwd, bwd]) (by simp [fwd, bwd]))
    (algHom_ext (fun a ↦ by simp [fwd, bwd]) (by simp [fwd, bwd]))

/-- `innerTrivializeAlgEquiv σ x` fixes every constant `C a`. -/
@[simp, grind =]
theorem innerTrivializeAlgEquiv_C (σ : R →ₐ[k] R) (x a : R) :
    innerTrivializeAlgEquiv σ x (C a) = C a := by
  simp [innerTrivializeAlgEquiv]

/-- `innerTrivializeAlgEquiv σ x` sends the indeterminate `X` to `X - C x`. -/
@[simp, grind =]
theorem innerTrivializeAlgEquiv_X (σ : R →ₐ[k] R) (x : R) :
    innerTrivializeAlgEquiv σ x X = X - C x := by
  simp [innerTrivializeAlgEquiv]

/-- The inverse of `innerTrivializeAlgEquiv σ x` fixes every constant `C a`. -/
@[simp, grind =]
theorem innerTrivializeAlgEquiv_symm_C (σ : R →ₐ[k] R) (x a : R) :
    (innerTrivializeAlgEquiv σ x).symm (C a) = C a := by
  simp [innerTrivializeAlgEquiv]

/-- The inverse of `innerTrivializeAlgEquiv σ x` sends the indeterminate `X` to `X + C x`. -/
@[simp, grind =]
theorem innerTrivializeAlgEquiv_symm_X (σ : R →ₐ[k] R) (x : R) :
    (innerTrivializeAlgEquiv σ x).symm X = X + C x := by
  simp [innerTrivializeAlgEquiv]

/-- `innerTrivializeAlgEquiv σ x` sends `monomial n a` to `C a * (X - C x) ^ n`. -/
@[simp, grind =]
theorem innerTrivializeAlgEquiv_monomial (σ : R →ₐ[k] R) (x : R) (n : ℕ) (a : R) :
    innerTrivializeAlgEquiv σ x (monomial n a) = C a * (X - C x) ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, innerTrivializeAlgEquiv_C,
    innerTrivializeAlgEquiv_X]

/-- Explicit evaluation formula for `innerTrivializeAlgEquiv` at `X - C x`. -/
theorem innerTrivializeAlgEquiv_def (σ : R →ₐ[k] R) (x : R) (p : OreExtension σ 0) :
    innerTrivializeAlgEquiv σ x p = eval₂ CRingHom (X - C x) p := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [map_add, map_add, ih, innerTrivializeAlgEquiv_monomial, eval₂_monomial, CRingHom_eq_C]

/-- `innerTrivializeAlgEquiv` preserves `natDegree` without any domain or injectivity hypothesis on
`R` or `σ`. -/
@[simp, grind =]
theorem natDegree_innerTrivializeAlgEquiv (σ : R →ₐ[k] R) (x : R) (p : OreExtension σ 0) :
    (innerTrivializeAlgEquiv σ x p).natDegree = p.natDegree := by
  have hfwd : (innerTrivializeAlgEquiv σ x).toAlgHom X = X + C (-x) := by
    rw [AlgEquiv.coe_toAlgHom, innerTrivializeAlgEquiv_X, map_neg, sub_eq_add_neg]
  refine le_antisymm
    (natDegree_eval_X_add_C_le (innerTrivializeAlgEquiv σ x).toAlgHom (-x)
      (innerTrivializeAlgEquiv_C σ x) hfwd p) ?_
  calc
    p.natDegree = ((innerTrivializeAlgEquiv σ x).symm (innerTrivializeAlgEquiv σ x p)).natDegree :=
      by rw [AlgEquiv.symm_apply_apply]
    _ ≤ (innerTrivializeAlgEquiv σ x p).natDegree :=
      natDegree_eval_X_add_C_le (innerTrivializeAlgEquiv σ x).symm.toAlgHom x
        (innerTrivializeAlgEquiv_symm_C σ x) (innerTrivializeAlgEquiv_symm_X σ x)
        (innerTrivializeAlgEquiv σ x p)

/-- `innerTrivializeAlgEquiv` preserves `leadingCoeff` without any domain or injectivity hypothesis
on `R` or `σ`. -/
@[simp, grind =]
theorem leadingCoeff_innerTrivializeAlgEquiv (σ : R →ₐ[k] R) (x : R) (p : OreExtension σ 0) :
    (innerTrivializeAlgEquiv σ x p).leadingCoeff = p.leadingCoeff := by
  have hfwd : (innerTrivializeAlgEquiv σ x).toAlgHom X = X + C (-x) := by
    rw [AlgEquiv.coe_toAlgHom, innerTrivializeAlgEquiv_X, map_neg, sub_eq_add_neg]
  rw [leadingCoeff_def, leadingCoeff_def, natDegree_innerTrivializeAlgEquiv]
  exact coeff_eval_X_add_C_natDegree (innerTrivializeAlgEquiv σ x).toAlgHom (-x)
    (innerTrivializeAlgEquiv_C σ x) hfwd p

/-- Every Ore extension by an inner `σ`-derivation is isomorphic as a `k`-algebra to the pure skew
polynomial extension `OreExtension σ 0` via an isomorphism fixing `C a` and preserving `natDegree`
and `leadingCoeff`. -/
theorem exists_algEquiv_zero_of_isInner {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    (hδ : δ.IsInner) :
    ∃ e : OreExtension σ 0 ≃ₐ[k] OreExtension σ δ,
      (∀ a, e (C a) = C a) ∧ (∀ p, (e p).natDegree = p.natDegree) ∧
        (∀ p, (e p).leadingCoeff = p.leadingCoeff) := by
  rcases hδ with ⟨x, rfl⟩
  exact ⟨innerTrivializeAlgEquiv σ x, innerTrivializeAlgEquiv_C σ x,
    natDegree_innerTrivializeAlgEquiv σ x, leadingCoeff_innerTrivializeAlgEquiv σ x⟩

end InnerTrivialization

/-! ### 2. Unit variable scaling over a semiring -/

section UnitScaling

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]

/-- Conjugation of a `k`-algebra endomorphism `σ : R →ₐ[k] R` by a unit `u : Rˣ`, sending
`a ↦ ↑u * σ a * ↑u⁻¹`. -/
def conjTwist (u : Rˣ) (σ : R →ₐ[k] R) : R →ₐ[k] R where
  toFun a := (u : R) * σ a * (↑u⁻¹ : R)
  map_one' := by simp
  map_mul' a b := by
    calc
      (u : R) * σ (a * b) * (↑u⁻¹ : R) = (u : R) * (σ a * σ b) * (↑u⁻¹ : R) := by rw [map_mul]
      _ = ((u : R) * σ a * (↑u⁻¹ : R)) * ((u : R) * σ b * (↑u⁻¹ : R)) := by
        simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' a b := by rw [map_add, mul_add, add_mul]
  commutes' c := by
    rw [AlgHom.commutes, ← Algebra.commutes c (u : R), mul_assoc, Units.mul_inv, mul_one]

/-- Explicit pointwise formula for `conjTwist`. -/
theorem conjTwist_def (u : Rˣ) (σ : R →ₐ[k] R) :
    (conjTwist u σ : R → R) = fun a ↦ (u : R) * σ a * (↑u⁻¹ : R) :=
  rfl

/-- Evaluation of the conjugated twist `conjTwist u σ` at `a`. -/
@[simp, grind =]
theorem conjTwist_apply (u : Rˣ) (σ : R →ₐ[k] R) (a : R) :
    conjTwist u σ a = (u : R) * σ a * (↑u⁻¹ : R) :=
  rfl

/-- Conjugating `σ` by `1 : Rˣ` leaves `σ` unchanged. -/
@[simp]
theorem conjTwist_one (σ : R →ₐ[k] R) : conjTwist (1 : Rˣ) σ = σ := by
  ext a
  simp

/-- Conjugation of algebra endomorphisms composes multiplicatively:
`conjTwist (u * v) σ = conjTwist u (conjTwist v σ)`. -/
theorem conjTwist_mul (u v : Rˣ) (σ : R →ₐ[k] R) :
    conjTwist (u * v) σ = conjTwist u (conjTwist v σ) := by
  ext a
  simp [mul_inv_rev, Units.val_mul, mul_assoc]

/-- Left scaling of a `σ`-derivation `δ` by a unit `u : Rˣ`, producing the `(conjTwist u σ)`-skew
derivation `a ↦ ↑u * δ a`. -/
def scaleSigmaDerivation (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) :
    SigmaDerivation (conjTwist u σ) where
  toLinearMap := (LinearMap.mulLeft k (u : R)).comp δ.toLinearMap
  leibniz' a b := by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, SigmaDerivation.coe_toLinearMap,
      conjTwist_apply, SigmaDerivation.leibniz, mul_add, mul_assoc, Units.inv_mul_cancel_left]
  map_one' := by simp

/-- Explicit pointwise formula for `scaleSigmaDerivation`. -/
theorem scaleSigmaDerivation_def (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) :
    (scaleSigmaDerivation u δ : R → R) = fun a ↦ (u : R) * δ a :=
  rfl

/-- Evaluation of the unit-scaled skew derivation `scaleSigmaDerivation u δ` at `a`. -/
@[simp, grind =]
theorem scaleSigmaDerivation_apply (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) (a : R) :
    scaleSigmaDerivation u δ a = (u : R) * δ a :=
  rfl

/-- Scaling the zero `σ`-derivation by `u` gives `0`. -/
@[simp]
theorem scaleSigmaDerivation_zero (u : Rˣ) (σ : R →ₐ[k] R) :
    scaleSigmaDerivation u (0 : SigmaDerivation σ) = 0 := by
  ext a
  simp

private lemma C_unit_mul_X_comm_C (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) (a : R) :
    (C (σ := σ) (δ := δ) (u : R) * X) * C a =
      C (conjTwist u σ a) * (C (u : R) * X) + C (scaleSigmaDerivation u δ a) := by
  calc
    (C (σ := σ) (δ := δ) (u : R) * X) * C a =
        C (u : R) * (C (σ a) * X + C (δ a)) := by rw [mul_assoc, X_mul_C]
    _ = C ((u : R) * σ a) * X + C ((u : R) * δ a) := by
      rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul]
    _ = C ((u : R) * σ a * (↑u⁻¹ : R) * (u : R)) * X + C ((u : R) * δ a) := by
      rw [mul_assoc ((u : R) * σ a), Units.inv_mul, mul_one]
    _ = C (conjTwist u σ a) * (C (u : R) * X) + C (scaleSigmaDerivation u δ a) := by
      rw [C_mul, mul_assoc, conjTwist_apply, scaleSigmaDerivation_apply]

private lemma C_unit_inv_mul_X_comm_C (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) (a : R) :
    (C (σ := conjTwist u σ) (δ := scaleSigmaDerivation u δ) (↑u⁻¹ : R) * X) * C a =
      C (σ a) * (C (↑u⁻¹ : R) * X) + C (δ a) := by
  have h1 : (↑u⁻¹ : R) * conjTwist u σ a = σ a * (↑u⁻¹ : R) := by
    rw [conjTwist_apply, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  have h2 : (↑u⁻¹ : R) * scaleSigmaDerivation u δ a = δ a := by
    rw [scaleSigmaDerivation_apply, ← mul_assoc, Units.inv_mul, one_mul]
  calc
    (C (σ := conjTwist u σ) (δ := scaleSigmaDerivation u δ) (↑u⁻¹ : R) * X) * C a =
        C (↑u⁻¹ : R) * (C (conjTwist u σ a) * X + C (scaleSigmaDerivation u δ a)) := by
      rw [mul_assoc, X_mul_C]
    _ = C ((↑u⁻¹ : R) * conjTwist u σ a) * X + C ((↑u⁻¹ : R) * scaleSigmaDerivation u δ a) := by
      rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul]
    _ = C (σ a) * (C (↑u⁻¹ : R) * X) + C (δ a) := by
      rw [h1, h2, C_mul, mul_assoc]

/-- The `k`-algebra isomorphism
`R[X; conjTwist u σ, scaleSigmaDerivation u δ] ≃ₐ[k] R[X; σ, δ]` fixing every constant `C a` and
scaling the variable via `X ↦ C ↑u * X`, with explicit inverse `X ↦ C ↑u⁻¹ * X`. -/
noncomputable def scaleAlgEquiv (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) :
    OreExtension (conjTwist u σ) (scaleSigmaDerivation u δ) ≃ₐ[k] OreExtension σ δ :=
  let fwd : OreExtension (conjTwist u σ) (scaleSigmaDerivation u δ) →ₐ[k] OreExtension σ δ :=
    liftAlgHom CAlgHom (C (u : R) * X) fun a ↦ by
      simpa only [CAlgHom_eq_C] using C_unit_mul_X_comm_C u δ a
  let bwd : OreExtension σ δ →ₐ[k] OreExtension (conjTwist u σ) (scaleSigmaDerivation u δ) :=
    liftAlgHom CAlgHom (C (↑u⁻¹ : R) * X) fun a ↦ by
      simpa only [CAlgHom_eq_C] using C_unit_inv_mul_X_comm_C u δ a
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext
      (fun a ↦ by simp [fwd, bwd])
      (by simp [fwd, bwd, ← mul_assoc, ← C_mul]))
    (algHom_ext
      (fun a ↦ by simp [fwd, bwd])
      (by simp [fwd, bwd, ← mul_assoc, ← C_mul]))

/-- `scaleAlgEquiv u δ` fixes every constant `C a`. -/
@[simp, grind =]
theorem scaleAlgEquiv_C (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) (a : R) :
    scaleAlgEquiv u δ (C a) = C a := by
  simp [scaleAlgEquiv]

/-- `scaleAlgEquiv u δ` sends the indeterminate `X` to `C ↑u * X`. -/
@[simp, grind =]
theorem scaleAlgEquiv_X (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) :
    scaleAlgEquiv u δ X = C (u : R) * X := by
  simp [scaleAlgEquiv]

/-- The inverse of `scaleAlgEquiv u δ` fixes every constant `C a`. -/
@[simp, grind =]
theorem scaleAlgEquiv_symm_C (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) (a : R) :
    (scaleAlgEquiv u δ).symm (C a) = C a := by
  simp [scaleAlgEquiv]

/-- The inverse of `scaleAlgEquiv u δ` sends the indeterminate `X` to `C ↑u⁻¹ * X`. -/
@[simp, grind =]
theorem scaleAlgEquiv_symm_X (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) :
    (scaleAlgEquiv u δ).symm X = C (↑u⁻¹ : R) * X := by
  simp [scaleAlgEquiv]

/-- `scaleAlgEquiv u δ` sends `monomial n a` to `C a * (C ↑u * X) ^ n`. -/
@[simp, grind =]
theorem scaleAlgEquiv_monomial (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) (n : ℕ) (a : R) :
    scaleAlgEquiv u δ (monomial n a) = C a * (C (u : R) * X) ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, scaleAlgEquiv_C, scaleAlgEquiv_X]

/-- Explicit evaluation formula for `scaleAlgEquiv` at `C ↑u * X`. -/
theorem scaleAlgEquiv_def (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ)
    (p : OreExtension (conjTwist u σ) (scaleSigmaDerivation u δ)) :
    scaleAlgEquiv u δ p = eval₂ CRingHom (C (u : R) * X) p := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [map_add, map_add, ih, scaleAlgEquiv_monomial, eval₂_monomial, CRingHom_eq_C]

/-- Uniqueness of the unit-scaling homomorphism: any `k`-algebra homomorphism
`OreExtension (conjTwist u σ) (scaleSigmaDerivation u δ) →ₐ[k] OreExtension σ δ` fixing `C a` for
all `a` and sending `X ↦ C ↑u * X` equals `(scaleAlgEquiv u δ).toAlgHom`. -/
theorem algHom_eq_scaleAlgEquiv (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ)
    {f : OreExtension (conjTwist u σ) (scaleSigmaDerivation u δ) →ₐ[k] OreExtension σ δ}
    (hC : ∀ a, f (C a) = C a) (hX : f X = C (u : R) * X) :
    f = (scaleAlgEquiv u δ).toAlgHom :=
  algHom_ext
    (fun a ↦ (hC a).trans (scaleAlgEquiv_C u δ a).symm)
    (hX.trans (scaleAlgEquiv_X u δ).symm)

private lemma natDegree_C_mul_X_pow_le {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) (c : R) (n : ℕ) :
    natDegree ((C (σ := σ) (δ := δ) c * X) ^ n) ≤ n := by
  have h1 : natDegree (C (σ := σ) (δ := δ) c * X) ≤ 1 := by
    have hmon : C (σ := σ) (δ := δ) c * X = monomial 1 c := by
      simpa only [pow_one] using C_mul_X_pow_eq_monomial (σ := σ) (δ := δ) c 1
    rw [hmon]
    exact natDegree_monomial_le 1 c
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (natDegree_mul_le _ _).trans (Nat.add_le_add ih h1)

private lemma natDegree_eval_C_mul_X_le {σ₁ σ₂ : R →ₐ[k] R}
    {δ₁ : SigmaDerivation σ₁} {δ₂ : SigmaDerivation σ₂}
    (f : OreExtension σ₁ δ₁ →ₐ[k] OreExtension σ₂ δ₂) (c : R)
    (hC : ∀ a, f (C a) = C a) (hX : f X = C c * X) (p : OreExtension σ₁ δ₁) :
    (f p).natDegree ≤ p.natDegree := by
  refine natDegree_le_iff.mpr fun j hj ↦ ?_
  conv_lhs => rw [← sum_monomial_eq p]
  rw [map_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_deg : i ≤ p.natDegree :=
    le_natDegree_of_ne_zero (by simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi)
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hC, hX, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_C_mul_X_pow_le δ₂ c i) (lt_of_le_of_lt hi_deg hj)),
    mul_zero]

/-- Unit variable scaling `scaleAlgEquiv` preserves `natDegree` without any domain or injectivity
hypothesis on `R` or `σ`. -/
@[simp, grind =]
theorem natDegree_scaleAlgEquiv (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ)
    (p : OreExtension (conjTwist u σ) (scaleSigmaDerivation u δ)) :
    (scaleAlgEquiv u δ p).natDegree = p.natDegree := by
  refine le_antisymm
    (natDegree_eval_C_mul_X_le (scaleAlgEquiv u δ).toAlgHom (u : R)
      (scaleAlgEquiv_C u δ) (scaleAlgEquiv_X u δ) p) ?_
  calc
    p.natDegree = ((scaleAlgEquiv u δ).symm (scaleAlgEquiv u δ p)).natDegree := by
      rw [AlgEquiv.symm_apply_apply]
    _ ≤ (scaleAlgEquiv u δ p).natDegree :=
      natDegree_eval_C_mul_X_le (scaleAlgEquiv u δ).symm.toAlgHom (↑u⁻¹ : R)
        (scaleAlgEquiv_symm_C u δ) (scaleAlgEquiv_symm_X u δ) (scaleAlgEquiv u δ p)

/-- The inverse of `scaleAlgEquiv` preserves `natDegree`. -/
@[simp, grind =]
theorem natDegree_scaleAlgEquiv_symm (u : Rˣ) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ)
    (q : OreExtension σ δ) :
    ((scaleAlgEquiv u δ).symm q).natDegree = q.natDegree := by
  rw [← natDegree_scaleAlgEquiv u δ, AlgEquiv.apply_symm_apply]

end UnitScaling

/-! ### 3. General affine variable changes over a ring -/

section AffineChange

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- The `(conjTwist u σ)`-skew derivation `a ↦ ↑u * δ a + v * a - conjTwist u σ a * v` governing
the affine substitution `X ↦ C ↑u * X + C v`. -/
def affineSigmaDerivation (u : Rˣ) (v : R) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) :
    SigmaDerivation (conjTwist u σ) :=
  scaleSigmaDerivation u δ - SigmaDerivation.inner (conjTwist u σ) (-v)

/-- Definitional decomposition of `affineSigmaDerivation` into unit scaling and an inner skew
derivation. -/
theorem affineSigmaDerivation_def (u : Rˣ) (v : R) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) :
    affineSigmaDerivation u v δ =
      scaleSigmaDerivation u δ - SigmaDerivation.inner (conjTwist u σ) (-v) :=
  rfl

/-- Evaluation of the affine-changed skew derivation `affineSigmaDerivation u v δ` at `a`. -/
@[simp, grind =]
theorem affineSigmaDerivation_apply (u : Rˣ) (v : R) {σ : R →ₐ[k] R}
    (δ : SigmaDerivation σ) (a : R) :
    affineSigmaDerivation u v δ a = (u : R) * δ a + v * a - conjTwist u σ a * v := by
  rw [affineSigmaDerivation_def, SigmaDerivation.sub_apply, scaleSigmaDerivation_apply,
    SigmaDerivation.inner_apply, neg_mul, mul_neg]
  abel

/-- The `k`-algebra isomorphism
`R[X; conjTwist u σ, affineSigmaDerivation u v δ] ≃ₐ[k] R[X; σ, δ]` fixing every constant `C a` and
sending `X ↦ C ↑u * X + C v` (with inverse `X ↦ C ↑u⁻¹ * X - C (↑u⁻¹ * v)`), constructed as the
composite of variable translation by `-v` and unit variable scaling by `u`. -/
noncomputable def affineChangeAlgEquiv (u : Rˣ) (v : R) {σ : R →ₐ[k] R}
    (δ : SigmaDerivation σ) :
    OreExtension (conjTwist u σ) (affineSigmaDerivation u v δ) ≃ₐ[k] OreExtension σ δ :=
  (translateAlgEquiv (scaleSigmaDerivation u δ) (-v)).trans (scaleAlgEquiv u δ)

/-- Decomposition of `affineChangeAlgEquiv` into `translateAlgEquiv` followed by `scaleAlgEquiv`. -/
theorem affineChangeAlgEquiv_def (u : Rˣ) (v : R) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) :
    affineChangeAlgEquiv u v δ =
      (translateAlgEquiv (scaleSigmaDerivation u δ) (-v)).trans (scaleAlgEquiv u δ) :=
  rfl

/-- `affineChangeAlgEquiv u v δ` fixes every constant `C a`. -/
@[simp, grind =]
theorem affineChangeAlgEquiv_C (u : Rˣ) (v : R) {σ : R →ₐ[k] R}
    (δ : SigmaDerivation σ) (a : R) :
    affineChangeAlgEquiv u v δ (C a) = C a :=
  ((scaleAlgEquiv u δ).congr_arg
    (translateAlgEquiv_C (scaleSigmaDerivation u δ) (-v) a)).trans
    (scaleAlgEquiv_C u δ a)

/-- `affineChangeAlgEquiv u v δ` sends the indeterminate `X` to `C ↑u * X + C v`. -/
@[simp, grind =]
theorem affineChangeAlgEquiv_X (u : Rˣ) (v : R) {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) :
    affineChangeAlgEquiv u v δ X = C (u : R) * X + C v := by
  change scaleAlgEquiv u δ (translateAlgEquiv (scaleSigmaDerivation u δ) (-v) X) =
    C (u : R) * X + C v
  rw [translateAlgEquiv_X, map_neg, sub_neg_eq_add, map_add, scaleAlgEquiv_X, scaleAlgEquiv_C]

/-- The inverse of `affineChangeAlgEquiv u v δ` fixes every constant `C a`. -/
@[simp, grind =]
theorem affineChangeAlgEquiv_symm_C (u : Rˣ) (v : R) {σ : R →ₐ[k] R}
    (δ : SigmaDerivation σ) (a : R) :
    (affineChangeAlgEquiv u v δ).symm (C a) = C a := by
  change (translateAlgEquiv (scaleSigmaDerivation u δ) (-v)).symm ((scaleAlgEquiv u δ).symm (C a)) =
    C a
  rw [scaleAlgEquiv_symm_C, translateAlgEquiv_symm_C]

/-- The inverse of `affineChangeAlgEquiv u v δ` sends the indeterminate `X` to
`C ↑u⁻¹ * X - C (↑u⁻¹ * v)`. -/
@[simp, grind =]
theorem affineChangeAlgEquiv_symm_X (u : Rˣ) (v : R) {σ : R →ₐ[k] R}
    (δ : SigmaDerivation σ) :
    (affineChangeAlgEquiv u v δ).symm X = C (↑u⁻¹ : R) * X - C ((↑u⁻¹ : R) * v) := by
  rw [AlgEquiv.symm_apply_eq, map_sub, map_mul, affineChangeAlgEquiv_C, affineChangeAlgEquiv_X,
    affineChangeAlgEquiv_C, mul_add, ← mul_assoc, ← C_mul, ← C_mul, Units.inv_mul, C_one, one_mul,
    add_sub_cancel_right]

/-- Uniqueness of the general affine variable change: any `k`-algebra homomorphism
`OreExtension (conjTwist u σ) (affineSigmaDerivation u v δ) →ₐ[k] OreExtension σ δ` fixing `C a`
for all `a` and sending `X ↦ C ↑u * X + C v` equals `(affineChangeAlgEquiv u v δ).toAlgHom`. -/
theorem algHom_eq_affineChangeAlgEquiv (u : Rˣ) (v : R) {σ : R →ₐ[k] R}
    (δ : SigmaDerivation σ)
    {f : OreExtension (conjTwist u σ) (affineSigmaDerivation u v δ) →ₐ[k] OreExtension σ δ}
    (hC : ∀ a, f (C a) = C a) (hX : f X = C (u : R) * X + C v) :
    f = (affineChangeAlgEquiv u v δ).toAlgHom :=
  algHom_ext
    (fun a ↦ (hC a).trans (affineChangeAlgEquiv_C u v δ a).symm)
    (hX.trans (affineChangeAlgEquiv_X u v δ).symm)

/-- General affine variable changes preserve `natDegree` on every Ore polynomial without any domain
or injectivity hypothesis on `R` or `σ`. -/
@[simp, grind =]
theorem natDegree_affineChangeAlgEquiv (u : Rˣ) (v : R) {σ : R →ₐ[k] R}
    (δ : SigmaDerivation σ)
    (p : OreExtension (conjTwist u σ) (affineSigmaDerivation u v δ)) :
    (affineChangeAlgEquiv u v δ p).natDegree = p.natDegree := by
  let p' : OreExtension (conjTwist u σ)
      (scaleSigmaDerivation u δ - SigmaDerivation.inner (conjTwist u σ) (-v)) := p
  change (scaleAlgEquiv u δ (translateAlgEquiv (scaleSigmaDerivation u δ) (-v) p')).natDegree =
    p'.natDegree
  rw [natDegree_scaleAlgEquiv, natDegree_translateAlgEquiv]

/-- The inverse of `affineChangeAlgEquiv` preserves `natDegree`. -/
@[simp, grind =]
theorem natDegree_affineChangeAlgEquiv_symm (u : Rˣ) (v : R) {σ : R →ₐ[k] R}
    (δ : SigmaDerivation σ) (q : OreExtension σ δ) :
    ((affineChangeAlgEquiv u v δ).symm q).natDegree = q.natDegree := by
  rw [← natDegree_affineChangeAlgEquiv u v δ, AlgEquiv.apply_symm_apply]

end AffineChange

/-! ### 4. Concrete noncommutative gauge witness over `Matrix (Fin 2) (Fin 2) ℤ` -/

section MatrixGaugeWitness

/-- Over `Matrix (Fin 2) (Fin 2) ℤ`, twisting `σ₀ = id` and `δ₀ = 0` by the unipotent elementary
unit `↑u = 1 + Matrix.single 0 1 1` and translation matrix `v = Matrix.single 1 0 1` produces a
genuinely nontrivial twist `conjTwist u σ₀ ≠ σ₀` and a genuinely nonzero skew derivation
`affineSigmaDerivation u v δ₀ ≠ 0` whose Ore extension is nonetheless isomorphic as a `ℤ`-algebra
to `OreExtension σ₀ δ₀`. -/
theorem exists_nontrivial_affine_gauge_matrix_int :
    let σ₀ : Matrix (Fin 2) (Fin 2) ℤ →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
      AlgHom.id ℤ (Matrix (Fin 2) (Fin 2) ℤ)
    let δ₀ : SigmaDerivation σ₀ := 0
    ∃ (u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (v : Matrix (Fin 2) (Fin 2) ℤ),
      (u : Matrix (Fin 2) (Fin 2) ℤ) = 1 + Matrix.single 0 1 1 ∧
        (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) = 1 - Matrix.single 0 1 1 ∧
        v = Matrix.single 1 0 1 ∧
        conjTwist u σ₀ ≠ σ₀ ∧
        affineSigmaDerivation u v δ₀ ≠ 0 ∧
        Nonempty
          (OreExtension (conjTwist u σ₀) (affineSigmaDerivation u v δ₀) ≃ₐ[ℤ]
            OreExtension σ₀ δ₀) := by
  intro σ₀ δ₀
  let e01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  let e10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 1 0 1
  let e00 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
  have he01_sq : e01 * e01 = 0 :=
    Matrix.single_mul_single_of_ne 1 (0 : Fin 2) (1 : Fin 2) (0 : Fin 2)
      (by intro h; exact zero_ne_one (congrArg Fin.val h.symm)) 1
  let u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
    { val := 1 + e01
      inv := 1 - e01
      val_inv := by
        rw [add_mul, one_mul, mul_sub, mul_one, he01_sq, sub_zero, sub_add_cancel]
      inv_val := by
        rw [sub_mul, one_mul, mul_add, mul_one, he01_sq, add_zero, add_sub_cancel_right] }
  let eRing := @AlgEquiv.toRingEquiv ℤ _ _ _ _ _ _ instAlgebra.toSMul instAlgebra.toSMul
    (affineChangeAlgEquiv u e10 δ₀)
  refine ⟨u, e10, rfl, rfl, rfl, ?_, ?_, ⟨eRing.toIntAlgEquiv⟩⟩
  · intro hσ
    have hval : conjTwist u σ₀ e00 0 1 = σ₀ e00 0 1 := by rw [hσ]
    change (((1 + e01) * e00 * (1 - e01)) 0 1 : ℤ) = e00 0 1 at hval
    simp [e01, e00, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] at hval
  · intro hδ
    have hval : affineSigmaDerivation u e10 δ₀ e01 1 1 =
        (0 : SigmaDerivation (conjTwist u σ₀)) e01 1 1 := by rw [hδ]
    rw [affineSigmaDerivation_apply, SigmaDerivation.zero_apply] at hval
    change (((1 + e01) * (0 : Matrix (Fin 2) (Fin 2) ℤ) + e10 * e01 -
      ((1 + e01) * e01 * (1 - e01)) * e10) 1 1 : ℤ) = 0 at hval
    simp [e01, e10, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] at hval

end MatrixGaugeWitness

end TauCeti.OreExtension
