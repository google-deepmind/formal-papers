module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.FieldTheory.GaloisGroups.Stabilizer
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# One-Dimensional Affine Galois Representations of Radical Polynomials

Let `F` be a field, `n : ℕ` (`[NeZero n]`), and `a ∈ F` (`a ≠ 0`). When `(n : F) ≠ 0`, adjoining
all roots of the radical binomial `X ^ n - C a` in any splitting extension `E / F` automatically
adjoins a primitive `n`-th root of unity `ζ ∈ E`. Choosing a root `α` of `X ^ n - C a` and a
primitive `n`-th root of unity `ζ` in `(X ^ n - C a).SplittingField` parameterizes the root set
bijectively over `ZMod n` via `k ↦ ζ ^ k.val * α` and embeds the polynomial Galois group
`(X ^ n - C a).Gal` faithfully and equivariantly into the one-dimensional affine general linear
group `TauCeti.AffineGroup (ZMod n) = Multiplicative (ZMod n) ⋊ (ZMod n)ˣ` of order `n * φ(n)`.

This module establishes:

1. **Separability and primitive roots of unity in radical splitting extensions**: monicity,
   separability, degree `n`, existence of a nonzero root `α` with `α ^ n = a`, and existence of a
   primitive `n`-th root of unity `ζ` in every extension `E / F` over which `X ^ n - C a` splits.
2. **Parameterized radical root bijection and affine Galois homomorphism**: the bijection
   `Polynomial.radicalRootEquiv : ZMod n ≃ (X ^ n - C a).rootSet E` (`k ↦ ζ ^ k.val * α`) and the
   bundled group homomorphism
   `Polynomial.Gal.radicalAffineHom : (X ^ n - C a).Gal →* TauCeti.AffineGroup (ZMod n)`
   assembling the Kummer cocycle and the cyclotomic unit character `IsPrimitiveRoot.autToPow`.
3. **Affine equivariance, faithfulness, and subgroup dictionary**: equivariance of
   `radicalRootEquiv` under `radicalAffineHom`, injectivity of `radicalAffineHom`, preimage
   identification of `TauCeti.affineTranslationSubgroup (ZMod n)` with the normal cyclic subgroup
   `F⟮ζ⟯.fixingSubgroup` of order dividing `n`, and preimage identification of
   `TauCeti.affineLinearSubgroup (ZMod n)` with the root stabilizer `F⟮α⟯.fixingSubgroup`.
4. **Solvability, order divisibility, and full affine realization**: metabelian solvability of
   `TauCeti.AffineGroup R` over commutative rings, cardinality `n * φ(n)` of
   `TauCeti.AffineGroup (ZMod n)`, solvability and `n * φ(n)` order divisibility for
   `(X ^ n - C a).Gal`, surjectivity and promoted `MulEquiv` criteria, and the coprime-totient
   irreducibility realization theorem (`gcd(n, φ(n)) = 1`, `Irreducible (X ^ n - C a)`, and
   `[F(ζ) : F] = φ(n)`).
5. **Rational prime-degree and Eisenstein realizations**: full affine Galois group
   `TauCeti.AffineGroup (ZMod p)` of order `p * (p - 1)` for every prime `p` and irreducible
   `X ^ p - C a` over `ℚ`, unconditional Eisenstein irreducibility and full affine realization for
   `X ^ p - C (q : ℚ)` across all primes `p, q`, and the reducible contrast witness
   `X ^ 3 - C (1 : ℚ)` of Galois order `2 < 6` whose affine homomorphism is not surjective.

## Main declarations

* `Polynomial.exists_root_and_isPrimitiveRoot_of_splits_X_pow_sub_C`,
  `Polynomial.exists_root_X_pow_sub_C_of_splits`,
  `Polynomial.exists_isPrimitiveRoot_of_splits_X_pow_sub_C`,
  `Polynomial.exists_root_X_pow_sub_C_splittingField`,
  `Polynomial.exists_isPrimitiveRoot_splittingField_X_pow_sub_C`: nonzero roots and primitive
  `n`-th roots of unity in radical splitting extensions.
* `Polynomial.radicalRootEquiv`, `Polynomial.radicalRootEquiv_bijective`: parameterized bijection
  `ZMod n ≃ (X ^ n - C a).rootSet E` sending `k` to `ζ ^ k.val * α`.
* `Polynomial.Gal.radicalAffineHom`, `Polynomial.Gal.radicalRootEquiv_radicalAffineHom_smul`,
  `Polynomial.Gal.radicalAffineHom_injective`: the faithful equivariant homomorphism
  `(X ^ n - C a).Gal →* TauCeti.AffineGroup (ZMod n)`.
* `Polynomial.Gal.radicalAffineHom_mem_affineTranslationSubgroup_iff`,
  `Polynomial.Gal.comap_affineTranslationSubgroup_radicalAffineHom`,
  `Polynomial.Gal.normal_fixingSubgroup_adjoin_isPrimitiveRoot`,
  `Polynomial.Gal.isCyclic_fixingSubgroup_adjoin_isPrimitiveRoot`,
  `Polynomial.Gal.card_fixingSubgroup_adjoin_isPrimitiveRoot_dvd`,
  `Polynomial.Gal.radicalAffineHom_mem_affineLinearSubgroup_iff`,
  `Polynomial.Gal.comap_affineLinearSubgroup_radicalAffineHom`: the translation and linear subgroup
  dictionary.
* `TauCeti.isSolvable_affineGroup`, `TauCeti.card_affineGroup_zmod`,
  `Polynomial.Gal.isSolvable_X_pow_sub_C`, `Polynomial.Gal.card_X_pow_sub_C_dvd_mul_totient`,
  `Polynomial.Gal.surjective_radicalAffineHom_iff_card_eq`,
  `Polynomial.Gal.radicalAffineMulEquiv`,
  `Polynomial.Gal.card_X_pow_sub_C_eq_mul_totient_of_coprime`,
  `Polynomial.Gal.bijective_radicalAffineHom_of_coprime`,
  `Polynomial.Gal.radicalAffineMulEquivOfCoprime`: solvability, order divisibility, and full affine
  isomorphism criteria.
* `Nat.Prime.coprime_totient`, `Polynomial.Gal.radicalAffineMulEquivRatPrime`,
  `Polynomial.Gal.nonempty_mulEquiv_affineGroup_rat_of_prime`,
  `Polynomial.Gal.card_X_pow_sub_C_rat_of_prime`,
  `Polynomial.irreducible_X_pow_prime_sub_C_prime_rat`,
  `Polynomial.Gal.radicalAffineMulEquivRatPrimeNatCast`,
  `Polynomial.Gal.nonempty_mulEquiv_affineGroup_rat_prime_natCast`,
  `Polynomial.Gal.card_X_pow_prime_sub_C_prime_rat`,
  `Polynomial.Gal.card_X_pow_three_sub_C_one_rat`,
  `Polynomial.Gal.not_surjective_radicalAffineHom_X_pow_three_sub_C_one_rat`: rational prime-degree
  realizations, Eisenstein primes, and the reducible cubic contrast witness.
-/

public section

open Polynomial IntermediateField

/-! ### 1. Separability and Primitive Roots of Unity in Radical Splitting Extensions -/

namespace Polynomial

section SplittingRoots

variable {F : Type*} [Field F] {n : ℕ} [NeZero n] {a : F}

/-- For `n ≠ 0` (`[NeZero n]`), the radical binomial `X ^ n - C a` over a field `F` is monic. -/
theorem monic_X_pow_sub_C_of_neZero (a : F) : (X ^ n - C a : F[X]).Monic :=
  monic_X_pow_sub_C a (NeZero.ne n)

private lemma coe_root_X_pow_sub_C_ne_zero {E : Type*} [Field E] [Algebra F E] (ha : a ≠ 0)
    (r : (X ^ n - C a).rootSet E) : (r : E) ≠ 0 := fun hr0 ↦ ha <|
  (map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp <| by
    rw [← (mem_rootSet_X_pow_sub_C (NeZero.ne n)).mp r.property, hr0, zero_pow (NeZero.ne n)]

/-- **Separability and primitive roots of unity in radical splitting extensions.**
Let `F` be a field, `n : ℕ` with `[NeZero n]` and `(n : F) ≠ 0`, and `a ∈ F` with `a ≠ 0`. In
every field extension `E / F` over which `(X ^ n - C a).map (algebraMap F E)` splits into linear
factors, there exist a root `α ∈ (X ^ n - C a).rootSet E` satisfying `(α : E) ≠ 0` and
`(α : E) ^ n = algebraMap F E a`, together with a primitive `n`-th root of unity `ζ ∈ E`. -/
theorem exists_root_and_isPrimitiveRoot_of_splits_X_pow_sub_C (hnF : (n : F) ≠ 0) (ha : a ≠ 0)
    (E : Type*) [Field E] [Algebra F E]
    (hsplit : (((X ^ n - C a : F[X]).map (algebraMap F E))).Splits) :
    (∃ α : (X ^ n - C a).rootSet E, (α : E) ≠ 0 ∧ (α : E) ^ n = algebraMap F E a) ∧
      ∃ ζ : E, IsPrimitiveRoot ζ n := by
  have hsep : (X ^ n - C a : F[X]).Separable := separable_X_pow_sub_C a hnF ha
  have hcard : Nat.card ((X ^ n - C a).rootSet E) = n := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep hsplit, natDegree_X_pow_sub_C]
  have hpos : 0 < Nat.card ((X ^ n - C a).rootSet E) := by
    rw [hcard]
    exact NeZero.pos n
  obtain ⟨α⟩ := (Nat.card_pos_iff.mp hpos).1
  have hα_pow : (α : E) ^ n = algebraMap F E a :=
    (mem_rootSet_X_pow_sub_C (NeZero.ne n)).mp α.property
  have hα_ne : (α : E) ≠ 0 := coe_root_X_pow_sub_C_ne_zero ha α
  refine ⟨⟨α, hα_ne, hα_pow⟩, ?_⟩
  let uα : Eˣ := Units.mk0 (α : E) hα_ne
  have huα_pow : (uα : E) ^ n = algebraMap F E a := hα_pow
  let f : (X ^ n - C a).rootSet E → rootsOfUnity n E := fun r ↦
    ⟨Units.mk0 (r : E) (coe_root_X_pow_sub_C_ne_zero ha r) * uα⁻¹,
      (mem_rootsOfUnity n _).mpr <| Units.ext <| by
        simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0, Units.val_one,
          mul_pow, (mem_rootSet_X_pow_sub_C (NeZero.ne n)).mp r.property,
          Units.val_inv_eq_inv_val, inv_pow, huα_pow]
        exact mul_inv_cancel₀ (by rwa [Ne, map_eq_zero_iff _ (algebraMap F E).injective])⟩
  have hfinj : Function.Injective f := fun r₁ r₂ hr ↦ by
    have h1 := congrArg (fun x : rootsOfUnity n E ↦ ((x : Eˣ) : E)) hr
    simp only [f, Units.val_mul, Units.val_mk0] at h1
    exact Subtype.ext (mul_right_cancel₀ (Units.ne_zero uα⁻¹) h1)
  have hle0 : Nat.card ((X ^ n - C a).rootSet E) ≤ Nat.card (rootsOfUnity n E) :=
    Nat.card_le_card_of_injective f hfinj
  rw [hcard] at hle0
  exact card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp
    (le_antisymm (card_rootsOfUnity E n) hle0)

/-- In any field extension `E / F` over which `X ^ n - C a` (`[NeZero n]`, `(n : F) ≠ 0`, `a ≠ 0`)
splits, there exists a root `α ∈ (X ^ n - C a).rootSet E` with `(α : E) ≠ 0` and
`(α : E) ^ n = algebraMap F E a`. -/
theorem exists_root_X_pow_sub_C_of_splits (hnF : (n : F) ≠ 0) (ha : a ≠ 0)
    (E : Type*) [Field E] [Algebra F E]
    (hsplit : (((X ^ n - C a : F[X]).map (algebraMap F E))).Splits) :
    ∃ α : (X ^ n - C a).rootSet E, (α : E) ≠ 0 ∧ (α : E) ^ n = algebraMap F E a :=
  (exists_root_and_isPrimitiveRoot_of_splits_X_pow_sub_C hnF ha E hsplit).1

/-- In any field extension `E / F` over which `X ^ n - C a` (`[NeZero n]`, `(n : F) ≠ 0`, `a ≠ 0`)
splits, `E` contains a primitive `n`-th root of unity. -/
theorem exists_isPrimitiveRoot_of_splits_X_pow_sub_C (hnF : (n : F) ≠ 0) (ha : a ≠ 0)
    (E : Type*) [Field E] [Algebra F E]
    (hsplit : (((X ^ n - C a : F[X]).map (algebraMap F E))).Splits) :
    ∃ ζ : E, IsPrimitiveRoot ζ n :=
  (exists_root_and_isPrimitiveRoot_of_splits_X_pow_sub_C hnF ha E hsplit).2

/-- When `[NeZero n]`, `(n : F) ≠ 0`, and `a ≠ 0`, the splitting field
`(X ^ n - C a).SplittingField` contains a root `α ∈ (X ^ n - C a).rootSet _` with `(α : _) ≠ 0`
and `(α : _) ^ n = algebraMap F _ a`. -/
theorem exists_root_X_pow_sub_C_splittingField (hnF : (n : F) ≠ 0) (ha : a ≠ 0) :
    ∃ α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField,
      (α : (X ^ n - C a).SplittingField) ≠ 0 ∧
        (α : (X ^ n - C a).SplittingField) ^ n =
          algebraMap F (X ^ n - C a).SplittingField a :=
  exists_root_X_pow_sub_C_of_splits hnF ha (X ^ n - C a).SplittingField
    (SplittingField.splits (X ^ n - C a))

/-- When `[NeZero n]`, `(n : F) ≠ 0`, and `a ≠ 0`, the splitting field
`(X ^ n - C a).SplittingField` contains a primitive `n`-th root of unity. -/
theorem exists_isPrimitiveRoot_splittingField_X_pow_sub_C (hnF : (n : F) ≠ 0) (ha : a ≠ 0) :
    ∃ ζ : (X ^ n - C a).SplittingField, IsPrimitiveRoot ζ n :=
  exists_isPrimitiveRoot_of_splits_X_pow_sub_C hnF ha (X ^ n - C a).SplittingField
    (SplittingField.splits (X ^ n - C a))

end SplittingRoots

/-! ### 2. Parameterized Radical Root Bijection -/

private lemma pow_val_natCast_eq_pow {E : Type*} [Field E] {n : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ n) (m : ℕ) :
    ζ ^ (m : ZMod n).val = ζ ^ m := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    rw [ZMod.val_natCast]
    conv_rhs => rw [← Nat.mod_add_div m n]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

section RadicalRootEquiv

variable {F : Type*} [Field F] {n : ℕ} [NeZero n] {a : F}

/-- Given a field extension `E / F`, a nonzero element `a ∈ F`, a root
`α ∈ (X ^ n - C a).rootSet E`, and a primitive `n`-th root of unity `ζ ∈ E` (`[NeZero n]`), the
**radical root bijection** `ZMod n ≃ (X ^ n - C a).rootSet E` sends `k : ZMod n` to
`ζ ^ k.val * α`. -/
noncomputable def radicalRootEquiv {E : Type*} [Field E] [Algebra F E]
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet E) {ζ : E} (hζ : IsPrimitiveRoot ζ n) :
    ZMod n ≃ (X ^ n - C a).rootSet E :=
  Equiv.ofBijective
    (fun k : ZMod n ↦
      ⟨ζ ^ k.val * (α : E), by
        rw [mem_rootSet_X_pow_sub_C (NeZero.ne n), mul_pow, pow_right_comm, hζ.pow_eq_one,
          one_pow, one_mul]
        exact (mem_rootSet_X_pow_sub_C (NeZero.ne n)).mp α.property⟩)
    ⟨fun k₁ k₂ hk ↦
      ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt k₁) (ZMod.val_lt k₂)
        (mul_right_cancel₀ (coe_root_X_pow_sub_C_ne_zero ha α) (congrArg Subtype.val hk))),
    fun r ↦ by
      have hα_pow : (α : E) ^ n = algebraMap F E a :=
        (mem_rootSet_X_pow_sub_C (NeZero.ne n)).mp α.property
      have hr_pow : (r : E) ^ n = algebraMap F E a :=
        (mem_rootSet_X_pow_sub_C (NeZero.ne n)).mp r.property
      have hα_ne : (α : E) ≠ 0 := coe_root_X_pow_sub_C_ne_zero ha α
      have hquot : ((r : E) * (α : E)⁻¹) ^ n = 1 := by
        rw [mul_pow, hr_pow, inv_pow, hα_pow,
          mul_inv_cancel₀ (by rwa [Ne, map_eq_zero_iff _ (algebraMap F E).injective])]
      obtain ⟨m, hm_lt, hm_eq⟩ := hζ.eq_pow_of_pow_eq_one hquot
      refine ⟨(m : ZMod n), Subtype.ext ?_⟩
      change ζ ^ (m : ZMod n).val * (α : E) = (r : E)
      rw [ZMod.val_cast_of_lt hm_lt, hm_eq, inv_mul_cancel_right₀ hα_ne]⟩

/-- Explicit subtype formula for `Polynomial.radicalRootEquiv`. -/
theorem radicalRootEquiv_def {E : Type*} [Field E] [Algebra F E]
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet E) {ζ : E} (hζ : IsPrimitiveRoot ζ n) (k : ZMod n) :
    radicalRootEquiv ha α hζ k =
      ⟨ζ ^ k.val * (α : E), by
        rw [mem_rootSet_X_pow_sub_C (NeZero.ne n), mul_pow, pow_right_comm, hζ.pow_eq_one,
          one_pow, one_mul]
        exact (mem_rootSet_X_pow_sub_C (NeZero.ne n)).mp α.property⟩ := by
  rfl

/-- Ambient field coercion of `Polynomial.radicalRootEquiv`: `k ↦ ζ ^ k.val * α`. -/
@[simp, grind =]
theorem coe_radicalRootEquiv_apply {E : Type*} [Field E] [Algebra F E]
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet E) {ζ : E} (hζ : IsPrimitiveRoot ζ n) (k : ZMod n) :
    (radicalRootEquiv ha α hζ k : E) = ζ ^ k.val * (α : E) := by
  rfl

/-- Evaluating `Polynomial.radicalRootEquiv` at a natural number cast `(m : ZMod n)` yields
`ζ ^ m * α`. -/
theorem coe_radicalRootEquiv_natCast {E : Type*} [Field E] [Algebra F E]
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet E) {ζ : E} (hζ : IsPrimitiveRoot ζ n) (m : ℕ) :
    (radicalRootEquiv ha α hζ (m : ZMod n) : E) = ζ ^ m * (α : E) := by
  rw [coe_radicalRootEquiv_apply, pow_val_natCast_eq_pow hζ m]

/-- `Polynomial.radicalRootEquiv` sends `0 : ZMod n` to the base root `α`. -/
@[simp, grind =]
theorem radicalRootEquiv_zero {E : Type*} [Field E] [Algebra F E]
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet E) {ζ : E} (hζ : IsPrimitiveRoot ζ n) :
    radicalRootEquiv ha α hζ 0 = α := by
  apply Subtype.ext
  rw [coe_radicalRootEquiv_apply, ZMod.val_zero, pow_zero, one_mul]

/-- The radical root parameterization `Polynomial.radicalRootEquiv ha α hζ` is bijective. -/
theorem radicalRootEquiv_bijective {E : Type*} [Field E] [Algebra F E]
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet E) {ζ : E} (hζ : IsPrimitiveRoot ζ n) :
    Function.Bijective (radicalRootEquiv ha α hζ) :=
  (radicalRootEquiv ha α hζ).bijective

end RadicalRootEquiv

/-! ### 3. Radical Affine Galois Homomorphism, Equivariance, and Subgroup Dictionary -/

private lemma isCyclic_affineTranslationSubgroup_zmod (m : ℕ) :
    IsCyclic (TauCeti.affineTranslationSubgroup (ZMod m)) := by
  let f : Multiplicative (ZMod m) →* TauCeti.affineTranslationSubgroup (ZMod m) :=
    (SemidirectProduct.inl : Multiplicative (ZMod m) →* TauCeti.AffineGroup (ZMod m)).codRestrict
      (TauCeti.affineTranslationSubgroup (ZMod m)) fun x ↦ by
        rw [TauCeti.mem_affineTranslationSubgroup_iff, SemidirectProduct.right_inl]
  have hf_surj : Function.Surjective f := fun ⟨g, hg⟩ ↦ by
    have hg1 : g.right = 1 := (TauCeti.mem_affineTranslationSubgroup_iff g).mp hg
    exact ⟨g.left, Subtype.ext (SemidirectProduct.ext rfl hg1.symm)⟩
  exact isCyclic_of_surjective f hf_surj

namespace Gal

section RadicalAffineHom

variable {F : Type*} [Field F] {n : ℕ} [NeZero n] {a : F}

private noncomputable def radicalAffineFun
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (σ : (X ^ n - C a).Gal) : TauCeti.AffineGroup (ZMod n) :=
  ⟨Multiplicative.ofAdd ((radicalRootEquiv ha α hζ).symm (σ • α)), hζ.autToPow F σ⟩

private lemma radicalRootEquiv_radicalAffineFun_smul
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (σ : (X ^ n - C a).Gal) (k : ZMod n) :
    radicalRootEquiv ha α hζ (radicalAffineFun ha α hζ σ • k) =
      σ • radicalRootEquiv ha α hζ k := by
  apply Subtype.ext
  rw [Gal.coe_smul, coe_radicalRootEquiv_apply, coe_radicalRootEquiv_apply, map_mul, map_pow]
  have hζ_smul : σ ζ = ζ ^ (hζ.autToPow F σ : ZMod n).val := (hζ.autToPow_spec F σ).symm
  rw [hζ_smul, ← pow_mul]
  have hα_smul : σ (α : (X ^ n - C a).SplittingField) =
      ζ ^ ((radicalRootEquiv ha α hζ).symm (σ • α)).val * (α : (X ^ n - C a).SplittingField) := by
    have h := congrArg Subtype.val ((radicalRootEquiv ha α hζ).apply_symm_apply (σ • α))
    rwa [coe_radicalRootEquiv_apply, Gal.coe_smul, eq_comm] at h
  rw [hα_smul, ← mul_assoc, ← pow_add]
  congr 1
  rw [TauCeti.AffineGroup.smul_def, radicalAffineFun]
  dsimp only [toAdd_ofAdd]
  have hcast :
      ((radicalRootEquiv ha α hζ).symm (σ • α) + (hζ.autToPow F σ : ZMod n) * k : ZMod n) =
      ((((radicalRootEquiv ha α hζ).symm (σ • α)).val +
        (hζ.autToPow F σ : ZMod n).val * k.val : ℕ) : ZMod n) := by
    push_cast
    simp
  rw [hcast, pow_val_natCast_eq_pow hζ, add_comm]

/-- Given `a ≠ 0` in a field `F`, a root `α` of `X ^ n - C a` in `(X ^ n - C a).SplittingField`,
and a primitive `n`-th root of unity `ζ` in `(X ^ n - C a).SplittingField` (`[NeZero n]`), the
**radical affine Galois homomorphism** embeds `(X ^ n - C a).Gal` into
`TauCeti.AffineGroup (ZMod n)` via `σ ↦ (b_σ, u_σ)`, where `σ α = ζ ^ b_σ * α` and
`σ ζ = ζ ^ u_σ`. -/
noncomputable def radicalAffineHom
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n) :
    (X ^ n - C a).Gal →* TauCeti.AffineGroup (ZMod n) where
  toFun := radicalAffineFun ha α hζ
  map_one' := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := ZMod n)
    intro k
    apply (radicalRootEquiv ha α hζ).injective
    rw [radicalRootEquiv_radicalAffineFun_smul, one_smul, one_smul]
  map_mul' σ τ := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := ZMod n)
    intro k
    apply (radicalRootEquiv ha α hζ).injective
    rw [radicalRootEquiv_radicalAffineFun_smul, mul_smul, ← radicalRootEquiv_radicalAffineFun_smul,
      ← radicalRootEquiv_radicalAffineFun_smul, mul_smul]

/-- Explicit coordinate formula for `Polynomial.Gal.radicalAffineHom`. -/
theorem radicalAffineHom_def
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n) (σ : (X ^ n - C a).Gal) :
    radicalAffineHom ha α hζ σ =
      ⟨Multiplicative.ofAdd ((radicalRootEquiv ha α hζ).symm (σ • α)), hζ.autToPow F σ⟩ := by
  rfl

/-- The translation coordinate `(radicalAffineHom ha α hζ σ).left.toAdd` is the `ZMod n` index of
`σ • α` under `Polynomial.radicalRootEquiv`. -/
@[simp, grind =]
theorem radicalAffineHom_left_toAdd
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n) (σ : (X ^ n - C a).Gal) :
    (radicalAffineHom ha α hζ σ).left.toAdd = (radicalRootEquiv ha α hζ).symm (σ • α) := by
  rfl

/-- The linear coordinate `(radicalAffineHom ha α hζ σ).right` is the cyclotomic character
`hζ.autToPow F σ`. -/
@[simp, grind =]
theorem radicalAffineHom_right
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n) (σ : (X ^ n - C a).Gal) :
    (radicalAffineHom ha α hζ σ).right = hζ.autToPow F σ := by
  rfl

/-- Cyclotomic characterizing equation for the linear coordinate of `radicalAffineHom`:
`ζ ^ ((radicalAffineHom ha α hζ σ).right : ZMod n).val = σ ζ`. -/
theorem pow_radicalAffineHom_right_val
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n) (σ : (X ^ n - C a).Gal) :
    ζ ^ ((radicalAffineHom ha α hζ σ).right : ZMod n).val = σ ζ :=
  hζ.autToPow_spec F σ

/-- Kummer cocycle characterizing equation for the translation coordinate of `radicalAffineHom`:
`σ α = ζ ^ (radicalAffineHom ha α hζ σ).left.toAdd.val * α`. -/
theorem apply_coe_eq_pow_radicalAffineHom_left_mul
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n) (σ : (X ^ n - C a).Gal) :
    σ (α : (X ^ n - C a).SplittingField) =
      ζ ^ (radicalAffineHom ha α hζ σ).left.toAdd.val * (α : (X ^ n - C a).SplittingField) := by
  have h := congrArg Subtype.val ((radicalRootEquiv ha α hζ).apply_symm_apply (σ • α))
  rwa [coe_radicalRootEquiv_apply, Gal.coe_smul, eq_comm] at h

/-- **Affine equivariance of the radical root parameterization.** For every
`σ : (X ^ n - C a).Gal` and `k : ZMod n`, `radicalRootEquiv` intertwines the affine action of
`radicalAffineHom ha α hζ σ` on `ZMod n` with the Galois action of `σ` on the roots of
`X ^ n - C a`. -/
@[simp, grind =]
theorem radicalRootEquiv_radicalAffineHom_smul
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (σ : (X ^ n - C a).Gal) (k : ZMod n) :
    radicalRootEquiv ha α hζ (radicalAffineHom ha α hζ σ • k) =
      σ • radicalRootEquiv ha α hζ k :=
  radicalRootEquiv_radicalAffineFun_smul ha α hζ σ k

/-- **Faithfulness of the radical affine Galois representation.** The group homomorphism
`Polynomial.Gal.radicalAffineHom ha α hζ` is injective. -/
theorem radicalAffineHom_injective
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n) :
    Function.Injective (radicalAffineHom ha α hζ) := by
  intro σ τ hστ
  ext x hx
  obtain ⟨k, hk⟩ := (radicalRootEquiv ha α hζ).surjective ⟨x, hx⟩
  have hsmul : σ • radicalRootEquiv ha α hζ k = τ • radicalRootEquiv ha α hζ k := by
    rw [← radicalRootEquiv_radicalAffineHom_smul, ← radicalRootEquiv_radicalAffineHom_smul, hστ]
  have hval := congrArg Subtype.val hsmul
  simp only [Gal.coe_smul, hk] at hval
  exact hval

private lemma autToPow_eq_one_iff {L : Type*} [Field L] [Algebra F L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) (σ : L ≃ₐ[F] L) :
    hζ.autToPow F σ = 1 ↔ σ ζ = ζ := by
  refine ⟨fun h1 ↦ ?_, fun hfix ↦ ?_⟩
  · rw [← hζ.autToPow_spec F σ, h1, Units.val_one]
    rcases eq_or_ne n 1 with rfl | hn1
    · have : Subsingleton (ZMod 1) := inferInstance
      rw [Subsingleton.elim (1 : ZMod 1) 0, ZMod.val_zero, pow_zero]
      exact (IsPrimitiveRoot.one_right_iff.mp hζ).symm
    · have : Fact (1 < n) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne n, hn1⟩⟩
      rw [ZMod.val_one, pow_one]
  · have hspec : ζ ^ (hζ.autToPow F σ : ZMod n).val = ζ ^ 1 := by
      rw [pow_one, hζ.autToPow_spec F σ, hfix]
    rcases eq_or_ne n 1 with rfl | hn1
    · exact Subsingleton.elim _ _
    · have h1lt : 1 < n := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne n, hn1⟩
      have : Fact (1 < n) := ⟨h1lt⟩
      have hval : (hζ.autToPow F σ : ZMod n).val = (1 : ZMod n).val := by
        rw [ZMod.val_one]
        exact hζ.pow_inj (ZMod.val_lt _) h1lt hspec
      exact Units.ext (ZMod.val_injective n hval)

/-- Under `radicalAffineHom`, an automorphism `σ ∈ (X ^ n - C a).Gal` maps into the translation
subgroup `TauCeti.affineTranslationSubgroup (ZMod n)` if and only if `σ` lies in the fixing
subgroup of the cyclotomic intermediate field `F⟮ζ⟯`. -/
theorem radicalAffineHom_mem_affineTranslationSubgroup_iff
    (ha : a ≠ 0) (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (σ : (X ^ n - C a : F[X]).Gal) :
    radicalAffineHom ha α hζ σ ∈ TauCeti.affineTranslationSubgroup (ZMod n) ↔
      σ ∈ F⟮ζ⟯.fixingSubgroup := by
  rw [TauCeti.mem_affineTranslationSubgroup_iff, radicalAffineHom_right]
  refine (autToPow_eq_one_iff hζ σ).trans ?_
  rw [IntermediateField.fixingSubgroup_adjoin_simple]
  rfl

/-- The preimage of `TauCeti.affineTranslationSubgroup (ZMod n)` under `radicalAffineHom ha α hζ`
is the fixing subgroup `F⟮ζ⟯.fixingSubgroup` of `F⟮ζ⟯` in `(X ^ n - C a).Gal`. -/
theorem comap_affineTranslationSubgroup_radicalAffineHom
    (ha : a ≠ 0) (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n) :
    (TauCeti.affineTranslationSubgroup (ZMod n)).comap (radicalAffineHom ha α hζ) =
      F⟮ζ⟯.fixingSubgroup := by
  ext σ
  exact radicalAffineHom_mem_affineTranslationSubgroup_iff ha α hζ σ

/-- For any root `α` of `X ^ n - C a` (`a ≠ 0`) and any primitive `n`-th root of unity `ζ` in
`(X ^ n - C a).SplittingField`, the fixing subgroup `F⟮ζ⟯.fixingSubgroup` is normal in
`(X ^ n - C a).Gal`. -/
theorem normal_fixingSubgroup_adjoin_isPrimitiveRoot
    (ha : a ≠ 0) (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n) :
    F⟮ζ⟯.fixingSubgroup.Normal := by
  have hcomap := comap_affineTranslationSubgroup_radicalAffineHom ha α hζ
  have hnorm :
      ((TauCeti.affineTranslationSubgroup (ZMod n)).comap (radicalAffineHom ha α hζ)).Normal :=
    inferInstance
  exact ⟨fun g hg h ↦ hcomap ▸ hnorm.conj_mem g (hcomap.symm ▸ hg) h⟩

private noncomputable def fixingSubgroupToTranslation
    (ha : a ≠ 0) (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n) :
    F⟮ζ⟯.fixingSubgroup →* TauCeti.affineTranslationSubgroup (ZMod n) where
  toFun σ := ⟨radicalAffineHom ha α hζ σ.val,
    (radicalAffineHom_mem_affineTranslationSubgroup_iff ha α hζ σ.val).mpr σ.property⟩
  map_one' := Subtype.ext (map_one (radicalAffineHom ha α hζ))
  map_mul' x y := Subtype.ext (map_mul (radicalAffineHom ha α hζ) x.val y.val)

private lemma fixingSubgroupToTranslation_injective
    (ha : a ≠ 0) (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n) :
    Function.Injective (fixingSubgroupToTranslation ha α hζ) := by
  intro σ₁ σ₂ h
  exact Subtype.ext (radicalAffineHom_injective ha α hζ
    (congrArg Subtype.val (h : fixingSubgroupToTranslation ha α hζ σ₁ =
      fixingSubgroupToTranslation ha α hζ σ₂)))

/-- For any root `α` of `X ^ n - C a` (`a ≠ 0`) and any primitive `n`-th root of unity `ζ` in
`(X ^ n - C a).SplittingField`, the fixing subgroup `F⟮ζ⟯.fixingSubgroup` is cyclic. -/
theorem isCyclic_fixingSubgroup_adjoin_isPrimitiveRoot
    (ha : a ≠ 0) (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n) :
    IsCyclic F⟮ζ⟯.fixingSubgroup := by
  have : IsCyclic (TauCeti.affineTranslationSubgroup (ZMod n)) :=
    isCyclic_affineTranslationSubgroup_zmod n
  exact (MonoidHom.ofInjective (fixingSubgroupToTranslation_injective ha α hζ)).isCyclic.mpr
    inferInstance

/-- For any root `α` of `X ^ n - C a` (`a ≠ 0`) and any primitive `n`-th root of unity `ζ` in
`(X ^ n - C a).SplittingField`, the cardinality of `F⟮ζ⟯.fixingSubgroup` divides `n`. -/
theorem card_fixingSubgroup_adjoin_isPrimitiveRoot_dvd
    (ha : a ≠ 0) (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n) :
    Nat.card F⟮ζ⟯.fixingSubgroup ∣ n := by
  rw [Nat.card_congr
    (MonoidHom.ofInjective (fixingSubgroupToTranslation_injective ha α hζ)).toEquiv]
  have hdvd : Nat.card (fixingSubgroupToTranslation ha α hζ).range ∣
      Nat.card (TauCeti.affineTranslationSubgroup (ZMod n)) :=
    Subgroup.card_subgroup_dvd_card (fixingSubgroupToTranslation ha α hζ).range
  rwa [TauCeti.card_affineTranslationSubgroup, Nat.card_zmod] at hdvd

/-- Under `radicalAffineHom`, an automorphism `σ ∈ (X ^ n - C a).Gal` maps into the linear
subgroup `TauCeti.affineLinearSubgroup (ZMod n)` if and only if `σ` lies in the fixing subgroup
of the simple radical extension `F⟮α⟯`. -/
theorem radicalAffineHom_mem_affineLinearSubgroup_iff
    (ha : a ≠ 0) (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (σ : (X ^ n - C a : F[X]).Gal) :
    radicalAffineHom ha α hζ σ ∈ TauCeti.affineLinearSubgroup (ZMod n) ↔
      σ ∈ F⟮α.val⟯.fixingSubgroup := by
  rw [TauCeti.mem_affineLinearSubgroup_iff, radicalAffineHom_left_toAdd,
    Equiv.symm_apply_eq, radicalRootEquiv_zero, ← MulAction.mem_stabilizer_iff,
    TauCeti.stabilizer_eq_fixingSubgroup_adjoin_simple]
  rfl

/-- The preimage of `TauCeti.affineLinearSubgroup (ZMod n)` under `radicalAffineHom ha α hζ` is
the fixing subgroup `F⟮α⟯.fixingSubgroup` of `F⟮α⟯` in `(X ^ n - C a).Gal`. -/
theorem comap_affineLinearSubgroup_radicalAffineHom
    (ha : a ≠ 0) (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n) :
    (TauCeti.affineLinearSubgroup (ZMod n)).comap (radicalAffineHom ha α hζ) =
      F⟮α.val⟯.fixingSubgroup := by
  ext σ
  exact radicalAffineHom_mem_affineLinearSubgroup_iff ha α hζ σ

end RadicalAffineHom

end Gal

end Polynomial

/-! ### 4. Solvability, Order Divisibility, and Full Affine Realization -/

namespace TauCeti

/-- Over any commutative ring `R`, the one-dimensional affine group `TauCeti.AffineGroup R` is
solvable (being an extension of the abelian unit group `Rˣ` by the abelian additive group `R`). -/
theorem isSolvable_affineGroup (R : Type*) [CommRing R] :
    Group.IsSolvable (AffineGroup R) :=
  Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
    (by rw [SemidirectProduct.range_inl_eq_ker_rightHom])

/-- For `n : ℕ` with `[NeZero n]`, the modular one-dimensional affine group
`TauCeti.AffineGroup (ZMod n)` has cardinality `n * Nat.totient n`. -/
theorem card_affineGroup_zmod (n : ℕ) [NeZero n] :
    Nat.card (AffineGroup (ZMod n)) = n * Nat.totient n := by
  rw [SemidirectProduct.card, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

end TauCeti

/-- Every prime number `p` is coprime to Euler's totient `Nat.totient p = p - 1`. -/
theorem Nat.Prime.coprime_totient {p : ℕ} (hp : p.Prime) : p.Coprime (Nat.totient p) := by
  have hp1 : 1 < p := hp.one_lt
  rw [Nat.totient_prime hp]
  exact hp.coprime_iff_not_dvd.mpr fun hdvd ↦
    absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt hp1) hdvd) (by omega)

namespace Polynomial.Gal

section IsomorphismCriterion

variable {F : Type*} [Field F] {n : ℕ} [NeZero n] {a : F}

/-- For `n : ℕ` (`[NeZero n]`) with `(n : F) ≠ 0` and `a ≠ 0` in `F`, the polynomial Galois group
`(X ^ n - C a).Gal` is solvable. -/
theorem isSolvable_X_pow_sub_C (hnF : (n : F) ≠ 0) (ha : a ≠ 0) :
    Group.IsSolvable (X ^ n - C a).Gal := by
  obtain ⟨α, -⟩ := exists_root_X_pow_sub_C_splittingField hnF ha
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_splittingField_X_pow_sub_C hnF ha
  have := TauCeti.isSolvable_affineGroup (ZMod n)
  exact Group.isSolvable_of_isSolvable_injective (radicalAffineHom_injective ha α hζ)

/-- For `n : ℕ` (`[NeZero n]`) with `(n : F) ≠ 0` and `a ≠ 0` in `F`, the cardinality of
`(X ^ n - C a).Gal` divides `n * Nat.totient n`. -/
theorem card_X_pow_sub_C_dvd_mul_totient (hnF : (n : F) ≠ 0) (ha : a ≠ 0) :
    Nat.card (X ^ n - C a).Gal ∣ n * Nat.totient n := by
  obtain ⟨α, -⟩ := exists_root_X_pow_sub_C_splittingField hnF ha
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_splittingField_X_pow_sub_C hnF ha
  rw [← TauCeti.card_affineGroup_zmod n,
    Nat.card_congr (MonoidHom.ofInjective (radicalAffineHom_injective ha α hζ)).toEquiv]
  exact Subgroup.card_subgroup_dvd_card (radicalAffineHom ha α hζ).range

/-- For any root `α` of `X ^ n - C a` (`a ≠ 0`) and any primitive `n`-th root of unity `ζ` in
`(X ^ n - C a).SplittingField` (`[NeZero n]`), the injective homomorphism
`radicalAffineHom ha α hζ` is surjective if and only if
`Nat.card (X ^ n - C a).Gal = n * Nat.totient n`. -/
theorem surjective_radicalAffineHom_iff_card_eq
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n) :
    Function.Surjective (radicalAffineHom ha α hζ) ↔
      Nat.card (X ^ n - C a).Gal = n * Nat.totient n := by
  have hinj := radicalAffineHom_injective ha α hζ
  refine ⟨fun hsurj ↦ ?_, fun hcard ↦ ?_⟩
  · rw [Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), TauCeti.card_affineGroup_zmod]
  · have : Fintype (TauCeti.AffineGroup (ZMod n)) := Fintype.ofFinite _
    have hcard_eq : Fintype.card (X ^ n - C a).Gal =
        Fintype.card (TauCeti.AffineGroup (ZMod n)) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard,
        TauCeti.card_affineGroup_zmod]
    exact ((Fintype.bijective_iff_injective_and_card (radicalAffineHom ha α hζ)).mpr
      ⟨hinj, hcard_eq⟩).2

/-- When `Nat.card (X ^ n - C a).Gal = n * Nat.totient n`, the radical affine Galois homomorphism
`radicalAffineHom ha α hζ` promotes to a bundled group isomorphism
`(X ^ n - C a).Gal ≃* TauCeti.AffineGroup (ZMod n)`. -/
noncomputable def radicalAffineMulEquiv
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (hcard : Nat.card (X ^ n - C a).Gal = n * Nat.totient n) :
    (X ^ n - C a).Gal ≃* TauCeti.AffineGroup (ZMod n) :=
  MulEquiv.ofBijective (radicalAffineHom ha α hζ)
    ⟨radicalAffineHom_injective ha α hζ,
      (surjective_radicalAffineHom_iff_card_eq ha α hζ).mpr hcard⟩

/-- Explicit definition of `Polynomial.Gal.radicalAffineMulEquiv` via `MulEquiv.ofBijective`. -/
theorem radicalAffineMulEquiv_def
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (hcard : Nat.card (X ^ n - C a).Gal = n * Nat.totient n) :
    radicalAffineMulEquiv ha α hζ hcard =
      MulEquiv.ofBijective (radicalAffineHom ha α hζ)
        ⟨radicalAffineHom_injective ha α hζ,
          (surjective_radicalAffineHom_iff_card_eq ha α hζ).mpr hcard⟩ := by
  rfl

/-- Forward evaluation of `Polynomial.Gal.radicalAffineMulEquiv` agrees with
`Polynomial.Gal.radicalAffineHom`. -/
@[simp, grind =]
theorem radicalAffineMulEquiv_apply
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (hcard : Nat.card (X ^ n - C a).Gal = n * Nat.totient n) (σ : (X ^ n - C a).Gal) :
    radicalAffineMulEquiv ha α hζ hcard σ = radicalAffineHom ha α hζ σ := by
  rfl

/-- Left inverse cancellation for `Polynomial.Gal.radicalAffineMulEquiv` on
`Polynomial.Gal.radicalAffineHom`. -/
@[simp, grind =]
theorem radicalAffineMulEquiv_symm_apply
    (ha : a ≠ 0) (α : (X ^ n - C a).rootSet (X ^ n - C a).SplittingField)
    {ζ : (X ^ n - C a).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (hcard : Nat.card (X ^ n - C a).Gal = n * Nat.totient n) (σ : (X ^ n - C a).Gal) :
    (radicalAffineMulEquiv ha α hζ hcard).symm (radicalAffineHom ha α hζ σ) = σ :=
  (radicalAffineMulEquiv ha α hζ hcard).symm_apply_apply σ

private lemma dvd_finrank_of_irreducible_X_pow_sub_C
    {M : Type*} [Field M] [Algebra F M] [FiniteDimensional F M]
    (hirr : Irreducible (X ^ n - C a)) {x : M} (hx : x ∈ (X ^ n - C a).rootSet M) :
    n ∣ Module.finrank F M := by
  have hint : IsIntegral F x := (isAlgebraic_of_mem_rootSet hx).isIntegral
  have hmin : minpoly F x = X ^ n - C a :=
    (minpoly.eq_of_irreducible_of_monic hirr (aeval_eq_zero_of_mem_rootSet hx)
      (monic_X_pow_sub_C a (NeZero.ne n))).symm
  have hdeg : Module.finrank F F⟮x⟯ = n := by
    rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  refine ⟨Module.finrank F⟮x⟯ M, ?_⟩
  rw [← hdeg, Module.finrank_mul_finrank]

private lemma dvd_finrank_of_finrank_adjoin_eq
    {M : Type*} [Field M] [Algebra F M] [FiniteDimensional F M]
    {ζ : M} {m : ℕ} (hdeg : Module.finrank F F⟮ζ⟯ = m) :
    m ∣ Module.finrank F M := by
  refine ⟨Module.finrank F⟮ζ⟯ M, ?_⟩
  rw [← hdeg, Module.finrank_mul_finrank]

/-- **Coprime-totient full affine Galois order criterion.** Suppose `[NeZero n]`, `(n : F) ≠ 0`,
`a ≠ 0`, `n.Coprime (Nat.totient n)`, `Irreducible (X ^ n - C a)`, and
`Module.finrank F F⟮ζ⟯ = Nat.totient n` for a primitive `n`-th root of unity `ζ` in
`(X ^ n - C a).SplittingField`. Then `Nat.card (X ^ n - C a).Gal = n * Nat.totient n`. -/
theorem card_X_pow_sub_C_eq_mul_totient_of_coprime
    (hnF : (n : F) ≠ 0) (ha : a ≠ 0) (hcop : n.Coprime (Nat.totient n))
    (hirr : Irreducible (X ^ n - C a))
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (hdegζ : Module.finrank F F⟮ζ⟯ = Nat.totient n) :
    Nat.card (X ^ n - C a).Gal = n * Nat.totient n := by
  obtain ⟨α, -⟩ := exists_root_X_pow_sub_C_splittingField hnF ha
  have hupper : Nat.card (X ^ n - C a).Gal ∣ n * Nat.totient n := by
    rw [← TauCeti.card_affineGroup_zmod n,
      Nat.card_congr (MonoidHom.ofInjective (radicalAffineHom_injective ha α hζ)).toEquiv]
    exact Subgroup.card_subgroup_dvd_card (radicalAffineHom ha α hζ).range
  have hsep : (X ^ n - C a : F[X]).Separable := separable_X_pow_sub_C a hnF ha
  have hcard : Nat.card (X ^ n - C a).Gal =
      Module.finrank F (X ^ n - C a : F[X]).SplittingField := Gal.card_of_separable hsep
  have hdvd1 : n ∣ Module.finrank F (X ^ n - C a : F[X]).SplittingField :=
    dvd_finrank_of_irreducible_X_pow_sub_C hirr α.property
  have hdvd2 : Nat.totient n ∣ Module.finrank F (X ^ n - C a : F[X]).SplittingField :=
    dvd_finrank_of_finrank_adjoin_eq hdegζ
  have hlower : n * Nat.totient n ∣ Nat.card (X ^ n - C a).Gal := by
    rw [hcard]
    exact hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
  exact Nat.dvd_antisymm hupper hlower

/-- Under the hypotheses of `card_X_pow_sub_C_eq_mul_totient_of_coprime`, the radical affine
Galois homomorphism `radicalAffineHom ha α hζ` is bijective for every root
`α ∈ (X ^ n - C a).rootSet (X ^ n - C a).SplittingField`. -/
theorem bijective_radicalAffineHom_of_coprime
    (hnF : (n : F) ≠ 0) (ha : a ≠ 0) (hcop : n.Coprime (Nat.totient n))
    (hirr : Irreducible (X ^ n - C a))
    (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (hdegζ : Module.finrank F F⟮ζ⟯ = Nat.totient n) :
    Function.Bijective (radicalAffineHom ha α hζ) :=
  ⟨radicalAffineHom_injective ha α hζ,
    (surjective_radicalAffineHom_iff_card_eq ha α hζ).mpr
      (card_X_pow_sub_C_eq_mul_totient_of_coprime hnF ha hcop hirr hζ hdegζ)⟩

/-- **Coprime-totient full affine Galois isomorphism.** When `[NeZero n]`, `(n : F) ≠ 0`, `a ≠ 0`,
`n.Coprime (Nat.totient n)`, `Irreducible (X ^ n - C a)`, and
`Module.finrank F F⟮ζ⟯ = Nat.totient n` for a primitive `n`-th root of unity `ζ` in
`(X ^ n - C a).SplittingField`, every root
`α ∈ (X ^ n - C a).rootSet (X ^ n - C a).SplittingField` promotes `radicalAffineHom ha α hζ` to a
group isomorphism `(X ^ n - C a).Gal ≃* TauCeti.AffineGroup (ZMod n)`. -/
noncomputable def radicalAffineMulEquivOfCoprime
    (hnF : (n : F) ≠ 0) (ha : a ≠ 0) (hcop : n.Coprime (Nat.totient n))
    (hirr : Irreducible (X ^ n - C a))
    (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (hdegζ : Module.finrank F F⟮ζ⟯ = Nat.totient n) :
    (X ^ n - C a).Gal ≃* TauCeti.AffineGroup (ZMod n) :=
  radicalAffineMulEquiv ha α hζ
    (card_X_pow_sub_C_eq_mul_totient_of_coprime hnF ha hcop hirr hζ hdegζ)

/-- Explicit definition of `Polynomial.Gal.radicalAffineMulEquivOfCoprime` in terms of
`Polynomial.Gal.radicalAffineMulEquiv`. -/
theorem radicalAffineMulEquivOfCoprime_def
    (hnF : (n : F) ≠ 0) (ha : a ≠ 0) (hcop : n.Coprime (Nat.totient n))
    (hirr : Irreducible (X ^ n - C a))
    (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (hdegζ : Module.finrank F F⟮ζ⟯ = Nat.totient n) :
    radicalAffineMulEquivOfCoprime hnF ha hcop hirr α hζ hdegζ =
      radicalAffineMulEquiv ha α hζ
        (card_X_pow_sub_C_eq_mul_totient_of_coprime hnF ha hcop hirr hζ hdegζ) := by
  rfl

/-- Forward evaluation of `Polynomial.Gal.radicalAffineMulEquivOfCoprime` agrees with
`Polynomial.Gal.radicalAffineHom`. -/
@[simp, grind =]
theorem radicalAffineMulEquivOfCoprime_apply
    (hnF : (n : F) ≠ 0) (ha : a ≠ 0) (hcop : n.Coprime (Nat.totient n))
    (hirr : Irreducible (X ^ n - C a))
    (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (hdegζ : Module.finrank F F⟮ζ⟯ = Nat.totient n) (σ : (X ^ n - C a).Gal) :
    radicalAffineMulEquivOfCoprime hnF ha hcop hirr α hζ hdegζ σ =
      radicalAffineHom ha α hζ σ := by
  rfl

/-- Left inverse cancellation for `Polynomial.Gal.radicalAffineMulEquivOfCoprime` on
`Polynomial.Gal.radicalAffineHom`. -/
@[simp, grind =]
theorem radicalAffineMulEquivOfCoprime_symm_apply
    (hnF : (n : F) ≠ 0) (ha : a ≠ 0) (hcop : n.Coprime (Nat.totient n))
    (hirr : Irreducible (X ^ n - C a))
    (α : (X ^ n - C a : F[X]).rootSet (X ^ n - C a : F[X]).SplittingField)
    {ζ : (X ^ n - C a : F[X]).SplittingField} (hζ : IsPrimitiveRoot ζ n)
    (hdegζ : Module.finrank F F⟮ζ⟯ = Nat.totient n) (σ : (X ^ n - C a).Gal) :
    (radicalAffineMulEquivOfCoprime hnF ha hcop hirr α hζ hdegζ).symm
      (radicalAffineHom ha α hζ σ) = σ :=
  (radicalAffineMulEquivOfCoprime hnF ha hcop hirr α hζ hdegζ).symm_apply_apply σ

end IsomorphismCriterion

end Polynomial.Gal

/-! ### 5. Full Affine Galois Groups Over `ℚ` and Eisenstein Primes -/

namespace Polynomial

section RationalPrimeRealization

private lemma finrank_rat_adjoin_isPrimitiveRoot {n : ℕ} (hn : 0 < n) {L : Type*} [Field L]
    [Algebra ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ n) :
    Module.finrank ℚ ℚ⟮ζ⟯ = Nat.totient n := by
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  have hint : IsIntegral ℚ ζ := IsIntegral.tower_top (R := ℤ) (hζ.isIntegral hn)
  rw [IntermediateField.adjoin.finrank hint,
    ← hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hn),
    natDegree_cyclotomic]

/-- **Explicit affine Galois isomorphism for irreducible prime-degree radical binomials over `ℚ`.**
For every prime `p` and every `a ∈ ℚ` such that `X ^ p - C a` is irreducible in `ℚ[X]`, choosing a
root and a primitive `p`-th root of unity in `(X ^ p - C a : ℚ[X]).SplittingField` constructs a
group isomorphism `(X ^ p - C a : ℚ[X]).Gal ≃* TauCeti.AffineGroup (ZMod p)`. -/
noncomputable def Gal.radicalAffineMulEquivRatPrime {p : ℕ} (hp : p.Prime) {a : ℚ}
    (hirr : Irreducible (X ^ p - C a : ℚ[X])) :
    (X ^ p - C a : ℚ[X]).Gal ≃* TauCeti.AffineGroup (ZMod p) :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ha : a ≠ 0 := ne_zero_of_irreducible_X_pow_sub_C' hp.ne_one hirr
  let α := (exists_root_X_pow_sub_C_splittingField hpQ ha).choose
  let hζ := (exists_isPrimitiveRoot_splittingField_X_pow_sub_C hpQ ha).choose_spec
  Gal.radicalAffineMulEquivOfCoprime hpQ ha hp.coprime_totient hirr α hζ
    (finrank_rat_adjoin_isPrimitiveRoot hp.pos hζ)

/-- For every prime `p` and every `a ∈ ℚ` such that `X ^ p - C a` is irreducible in `ℚ[X]`, the
Galois group `(X ^ p - C a : ℚ[X]).Gal` is isomorphic to `TauCeti.AffineGroup (ZMod p)`. -/
theorem Gal.nonempty_mulEquiv_affineGroup_rat_of_prime {p : ℕ} (hp : p.Prime) {a : ℚ}
    (hirr : Irreducible (X ^ p - C a : ℚ[X])) :
    Nonempty ((X ^ p - C a : ℚ[X]).Gal ≃* TauCeti.AffineGroup (ZMod p)) :=
  ⟨Gal.radicalAffineMulEquivRatPrime hp hirr⟩

/-- For every prime `p` and every `a ∈ ℚ` such that `X ^ p - C a` is irreducible in `ℚ[X]`,
`Nat.card (X ^ p - C a : ℚ[X]).Gal = p * (p - 1)`. -/
theorem Gal.card_X_pow_sub_C_rat_of_prime {p : ℕ} (hp : p.Prime) {a : ℚ}
    (hirr : Irreducible (X ^ p - C a : ℚ[X])) :
    Nat.card (X ^ p - C a : ℚ[X]).Gal = p * (p - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_congr (Gal.radicalAffineMulEquivRatPrime hp hirr).toEquiv,
    TauCeti.card_affineGroup_zmod, Nat.totient_prime hp]

/-- **Eisenstein irreducibility of `X ^ p - q` over `ℚ`.** For every prime `p` and every prime `q`,
the radical binomial `X ^ p - C (q : ℚ)` is irreducible in `ℚ[X]`. -/
theorem irreducible_X_pow_prime_sub_C_prime_rat {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Irreducible (X ^ p - C (q : ℚ) : ℚ[X]) := by
  have hZ : (X ^ p - C (q : ℤ) : ℤ[X]).IsEisensteinAt (Ideal.span {(q : ℤ)}) := by
    refine TauCeti.isEisensteinAt_X_pow_sub_C (Ideal.mem_span_singleton_self _) ?_ hp.pos
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro hdvd
    have hndvd : ¬ q ^ 2 ∣ q := by
      rw [sq]
      rintro ⟨k, hk⟩
      have h1 : 1 = q * k := Nat.eq_of_mul_eq_mul_left hq.pos (by linarith)
      exact hq.ne_one (Nat.eq_one_of_mul_eq_one_right h1.symm)
    exact hndvd (Int.natCast_dvd_natCast.mp (by simpa [sq] using hdvd))
  have hprime : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hq.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hq)
  have hirrZ : Irreducible (X ^ p - C (q : ℤ) : ℤ[X]) :=
    hZ.irreducible hprime (monic_X_pow_sub_C (q : ℤ) hp.ne_zero).isPrimitive
      (by rw [natDegree_X_pow_sub_C]; exact hp.pos)
  have hmap : (X ^ p - C (q : ℤ) : ℤ[X]).map (algebraMap ℤ ℚ) = (X ^ p - C (q : ℚ) : ℚ[X]) := by
    simp
  rw [← hmap]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (monic_X_pow_sub_C (q : ℤ) hp.ne_zero).isPrimitive).mp hirrZ

/-- Explicit group isomorphism `(X ^ p - C (q : ℚ) : ℚ[X]).Gal ≃* TauCeti.AffineGroup (ZMod p)`
for arbitrary primes `p` and `q`. -/
noncomputable def Gal.radicalAffineMulEquivRatPrimeNatCast {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) :
    (X ^ p - C (q : ℚ) : ℚ[X]).Gal ≃* TauCeti.AffineGroup (ZMod p) :=
  Gal.radicalAffineMulEquivRatPrime hp (irreducible_X_pow_prime_sub_C_prime_rat hp hq)

/-- For every prime `p` and every prime `q`, `(X ^ p - C (q : ℚ) : ℚ[X]).Gal` is isomorphic to
`TauCeti.AffineGroup (ZMod p)`. -/
theorem Gal.nonempty_mulEquiv_affineGroup_rat_prime_natCast {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) :
    Nonempty ((X ^ p - C (q : ℚ) : ℚ[X]).Gal ≃* TauCeti.AffineGroup (ZMod p)) :=
  ⟨Gal.radicalAffineMulEquivRatPrimeNatCast hp hq⟩

/-- For every prime `p` and every prime `q`,
`Nat.card (X ^ p - C (q : ℚ) : ℚ[X]).Gal = p * (p - 1)`. -/
theorem Gal.card_X_pow_prime_sub_C_prime_rat {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Nat.card (X ^ p - C (q : ℚ) : ℚ[X]).Gal = p * (p - 1) :=
  Gal.card_X_pow_sub_C_rat_of_prime hp (irreducible_X_pow_prime_sub_C_prime_rat hp hq)

/-- **Reducible cubic contrast witness:** the Galois group of `X ^ 3 - C (1 : ℚ)` over `ℚ` has
cardinality `2` (`< 6 = 3 * φ(3)`). -/
theorem Gal.card_X_pow_three_sub_C_one_rat :
    Nat.card (X ^ 3 - C (1 : ℚ) : ℚ[X]).Gal = 2 := by
  have h1 : (X ^ 3 - C (1 : ℚ) : ℚ[X]) = (X ^ 3 - 1 : ℚ[X]) := by simp
  rw [h1]
  have : NeZero (3 : ℚ) := inferInstance
  let e : (X ^ 3 - 1 : ℚ[X]).Gal ≃* (ZMod 3)ˣ :=
    @galXPowEquivUnitsZMod 3 _ ℚ _ (CyclotomicField 3 ℚ) _ _
      (CyclotomicField.isCyclotomicExtension 3 ℚ)
      (cyclotomic.irreducible_rat (by decide : 0 < 3))
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

/-- **Non-surjectivity witness for reducible `X ^ 3 - 1` over `ℚ`:** for every root `α` of
`X ^ 3 - C (1 : ℚ)` and every primitive cube root of unity `ζ` in its splitting field, the radical
affine Galois homomorphism `radicalAffineHom one_ne_zero α hζ` into
`TauCeti.AffineGroup (ZMod 3)` is not surjective. -/
theorem Gal.not_surjective_radicalAffineHom_X_pow_three_sub_C_one_rat
    (α : (X ^ 3 - C (1 : ℚ) : ℚ[X]).rootSet (X ^ 3 - C (1 : ℚ) : ℚ[X]).SplittingField)
    {ζ : (X ^ 3 - C (1 : ℚ) : ℚ[X]).SplittingField} (hζ : IsPrimitiveRoot ζ 3) :
    ¬ Function.Surjective (Gal.radicalAffineHom (one_ne_zero : (1 : ℚ) ≠ 0) α hζ) := by
  rw [Gal.surjective_radicalAffineHom_iff_card_eq, Gal.card_X_pow_three_sub_C_one_rat]
  decide

end RationalPrimeRealization

end Polynomial
