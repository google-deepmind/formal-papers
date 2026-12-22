module

public import PaperLib.FieldTheory.Transcendence.DerivationExtension.Polynomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.RingTheory.Derivation.FormallyEtale
public import TauCeti.RingTheory.Derivation.Localization

import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Etale.Field

/-!
# Extension of Derivations Across Transcendence Bases and Existence of Nonzero Derivations

Given a field extension `K / F` in characteristic zero over a commutative base ring `R` and a
transcendence basis `v : ι → K` (in particular a transcendence basis `s : Set K` via
`((↑) : s → K)`, covering both `s = ∅` when `K / F` is algebraic and `s ≠ ∅` when `K / F` is
transcendental), every `R`-derivation `d : Derivation R F K` and arbitrary assignment `u : ι → K`
extend uniquely to an `R`-derivation `g : Derivation R K K`.

The construction factors across the three canonical stages of a field extension:
1. Polynomial subalgebra `A_v := Algebra.adjoin F (Set.range v)`, via
   `PaperLib.AlgebraicIndependent.adjoinDerivation`.
2. Purely transcendental intermediate field `F_v := IntermediateField.adjoin F (Set.range v)`, via
   `Derivation.extendOfIsLocalization` at `nonZeroDivisors A_v`.
3. Separable algebraic top extension `K / F_v` in characteristic zero, via
   `Algebra.FormallyEtale.of_isSeparable` and `Derivation.extendOfFormallyEtale`.

As consequences, this module establishes the `K`-linear classification isomorphism
`Derivation R K K ≃ₗ[K] Derivation R F K × (ι → K)`, Kuczma's subfield `ℤ`-derivation extension
theorem, the characterization `(∃ d : Derivation ℤ K K, d ≠ 0) ↔ ¬ Algebra.IsAlgebraic ℚ K` in
characteristic zero, the existence of nonzero discontinuous derivations on `ℝ`, `ℂ`, and arbitrary
`RCLike` fields, and an explicit positive-characteristic counterexample on `RatFunc (ZMod 2)` over
`IntermediateField.adjoin (ZMod 2) {RatFunc.X ^ 2}` demonstrating that `[CharZero K]` cannot be
dropped in uniqueness across algebraic extensions.

## Main definitions

- `PaperLib.IsTranscendenceBasis.extendDerivation`: unique `R`-derivation `K → K` extending
  `d : Derivation R F K` on `F` and taking prescribed values `u : ι → K` on a transcendence basis
  `v : ι → K` in characteristic zero.
- `PaperLib.IsTranscendenceBasis.derivationLinearEquiv`: `K`-linear classification equivalence
  `Derivation R K K ≃ₗ[K] Derivation R F K × (ι → K)`.
- `PaperLib.RatFunc.zmodTwoFormalDerivation`: formal `ℤ`-derivation on `RatFunc (ZMod 2)`
  extending `Polynomial.derivative'` across localization.

## Main results

- `PaperLib.IsTranscendenceBasis.formallyEtale_adjoin`,
  `PaperLib.IsTranscendenceBasis.extendDerivation_def`,
  `PaperLib.IsTranscendenceBasis.extendDerivation_algebraMap`,
  `PaperLib.IsTranscendenceBasis.extendDerivation_basis`,
  `PaperLib.IsTranscendenceBasis.extendDerivation_mem`,
  `PaperLib.IsTranscendenceBasis.eq_extendDerivation`,
  `PaperLib.IsTranscendenceBasis.existsUnique_derivation_extending`: existence and uniqueness of
  derivation extensions across transcendence bases in characteristic zero.
- `PaperLib.IsTranscendenceBasis.derivationLinearEquiv_apply`,
  `PaperLib.IsTranscendenceBasis.derivationLinearEquiv_symm_apply`,
  `PaperLib.IsTranscendenceBasis.extendDerivation_zero`,
  `PaperLib.IsTranscendenceBasis.extendDerivation_add`,
  `PaperLib.IsTranscendenceBasis.extendDerivation_smul`: evaluation and `K`-linearity properties of
  `PaperLib.IsTranscendenceBasis.derivationLinearEquiv` and
  `PaperLib.IsTranscendenceBasis.extendDerivation`.
- `PaperLib.Subfield.existsUnique_zderivation_extending`,
  `PaperLib.Subfield.existsUnique_zderivation_extending_self`: Kuczma's subfield derivation
  extension theorems (`R = ℤ`, `F : Subfield K`).
- `PaperLib.Derivation.map_ratCast`, `PaperLib.Derivation.eq_zero_of_isAlgebraic_rat`,
  `PaperLib.Derivation.exists_ne_zero_iff_not_isAlgebraic_rat`: vanishing on rational casts and
  exact transcendence criterion for nonzero absolute derivations in characteristic zero.
- `PaperLib.Real.not_isAlgebraic_rat`, `PaperLib.RCLike.not_isAlgebraic_rat`,
  `PaperLib.RCLike.exists_ne_zero_derivation`, `PaperLib.Real.exists_ne_zero_derivation`,
  `PaperLib.Complex.exists_ne_zero_derivation`: non-algebraicity over `ℚ` and existence of nonzero
  `ℤ`-derivations on `ℝ`, `ℂ`, and `RCLike` fields.
- `PaperLib.RatFunc.zmodTwoFormalDerivation_X`, `PaperLib.RatFunc.zmodTwoFormalDerivation_X_sq`,
  `PaperLib.RatFunc.zmodTwoFormalDerivation_ne_zero`,
  `PaperLib.RatFunc.isAlgebraic_adjoin_X_sq_zmod_two`,
  `PaperLib.RatFunc.isTranscendenceBasis_empty_adjoin_X_sq_zmod_two`,
  `PaperLib.RatFunc.zmodTwoFormalDerivation_algebraMap_adjoin_X_sq`,
  `PaperLib.RatFunc.exists_ne_zero_zderivation_vanishing_on_algebraic_subfield_charTwo`:
  prime-characteristic sharpness counterexample showing failure of uniqueness when `CharZero K` is
  omitted.

## References

- M. Kuczma, *An Introduction to the Theory of Functional Equations and Inequalities*, 2nd edition,
  Birkhäuser Basel, 2009, DOI: 10.1007/978-3-7643-8749-5.
- N. Bourbaki, *Algebra. II. Chapters 4--7*, Springer-Verlag, Berlin, 1990, ISBN: 3-540-19375-8.
* Włodzimierz Fechner, Eszter Gselmann, *A characterization of differential operators in the
  ring of complex polynomials*, arXiv:2311.04671 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial IntermediateField.algebraAdjoinAdjoin

namespace PaperLib

/-! ### 1. Extension and uniqueness of derivations across transcendence bases -/

namespace IsTranscendenceBasis

section GeneralBasis

variable {R F K ι : Type*} [CommRing R] [Field F] [Field K]
  [Algebra R F] [Algebra R K] [Algebra F K] [IsScalarTower R F K] [CharZero K]

/-- In characteristic zero, a field `K` is formally étale over the intermediate field
`IntermediateField.adjoin F (Set.range v)` generated by a transcendence basis `v` of `K / F`. -/
theorem formallyEtale_adjoin {v : ι → K} (hv : IsTranscendenceBasis F v) :
    Algebra.FormallyEtale (IntermediateField.adjoin F (Set.range v)) K := by
  let E := IntermediateField.adjoin F (Set.range v)
  have : CharZero E :=
    ⟨fun a b h ↦ Nat.cast_injective (R := K) (by simpa using congr_arg (algebraMap E K) h)⟩
  have : Algebra.IsAlgebraic E K := hv.isAlgebraic_field
  exact Algebra.FormallyEtale.of_isSeparable E K

/-- The unique `R`-derivation `K → K` extending `d : Derivation R F K` on `F` and taking
prescribed values `u : ι → K` along a transcendence basis `v : ι → K` of `K / F` in characteristic
zero. -/
@[expose] noncomputable def extendDerivation {v : ι → K} (hv : IsTranscendenceBasis F v)
    (d : Derivation R F K) (u : ι → K) : Derivation R K K :=
  let A_v := Algebra.adjoin F (Set.range v)
  let F_v := IntermediateField.adjoin F (Set.range v)
  have : IsScalarTower R A_v K := .of_algebraMap_eq' rfl
  have : IsScalarTower R F_v K := .of_algebraMap_eq' rfl
  have : Algebra.FormallyEtale F_v K := formallyEtale_adjoin hv
  let d₂ : Derivation R F_v K :=
    (PaperLib.AlgebraicIndependent.adjoinDerivation hv.1 d u).extendOfIsLocalization
      (nonZeroDivisors A_v)
  d₂.extendOfFormallyEtale K

/-- Three-stage definitional factorization of `PaperLib.IsTranscendenceBasis.extendDerivation`
through `Algebra.adjoin`, `Derivation.extendOfIsLocalization`, and
`Derivation.extendOfFormallyEtale`. -/
theorem extendDerivation_def {v : ι → K} (hv : IsTranscendenceBasis F v)
    (d : Derivation R F K) (u : ι → K) :
    extendDerivation hv d u =
      let A_v := Algebra.adjoin F (Set.range v)
      let F_v := IntermediateField.adjoin F (Set.range v)
      have : IsScalarTower R A_v K := .of_algebraMap_eq' rfl
      have : IsScalarTower R F_v K := .of_algebraMap_eq' rfl
      have : Algebra.FormallyEtale F_v K := formallyEtale_adjoin hv
      let d₂ : Derivation R F_v K :=
        (PaperLib.AlgebraicIndependent.adjoinDerivation hv.1 d u).extendOfIsLocalization
          (nonZeroDivisors A_v)
      d₂.extendOfFormallyEtale K :=
  rfl

private lemma extendDerivation_algebraMap_adjoin {v : ι → K} (hv : IsTranscendenceBasis F v)
    (d : Derivation R F K) (u : ι → K) (z : Algebra.adjoin F (Set.range v)) :
    extendDerivation hv d u (algebraMap (Algebra.adjoin F (Set.range v)) K z) =
      PaperLib.AlgebraicIndependent.adjoinDerivation hv.1 d u z := by
  let A_v := Algebra.adjoin F (Set.range v)
  let F_v := IntermediateField.adjoin F (Set.range v)
  have : IsScalarTower R A_v K := .of_algebraMap_eq' rfl
  have : IsScalarTower R F_v K := .of_algebraMap_eq' rfl
  have : Algebra.FormallyEtale F_v K := formallyEtale_adjoin hv
  have hz : algebraMap A_v K z = algebraMap F_v K (algebraMap A_v F_v z) := rfl
  rw [extendDerivation_def, hz, _root_.Derivation.extendOfFormallyEtale_algebraMap,
    _root_.Derivation.extendOfIsLocalization_algebraMap]

@[simp, grind =]
theorem extendDerivation_algebraMap {v : ι → K} (hv : IsTranscendenceBasis F v)
    (d : Derivation R F K) (u : ι → K) (a : F) :
    extendDerivation hv d u (algebraMap F K a) = d a :=
  (extendDerivation_algebraMap_adjoin hv d u (algebraMap F _ a)).trans
    (PaperLib.AlgebraicIndependent.adjoinDerivation_algebraMap hv.1 d u a)

/-- `PaperLib.IsTranscendenceBasis.extendDerivation hv d u` evaluates to `u i` at every element
`v i` of an indexed transcendence basis `v : ι → K`. -/
theorem extendDerivation_basis {v : ι → K} (hv : IsTranscendenceBasis F v)
    (d : Derivation R F K) (u : ι → K) (i : ι) :
    extendDerivation hv d u (v i) = u i :=
  (extendDerivation_algebraMap_adjoin hv d u ⟨v i, Algebra.subset_adjoin ⟨i, rfl⟩⟩).trans
    (PaperLib.AlgebraicIndependent.adjoinDerivation_gen hv.1 d u i)

@[simp, grind =]
theorem extendDerivation_mem {s : Set K} (hs : IsTranscendenceBasis F ((↑) : s → K))
    (d : Derivation R F K) (u : s → K) (x : s) :
    extendDerivation hs d u (x : K) = u x :=
  extendDerivation_basis hs d u x

/-- Uniqueness of derivation extension across a transcendence basis in characteristic zero: any
`g : Derivation R K K` agreeing with `d` on `F` and with `u` on `v` equals
`PaperLib.IsTranscendenceBasis.extendDerivation hv d u`. -/
theorem eq_extendDerivation {v : ι → K} (hv : IsTranscendenceBasis F v)
    {d : Derivation R F K} {u : ι → K} {g : Derivation R K K}
    (hgF : ∀ a : F, g (algebraMap F K a) = d a)
    (hgv : ∀ i : ι, g (v i) = u i) :
    g = extendDerivation hv d u := by
  let A_v := Algebra.adjoin F (Set.range v)
  let F_v := IntermediateField.adjoin F (Set.range v)
  have : IsScalarTower R A_v K := .of_algebraMap_eq' rfl
  have : IsScalarTower R F_v K := .of_algebraMap_eq' rfl
  have : Algebra.FormallyEtale F_v K := formallyEtale_adjoin hv
  let d₁ := PaperLib.AlgebraicIndependent.adjoinDerivation hv.1 d u
  let d₂ : Derivation R F_v K := d₁.extendOfIsLocalization (nonZeroDivisors A_v)
  have hA : g.compAlgebraMap A_v = d₁ :=
    PaperLib.AlgebraicIndependent.eq_adjoinDerivation hv.1 (fun a ↦ hgF a) (fun i ↦ hgv i)
  have hF_fun : (g.compAlgebraMap F_v : F_v → K) = d₂ :=
    IsLocalization.eq_of_leibniz (nonZeroDivisors A_v)
      (g.compAlgebraMap F_v).leibniz d₂.leibniz fun z ↦ by
        rw [d₁.extendOfIsLocalization_algebraMap (nonZeroDivisors A_v) z]
        exact DFunLike.congr_fun hA z
  exact d₂.eq_extendOfFormallyEtale (T := K) (δ := g) fun y ↦ congr_fun hF_fun y

/-- Existence and uniqueness of an `R`-derivation `K → K` extending `d : Derivation R F K` on `F`
and taking prescribed values `u : ι → K` on a transcendence basis `v : ι → K` in characteristic
zero. -/
theorem existsUnique_derivation_extending {v : ι → K} (hv : IsTranscendenceBasis F v)
    (d : Derivation R F K) (u : ι → K) :
    ∃! g : Derivation R K K,
      (∀ a : F, g (algebraMap F K a) = d a) ∧ ∀ i : ι, g (v i) = u i :=
  ⟨extendDerivation hv d u,
    ⟨extendDerivation_algebraMap hv d u, extendDerivation_basis hv d u⟩,
    fun _ ⟨hgF, hgv⟩ ↦ eq_extendDerivation hv hgF hgv⟩

/-! ### 2. Linear equivalence of derivation spaces -/

/-- Canonical `K`-linear equivalence `Derivation R K K ≃ₗ[K] Derivation R F K × (ι → K)` sending a
derivation `g` on `K` to its restriction to `F` paired with its values along the transcendence
basis `v`. -/
@[expose] noncomputable def derivationLinearEquiv {v : ι → K} (hv : IsTranscendenceBasis F v) :
    Derivation R K K ≃ₗ[K] Derivation R F K × (ι → K) where
  toFun g := (g.compAlgebraMap F, fun i ↦ g (v i))
  invFun p := extendDerivation hv p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv g := (eq_extendDerivation hv (g := g) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
  right_inv p :=
    Prod.ext (_root_.Derivation.ext (extendDerivation_algebraMap hv p.1 p.2))
      (funext (extendDerivation_basis hv p.1 p.2))

@[simp]
theorem derivationLinearEquiv_apply {v : ι → K} (hv : IsTranscendenceBasis F v)
    (g : Derivation R K K) :
    derivationLinearEquiv hv g = (g.compAlgebraMap F, fun i ↦ g (v i)) :=
  rfl

@[simp]
theorem derivationLinearEquiv_symm_apply {v : ι → K} (hv : IsTranscendenceBasis F v)
    (p : Derivation R F K × (ι → K)) :
    (derivationLinearEquiv hv).symm p = extendDerivation hv p.1 p.2 :=
  rfl

@[simp]
theorem extendDerivation_zero {v : ι → K} (hv : IsTranscendenceBasis F v) :
    extendDerivation hv (0 : Derivation R F K) (0 : ι → K) = 0 :=
  (derivationLinearEquiv hv).symm.map_zero

/-- Additivity of `PaperLib.IsTranscendenceBasis.extendDerivation` in `(d, u)`. -/
theorem extendDerivation_add {v : ι → K} (hv : IsTranscendenceBasis F v)
    (d₁ d₂ : Derivation R F K) (u₁ u₂ : ι → K) :
    extendDerivation hv (d₁ + d₂) (u₁ + u₂) =
      extendDerivation hv d₁ u₁ + extendDerivation hv d₂ u₂ :=
  (derivationLinearEquiv hv).symm.map_add (d₁, u₁) (d₂, u₂)

/-- `K`-linearity of `PaperLib.IsTranscendenceBasis.extendDerivation` in `(d, u)`. -/
theorem extendDerivation_smul {v : ι → K} (hv : IsTranscendenceBasis F v)
    (c : K) (d : Derivation R F K) (u : ι → K) :
    extendDerivation hv (c • d) (c • u) = c • extendDerivation hv d u :=
  (derivationLinearEquiv hv).symm.map_smul c (d, u)

end GeneralBasis

end IsTranscendenceBasis

/-! ### 3. Kuczma's subfield `ℤ`-derivation extension theorems -/

/-- **Kuczma's subfield derivation extension lemma**: for any subfield `F` of a characteristic-zero
field `K`, any transcendence basis `s : Set K` of `K` over `F`, any derivation
`d : Derivation ℤ F K`, and any function `u : s → K`, there exists a unique derivation
`g : Derivation ℤ K K` agreeing with `d` on `F` and with `u` on `s`. -/
theorem Subfield.existsUnique_zderivation_extending {K : Type*} [Field K] [CharZero K]
    (F : _root_.Subfield K) {s : Set K} (hs : IsTranscendenceBasis F ((↑) : s → K))
    (d : Derivation ℤ F K) (u : s → K) :
    ∃! g : Derivation ℤ K K, (∀ a : F, g (a : K) = d a) ∧ ∀ x : s, g (x : K) = u x :=
  IsTranscendenceBasis.existsUnique_derivation_extending hs d u

/-- Specialization of `PaperLib.Subfield.existsUnique_zderivation_extending` to a self-derivation
`d : Derivation ℤ F F` of a subfield `F : Subfield K`. -/
theorem Subfield.existsUnique_zderivation_extending_self {K : Type*} [Field K] [CharZero K]
    (F : _root_.Subfield K) {s : Set K} (hs : IsTranscendenceBasis F ((↑) : s → K))
    (d : Derivation ℤ F F) (u : s → K) :
    ∃! g : Derivation ℤ K K, (∀ a : F, g (a : K) = (d a : K)) ∧ ∀ x : s, g (x : K) = u x :=
  IsTranscendenceBasis.existsUnique_derivation_extending hs ((Algebra.linearMap F K).compDer d) u

/-! ### 4. Criterion for nonzero absolute derivations and consequences for `ℝ` and `ℂ` -/

namespace Derivation

/-- Every derivation from a field `A` into an `A`-module `M` vanishes on rational casts
`(q : A)`. -/
@[simp]
theorem map_ratCast {R A M : Type*} [CommRing R] [Field A] [AddCommGroup M]
    [Algebra R A] [Module A M] [Module R M] (D : _root_.Derivation R A M) (q : ℚ) :
    D (q : A) = 0 := by
  rw [Rat.cast_def, div_eq_mul_inv, D.leibniz, D.map_intCast, smul_zero, add_zero]
  by_cases hden : (q.den : A) = 0
  · rw [hden, inv_zero, D.map_zero, smul_zero]
  · have h1 : D ((q.den : A) * (q.den : A)⁻¹) = 0 := by
      rw [mul_inv_cancel₀ hden, D.map_one_eq_zero]
    rw [D.leibniz, D.map_natCast, smul_zero, add_zero] at h1
    have hinv : D ((q.den : A)⁻¹) = 0 := by
      have hmul := congr_arg ((q.den : A)⁻¹ • ·) h1
      rwa [smul_smul, inv_mul_cancel₀ hden, one_smul, smul_zero] at hmul
    rw [hinv, smul_zero]

/-- If `K` is a field of characteristic zero that is algebraic over `ℚ`, every absolute derivation
`d : Derivation ℤ K K` vanishes identically. -/
theorem eq_zero_of_isAlgebraic_rat {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (d : _root_.Derivation ℤ K K) : d = 0 := by
  have : Algebra.FormallyEtale ℚ K := Algebra.FormallyEtale.of_isSeparable ℚ K
  exact _root_.Derivation.eq_of_formallyUnramified (S := ℚ) fun q ↦ by
    rw [eq_ratCast, map_ratCast d, zero_apply]

/-- A field `K` of characteristic zero admits a nonzero absolute derivation
`d : Derivation ℤ K K` if and only if `K` is not algebraic over `ℚ`. -/
theorem exists_ne_zero_iff_not_isAlgebraic_rat {K : Type*} [Field K] [CharZero K] :
    (∃ d : _root_.Derivation ℤ K K, d ≠ 0) ↔ ¬ Algebra.IsAlgebraic ℚ K := by
  refine ⟨fun ⟨d, hd⟩ halg ↦ hd (@eq_zero_of_isAlgebraic_rat K _ _ halg d), fun hnot ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  have hne : ¬ IsEmpty s := fun hemp ↦ hnot (hs.isEmpty_iff_isAlgebraic.mp hemp)
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hne
  refine ⟨IsTranscendenceBasis.extendDerivation hs (0 : _root_.Derivation ℤ ℚ K)
    (fun _ ↦ (1 : K)), fun h0 ↦ ?_⟩
  have h1 : IsTranscendenceBasis.extendDerivation hs (0 : _root_.Derivation ℤ ℚ K)
      (fun _ ↦ (1 : K)) (x₀ : K) = 1 :=
    IsTranscendenceBasis.extendDerivation_mem hs 0 (fun _ ↦ 1) x₀
  rw [h0, zero_apply] at h1
  exact zero_ne_one h1

end Derivation

/-- The field `ℝ` of real numbers is not algebraic over `ℚ`. -/
theorem Real.not_isAlgebraic_rat : ¬ Algebra.IsAlgebraic ℚ ℝ := by
  intro halg
  have hle : Cardinal.mk ℝ ≤ max (Cardinal.mk ℚ) Cardinal.aleph0 :=
    Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ
  have hq : Cardinal.mk ℚ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hr : Cardinal.mk ℝ ≤ Cardinal.aleph0 := hle.trans (max_le hq le_rfl)
  have : Countable ℝ := Cardinal.mk_le_aleph0_iff.mp hr
  exact Cardinal.not_countable_real Set.countable_univ

/-- No `RCLike` field `𝕂` is algebraic over `ℚ`. -/
theorem RCLike.not_isAlgebraic_rat (𝕂 : Type*) [RCLike 𝕂] : ¬ Algebra.IsAlgebraic ℚ 𝕂 := by
  intro halg
  apply Real.not_isAlgebraic_rat
  have : IsScalarTower ℚ ℝ 𝕂 :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp [eq_ratCast]
  exact ⟨fun x ↦ (isAlgebraic_algebraMap_iff (algebraMap ℝ 𝕂).injective).mp
    (Algebra.IsAlgebraic.isAlgebraic (algebraMap ℝ 𝕂 x))⟩

/-- Every `RCLike` field `𝕂` admits a nonzero absolute derivation `d : Derivation ℤ 𝕂 𝕂`. -/
theorem RCLike.exists_ne_zero_derivation (𝕂 : Type*) [RCLike 𝕂] :
    ∃ d : Derivation ℤ 𝕂 𝕂, d ≠ 0 :=
  Derivation.exists_ne_zero_iff_not_isAlgebraic_rat.mpr (RCLike.not_isAlgebraic_rat 𝕂)

/-- The field `ℝ` admits a nonzero absolute derivation `d : Derivation ℤ ℝ ℝ`. -/
theorem Real.exists_ne_zero_derivation : ∃ d : Derivation ℤ ℝ ℝ, d ≠ 0 :=
  RCLike.exists_ne_zero_derivation ℝ

/-- The field `ℂ` admits a nonzero absolute derivation `d : Derivation ℤ ℂ ℂ`. -/
theorem Complex.exists_ne_zero_derivation : ∃ d : Derivation ℤ ℂ ℂ, d ≠ 0 :=
  RCLike.exists_ne_zero_derivation ℂ

/-! ### 5. Positive-characteristic sharpness counterexample (`RatFunc (ZMod 2)`) -/

namespace RatFunc

/-- Formal `ℤ`-derivation on `RatFunc (ZMod 2)` obtained by extending `Polynomial.derivative'`
across localization from `(ZMod 2)[X]` to `RatFunc (ZMod 2)` and restricting scalars to `ℤ`. -/
noncomputable def zmodTwoFormalDerivation :
    _root_.Derivation ℤ (_root_.RatFunc (ZMod 2)) (_root_.RatFunc (ZMod 2)) :=
  (((Algebra.linearMap (ZMod 2)[X] (_root_.RatFunc (ZMod 2))).compDer Polynomial.derivative'
    |>.extendOfIsLocalization (nonZeroDivisors (ZMod 2)[X]))).restrictScalars ℤ

@[simp]
theorem zmodTwoFormalDerivation_X :
    zmodTwoFormalDerivation (_root_.RatFunc.X : _root_.RatFunc (ZMod 2)) = 1 := by
  rw [zmodTwoFormalDerivation, _root_.Derivation.restrictScalars_apply,
    ← _root_.RatFunc.algebraMap_X, _root_.Derivation.extendOfIsLocalization_algebraMap]
  simp

/-- In characteristic `2`, the formal derivation on `RatFunc (ZMod 2)` vanishes on
`RatFunc.X ^ 2`. -/
theorem zmodTwoFormalDerivation_X_sq :
    zmodTwoFormalDerivation ((_root_.RatFunc.X : _root_.RatFunc (ZMod 2)) ^ 2) = 0 := by
  rw [sq, zmodTwoFormalDerivation.leibniz, zmodTwoFormalDerivation_X, smul_eq_mul, mul_one,
    ← two_mul]
  have h2 : ((2 : ℕ) : _root_.RatFunc (ZMod 2)) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) (_root_.RatFunc (ZMod 2))), ZMod.natCast_self, map_zero]
  rw [Nat.cast_two] at h2
  rw [h2, zero_mul]

/-- The formal derivation `PaperLib.RatFunc.zmodTwoFormalDerivation` on `RatFunc (ZMod 2)` is
nonzero. -/
theorem zmodTwoFormalDerivation_ne_zero : zmodTwoFormalDerivation ≠ 0 := by
  intro h0
  have h1 := zmodTwoFormalDerivation_X
  rw [h0, zero_apply] at h1
  exact zero_ne_one h1

/-- `RatFunc (ZMod 2)` is algebraic over the subfield generated by `RatFunc.X ^ 2`. -/
theorem isAlgebraic_adjoin_X_sq_zmod_two :
    Algebra.IsAlgebraic
      (IntermediateField.adjoin (ZMod 2) ({(_root_.RatFunc.X : _root_.RatFunc (ZMod 2)) ^ 2} :
        Set (_root_.RatFunc (ZMod 2))))
      (_root_.RatFunc (ZMod 2)) := by
  apply _root_.RatFunc.isAlgebraic_adjoin_simple_X'
  rintro ⟨c, hc⟩
  have hmap :
      algebraMap (ZMod 2)[X] (_root_.RatFunc (ZMod 2)) (Polynomial.X ^ 2) =
        algebraMap (ZMod 2)[X] (_root_.RatFunc (ZMod 2)) (Polynomial.C c) := by
    simpa [map_pow, _root_.RatFunc.algebraMap_X, _root_.RatFunc.algebraMap_C] using hc
  have hpoly : (Polynomial.X ^ 2 : (ZMod 2)[X]) = Polynomial.C c :=
    _root_.RatFunc.algebraMap_injective (ZMod 2) hmap
  have hdeg := congr_arg Polynomial.natDegree hpoly
  simp at hdeg

/-- The empty set `∅` is a transcendence basis of `RatFunc (ZMod 2)` over
`IntermediateField.adjoin (ZMod 2) {RatFunc.X ^ 2}`. -/
theorem isTranscendenceBasis_empty_adjoin_X_sq_zmod_two :
    IsTranscendenceBasis
      (IntermediateField.adjoin (ZMod 2) ({(_root_.RatFunc.X : _root_.RatFunc (ZMod 2)) ^ 2} :
        Set (_root_.RatFunc (ZMod 2))))
      ((↑) : (∅ : Set (_root_.RatFunc (ZMod 2))) → _root_.RatFunc (ZMod 2)) := by
  let F := IntermediateField.adjoin (ZMod 2)
    ({(_root_.RatFunc.X : _root_.RatFunc (ZMod 2)) ^ 2} : Set (_root_.RatFunc (ZMod 2)))
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F (_root_.RatFunc (ZMod 2))
  have : IsEmpty s := hs.isEmpty_iff_isAlgebraic.mpr isAlgebraic_adjoin_X_sq_zmod_two
  rwa [Set.eq_empty_of_isEmpty s] at hs

/-- `PaperLib.RatFunc.zmodTwoFormalDerivation` vanishes identically on
`IntermediateField.adjoin (ZMod 2) {RatFunc.X ^ 2}`. -/
theorem zmodTwoFormalDerivation_algebraMap_adjoin_X_sq
    (y : IntermediateField.adjoin (ZMod 2)
      ({(_root_.RatFunc.X : _root_.RatFunc (ZMod 2)) ^ 2} : Set (_root_.RatFunc (ZMod 2)))) :
    zmodTwoFormalDerivation (y : _root_.RatFunc (ZMod 2)) = 0 := by
  let K := _root_.RatFunc (ZMod 2)
  let D₀ : _root_.Derivation (ZMod 2) K K :=
    ((Algebra.linearMap (ZMod 2)[X] K).compDer Polynomial.derivative').extendOfIsLocalization
      (nonZeroDivisors (ZMod 2)[X])
  let E : IntermediateField (ZMod 2) K :=
    { carrier := { z : K | zmodTwoFormalDerivation z = 0 }
      add_mem' := fun {a b} ha hb ↦ by
        change zmodTwoFormalDerivation (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero zmodTwoFormalDerivation
      mul_mem' := fun {a b} ha hb ↦ by
        change zmodTwoFormalDerivation (a * b) = 0
        rw [zmodTwoFormalDerivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := zmodTwoFormalDerivation.map_one_eq_zero
      inv_mem' := fun a ha ↦ by
        change zmodTwoFormalDerivation a⁻¹ = 0
        by_cases ha0 : a = 0
        · rw [ha0, inv_zero, map_zero]
        · have h1 : zmodTwoFormalDerivation (a * a⁻¹) = 0 := by
            rw [mul_inv_cancel₀ ha0, zmodTwoFormalDerivation.map_one_eq_zero]
          have ha' : zmodTwoFormalDerivation a = 0 := ha
          rw [zmodTwoFormalDerivation.leibniz, ha', smul_zero, add_zero, smul_eq_mul,
            mul_eq_zero] at h1
          exact h1.resolve_left ha0
      algebraMap_mem' := fun c ↦ D₀.map_algebraMap c }
  have hle : IntermediateField.adjoin (ZMod 2) ({(_root_.RatFunc.X : K) ^ 2} : Set K) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr zmodTwoFormalDerivation_X_sq)
  exact hle y.property

/-- **Positive-characteristic sharpness of `[CharZero K]`**: on `K = RatFunc (ZMod 2)` over its
algebraic subfield `F = IntermediateField.adjoin (ZMod 2) {RatFunc.X ^ 2}` (for which `s = ∅` is a
transcendence basis), there exists a nonzero derivation `D : Derivation ℤ K K` vanishing on `F` and
agreeing vacuously with `0` on `s = ∅`, refuting uniqueness of derivation extensions without
`[CharZero K]`. -/
theorem exists_ne_zero_zderivation_vanishing_on_algebraic_subfield_charTwo :
    let F := IntermediateField.adjoin (ZMod 2)
      ({(_root_.RatFunc.X : _root_.RatFunc (ZMod 2)) ^ 2} : Set (_root_.RatFunc (ZMod 2)))
    IsTranscendenceBasis F ((↑) : (∅ : Set (_root_.RatFunc (ZMod 2))) → _root_.RatFunc (ZMod 2)) ∧
      ∃ D : _root_.Derivation ℤ (_root_.RatFunc (ZMod 2)) (_root_.RatFunc (ZMod 2)),
        D ≠ 0 ∧ (∀ y : F, D (algebraMap F (_root_.RatFunc (ZMod 2)) y) = 0) ∧
          ∀ x : (∅ : Set (_root_.RatFunc (ZMod 2))), D (x : _root_.RatFunc (ZMod 2)) = 0 :=
  ⟨isTranscendenceBasis_empty_adjoin_X_sq_zmod_two, zmodTwoFormalDerivation,
    zmodTwoFormalDerivation_ne_zero, zmodTwoFormalDerivation_algebraMap_adjoin_X_sq,
    fun x ↦ x.property.elim⟩

end RatFunc

end PaperLib
