module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Unramified.Finite
import TauCeti.AlgebraicGeometry.Birational.RationalMap.Basic
import TauCeti.AlgebraicGeometry.Birational.RationalMap.Hartogs
import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Generic Smooth Proper Curve Slices through Rational Points

Given a proper integral scheme `A` over a field `K` that is smooth of relative dimension `d ≥ 1`
over `Spec K` and carries a `K`-rational point `x₀ : Spec K ⟶ A`, this module constructs an
algebraically closed field extension `Ω / K`, a smooth proper connected curve `C` over `Spec Ω`,
an `Ω`-point `c₀ : Spec Ω ⟶ C`, and a `K`-morphism `g : C ⟶ A` sending `c₀` to `x₀` and the
generic point of `C` to the generic point of `A` (`exists_genericCurveSlice`).

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_genericCurveSlice`: existence of a dominant
  generic smooth proper curve slice through a `K`-rational point on a smooth proper integral
  `K`-scheme of dimension `d ≥ 1`.

## Proof overview

1. Around `x₀`, `exists_isStandardSmoothOfRelativeDimension` produces an affine open `W` whose
   coordinate ring `R = Γ(A, W)` admits a `SubmersivePresentation` of relative dimension `d`.
   Reordering the presentation splits off `d` coordinates and gives a standard-smooth relative
   dimension `0` (hence étale) `K`-algebra hom `α₀ : K[X₁, ..., X_d] → R` sending `x₀` to the
   origin (`exists_etale_mvPolynomial_of_isStandardSmoothOfRelativeDimension`).
2. Over `Ω := AlgebraicClosure (FractionRing (MvPolynomial (Fin (d - 1)) K))`, the generic line
   through the origin `ψ : K[X₁, ..., X_d] → Ω[T]` (`X₀ ↦ T`, `X_{i+1} ↦ u_i T`) is injective
   (`genericLineHom_injective`).
3. Base-changing `α₀` along `ψ` yields a regular Noetherian affine curve `Spec R_line` smooth of
   relative dimension `1` over `Ω`, carrying an `Ω`-point over `(x₀, 0)`. Isolating the unique
   minimal prime `𝔭₀` inside the corresponding maximal ideal via a comaximal idempotent yields an
   integral regular affine curve `C₀ = Spec (R_line ⧸ 𝔭₀)` étale over `𝔸¹_Ω` with an injective
   ring hom `R ↪ R_line ⧸ 𝔭₀` (`exists_integral_component_etale`).
4. Completing `C₀` to its smooth proper model `C := twoChartModel` and applying
   `Scheme.homOfFunctionField` twice (to extend `Spec K(C) ⟶ A` to `g : C ⟶ A` and
   `Spec K(C₀) ⟶ C` to `j : C₀ ⟶ C`) produces the desired slice with `c₀ := c₀_open ≫ j`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

/-! ### Step 1: Étale coordinates from a submersive presentation -/

section EtaleCoordinates

/-- Partial derivative commutes with `MvPolynomial.renameEquiv` followed by
`MvPolynomial.sumAlgEquiv`. -/
private lemma pderiv_sumAlgEquiv_renameEquiv
    {K : Type u} [CommRing K] {ι σ τ : Type} (e : σ ⊕ τ ≃ ι) (s : σ) (f : MvPolynomial ι K) :
    let Φ : MvPolynomial ι K ≃ₐ[K] MvPolynomial σ (MvPolynomial τ K) :=
      (MvPolynomial.renameEquiv K e.symm).trans (MvPolynomial.sumAlgEquiv K σ τ)
    MvPolynomial.pderiv s (Φ f) = Φ (MvPolynomial.pderiv (e (.inl s)) f) := by
  intro Φ
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hΦC : Φ (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
      simp [Φ, MvPolynomial.sumAlgEquiv_C_inl]
    rw [hΦC, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    classical
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp]
    congr 1
    rcases he : e.symm i with s' | j
    · have hi : i = e (.inl s') := by rw [← e.apply_symm_apply i, he]
      subst hi
      have hΦX : Φ (MvPolynomial.X (e (.inl s'))) = MvPolynomial.X s' := by
        simp [Φ, MvPolynomial.sumAlgEquiv_X_inl]
      rw [hΦX, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      by_cases hs : s' = s
      · subst hs
        simp [Pi.single_eq_same]
      · have hne : e (.inl s') ≠ e (.inl s) := fun h ↦ hs (Sum.inl.inj (e.injective h))
        simp [Pi.single_eq_of_ne hs, Pi.single_eq_of_ne hne]
    · have hi : i = e (.inr j) := by rw [← e.apply_symm_apply i, he]
      subst hi
      have hΦX : Φ (MvPolynomial.X (e (.inr j))) = MvPolynomial.C (MvPolynomial.X j) := by
        simp [Φ, MvPolynomial.sumAlgEquiv_X_inr]
      have hne : e (.inr j) ≠ e (.inl s) := fun h ↦ Sum.inr_ne_inl (e.injective h)
      rw [hΦX, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, map_zero,
        mul_zero]

/-- From a standard-smooth `K`-algebra `R` of relative dimension `d` equipped with a `K`-point
`ev₀ : R →ₐ[K] K`, construct a `K`-algebra hom `α₀ : MvPolynomial (Fin d) K →ₐ[K] R` making `R`
standard-smooth of relative dimension `0` over `MvPolynomial (Fin d) K` and sending `ev₀` to the
origin `0`. -/
private lemma exists_etale_mvPolynomial_of_isStandardSmoothOfRelativeDimension
    {K R : Type u} [Field K] [CommRing R] [Algebra K R] {d : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension d K R] (ev₀ : R →ₐ[K] K) :
    ∃ α₀ : MvPolynomial (Fin d) K →ₐ[K] R,
      (let _ : Algebra (MvPolynomial (Fin d) K) R := α₀.toRingHom.toAlgebra;
        Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin d) K) R) ∧
      ev₀.comp α₀ = MvPolynomial.aeval (0 : Fin d → K) := by
  classical
  obtain ⟨ι, σ, hfinσ, hfinι, P, hPdim⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := d) (R := K) (S := R)
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : Fintype σ := Fintype.ofFinite σ
  let κ := { i : ι // i ∉ Set.range P.map }
  have hcardκ : Fintype.card κ = d := by
    have hcard_range : Fintype.card (Set.range P.map) = Fintype.card σ :=
      (Fintype.card_congr (Equiv.ofInjective P.map P.map_inj)).symm
    have hle : Fintype.card σ ≤ Fintype.card ι := Fintype.card_le_of_injective P.map P.map_inj
    have hsum := Fintype.card_subtype_compl (p := fun i : ι ↦ i ∈ Set.range P.map)
    have hdim : Fintype.card ι - Fintype.card σ = d := by
      simpa [Algebra.Presentation.dimension, Nat.card_eq_fintype_card] using hPdim
    rw [hcard_range] at hsum
    dsimp only [κ]
    omega
  let eκ : Fin d ≃ κ := (Fintype.equivFinOfCardEq hcardκ).symm
  let eι : σ ⊕ Fin d ≃ ι :=
    Equiv.ofBijective (Sum.elim P.map (fun j ↦ (eκ j).val))
      ⟨by
        rintro (s₁ | j₁) (s₂ | j₂) h
        · exact congrArg Sum.inl (P.map_inj h)
        · exact absurd ⟨s₁, h⟩ (eκ j₂).property
        · exact absurd ⟨s₂, h.symm⟩ (eκ j₁).property
        · exact congrArg Sum.inr (eκ.injective (Subtype.ext h)),
       by
        intro i
        by_cases hi : i ∈ Set.range P.map
        · obtain ⟨s, rfl⟩ := hi
          exact ⟨.inl s, rfl⟩
        · exact ⟨.inr (eκ.symm ⟨i, hi⟩), congrArg Subtype.val (eκ.apply_symm_apply ⟨i, hi⟩)⟩⟩
  have heι_inl (s : σ) : eι (.inl s) = P.map s := rfl
  have heι_inr (j : Fin d) : eι (.inr j) = (eκ j).val := rfl
  let B := MvPolynomial (Fin d) K
  let α : B →ₐ[K] R := MvPolynomial.aeval (fun j : Fin d ↦ P.val (eκ j).val)
  let _ : Algebra B R := α.toRingHom.toAlgebra
  have _ : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K R c =
      MvPolynomial.aeval (fun j : Fin d ↦ P.val (eκ j).val) (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C]
  let Φ : MvPolynomial ι K ≃ₐ[K] MvPolynomial σ B :=
    (MvPolynomial.renameEquiv K eι.symm).trans (MvPolynomial.sumAlgEquiv K σ (Fin d))
  have hΦ_eval (f : MvPolynomial ι K) :
      MvPolynomial.aeval (fun s : σ ↦ P.val (P.map s)) (Φ f) = MvPolynomial.aeval P.val f := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      have hΦC : Φ (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
        change MvPolynomial.sumAlgEquiv K σ (Fin d)
          (MvPolynomial.rename eι.symm (MvPolynomial.C c)) = _
        rw [MvPolynomial.rename_C, MvPolynomial.sumAlgEquiv_C_inl]
      rw [hΦC, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      change MvPolynomial.aeval (fun j : Fin d ↦ P.val (eκ j).val) (MvPolynomial.C c) =
        algebraMap K R c
      rw [MvPolynomial.aeval_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      rcases he : eι.symm i with s | j
      · have hi : i = eι (.inl s) := by rw [← eι.apply_symm_apply i, he]
        rw [hi]
        have hΦX : Φ (MvPolynomial.X (eι (.inl s))) = MvPolynomial.X s := by
          change MvPolynomial.sumAlgEquiv K σ (Fin d)
            (MvPolynomial.rename eι.symm (MvPolynomial.X (eι (.inl s)))) = _
          rw [MvPolynomial.rename_X, eι.symm_apply_apply, MvPolynomial.sumAlgEquiv_X_inl]
        rw [hΦX, MvPolynomial.aeval_X, MvPolynomial.aeval_X, heι_inl]
      · have hi : i = eι (.inr j) := by rw [← eι.apply_symm_apply i, he]
        rw [hi]
        have hΦX : Φ (MvPolynomial.X (eι (.inr j))) = MvPolynomial.C (MvPolynomial.X j) := by
          change MvPolynomial.sumAlgEquiv K σ (Fin d)
            (MvPolynomial.rename eι.symm (MvPolynomial.X (eι (.inr j)))) = _
          rw [MvPolynomial.rename_X, eι.symm_apply_apply, MvPolynomial.sumAlgEquiv_X_inr]
        rw [hΦX, MvPolynomial.aeval_C, MvPolynomial.aeval_X, heι_inr]
        change MvPolynomial.aeval (fun j : Fin d ↦ P.val (eκ j).val) (MvPolynomial.X j) =
          P.val (eκ j).val
        rw [MvPolynomial.aeval_X]
  let genQ : Algebra.Generators B R σ :=
    Algebra.Generators.ofSurjective (fun s : σ ↦ P.val (P.map s)) fun r ↦ by
      obtain ⟨f, hf⟩ := P.aeval_val_surjective r
      exact ⟨Φ f, (hΦ_eval f).trans hf⟩
  let presQ : Algebra.Presentation B R σ σ :=
    { toGenerators := genQ
      relation := fun s ↦ Φ (P.relation s)
      span_range_relation_eq_ker := by
        have hker : RingHom.ker (MvPolynomial.aeval genQ.val).toRingHom =
            Ideal.map Φ.toRingHom (RingHom.ker (MvPolynomial.aeval P.val).toRingHom) := by
          ext q
          rw [RingHom.mem_ker, Ideal.mem_map_iff_of_surjective Φ.toRingHom Φ.surjective]
          constructor
          · intro hq
            refine ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩
            rw [RingHom.mem_ker]
            change MvPolynomial.aeval P.val (Φ.symm q) = 0
            rw [← hΦ_eval (Φ.symm q), Φ.apply_symm_apply]
            exact hq
          · rintro ⟨f, hf, rfl⟩
            rw [RingHom.mem_ker] at hf
            change MvPolynomial.aeval (fun s ↦ P.val (P.map s)) (Φ f) = 0
            rw [hΦ_eval]
            exact hf
        have hmap : Ideal.map Φ.toRingHom (Ideal.span (Set.range P.relation)) =
            Ideal.span (Set.range fun s ↦ Φ (P.relation s)) := by
          rw [Ideal.map_span, ← Set.range_comp]
          rfl
        have hQker : genQ.ker = RingHom.ker (MvPolynomial.aeval genQ.val).toRingHom :=
          genQ.ker_eq_ker_aeval_val
        have hPker : P.ker = RingHom.ker (MvPolynomial.aeval P.val).toRingHom :=
          P.ker_eq_ker_aeval_val
        change Ideal.span (Set.range fun s ↦ Φ (P.relation s)) = genQ.ker
        rw [hQker, hker, ← hPker, ← P.span_range_relation_eq_ker, hmap] }
  let preQ : Algebra.PreSubmersivePresentation B R σ σ :=
    { toPresentation := presQ
      map := id
      map_inj := Function.injective_id }
  have haeval_eq : preQ.aevalDifferential = P.aevalDifferential := by
    apply (Pi.basisFun R σ).ext
    intro i
    ext j
    rw [Pi.basisFun_apply, preQ.aevalDifferential_single, P.aevalDifferential_single]
    change MvPolynomial.aeval (fun s ↦ P.val (P.map s))
        (MvPolynomial.pderiv j (Φ (P.relation i))) =
      MvPolynomial.aeval P.val (MvPolynomial.pderiv (P.map j) (P.relation i))
    rw [pderiv_sumAlgEquiv_renameEquiv eι j (P.relation i), hΦ_eval, heι_inl]
  let subQ : Algebra.SubmersivePresentation B R σ σ :=
    { toPreSubmersivePresentation := preQ
      jacobian_isUnit := by
        rw [preQ.jacobian_eq_det_aevalDifferential, haeval_eq,
          ← P.jacobian_eq_det_aevalDifferential]
        exact P.jacobian_isUnit }
  have hQ0 : Algebra.IsStandardSmoothOfRelativeDimension 0 B R :=
    subQ.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  -- Shift coordinates by `a j := ev₀ (α (X j))` so `ev₀` maps to the origin `0`.
  let a : Fin d → K := fun j ↦ ev₀ (α (MvPolynomial.X j))
  let shift : B ≃ₐ[K] B :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval (fun j ↦ MvPolynomial.X j - MvPolynomial.C (a j)))
      (MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (a j)))
      (by
        apply MvPolynomial.algHom_ext
        intro j
        dsimp only [B]
        rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_add,
          MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, sub_add_cancel])
      (by
        apply MvPolynomial.algHom_ext
        intro j
        dsimp only [B]
        rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_sub,
          MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          add_sub_cancel_right])
  let α₀ : B →ₐ[K] R := α.comp shift.toAlgHom
  refine ⟨α₀, ?_, ?_⟩
  · let _ : Algebra B R := α₀.toRingHom.toAlgebra
    have hsm : Algebra.IsStandardSmoothOfRelativeDimension 0 B R := by
      have h0 : (α.toRingHom).IsStandardSmoothOfRelativeDimension 0 := hQ0
      have hcomp : α₀.toRingHom = α.toRingHom.comp shift.toRingEquiv.toRingHom := rfl
      change α₀.toRingHom.IsStandardSmoothOfRelativeDimension 0
      rw [hcomp]
      exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 0)).right
        α.toRingHom shift.toRingEquiv h0
    exact hsm
  · apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, Pi.zero_apply]
    change ev₀ (α (shift (MvPolynomial.X j))) = 0
    dsimp only [shift, B]
    rw [AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X, map_sub, map_sub,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact sub_self _

end EtaleCoordinates

/-! ### Step 2: Injective generic line through the origin -/

section GenericLine

/-- Base field `Ω = AlgebraicClosure (FractionRing (MvPolynomial (Fin m) K))` supporting the
generic line through the origin in `𝔸^{m+1}`. -/
private abbrev GenericLineField (K : Type u) [Field K] (m : ℕ) : Type u :=
  AlgebraicClosure (FractionRing (MvPolynomial (Fin m) K))

private lemma algebraMap_mvPoly_genericLineField_injective (K : Type u) [Field K] (m : ℕ) :
    Function.Injective
      (algebraMap (MvPolynomial (Fin m) K) (GenericLineField K m)) := by
  have h1 : Function.Injective
      (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))) :=
    IsFractionRing.injective _ _
  have h2 : Function.Injective
      (algebraMap (FractionRing (MvPolynomial (Fin m) K)) (GenericLineField K m)) :=
    RingHom.injective _
  have hcomp : algebraMap (MvPolynomial (Fin m) K) (GenericLineField K m) =
      (algebraMap (FractionRing (MvPolynomial (Fin m) K)) (GenericLineField K m)).comp
        (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))) :=
    IsScalarTower.algebraMap_eq _ _ _
  rw [hcomp]
  exact h2.comp h1

/-- The generic line `K[X₀, ..., X_m] →ₐ[K] Ω[T]` sending `X₀ ↦ T` and `X_{i+1} ↦ u_i T`. -/
private def genericLineHom (K : Type u) [Field K] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) K →ₐ[K] Polynomial (GenericLineField K m) :=
  MvPolynomial.aeval
    (Fin.cases Polynomial.X
      (fun i : Fin m ↦
        Polynomial.C (algebraMap (MvPolynomial (Fin m) K) (GenericLineField K m)
          (MvPolynomial.X i)) * Polynomial.X))

/-- Evaluating `genericLineHom` at `T = 0` equals evaluating at the origin `0 ∈ 𝔸^{m+1}`. -/
private lemma aeval_zero_comp_genericLineHom (K : Type u) [Field K] (m : ℕ) :
    (Polynomial.aeval (0 : GenericLineField K m)).toRingHom.comp
        (genericLineHom K m).toRingHom =
      (algebraMap K (GenericLineField K m)).comp
        (MvPolynomial.aeval (0 : Fin (m + 1) → K)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [genericLineHom]
  · intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [genericLineHom]
    · simp [genericLineHom]

/-- `genericLineHom` maps every monomial to a single monomial in `T` of degree equal to its total
degree. -/
private lemma genericLineHom_monomial (K : Type u) [Field K] (m : ℕ)
    (e : Fin (m + 1) →₀ ℕ) (c : K) :
    genericLineHom K m (MvPolynomial.monomial e c) =
      Polynomial.monomial (∑ j : Fin (m + 1), e j)
        (algebraMap (MvPolynomial (Fin m) K) (GenericLineField K m)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ e i.succ) c)) := by
  let Ω := GenericLineField K m
  let u : Fin m → Ω := fun i ↦ algebraMap (MvPolynomial (Fin m) K) Ω (MvPolynomial.X i)
  rw [genericLineHom, MvPolynomial.aeval_monomial]
  have hprod : (e.prod fun j k ↦ (Fin.cases Polynomial.X
        (fun i : Fin m ↦ Polynomial.C (u i) * Polynomial.X) j) ^ k) =
      Polynomial.C (∏ i : Fin m, (u i) ^ (e i.succ)) *
        Polynomial.X ^ (∑ j : Fin (m + 1), e j) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, mul_pow, Finset.prod_mul_distrib,
      ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum, pow_add]
    ring
  rw [hprod]
  have halg : algebraMap K (Polynomial Ω) c = Polynomial.C (algebraMap K Ω c) := rfl
  rw [halg, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  have hmon : algebraMap (MvPolynomial (Fin m) K) Ω
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ e i.succ) c) =
      algebraMap K Ω c * ∏ i : Fin m, (u i) ^ (e i.succ) := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [u]
  rw [hmon]

/-- The generic line map `genericLineHom K m : K[X₀, ..., X_m] →ₐ[K] Ω[T]` is injective. -/
private lemma genericLineHom_injective (K : Type u) [Field K] (m : ℕ) :
    Function.Injective (genericLineHom K m) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  obtain ⟨e₀, he₀⟩ : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
  let n : ℕ := ∑ j : Fin (m + 1), e₀ j
  have hcoeff0 : (genericLineHom K m p).coeff n = 0 := by rw [hp, Polynomial.coeff_zero]
  have hexp : genericLineHom K m p =
      ∑ e ∈ p.support, genericLineHom K m (MvPolynomial.monomial e (p.coeff e)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [hexp, ← Polynomial.lcoeff_apply, map_sum] at hcoeff0
  simp only [Polynomial.lcoeff_apply] at hcoeff0
  let q : MvPolynomial (Fin m) K :=
    ∑ e ∈ p.support.filter (fun e ↦ ∑ j : Fin (m + 1), e j = n),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ e i.succ) (p.coeff e)
  have hq_map : algebraMap (MvPolynomial (Fin m) K) (GenericLineField K m) q = 0 := by
    rw [← hcoeff0, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [genericLineHom_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have hq0 : q = 0 :=
    algebraMap_mvPoly_genericLineField_injective K m (hq_map.trans (map_zero _).symm)
  let e₀' : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ e₀ i.succ
  have hq_coeff : q.coeff e₀' = p.coeff e₀ := by
    dsimp only [q]
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single e₀]
    · simp [e₀', MvPolynomial.coeff_monomial]
    · intro e he hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      exfalso
      apply hne
      have hdeg : ∑ j : Fin (m + 1), e j = ∑ j : Fin (m + 1), e₀ j := (Finset.mem_filter.mp he).2
      have hsucc : ∀ i : Fin m, e i.succ = e₀ i.succ := fun i ↦ by
        have h := DFunLike.congr_fun heq i
        simpa [e₀'] using h.symm
      have h0 : e 0 = e₀ 0 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hdeg
        have hsum_eq : ∑ i : Fin m, e i.succ = ∑ i : Fin m, e₀ i.succ :=
          Finset.sum_congr rfl fun i _ ↦ hsucc i
        omega
      ext j
      exact Fin.cases h0 hsucc j
    · intro hnot
      have hmem : e₀ ∈ p.support.filter (fun e ↦ ∑ j : Fin (m + 1), e j = n) :=
        Finset.mem_filter.mpr ⟨he₀, rfl⟩
      exact absurd hmem hnot
  rw [hq0, AddMonoidAlgebra.coeff_zero] at hq_coeff
  exact (MvPolynomial.mem_support_iff.mp he₀) hq_coeff.symm

end GenericLine

/-! ### Step 3: Regular integral component and injectivity of the ring map -/

section IntegralComponent

/-- Any flat ring homomorphism between integral domains is injective. -/
private lemma injective_of_flat_of_isDomain {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra A B] [Module.Flat A B] :
    Function.Injective (algebraMap A B) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  let f : A →ₗ[A] A := LinearMap.mulLeft A a
  have hf_inj : Function.Injective f := fun x y hxy ↦ mul_left_cancel₀ ha0 hxy
  have hflat := Module.Flat.lTensor_preserves_injective_linearMap (M := B) f hf_inj
  have h1 : (1 : B) ⊗ₜ[A] (1 : A) = (1 : B) ⊗ₜ[A] (0 : A) := hflat (by
    change (1 : B) ⊗ₜ[A] (a * 1) = (1 : B) ⊗ₜ[A] (a * 0)
    rw [mul_zero, TensorProduct.tmul_zero, ← smul_eq_mul, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one, ha, TensorProduct.zero_tmul])
  have h2 := congrArg (TensorProduct.rid A B) h1
  simp only [TensorProduct.rid_tmul, one_smul, zero_smul] at h2
  exact one_ne_zero h2

/-- If `A → B` is an étale algebra between integral domains, and `ι : B →+* D` is a ring hom such
that `ι ∘ algebraMap A B` is injective, then `ι` itself is injective. -/
private lemma injective_of_etale_of_comp_injective
    {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    [IsDomain A] [IsDomain B] [Algebra A B] [Algebra.Etale A B]
    (ι : B →+* D) (hcomp : Function.Injective (ι.comp (algebraMap A B))) :
    Function.Injective ι := by
  classical
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hr0
  let K := FractionRing A
  let KB := K ⊗[A] B
  have _ : Algebra.Etale K KB := inferInstance
  have _ : Module.Finite K KB := Algebra.FormallyUnramified.finite_of_free K KB
  have hint : IsIntegral K ((1 : K) ⊗ₜ[A] r : KB) := Algebra.IsIntegral.isIntegral _
  obtain ⟨pK, hpK_monic, hpK_eval⟩ := hint
  -- Clear denominators of `pK ∈ K[X]` to get a nonzero polynomial `pA ∈ A[X]` annihilating `r`.
  have hincl_inj : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[A] KB) := by
    have hmap_inj : Function.Injective (Algebra.linearMap A K) := IsFractionRing.injective A K
    have hflat := Module.Flat.rTensor_preserves_injective_linearMap (M := B)
      (Algebra.linearMap A K) hmap_inj
    intro x y hxy
    have h1 : (1 : A) ⊗ₜ[A] x = (1 : A) ⊗ₜ[A] y := hflat (by
      change (algebraMap A K 1) ⊗ₜ[A] x = (algebraMap A K 1) ⊗ₜ[A] y
      rw [map_one]
      exact hxy)
    have h2 := congrArg (TensorProduct.lid A B) h1
    simpa using h2
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (S := K) (nonZeroDivisors A)
    (Finset.image pK.coeff (Finset.range (pK.natDegree + 1))) id
  let cA : ℕ → A := fun n ↦
    if hn : n ∈ Finset.range (pK.natDegree + 1) then
      (hs (pK.coeff n) (Finset.mem_image_of_mem _ hn)).choose
    else 0
  let pA : Polynomial A := ∑ n ∈ Finset.range (pK.natDegree + 1), Polynomial.monomial n (cA n)
  have hpA_map : pA.map (algebraMap A K) = Polynomial.C (algebraMap A K s.val) * pK := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp only [pA]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hn : n ∈ Finset.range (pK.natDegree + 1)
    · rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [Polynomial.coeff_monomial, hkn])
        (fun h ↦ absurd hn h)]
      simp only [Polynomial.coeff_monomial, cA, hn, dite_true]
      simpa [Algebra.smul_def] using (hs (pK.coeff n) (Finset.mem_image_of_mem _ hn)).choose_spec
    · rw [Finset.sum_eq_zero (fun k hk ↦ by
        have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
        simp [Polynomial.coeff_monomial, hkn]), map_zero]
      have hgt : pK.natDegree < n := by simpa [Finset.mem_range] using hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  have hpA_ne : pA ≠ 0 := by
    intro h0
    have h1 : Polynomial.C (algebraMap A K s.val) * pK = 0 := by
      rw [← hpA_map, h0, Polynomial.map_zero]
    have hs0 : algebraMap A K s.val ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero s.property (IsFractionRing.injective A K (h.trans
        (map_zero _).symm))
    have hC0 : Polynomial.C (algebraMap A K s.val) ≠ 0 := fun h ↦ hs0 (Polynomial.C_eq_zero.mp h)
    exact hpK_monic.ne_zero ((mul_eq_zero.mp h1).resolve_left hC0)
  have hpA_eval : pA.eval₂ (algebraMap A B) r = 0 := by
    apply hincl_inj
    rw [map_zero]
    have heq : Algebra.TensorProduct.includeRight (pA.eval₂ (algebraMap A B) r) =
        Polynomial.aeval ((1 : K) ⊗ₜ[A] r : KB) (pA.map (algebraMap A K)) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := B)).toRingHom
        (pA.eval₂ (algebraMap A B) r) = _
      rw [Polynomial.hom_eval₂]
      congr 1
      apply RingHom.ext
      intro a
      exact (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := B)).commutes a
    rw [heq, hpA_map, map_mul, Polynomial.aeval_def, Polynomial.aeval_def, hpK_eval, mul_zero]
  -- Pick a nonzero polynomial in `A[X]` of minimal `natDegree` annihilating `r`.
  have hex : ∃ n : ℕ, ∃ q : Polynomial A, q ≠ 0 ∧ q.natDegree = n ∧
      q.eval₂ (algebraMap A B) r = 0 := ⟨pA.natDegree, pA, hpA_ne, rfl, hpA_eval⟩
  obtain ⟨q, hq_ne, hq_deg, hq_eval⟩ := Nat.find_spec hex
  have hq0_ne : q.coeff 0 ≠ 0 := by
    intro hq0
    have hdiv : q = Polynomial.X * q.divX := by
      have h1 := Polynomial.divX_mul_X_add q
      rw [hq0, map_zero, add_zero, mul_comm] at h1
      exact h1.symm
    have hdiv_ne : q.divX ≠ 0 := fun h ↦ hq_ne (by rw [hdiv, h, mul_zero])
    have hdiv_deg : q.divX.natDegree < Nat.find hex := by
      rw [← hq_deg]
      conv_rhs => rw [hdiv]
      rw [Polynomial.natDegree_X_mul hdiv_ne]
      exact Nat.lt_succ_self _
    have hdiv_eval : q.divX.eval₂ (algebraMap A B) r = 0 := by
      have hm : r * q.divX.eval₂ (algebraMap A B) r = 0 := by
        calc r * q.divX.eval₂ (algebraMap A B) r
            = Polynomial.eval₂ (algebraMap A B) r Polynomial.X *
                Polynomial.eval₂ (algebraMap A B) r q.divX := by rw [Polynomial.eval₂_X]
          _ = Polynomial.eval₂ (algebraMap A B) r (Polynomial.X * q.divX) :=
                (Polynomial.eval₂_mul _ _).symm
          _ = Polynomial.eval₂ (algebraMap A B) r q := by rw [← hdiv]
          _ = 0 := hq_eval
      exact (mul_eq_zero.mp hm).resolve_left hr0
    exact Nat.find_min hex hdiv_deg ⟨q.divX, hdiv_ne, rfl, hdiv_eval⟩
  have hιq : ι (algebraMap A B (q.coeff 0)) = 0 := by
    have h1 : ι (q.eval₂ (algebraMap A B) r) = 0 := by rw [hq_eval, map_zero]
    rw [Polynomial.hom_eval₂, hr, Polynomial.eval₂_at_zero] at h1
    exact h1
  exact hq0_ne (hcomp (hιq.trans (map_zero _).symm))

/-- `Polynomial Ω` is standard smooth of relative dimension `1` over `Ω`. -/
private lemma isStandardSmoothOfRelativeDimension_one_polynomial (Ω : Type u) [Field Ω] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 Ω (Polynomial Ω) := by
  let e : MvPolynomial (Fin 1) Ω ≃ₐ[Ω] Polynomial Ω :=
    (MvPolynomial.finSuccEquiv Ω 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv Ω (Fin 0)))
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) e

/-- Given an integral domain `R` standard-smooth of relative dimension `0` over
`B = MvPolynomial (Fin (m + 1)) K` with a `K`-point `ev₀ : R →ₐ[K] K` lying over the origin,
base-changing along `genericLineHom K m : B →ₐ[K] Ω[T]` and isolating the connected component
containing `(ev₀, 0)` produces an integral domain `D` standard-smooth of relative dimension `0`
over `Ω[T]` (hence smooth of relative dimension `1` over `Ω`), equipped with an injective
`K`-algebra hom `ι : R →ₐ[K] D` and an `Ω`-point `p₀' : D →ₐ[Ω] Ω` compatible with `ev₀`. -/
private lemma exists_integral_component_etale
    {K R : Type u} [Field K] [CommRing R] [IsDomain R] [Algebra K R] {m : ℕ}
    (α₀ : MvPolynomial (Fin (m + 1)) K →ₐ[K] R)
    (hα₀ : let _ : Algebra (MvPolynomial (Fin (m + 1)) K) R := α₀.toRingHom.toAlgebra;
      Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin (m + 1)) K) R)
    (ev₀ : R →ₐ[K] K) (hev₀ : ev₀.comp α₀ = MvPolynomial.aeval (0 : Fin (m + 1) → K)) :
    let Ω := GenericLineField K m
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra K D) (_ : Algebra Ω D)
      (_ : IsScalarTower K Ω D) (_ : Algebra (Polynomial Ω) D)
      (_ : IsScalarTower Ω (Polynomial Ω) D)
      (_ : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial Ω) D)
      (ι : R →ₐ[K] D) (p₀' : D →ₐ[Ω] Ω),
      Function.Injective ι ∧
      p₀'.toRingHom.comp ι.toRingHom = (algebraMap K Ω).comp ev₀.toRingHom := by
  classical
  let Ω := GenericLineField K m
  let B := MvPolynomial (Fin (m + 1)) K
  let _ : Algebra B R := α₀.toRingHom.toAlgebra
  have _ : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K R c = α₀ (MvPolynomial.C c)
    simp
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 B R := hα₀
  let ψ : B →ₐ[K] Polynomial Ω := genericLineHom K m
  let _ : Algebra B (Polynomial Ω) := ψ.toRingHom.toAlgebra
  have _ : IsScalarTower K B (Polynomial Ω) := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change Polynomial.C (algebraMap K Ω c) = genericLineHom K m (MvPolynomial.C c)
    rw [genericLineHom, MvPolynomial.aeval_C]
    rfl
  let Rline := Polynomial Ω ⊗[B] R
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial Ω) Rline :=
    Algebra.IsStandardSmoothOfRelativeDimension.baseChange 0 (Polynomial Ω)
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 1 Ω (Polynomial Ω) :=
    isStandardSmoothOfRelativeDimension_one_polynomial Ω
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 1 Ω Rline := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans
      (R := Ω) (S := Polynomial Ω) (T := Rline) (n := 1) (m := 0)
  have _ : Algebra.FinitePresentation Ω Rline :=
    (Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
      (R := Ω) (S := Rline)).finitePresentation
  have _ : Algebra.FiniteType Ω Rline := inferInstance
  have _ : IsNoetherianRing Rline := Algebra.FiniteType.isNoetherianRing Ω Rline
  -- `Spec Rline ⟶ Spec Ω` is smooth of relative dimension `1`, hence stalks are regular domains.
  have hsm_spec : SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap Ω Rline))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr inferInstance)
  have _ : Smooth (Spec.map (CommRingCat.ofHom (algebraMap Ω Rline))) :=
    SmoothOfRelativeDimension.smooth 1 _
  have hreg_stalk : ∀ q : PrimeSpectrum Rline,
      IsRegularLocalRing ((Spec (.of Rline)).presheaf.stalk q) :=
    isRegularLocalRing_stalk_of_smooth (Spec.map (CommRingCat.ofHom (algebraMap Ω Rline)))
  have hloc_domain : ∀ (q : Ideal Rline) [q.IsPrime], IsDomain (Localization.AtPrime q) := by
    intro q hq
    let e := StructureSheaf.stalkIso Rline ⟨q, hq⟩
    have _ : IsRegularLocalRing ((structurePresheafInCommRingCat Rline).stalk ⟨q, hq⟩) :=
      hreg_stalk ⟨q, hq⟩
    have _ : IsDomain ((structurePresheafInCommRingCat Rline).stalk ⟨q, hq⟩) :=
      TauCeti.IsRegularLocalRing.isDomain
    exact e.toMulEquiv.isDomain _
  -- Build the `Ω`-point `p₀ : Rline →ₐ[Ω] Ω` sending `T ↦ 0` and `R` via `ev₀`.
  let evΩ : R →ₐ[K] Ω := (Algebra.ofId K Ω).comp ev₀
  let _ : Algebra B Ω := ((Polynomial.aeval (0 : Ω)).toRingHom.comp ψ.toRingHom).toAlgebra
  have _ : IsScalarTower B B (Polynomial Ω) :=
    ⟨fun b₁ b₂ p ↦ by
      simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, map_mul, mul_assoc]⟩
  let f1 : Polynomial Ω →ₐ[B] Ω :=
    { toRingHom := (Polynomial.aeval (0 : Ω)).toRingHom
      commutes' := fun _ ↦ rfl }
  let f2 : R →ₐ[B] Ω :=
    { toRingHom := evΩ.toRingHom
      commutes' := fun b ↦ by
        change algebraMap K Ω (ev₀ (α₀ b)) = (Polynomial.aeval (0 : Ω)).toRingHom (ψ b)
        have h1 := RingHom.congr_fun (aeval_zero_comp_genericLineHom K m) b
        have h2 := AlgHom.congr_fun hev₀ b
        exact (congrArg (algebraMap K Ω) h2).trans h1.symm }
  let p₀B : Rline →ₐ[B] Ω := Algebra.TensorProduct.lift f1 f2 (fun _ _ ↦ mul_comm _ _)
  let p₀ : Rline →ₐ[Ω] Ω :=
    { toRingHom := p₀B.toRingHom
      commutes' := fun c ↦ by
        have h := AlgHom.congr_fun
          (Algebra.TensorProduct.lift_comp_includeLeft f1 f2 (fun _ _ ↦ mul_comm _ _))
          (Polynomial.C c)
        change p₀B (Algebra.TensorProduct.includeLeft (R := B) (S := B)
          (A := Polynomial Ω) (B := R) (Polynomial.C c)) = c
        exact h.trans (by simp [f1]) }
  have hp₀_right : ∀ r : R,
      p₀ (Algebra.TensorProduct.includeRight (R := B) (A := Polynomial Ω) (B := R) r) =
        algebraMap K Ω (ev₀ r) := fun r ↦
    AlgHom.congr_fun
      (Algebra.TensorProduct.lift_comp_includeRight f1 f2 (fun _ _ ↦ mul_comm _ _)) r
  let 𝔪 : Ideal Rline := RingHom.ker p₀.toRingHom
  have h𝔪_prime : 𝔪.IsPrime := by
    have : IsDomain (Rline ⧸ 𝔪) :=
      (RingHom.quotientKerEquivOfSurjective (f := p₀.toRingHom)
        (fun c ↦ ⟨algebraMap Ω Rline c, p₀.commutes c⟩)).toMulEquiv.isDomain Ω
    exact (Ideal.Quotient.isDomain_iff_prime 𝔪).mp this
  -- Every prime `q` of `Rline` contains a unique minimal prime (since `(Rline)_q` is a domain).
  have huniq_min : ∀ (q : Ideal Rline) [q.IsPrime] (p₁ p₂ : Ideal Rline),
      p₁ ∈ minimalPrimes Rline → p₂ ∈ minimalPrimes Rline → p₁ ≤ q → p₂ ≤ q → p₁ = p₂ := by
    intro q hq p₁ p₂ hp₁ hp₂ h1q h2q
    have _ : IsDomain (Localization.AtPrime q) := hloc_domain q
    let pker : Ideal Rline := Ideal.comap (algebraMap Rline (Localization.AtPrime q)) ⊥
    have hpker_prime : pker.IsPrime := Ideal.comap_isPrime ⊥ _
    have hle_ker : ∀ p ∈ minimalPrimes Rline, p ≤ q → p = pker := by
      intro p hp hpq
      have _ : p.IsPrime := hp.1.1
      have hkp : pker ≤ p := by
        intro x hx
        have hloc0 : algebraMap Rline (Localization.AtPrime q) x = 0 := hx
        rw [IsLocalization.map_eq_zero_iff q.primeCompl] at hloc0
        obtain ⟨s, hs⟩ := hloc0
        have hs_not : (s : Rline) ∉ p := fun h ↦ s.property (hpq h)
        have hmul0 : (s : Rline) * x ∈ p := hs.symm ▸ p.zero_mem
        exact (‹p.IsPrime›.mem_or_mem hmul0).resolve_left hs_not
      exact le_antisymm (hp.2 ⟨hpker_prime, bot_le⟩ hkp) hkp
    rw [hle_ker p₁ hp₁ h1q, hle_ker p₂ hp₂ h2q]
  -- `Rline` is reduced since every localization at a prime is a domain.
  have hred : ∀ x : Rline, (∀ p ∈ minimalPrimes Rline, x ∈ p) → x = 0 := by
    intro x hx
    have hnil : IsNilpotent x := by
      have hmem : x ∈ (⊥ : Ideal Rline).radical := by
        rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
        rintro P ⟨_, hP⟩
        obtain ⟨p, hp, hpP⟩ :=
          Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal Rline)) (J := P) bot_le
        exact hpP (hx p hp)
      obtain ⟨k, hk⟩ := hmem
      exact ⟨k, Ideal.mem_bot.mp hk⟩
    obtain ⟨k, hk⟩ := hnil
    by_contra hx0
    let ann : Ideal Rline :=
      { carrier := { y : Rline | y * x = 0 }
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b) * x = 0
          rw [add_mul, ha, hb, add_zero]
        zero_mem' := zero_mul x
        smul_mem' := fun r {y} hy ↦ by
          change (r * y) * x = 0
          rw [mul_assoc, hy, mul_zero] }
    have hann_ne : ann ≠ ⊤ := by
      rw [ne_eq, Ideal.eq_top_iff_one]
      change ¬ ((1 : Rline) * x = 0)
      rwa [one_mul]
    obtain ⟨𝔪x, h𝔪x_max, hle⟩ := Ideal.exists_le_maximal ann hann_ne
    have _ : 𝔪x.IsPrime := h𝔪x_max.isPrime
    have _ : IsDomain (Localization.AtPrime 𝔪x) := hloc_domain 𝔪x
    have hpow : (algebraMap Rline (Localization.AtPrime 𝔪x) x) ^ k = 0 := by
      rw [← map_pow, hk, map_zero]
    have hloc0 : algebraMap Rline (Localization.AtPrime 𝔪x) x = 0 := eq_zero_of_pow_eq_zero hpow
    rw [IsLocalization.map_eq_zero_iff 𝔪x.primeCompl] at hloc0
    obtain ⟨s, hs⟩ := hloc0
    exact s.property (hle hs)
  -- Pick the unique minimal prime `𝔭₀ ≤ 𝔪` and isolate `Rline ⧸ 𝔭₀` via a comaximal idempotent.
  obtain ⟨𝔭₀, h𝔭₀_min, h𝔭₀_le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal Rline))
    (J := 𝔪) bot_le
  have _ : 𝔭₀.IsPrime := h𝔭₀_min.1.1
  have hfin_min : (minimalPrimes Rline).Finite := minimalPrimes.finite_of_isNoetherianRing Rline
  let others : Finset (Ideal Rline) := (hfin_min.toFinset).erase 𝔭₀
  let J : Ideal Rline := ∏ p ∈ others, p
  have hcomax : 𝔭₀ ⊔ J = ⊤ := by
    by_contra hne
    obtain ⟨q, hq_max, hle⟩ := Ideal.exists_le_maximal (𝔭₀ ⊔ J) hne
    have _ : q.IsPrime := hq_max.isPrime
    have h𝔭₀_q : 𝔭₀ ≤ q := le_sup_left.trans hle
    have hJ_q : J ≤ q := le_sup_right.trans hle
    obtain ⟨p, hp_mem, hp_q⟩ := (Ideal.IsPrime.prod_le (P := q) inferInstance).mp hJ_q
    have hp_ne : p ≠ 𝔭₀ := (Finset.mem_erase.mp hp_mem).1
    have hp_min : p ∈ minimalPrimes Rline := hfin_min.mem_toFinset.mp (Finset.mem_erase.mp hp_mem).2
    exact hp_ne (huniq_min q p 𝔭₀ hp_min h𝔭₀_min hp_q h𝔭₀_q)
  obtain ⟨e₀, he₀, e₁, he₁, he01⟩ := Submodule.mem_sup.mp (hcomax.symm ▸ Submodule.mem_top :
    (1 : Rline) ∈ 𝔭₀ ⊔ J)
  have hmul_zero : ∀ a ∈ 𝔭₀, a * e₁ = 0 := by
    intro a ha
    refine hred (a * e₁) fun p hp ↦ ?_
    by_cases hp0 : p = 𝔭₀
    · rw [hp0]
      exact Ideal.mul_mem_right e₁ 𝔭₀ ha
    · have hp_mem : p ∈ others := Finset.mem_erase.mpr ⟨hp0, hfin_min.mem_toFinset.mpr hp⟩
      have hJ_le_p : J ≤ p := Ideal.prod_le_inf.trans (Finset.inf_le hp_mem)
      exact Ideal.mul_mem_left p a (hJ_le_p he₁)
  -- `Rline ⧸ 𝔭₀` is a localization of `Rline` away from `e₁`.
  let D := Rline ⧸ 𝔭₀
  have _ : IsDomain D := Ideal.Quotient.isDomain 𝔭₀
  have hloc_D : IsLocalization.Away e₁ D :=
    { map_units := by
        rintro ⟨_, n, rfl⟩
        have he1_mk : Ideal.Quotient.mk 𝔭₀ e₁ = 1 := by
          have h : Ideal.Quotient.mk 𝔭₀ e₀ + Ideal.Quotient.mk 𝔭₀ e₁ = 1 := by
            rw [← map_add, he01, map_one]
          rwa [(Ideal.Quotient.eq_zero_iff_mem).mpr he₀, zero_add] at h
        change IsUnit (Ideal.Quotient.mk 𝔭₀ (e₁ ^ n))
        rw [map_pow, he1_mk, one_pow]
        exact isUnit_one
      surj := fun z ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨(x, 1), by simp; rfl⟩
      exists_of_eq := fun {x y} hxy ↦ by
        have hsub : x - y ∈ 𝔭₀ := Ideal.Quotient.eq.mp hxy
        refine ⟨⟨e₁, ⟨1, pow_one e₁⟩⟩, ?_⟩
        change e₁ * x = e₁ * y
        have h0 : (x - y) * e₁ = 0 := hmul_zero (x - y) hsub
        linear_combination h0 }
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 Rline D :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away e₁
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial Ω) D := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans
      (R := Polynomial Ω) (S := Rline) (T := D) (n := 0) (m := 0)
  let ι : R →ₐ[K] D :=
    { toRingHom := (Ideal.Quotient.mk 𝔭₀).comp
        (Algebra.TensorProduct.includeRight (R := B) (A := Polynomial Ω) (B := R)).toRingHom
      commutes' := fun c ↦ by
        change Ideal.Quotient.mk 𝔭₀
          (Algebra.TensorProduct.includeRight (R := B) (A := Polynomial Ω) (B := R)
            (algebraMap K R c)) = algebraMap K D c
        have hc : Algebra.TensorProduct.includeRight (R := B) (A := Polynomial Ω) (B := R)
              (algebraMap K R c) = algebraMap K Rline c := by
          rw [IsScalarTower.algebraMap_apply K B R c, AlgHom.commutes]
          change Algebra.TensorProduct.includeLeft (R := B) (S := B) (A := Polynomial Ω) (B := R)
            (algebraMap B (Polynomial Ω) (algebraMap K B c)) = algebraMap K Rline c
          rw [← IsScalarTower.algebraMap_apply K B (Polynomial Ω) c]
          exact (IsScalarTower.algebraMap_apply K (Polynomial Ω) Rline c).symm
        rw [hc]
        exact (IsScalarTower.algebraMap_apply K Rline D c).symm }
  let p₀' : D →ₐ[Ω] Ω := Ideal.Quotient.liftₐ 𝔭₀ p₀ (fun a ha ↦ h𝔭₀_le ha)
  have hβ_inj : Function.Injective (algebraMap (Polynomial Ω) D) :=
    injective_of_flat_of_isDomain
  have hcomp_inj : Function.Injective (ι.toRingHom.comp α₀.toRingHom) := by
    have heq : ι.toRingHom.comp α₀.toRingHom =
        (algebraMap (Polynomial Ω) D).comp ψ.toRingHom := by
      apply RingHom.ext
      intro b
      change Ideal.Quotient.mk 𝔭₀
          (Algebra.TensorProduct.includeRight (R := B) (A := Polynomial Ω) (B := R)
            (algebraMap B R b)) =
        Ideal.Quotient.mk 𝔭₀
          (Algebra.TensorProduct.includeLeft (R := B) (S := B) (A := Polynomial Ω) (B := R) (ψ b))
      congr 1
      exact AlgHom.commutes
        (Algebra.TensorProduct.includeRight (R := B) (A := Polynomial Ω) (B := R)) b
    rw [heq]
    exact hβ_inj.comp (genericLineHom_injective K m)
  have hι_inj : Function.Injective ι :=
    injective_of_etale_of_comp_injective (A := B) (B := R) ι.toRingHom hcomp_inj
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ι, p₀', hι_inj, ?_⟩
  apply RingHom.ext
  intro r
  exact hp₀_right r

end IntegralComponent

/-! ### Step 4: Completion to a smooth proper curve and main slicing theorem -/

section MainSlice

/-- **Generic smooth proper curve slice through a `K`-rational point.**

Let `A` be a proper integral scheme over a field `K` that is smooth of relative dimension `d ≥ 1`
over `Spec K`, and let `x₀ : Spec K ⟶ A` be a `K`-rational point (`x₀ ≫ (A ↘ Spec K) = 𝟙 _`).
Then there exists an algebraically closed field extension `Ω / K`, a smooth proper connected
curve `C` over `Spec Ω` (`IsProper`, `SmoothOfRelativeDimension 1`, `IsIntegral`,
`ConnectedSpace`), an `Ω`-point `c₀ : Spec Ω ⟶ C`, and a `K`-morphism `g : C ⟶ A` such that:
1. `g ≫ (A ↘ Spec K) = (C ↘ Spec Ω) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω))`;
2. `c₀ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ x₀`;
3. `g (genericPoint C) = genericPoint A`. -/
theorem exists_genericCurveSlice
    {K : Type u} [Field K] {A : Scheme.{u}} [Scheme.Over A (Spec (.of K))]
    [IsProper (A ↘ Spec (.of K))] [IsIntegral A]
    {d : ℕ} (hd : 1 ≤ d) [SmoothOfRelativeDimension d (A ↘ Spec (.of K))]
    (x₀ : Spec (.of K) ⟶ A) (hx₀ : x₀ ≫ (A ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra K Ω)
      (C : Scheme.{u}) (_ : Scheme.Over C (Spec (.of Ω)))
      (_ : IsProper (C ↘ Spec (.of Ω)))
      (_ : SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω)))
      (_ : IsIntegral C) (_ : ConnectedSpace C)
      (c₀ : Spec (.of Ω) ⟶ C) (_ : c₀ ≫ (C ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)))
      (g : C ⟶ A),
        g ≫ (A ↘ Spec (.of K)) =
          (C ↘ Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ∧
        c₀ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ x₀ ∧
        g (genericPoint C) = genericPoint A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let ptK : Spec (.of K) := IsLocalRing.closedPoint K
  -- Step 1: Pick a standard-smooth affine open chart `W ∋ x₀(ptK)`.
  obtain ⟨W, hxW, hW_sm⟩ :=
    TauCeti.AlgebraicGeometry.exists_isStandardSmoothOfRelativeDimension K (m + 1) (x₀ ptK)
  have hW : IsAffineOpen W.val := W.property
  let R := Γ(A, W.val)
  have _ : Nonempty W.val := ⟨⟨x₀ ptK, hxW⟩⟩
  have _ : IsDomain R := inferInstance
  let _ : Algebra K R := ((A.baseRingToStructurePresheaf K).app (Opposite.op W.val)).hom.toAlgebra
  have _ : Algebra.IsStandardSmoothOfRelativeDimension (m + 1) K R := hW_sm
  have hW_over : hW.fromSpec ≫ (A ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    have h1 := (isAffineOpen_top (Spec (.of K))).SpecMap_appLE_fromSpec (A ↘ Spec (.of K))
      hW le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h1
    rw [← h1, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact (Scheme.baseRingToStructurePresheaf_app_eq_appLE K A W.val ▸ rfl)
  -- Lift `x₀` into `W` to obtain the `K`-point `ev₀ : R →ₐ[K] K`.
  have _ : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
  have hx₀_range : Set.range x₀ ⊆ hW.fromSpec.opensRange := by
    rintro _ ⟨z, rfl⟩
    rw [hW.opensRange_fromSpec, Subsingleton.elim z ptK]
    exact hxW
  let x₀W : Spec (.of K) ⟶ Spec (.of R) := IsOpenImmersion.lift hW.fromSpec x₀ hx₀_range
  have hx₀W_fac : x₀W ≫ hW.fromSpec = x₀ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨fEv, hfEv⟩ := Spec.map_surjective x₀W
  have hfEv_comp : CommRingCat.ofHom (algebraMap K R) ≫ fEv = 𝟙 (CommRingCat.of K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hfEv, ← hW_over, ← Category.assoc, hx₀W_fac, hx₀]
  let ev₀ : R →ₐ[K] K :=
    { toRingHom := fEv.hom
      commutes' := fun c ↦ congrArg (fun h : CommRingCat.of K ⟶ CommRingCat.of K ↦ h c) hfEv_comp }
  -- Step 2 & 3: Étale coordinates + generic line + regular integral component `D`.
  obtain ⟨α₀, hα₀, hev₀⟩ :=
    exists_etale_mvPolynomial_of_isStandardSmoothOfRelativeDimension (d := m + 1) ev₀
  obtain ⟨D, _, _, _, _, _, _, _, _, ι, p₀', hι_inj, hp₀'_comp⟩ :=
    exists_integral_component_etale α₀ hα₀ ev₀ hev₀
  let Ω := GenericLineField K m
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 1 Ω (Polynomial Ω) :=
    isStandardSmoothOfRelativeDimension_one_polynomial Ω
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 1 Ω D := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans
      (R := Ω) (S := Polynomial Ω) (T := D) (n := 1) (m := 0)
  -- Step 4: Construct `C₀ = Spec D` and its smooth proper completion `C = twoChartModel`.
  let C₀ : Scheme.{u} := Spec (.of D)
  let _ : Scheme.Over C₀ (Spec (.of Ω)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap Ω D))⟩
  have hC₀_sm : SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of Ω)) := by
    change SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap Ω D)))
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr inferInstance)
  have _ : Smooth (C₀ ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _
  have hC₀_dim : topologicalKrullDim C₀ = 1 := by
    simpa using topologicalKrullDim_eq_of_smoothOfRelativeDimension (C₀ ↘ Spec (.of Ω)) (n := 1)
  have hF : IsFunctionField Ω C₀.functionField :=
    (isFunctionField_functionField_iff Ω (X := C₀)).mpr hC₀_dim
  have hC₀_val : ∀ y : C₀, ValuationRing (C₀.presheaf.stalk y) := fun y ↦ by
    have _ : IsLocallyNoetherian C₀ := LocallyOfFiniteType.isLocallyNoetherian (C₀ ↘ Spec (.of Ω))
    have _ : IsRegularLocalRing (C₀.presheaf.stalk y) :=
      isRegularLocalRing_stalk_of_smooth (C₀ ↘ Spec (.of Ω)) y
    exact IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one (by
      rw [ringKrullDim_stalk_eq_coheight]
      exact (coheight_le_topologicalKrullDim y).trans hC₀_dim.le)
  -- `x := algebraMap (Polynomial Ω) C₀.functionField Polynomial.X` is transcendental over `Ω`.
  let eD : D →+* C₀.functionField :=
    (C₀.germToFunctionField ⊤).hom.comp (Scheme.ΓSpecIso (.of D)).inv.hom
  have heD_inj : Function.Injective eD :=
    (Scheme.germToFunctionField_injective C₀ ⊤).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of D)).inv).injective
  have hβ_inj : Function.Injective (algebraMap (Polynomial Ω) D) := injective_of_flat_of_isDomain
  have hpoly_inj : Function.Injective (eD.comp (algebraMap (Polynomial Ω) D)) :=
    heD_inj.comp hβ_inj
  have heD_Ω (c : Ω) : eD (algebraMap Ω D c) = algebraMap Ω C₀.functionField c := by
    have h := Scheme.baseRingToFunctionField_eq_comp_appLE Ω C₀ ⊤
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap Ω D))
    change (C₀.germToFunctionField ⊤) ((CommRingCat.ofHom (algebraMap Ω D) ≫
      (Scheme.ΓSpecIso (.of D)).inv) c) = (Scheme.baseRingToFunctionField Ω C₀) c
    rw [hnat, h]
    rfl
  let x : C₀.functionField := eD (algebraMap (Polynomial Ω) D Polynomial.X)
  have hxt : Transcendental Ω x := by
    rw [transcendental_iff]
    intro q hq
    have hq' : (eD.comp (algebraMap (Polynomial Ω) D)) q = 0 := by
      have hcomm : ∀ p : Polynomial Ω,
          (eD.comp (algebraMap (Polynomial Ω) D)) p = Polynomial.aeval x p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_mul,
            Polynomial.aeval_C, Polynomial.aeval_X_pow]
          congr 1
          change eD (algebraMap (Polynomial Ω) D (algebraMap Ω (Polynomial Ω) c)) =
            algebraMap Ω C₀.functionField c
          rw [← IsScalarTower.algebraMap_apply Ω (Polynomial Ω) D c, heD_Ω]
      rw [hcomm q]
      exact hq
    exact hpoly_inj (hq'.trans (map_zero _).symm)
  have hx0 : x ≠ 0 := hxt.ne_zero
  -- Build the smooth proper connected curve `C = twoChartModel hF hx0`.
  let C : Scheme.{u} := twoChartModel hF hx0
  have hC_prop : IsProper (C ↘ Spec (.of Ω)) := inferInstance
  have hC_sm : SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω)) :=
    twoChartModel.smoothOfRelativeDimension_one_of_perfectField hxt
  have hC_int : IsIntegral C := inferInstance
  have hC_conn : ConnectedSpace C := inferInstance
  have hC_val : ∀ y : C, ValuationRing (C.presheaf.stalk y) := fun _ ↦ inferInstance
  let eF : C.functionField ≃ₐ[Ω] C₀.functionField := twoChartModel.functionFieldEquiv hxt
  let fSymm : C₀.functionField ⟶ C.functionField := CommRingCat.ofHom eF.symm.toRingHom
  let fFwd : C.functionField ⟶ C₀.functionField := CommRingCat.ofHom eF.toRingHom
  -- Morphism `g₀ : C₀ ⟶ A` over `Spec K`.
  let g₀ : C₀ ⟶ A := Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ hW.fromSpec
  have hg₀_over : g₀ ≫ (A ↘ Spec (.of K)) =
      (C₀ ↘ Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
    dsimp only [g₀]
    rw [Category.assoc, hW_over, ← Spec.map_comp]
    change Spec.map _ =
      Spec.map (CommRingCat.ofHom (algebraMap Ω D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change ι (algebraMap K R c) = algebraMap Ω D (algebraMap K Ω c)
    rw [ι.commutes, IsScalarTower.algebraMap_apply K Ω D]
  -- Extend `Spec K(C) ⟶ Spec K(C₀) ⟶ C₀ ⟶ A` to `g : C ⟶ A` via `Scheme.homOfFunctionField`.
  let _ : Scheme.Over C (Spec (.of K)) :=
    ⟨(C ↘ Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω))⟩
  let φ_gen : Spec C.functionField ⟶ A :=
    Spec.map fSymm ≫ C₀.fromSpecStalk (genericPoint C₀) ≫ g₀
  have hφ_gen : φ_gen ≫ (A ↘ Spec (.of K)) =
      C.fromSpecStalk (genericPoint C) ≫ (C ↘ Spec (.of K)) := by
    have hΩ := Scheme.specMap_comp_fromSpecStalk_genericPoint_comp_over Ω fSymm
      (fun c ↦ eF.symm.commutes c)
    calc φ_gen ≫ (A ↘ Spec (.of K))
        = Spec.map fSymm ≫ C₀.fromSpecStalk (genericPoint C₀) ≫ (g₀ ≫ (A ↘ Spec (.of K))) := by
            simp only [φ_gen, Category.assoc]
      _ = ((Spec.map fSymm ≫ C₀.fromSpecStalk (genericPoint C₀)) ≫ (C₀ ↘ Spec (.of Ω))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
            rw [hg₀_over]; simp only [Category.assoc]
      _ = (C.fromSpecStalk (genericPoint C) ≫ (C ↘ Spec (.of Ω))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by rw [hΩ]
      _ = C.fromSpecStalk (genericPoint C) ≫ (C ↘ Spec (.of K)) := Category.assoc _ _ _
  let g : C ⟶ A := Scheme.homOfFunctionField (S := Spec (.of K)) hC_val φ_gen hφ_gen
  have hg_over : g ≫ (A ↘ Spec (.of K)) =
      (C ↘ Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω)) :=
    comp_over g (Spec (.of K))
  -- Extend `Spec K(C₀) ⟶ Spec K(C) ⟶ C` to `j : C₀ ⟶ C` over `Spec Ω`.
  let ψ_gen : Spec C₀.functionField ⟶ C :=
    Spec.map fFwd ≫ C.fromSpecStalk (genericPoint C)
  have hψ_gen : ψ_gen ≫ (C ↘ Spec (.of Ω)) =
      C₀.fromSpecStalk (genericPoint C₀) ≫ (C₀ ↘ Spec (.of Ω)) :=
    Scheme.specMap_comp_fromSpecStalk_genericPoint_comp_over Ω fFwd (fun c ↦ eF.commutes c)
  let j : C₀ ⟶ C := Scheme.homOfFunctionField (S := Spec (.of Ω)) hC₀_val ψ_gen hψ_gen
  have hj_over : j ≫ (C ↘ Spec (.of Ω)) = (C₀ ↘ Spec (.of Ω)) :=
    comp_over j (Spec (.of Ω))
  -- Prove `j ≫ g = g₀` by separatedness of `A` over `Spec K` and agreement at `genericPoint C₀`.
  have hjg_eq : j ≫ g = g₀ := by
    let _ : Scheme.Over C₀ (Spec (.of K)) :=
      ⟨(C₀ ↘ Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω))⟩
    have _ : Scheme.Hom.IsOver (j ≫ g) (Spec (.of K)) :=
      ⟨by rw [Category.assoc, hg_over, ← Category.assoc, hj_over]; rfl⟩
    have _ : Scheme.Hom.IsOver g₀ (Spec (.of K)) := ⟨hg₀_over⟩
    refine AlgebraicGeometry.ext_of_isDominant_of_isSeparated' (Spec (.of K))
      (C₀.fromSpecStalk (genericPoint C₀)) ?_
    rw [← Category.assoc, Scheme.fromSpecStalk_homOfFunctionField]
    dsimp only [ψ_gen]
    rw [Category.assoc, Scheme.fromSpecStalk_homOfFunctionField]
    dsimp only [φ_gen]
    rw [← Category.assoc, ← Spec.map_comp]
    have hid : fSymm ≫ fFwd = 𝟙 C₀.functionField := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      exact eF.apply_symm_apply z
    rw [hid, Spec.map_id, Category.id_comp]
  -- Define `c₀ : Spec Ω ⟶ C` as `Spec.map p₀' ≫ j`.
  let c₀ : Spec (.of Ω) ⟶ C := Spec.map (CommRingCat.ofHom p₀'.toRingHom) ≫ j
  have hc₀_over : c₀ ≫ (C ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) := by
    dsimp only [c₀]
    rw [Category.assoc, hj_over]
    change Spec.map (CommRingCat.ofHom p₀'.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Ω D)) = 𝟙 (Spec (.of Ω))
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact p₀'.commutes c
  have hc₀_g : c₀ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ x₀ := by
    dsimp only [c₀]
    rw [Category.assoc, hjg_eq]
    dsimp only [g₀]
    rw [← Category.assoc, ← Spec.map_comp, ← hx₀W_fac, ← hfEv, ← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    exact hp₀'_comp
  have hg_gen : g (genericPoint C) = genericPoint A := by
    have hpt : g (genericPoint C) = φ_gen (IsLocalRing.closedPoint C.functionField) := by
      have hcomp := congrArg (fun f : Spec C.functionField ⟶ A ↦
        f (IsLocalRing.closedPoint C.functionField))
        (Scheme.fromSpecStalk_homOfFunctionField (S := Spec (.of K)) hC_val φ_gen hφ_gen)
      have hfrom : C.fromSpecStalk (genericPoint C) (IsLocalRing.closedPoint C.functionField) =
          genericPoint C := Scheme.fromSpecStalk_closedPoint (X := C)
      change g (C.fromSpecStalk (genericPoint C) (IsLocalRing.closedPoint C.functionField)) = _
        at hcomp
      rw [hfrom] at hcomp
      exact hcomp
    rw [hpt]
    dsimp only [φ_gen, g₀]
    have h1 : (Spec.map fSymm ≫ C₀.fromSpecStalk (genericPoint C₀))
        (IsLocalRing.closedPoint C.functionField) = genericPoint C₀ := by
      change C₀.fromSpecStalk (genericPoint C₀)
        (Spec.map fSymm (IsLocalRing.closedPoint C.functionField)) = _
      rw [Subsingleton.elim (Spec.map fSymm (IsLocalRing.closedPoint C.functionField))
        (IsLocalRing.closedPoint C₀.functionField)]
      exact Scheme.fromSpecStalk_closedPoint (X := C₀)
    have hgenBot : ∀ (S : Type u) [CommRing S] [IsDomain S],
        (genericPoint (Spec (.of S))).asIdeal = ⊥ := fun S _ _ ↦
      le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes
        (genericPoint (Spec (.of S))) ⟨⊥, inferInstance⟩).mpr
        (genericPoint_specializes (⟨⊥, inferInstance⟩ : PrimeSpectrum S)))
    have h2 : Spec.map (CommRingCat.ofHom ι.toRingHom) (genericPoint C₀) =
        genericPoint (Spec (.of R)) := by
      apply PrimeSpectrum.ext
      change Ideal.comap ι.toRingHom (genericPoint C₀).asIdeal =
        (genericPoint (Spec (.of R))).asIdeal
      rw [hgenBot D, hgenBot R, ← RingHom.ker_eq_comap_bot, RingHom.ker_eq_bot_iff_eq_zero]
      exact fun x hx ↦ hι_inj (hx.trans (map_zero _).symm)
    have h3 : hW.fromSpec (genericPoint (Spec (.of R))) = genericPoint A := by
      have hgenW : genericPoint A ∈ hW.fromSpec.opensRange := by
        rw [hW.opensRange_fromSpec]
        exact (genericPoint_specializes (x₀ ptK)).mem_open W.val.isOpen hxW
      obtain ⟨z, hz⟩ := hgenW
      have hspec : hW.fromSpec (genericPoint (Spec (.of R))) ⤳ genericPoint A :=
        hz ▸ (genericPoint_specializes z).map hW.fromSpec.continuous
      exact Scheme.eq_genericPoint_of_isMax (Scheme.isMax_genericPoint.mono hspec)
    change hW.fromSpec (Spec.map (CommRingCat.ofHom ι.toRingHom)
      ((Spec.map fSymm ≫ C₀.fromSpecStalk (genericPoint C₀))
        (IsLocalRing.closedPoint C.functionField))) = _
    rw [h1, h2, h3]
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, C, inferInstance, hC_prop, hC_sm,
    hC_int, hC_conn, c₀, hc₀_over, g, hg_over, hc₀_g, hg_gen⟩

end MainSlice

end

end TauCeti.AlgebraicGeometry.AbelianVariety
