/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryWeylIntegration
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.Analysis.Matrix.UnitaryGroup.CircleCover
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.CentralCharacter
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification

/-!
# The Special Unitary Group `SU(N)`: Dominant Weights, Haar Factorization, and Schur Orthogonality

This module develops the representation-theoretic integration theory on the compact special unitary
group `Matrix.specialUnitaryGroup (Fin N) ℂ` equipped with its normalized Haar probability measure
`haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)` for every `N : ℕ`:

1. **Normalized `SU(N)` dominant weights**: `TauCeti.IsSUDominantWeight` characterizes dominant
   weights with vanishing last coordinate (`detShift = 0`), and `TauCeti.suWeightShift` shifts any
   `U(N)` weight into this normalized slice, yielding a bijection
   `TauCeti.suDominantWeightEquiv` between `{l // IsSUDominantWeight N l} × ℤ` and
   `TauCeti.DominantWeight N` for `0 < N`.
2. **Continuous restriction and Weyl characters**: `TauCeti.suToUHom`,
   `TauCeti.rationalToSpecialUnitaryContRep`, and `TauCeti.specialUnitaryWeylChar`, together with
   determinant-shift invariance on `SU(N)`.
3. **Haar measure factorization `Circle × SU(N) →* U(N)`**: `TauCeti.scalarUnitary` and the
   continuous surjective homomorphism `TauCeti.circleProdSpecialUnitary`, proving that
   `(haarProb Circle).prod (haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ))` pushes forward
   to `haarProb (Matrix.unitaryGroup (Fin N) ℂ)`.
4. **Irreducibility, inequivalence, and Schur orthogonality**: irreducibility of restricted
   rational irreducibles, pairwise inequivalence across distinct `SU(N)` dominant weights, exact
   orthonormality of `TauCeti.specialUnitaryWeylChar`, and rank-`2` non-vacuity witnesses.

## Main declarations

* **Normalized `SU(N)` dominant weights**: `TauCeti.IsSUDominantWeight`,
  `TauCeti.isSUDominantWeight_def`, `TauCeti.isSUDominantWeight_iff`,
  `TauCeti.isSUDominantWeight_zero`, `TauCeti.isSUDominantWeight_succ_iff`,
  `TauCeti.isPolynomial_of_isSUDominantWeight`, `TauCeti.suWeightShift`,
  `TauCeti.isSUDominantWeight_suWeightShift`, `TauCeti.suDominantWeightEquiv`.
* **Restriction and `SU(N)` Weyl characters**: `TauCeti.suToUHom`, `TauCeti.scalarUnitary`,
  `TauCeti.rationalToSpecialUnitaryContRep`, `TauCeti.specialUnitaryWeylChar`,
  `TauCeti.specialUnitaryWeylChar_def`, `TauCeti.specialUnitaryWeylChar_apply`,
  `TauCeti.isClassFunction_specialUnitaryWeylChar`, `TauCeti.specialUnitaryWeylChar_shift`.
* **Haar factorization**: `TauCeti.measurePreserving_circleProdSpecialUnitary`,
  `TauCeti.map_circleProdSpecialUnitary_haarProb`,
  `TauCeti.integral_haarProb_unitaryGroup_eq_prod_circle_specialUnitaryGroup`.
* **Irreducibility and Schur orthogonality**:
  `TauCeti.isIrreducible_rationalToSpecialUnitaryContRep`,
  `TauCeti.isEmpty_equiv_rationalToSpecialUnitaryContRep`,
  `TauCeti.integral_haarProb_specialUnitaryGroup_char_mul_conj`,
  `TauCeti.integral_haarProb_specialUnitaryGroup_char_mul_inv`,
  `TauCeti.integral_haarProb_specialUnitaryGroup_char_eq`.
* **Rank-`2` witnesses**: `TauCeti.exists_isSUDominantWeight_two`,
  `TauCeti.exists_not_isSUDominantWeight_two`,
  `TauCeti.integral_haarProb_specialUnitaryGroup_two_trace`,
  `TauCeti.integral_haarProb_specialUnitaryGroup_two_norm_sq_trace`.

## References

* Thibaut Lemoine, *Almost flat highest weights and application to Wilson loops on compact
  surfaces*, arXiv:2303.11286 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace TauCeti

/-! ### Normalized dominant weights for `SU(N)` -/

section SUDominantWeights

/-- A dominant weight `l : DominantWeight N` is normalized for `SU(N)` if its determinant-twist
exponent vanishes: `l.detShift = 0`. For `N > 0`, this means `l.1 (Fin.last _) = 0`, so `l`
selects a unique canonical representative in each equivalence class modulo constant shifts
`(1, …, 1)`. -/
def IsSUDominantWeight (N : ℕ) (l : DominantWeight N) : Prop :=
  l.detShift = 0

/-- Definitional characterization of `TauCeti.IsSUDominantWeight`. -/
theorem isSUDominantWeight_def {N : ℕ} {l : DominantWeight N} :
    IsSUDominantWeight N l ↔ l.detShift = 0 := (Iff.rfl)

/-- Simplification characterization of `TauCeti.IsSUDominantWeight`. -/
@[simp, grind =]
theorem isSUDominantWeight_iff {N : ℕ} {l : DominantWeight N} :
    IsSUDominantWeight N l ↔ l.detShift = 0 := (Iff.rfl)

/-- In rank zero, every dominant weight is an `SU(0)` dominant weight. -/
theorem isSUDominantWeight_zero (l : DominantWeight 0) : IsSUDominantWeight 0 l :=
  DominantWeight.detShift_eq_zero_of_isEmpty l

/-- In positive rank `N + 1`, `IsSUDominantWeight (N + 1) l` holds iff the last coordinate
`l.1 (Fin.last N)` vanishes. -/
theorem isSUDominantWeight_succ_iff (N : ℕ) (l : DominantWeight (N + 1)) :
    IsSUDominantWeight (N + 1) l ↔ l.val (Fin.last N) = 0 := by
  rw [isSUDominantWeight_iff, DominantWeight.detShift_succ]

/-- Every `SU(N)` dominant weight is polynomial (all entries are nonnegative). -/
theorem isPolynomial_of_isSUDominantWeight {N : ℕ} {l : DominantWeight N}
    (hl : IsSUDominantWeight N l) : l.IsPolynomial :=
  (DominantWeight.isPolynomial_iff_zero_le_detShift l).mpr
    (le_of_eq (isSUDominantWeight_iff.mp hl).symm)

/-- Shifting a dominant weight by `-l.detShift` produces its canonical `SU(N)`-normalized
representative. -/
def suWeightShift (N : ℕ) (l : DominantWeight N) : DominantWeight N :=
  l.shift (-l.detShift)

/-- Definitional unfolding of `TauCeti.suWeightShift`. -/
theorem suWeightShift_def (N : ℕ) (l : DominantWeight N) :
    suWeightShift N l = l.shift (-l.detShift) := (rfl)

/-- Entrywise formula for `TauCeti.suWeightShift`. -/
@[simp, grind =]
theorem suWeightShift_apply (N : ℕ) (l : DominantWeight N) (i : Fin N) :
    (suWeightShift N l).val i = l.val i - l.detShift :=
  sub_eq_add_neg (l.val i) l.detShift

/-- `TauCeti.suWeightShift N l` always satisfies `TauCeti.IsSUDominantWeight N`. -/
theorem isSUDominantWeight_suWeightShift (N : ℕ) (l : DominantWeight N) :
    IsSUDominantWeight N (suWeightShift N l) := by
  cases N with
  | zero => exact isSUDominantWeight_zero _
  | succ m =>
    rw [isSUDominantWeight_iff, suWeightShift_def, DominantWeight.detShift_shift, add_neg_cancel]

/-- An `SU(N)` dominant weight is fixed by `TauCeti.suWeightShift`. -/
theorem suWeightShift_eq_self_of_isSUDominantWeight {N : ℕ} {l : DominantWeight N}
    (hl : IsSUDominantWeight N l) : suWeightShift N l = l := by
  rw [suWeightShift_def, isSUDominantWeight_iff.mp hl, neg_zero, DominantWeight.shift_zero]

/-- For `0 < N`, shifting an `SU(N)` dominant weight by an integer constant establishes a bijection
`({l : DominantWeight N // IsSUDominantWeight N l} × ℤ) ≃ DominantWeight N`. -/
def suDominantWeightEquiv (N : ℕ) (hN : 0 < N) :
    ({l : DominantWeight N // IsSUDominantWeight N l} × ℤ) ≃ DominantWeight N where
  toFun p := p.1.val.shift p.2
  invFun l := (⟨suWeightShift N l, isSUDominantWeight_suWeightShift N l⟩, l.detShift)
  left_inv p := by
    cases N with
    | zero => exact absurd hN (lt_irrefl 0)
    | succ m =>
      have hp : p.1.val.val (Fin.last m) = 0 :=
          (isSUDominantWeight_succ_iff m p.1.val).mp p.1.property
      ext i
      · simp [suWeightShift_def, hp]
      · simp [hp]
  right_inv l := by
    simp [suWeightShift_def]

/-- Forward application of `TauCeti.suDominantWeightEquiv`. -/
@[simp, grind =]
theorem suDominantWeightEquiv_apply (N : ℕ) (hN : 0 < N)
    (p : {l : DominantWeight N // IsSUDominantWeight N l} × ℤ) :
    suDominantWeightEquiv N hN p = p.1.val.shift p.2 := (rfl)

/-- Inverse application of `TauCeti.suDominantWeightEquiv`. -/
@[simp, grind =]
theorem suDominantWeightEquiv_symm_apply (N : ℕ) (hN : 0 < N) (l : DominantWeight N) :
    (suDominantWeightEquiv N hN).symm l =
      (⟨suWeightShift N l, isSUDominantWeight_suWeightShift N l⟩, l.detShift) := (rfl)

/-- Positive non-vacuity witness in rank `2`: `(1, 0)` is a nontrivial `SU(2)` dominant weight. -/
theorem exists_isSUDominantWeight_two :
    ∃ l : DominantWeight 2, IsSUDominantWeight 2 l ∧ l ≠ ⟨0, antitone_const⟩ := by
  refine ⟨⟨![1, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩, ?_, ?_⟩
  · rw [isSUDominantWeight_succ_iff]; simp
  · intro h
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp at h0

/-- Negative non-vacuity witness in rank `2`: `(1, 1)` is not an `SU(2)` dominant weight. -/
theorem exists_not_isSUDominantWeight_two :
    ∃ l : DominantWeight 2, ¬ IsSUDominantWeight 2 l := by
  refine ⟨⟨![1, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩, ?_⟩
  rw [isSUDominantWeight_succ_iff]; simp

end SUDominantWeights

/-! ### Inclusion `SU(N) →* U(N)` and Haar factorization `Circle × SU(N) →* U(N)` -/

section HaarFactorization

/-- Canonical inclusion homomorphism `SU(N) →* U(N)` from `Matrix.specialUnitaryGroup (Fin N) ℂ`
to `Matrix.unitaryGroup (Fin N) ℂ`. -/
def suToUHom (N : ℕ) :
    Matrix.specialUnitaryGroup (Fin N) ℂ →* Matrix.unitaryGroup (Fin N) ℂ :=
  Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup

/-- Definitional unfolding of `TauCeti.suToUHom`. -/
theorem suToUHom_def (N : ℕ) :
    suToUHom N = Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup := (rfl)

/-- Matrix coercion of `TauCeti.suToUHom N V`. -/
@[simp, grind =]
theorem coe_suToUHom (N : ℕ) (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    (suToUHom N V : _root_.Matrix (Fin N) (Fin N) ℂ) = V := (rfl)

/-- `TauCeti.suToUHom N` is injective. -/
theorem suToUHom_injective (N : ℕ) : Function.Injective (suToUHom N) :=
  Submonoid.inclusion_injective Matrix.specialUnitaryGroup_le_unitaryGroup

/-- `TauCeti.suToUHom N` is continuous. -/
@[fun_prop]
theorem continuous_suToUHom (N : ℕ) : Continuous (suToUHom N) :=
  continuous_induced_rng.mpr continuous_subtypeVal

/-- Central scalar embedding `Circle →* U(N)` sending `z` to the scalar matrix `z • 1`. -/
noncomputable def scalarUnitary (N : ℕ) : Circle →* Matrix.unitaryGroup (Fin N) ℂ where
  toFun z := unitaryTorusHom (Fin N) fun _ ↦ z
  map_one' := Subtype.ext <| by simp
  map_mul' z w := Subtype.ext <| by simp

/-- Definitional unfolding of `TauCeti.scalarUnitary`. -/
theorem scalarUnitary_def (N : ℕ) (z : Circle) :
    scalarUnitary N z = unitaryTorusHom (Fin N) fun _ ↦ z := (rfl)

/-- Matrix coercion of `TauCeti.scalarUnitary N z` as a scalar matrix. -/
@[simp, grind =]
theorem coe_scalarUnitary (N : ℕ) (z : Circle) :
    (scalarUnitary N z : _root_.Matrix (Fin N) (Fin N) ℂ) = (z : ℂ) • 1 :=
  coe_unitaryTorusHom_const z

/-- Conversion of `TauCeti.scalarUnitary N z` to `GL (Fin N) ℂ`. -/
@[simp, grind =]
theorem toUnits_scalarUnitary (N : ℕ) (z : Circle) :
    Unitary.toUnits (scalarUnitary N z) =
      _root_.Matrix.GeneralLinearGroup.scalar (Fin N) (Circle.toUnits z) := by
  ext i j
  by_cases hij : i = j <;> simp [scalarUnitary_def, hij, _root_.Matrix.scalar_apply]

/-- `TauCeti.scalarUnitary N` is continuous. -/
@[fun_prop]
theorem continuous_scalarUnitary (N : ℕ) : Continuous (scalarUnitary N) :=
  continuous_unitaryTorusHom.comp (continuous_pi fun _ ↦ continuous_id)

/-- `TauCeti.scalarUnitary N z` lies in the center of `Matrix.unitaryGroup (Fin N) ℂ`. -/
theorem scalarUnitary_commute (N : ℕ) (z : Circle) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Commute (scalarUnitary N z) U := by
  apply Subtype.ext
  change (scalarUnitary N z : _root_.Matrix (Fin N) (Fin N) ℂ) * U =
    (U : _root_.Matrix (Fin N) (Fin N) ℂ) * (scalarUnitary N z : _root_.Matrix (Fin N) (Fin N) ℂ)
  rw [coe_scalarUnitary, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]

private theorem circleProdSpecialUnitary_eq_scalarUnitary_mul_suToUHom (N : ℕ) (z : Circle)
    (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    circleProdSpecialUnitary (n := Fin N) (z, V) = scalarUnitary N z * suToUHom N V := by
  apply Subtype.ext
  rw [coe_circleProdSpecialUnitary_apply, Submonoid.coe_mul, coe_scalarUnitary, coe_suToUHom,
    Algebra.smul_mul_assoc, one_mul]

private theorem isMulLeftInvariant_prod_haarProb (N : ℕ) :
    ((haarProb Circle).prod
      (haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ))).IsMulLeftInvariant where
  map_mul_left_eq_self p := by
    have h1 : MeasurePreserving (p.1 * ·) (haarProb Circle) (haarProb Circle) :=
      measurePreserving_mul_left (haarProb Circle) p.1
    have h2 : MeasurePreserving (p.2 * ·) (haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ))
        (haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)) :=
      measurePreserving_mul_left (haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)) p.2
    exact (h1.prod h2).map_eq

/-- **Haar measure pushforward from `Circle × SU(N)` to `U(N)`**:
`TauCeti.circleProdSpecialUnitary` is measure-preserving from
`(haarProb Circle).prod (haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ))` to
`haarProb (Matrix.unitaryGroup (Fin N) ℂ)` for every `N : ℕ` (including `N = 0`, where both
`U(0)` and `SU(0)` are singletons). -/
theorem measurePreserving_circleProdSpecialUnitary (N : ℕ) :
    MeasurePreserving (circleProdSpecialUnitary (n := Fin N))
      ((haarProb Circle).prod (haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)))
      (haarProb (Matrix.unitaryGroup (Fin N) ℂ)) := by
  let μ₀ : Measure (Circle × Matrix.specialUnitaryGroup (Fin N) ℂ) :=
    (haarProb Circle).prod (haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ))
  have hmeas : Measurable (circleProdSpecialUnitary (n := Fin N)) :=
    continuous_circleProdSpecialUnitary.measurable
  have : μ₀.IsMulLeftInvariant := isMulLeftInvariant_prod_haarProb N
  have hinv_map : (Measure.map (circleProdSpecialUnitary (n := Fin N)) μ₀).IsMulLeftInvariant :=
    isMulLeftInvariant_map (circleProdSpecialUnitary (n := Fin N)).toMulHom hmeas
      circleProdSpecialUnitary_surjective
  refine ⟨hmeas, Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ ?_⟩
  rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ]

/-- Pushforward identity for `TauCeti.circleProdSpecialUnitary`: the product of the normalized Haar
measures on `Circle` and `SU(N)` pushes forward to the normalized Haar measure on `U(N)`. -/
theorem map_circleProdSpecialUnitary_haarProb (N : ℕ) :
    Measure.map (circleProdSpecialUnitary (n := Fin N))
        ((haarProb Circle).prod (haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ))) =
      haarProb (Matrix.unitaryGroup (Fin N) ℂ) :=
  (measurePreserving_circleProdSpecialUnitary N).map_eq

/-- **Integral factorization `U(N) = Circle · SU(N)`**: for any continuous function
`f : Matrix.unitaryGroup (Fin N) ℂ → E` into a normed space `E`, integrating `f` over `U(N)`
reduces to iterated integration over `Circle` and `SU(N)`. -/
theorem integral_haarProb_unitaryGroup_eq_prod_circle_specialUnitaryGroup {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.unitaryGroup (Fin N) ℂ → E) (hf : Continuous f) :
    ∫ U, f U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      ∫ z, ∫ V, f (circleProdSpecialUnitary (n := Fin N) (z, V))
        ∂haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ) ∂haarProb Circle := by
  have hint : Integrable (fun p : Circle × Matrix.specialUnitaryGroup (Fin N) ℂ ↦
      f (circleProdSpecialUnitary (n := Fin N) p))
      ((haarProb Circle).prod (haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ))) :=
    (hf.comp continuous_circleProdSpecialUnitary).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_u : Integrable f (Measure.map (circleProdSpecialUnitary (n := Fin N))
      ((haarProb Circle).prod (haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)))) := by
    rw [map_circleProdSpecialUnitary_haarProb N]
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← map_circleProdSpecialUnitary_haarProb N,
    integral_map continuous_circleProdSpecialUnitary.measurable.aemeasurable
      hint_u.aestronglyMeasurable,
    integral_prod _ hint]

/-- For `N = 0`, `SU(0)` is a singleton and its Haar probability measure is `Measure.dirac 1`. -/
theorem haarProb_specialUnitaryGroup_zero :
    haarProb (Matrix.specialUnitaryGroup (Fin 0) ℂ) = Measure.dirac 1 := by
  refine Measure.ext fun s _ ↦ ?_
  by_cases h1 : (1 : Matrix.specialUnitaryGroup (Fin 0) ℂ) ∈ s
  · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun V ↦ by
      rwa [Subsingleton.elim V 1]
    simp [hs]
  · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun V hV ↦ by
      rw [Subsingleton.elim V 1] at hV; exact h1 hV
    simp [hs]

end HaarFactorization

/-! ### Continuous restriction to `SU(N)` and `SU(N)` Weyl characters -/

section SpecialUnitaryCharacters

private noncomputable def rationalToEuclideanEquiv' {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    W ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
  have : Module.Finite ℂ W := hρ.finite
  (Module.finBasis ℂ W).equivFun.trans (EuclideanSpace.equiv _ ℂ).symm.toLinearEquiv

private noncomputable def rationalToUnitaryContRep' {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    ContRepresentation ℂ (Matrix.unitaryGroup (Fin N) ℂ)
      (EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) :=
  let T := rationalToEuclideanEquiv' hρ
  .ofMonoidHom
    { toFun U := LinearMap.toContinuousLinearMap (T.conj (ρ (Unitary.toUnits U)))
      map_one' := by ext x; simp [LinearEquiv.conj_apply]
      map_mul' U V := by ext x; simp [LinearEquiv.conj_apply, map_mul] }

private theorem rationalToUnitaryContRep'_apply {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (w : W) :
    rationalToUnitaryContRep' hρ U (rationalToEuclideanEquiv' hρ w) =
      rationalToEuclideanEquiv' hρ (ρ (Unitary.toUnits U) w) :=
  congrArg (fun v ↦ rationalToEuclideanEquiv' hρ (ρ (Unitary.toUnits U) v))
    ((rationalToEuclideanEquiv' hρ).symm_apply_apply w)

private theorem continuous_rationalToUnitaryContRep' {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    Continuous (rationalToUnitaryContRep' hρ) := by
  have : Module.Finite ℂ W := hρ.finite
  refine continuous_clm_apply.mpr fun y ↦
    (EuclideanSpace.equiv _ ℂ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  exact hρ.continuous_dual_apply_toUnits ((Module.finBasis ℂ W).coord i)
    ((rationalToEuclideanEquiv' hρ).symm y)

/-- Continuous representation of `Matrix.specialUnitaryGroup (Fin N) ℂ` on
`EuclideanSpace ℂ (Fin (Module.finrank ℂ W))` obtained by restricting a rational representation
`ρ` of `GL (Fin N) ℂ` along `TauCeti.suToUHom N`. -/
noncomputable def rationalToSpecialUnitaryContRep {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin N) ℂ)
      (EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) :=
  (rationalToUnitaryContRep' hρ).restrict (suToUHom N)

/-- Continuity of `TauCeti.rationalToSpecialUnitaryContRep hρ`. -/
@[fun_prop]
theorem continuous_rationalToSpecialUnitaryContRep {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    Continuous (rationalToSpecialUnitaryContRep hρ) :=
  (continuous_rationalToUnitaryContRep' hρ).comp (continuous_suToUHom N)

private theorem rationalToSpecialUnitaryContRep_apply {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ)
    (V : Matrix.specialUnitaryGroup (Fin N) ℂ) (w : W) :
    rationalToSpecialUnitaryContRep hρ V (rationalToEuclideanEquiv' hρ w) =
      rationalToEuclideanEquiv' hρ (ρ (Unitary.toUnits (suToUHom N V)) w) :=
  rationalToUnitaryContRep'_apply hρ (suToUHom N V) w

/-- The continuous Weyl character `χ_λ|_{SU(N)} : SU(N) → ℂ` of the rational Weyl module
`TauCeti.rationalWeylRep ℂ N l` restricted to `Matrix.specialUnitaryGroup (Fin N) ℂ`. -/
noncomputable def specialUnitaryWeylChar (N : ℕ) (l : DominantWeight N) :
    C(Matrix.specialUnitaryGroup (Fin N) ℂ, ℂ) :=
  ContRepresentation.character
    (rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l))
    (continuous_rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l))

/-- Definitional unfolding of `TauCeti.specialUnitaryWeylChar`. -/
theorem specialUnitaryWeylChar_def (N : ℕ) (l : DominantWeight N) :
    specialUnitaryWeylChar N l =
      ContRepresentation.character
        (rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l))
        (continuous_rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l)) := (rfl)

/-- Pointwise evaluation of `TauCeti.specialUnitaryWeylChar`. -/
@[simp, grind =]
theorem specialUnitaryWeylChar_apply (N : ℕ) (l : DominantWeight N)
    (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    specialUnitaryWeylChar N l V =
      (rationalWeylRep ℂ N l).character (Unitary.toUnits (suToUHom N V)) := by
  have hρ := isRationalRep_rationalWeylRep N l
  have : Module.Finite ℂ _ := hρ.finite
  let eqv : Representation.Equiv
      ((rationalWeylRep ℂ N l).comp
        (Unitary.toUnits.comp (suToUHom N)))
      (rationalToSpecialUnitaryContRep hρ).toRepresentation :=
    Representation.Equiv.mk (rationalToEuclideanEquiv' hρ) fun V' ↦ LinearMap.ext fun w ↦ by
      simpa [_root_.ContRepresentation.toMonoidHom_apply] using
        (rationalToSpecialUnitaryContRep_apply hρ V' w).symm
  rw [specialUnitaryWeylChar_def, ContRepresentation.coe_character]
  exact (congrFun (Representation.char_iso eqv) V).symm

/-- Agreement between `TauCeti.specialUnitaryWeylChar` and `TauCeti.unitaryWeylChar` along
`TauCeti.suToUHom`. -/
theorem specialUnitaryWeylChar_eq_unitaryWeylChar (N : ℕ) (l : DominantWeight N)
    (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    specialUnitaryWeylChar N l V = unitaryWeylChar N l (suToUHom N V) := by
  rw [specialUnitaryWeylChar_apply, unitaryWeylChar_apply]

/-- Every `TauCeti.specialUnitaryWeylChar N l` is a class function on `SU(N)`. -/
theorem isClassFunction_specialUnitaryWeylChar (N : ℕ) (l : DominantWeight N) :
    IsClassFunction (specialUnitaryWeylChar N l) := by
  rw [specialUnitaryWeylChar_def]
  exact ContRepresentation.isClassFunction_character _ _

/-- Shifting a dominant weight by an integer constant multiplies `TauCeti.unitaryWeylChar` by the
corresponding power of the determinant. -/
theorem unitaryWeylChar_shift (N : ℕ) (l : DominantWeight N) (m : ℤ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryWeylChar N (l.shift m) U =
      (U : _root_.Matrix (Fin N) (Fin N) ℂ).det ^ m * unitaryWeylChar N l U := by
  obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom U
  obtain ⟨C, hC⟩ := isConj_iff.mp hz
  have hdet_eq : (U : _root_.Matrix (Fin N) (Fin N) ℂ).det =
      (unitaryTorusHom (Fin N) z : _root_.Matrix (Fin N) (Fin N) ℂ).det := by
    have hCmat := congrArg _root_.Matrix.det (congrArg Subtype.val hC)
    rw [Submonoid.coe_mul, Submonoid.coe_mul, _root_.Matrix.det_mul,
      _root_.Matrix.det_mul] at hCmat
    have hCinv : (C : _root_.Matrix (Fin N) (Fin N) ℂ).det *
        ((C⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : _root_.Matrix (Fin N) (Fin N) ℂ).det = 1 := by
      rw [← _root_.Matrix.det_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one,
        _root_.Matrix.det_one]
    calc (U : _root_.Matrix (Fin N) (Fin N) ℂ).det
        = (C : _root_.Matrix (Fin N) (Fin N) ℂ).det * (U : _root_.Matrix (Fin N) (Fin N) ℂ).det *
            ((C⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : _root_.Matrix (Fin N) (Fin N) ℂ).det := by
          linear_combination -(U : _root_.Matrix (Fin N) (Fin N) ℂ).det * hCinv
      _ = _ := hCmat
  rw [(isClassFunction_unitaryWeylChar N (l.shift m)).apply_eq_of_isConj hz,
    (isClassFunction_unitaryWeylChar N l).apply_eq_of_isConj hz, hdet_eq,
    unitaryWeylChar_apply, unitaryWeylChar_apply, toUnits_unitaryTorusHom,
    char_rationalWeylRep_shift_diagonal ℂ N l m]
  congr 1
  rw [coe_unitaryTorusHom, _root_.Matrix.det_diagonal, Units.val_zpow_eq_zpow_val, Units.coe_prod]
  rfl

/-- Constant shifts of dominant weights are invisible on `SU(N)`:
`specialUnitaryWeylChar N (l.shift m) = specialUnitaryWeylChar N l`. -/
@[simp]
theorem specialUnitaryWeylChar_shift (N : ℕ) (l : DominantWeight N) (m : ℤ) :
    specialUnitaryWeylChar N (l.shift m) = specialUnitaryWeylChar N l := by
  ext V
  rw [specialUnitaryWeylChar_eq_unitaryWeylChar, specialUnitaryWeylChar_eq_unitaryWeylChar,
    unitaryWeylChar_shift, coe_suToUHom,
        (_root_.Matrix.mem_specialUnitaryGroup_iff.mp V.property).2,
    one_zpow, one_mul]

/-- Replacing `l` by its canonical `SU(N)`-normalized shift `suWeightShift N l` leaves
`TauCeti.specialUnitaryWeylChar` unchanged. -/
@[simp]
theorem specialUnitaryWeylChar_suWeightShift (N : ℕ) (l : DominantWeight N) :
    specialUnitaryWeylChar N (suWeightShift N l) = specialUnitaryWeylChar N l :=
  specialUnitaryWeylChar_shift N l (-l.detShift)

private noncomputable def contEquivToRepEquiv {G V W : Type*} [Monoid G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    {π : ContRepresentation ℂ G V} {ρ : ContRepresentation ℂ G W}
    (φ : π.Equiv ρ) :
    π.toRepresentation.Equiv ρ.toRepresentation :=
  Representation.Equiv.mk φ.toContinuousLinearEquiv.toLinearEquiv fun g ↦ by
    ext v
    exact congr($(φ.isIntertwining g) v)

private theorem coe_toUnits_circle (z : Circle) : ((Circle.toUnits z : ℂˣ) : ℂ) = (z : ℂ) := rfl

/-- Conjugation by a unitary model preserves `TauCeti.specialUnitaryWeylChar`, yielding
inversion-conjugation symmetry
`specialUnitaryWeylChar N l V⁻¹ = conj (specialUnitaryWeylChar N l V)`. -/
theorem specialUnitaryWeylChar_inv (N : ℕ) (l : DominantWeight N)
    (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    specialUnitaryWeylChar N l V⁻¹ = starRingEnd ℂ (specialUnitaryWeylChar N l V) := by
  let π := rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l)
  have hπ := continuous_rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l)
  obtain ⟨e, he⟩ := π.exists_isUnitary_congr hπ
  let πu := ContinuousLinearEquiv.congr e π
  have hπu : Continuous πu := ContinuousLinearEquiv.continuous_congr e hπ
  have hchar : ContRepresentation.character πu hπu = specialUnitaryWeylChar N l := by
    ext W
    rw [ContRepresentation.coe_character, specialUnitaryWeylChar_def,
      ContRepresentation.coe_character]
    exact (congrFun (Representation.char_iso (contEquivToRepEquiv (π.congrEquiv e))) W).symm
  rw [← hchar]
  exact ContRepresentation.character_apply_inv πu hπu he V

/-- Character factorization on `Circle × SU(N)`: evaluating `unitaryWeylChar N l` at
`circleProdSpecialUnitary (z, V)` pulls out the central character `(z : ℂ) ^ (∑ i, l.1 i)`. -/
theorem unitaryWeylChar_circleProdSpecialUnitary (N : ℕ) (l : DominantWeight N) (z : Circle)
    (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    unitaryWeylChar N l (circleProdSpecialUnitary (n := Fin N) (z, V)) =
      (z : ℂ) ^ (∑ i : Fin N, l.val i) * specialUnitaryWeylChar N l V := by
  have hρ := isRationalRep_rationalWeylRep N l
  have : Module.Finite ℂ _ := hρ.finite
  have : (rationalWeylRep ℂ N l).IsIrreducible := isIrreducible_rationalWeylRep ℂ N l
  rw [unitaryWeylChar_apply, specialUnitaryWeylChar_apply,
    circleProdSpecialUnitary_eq_scalarUnitary_mul_suToUHom,
    Unitary.toUnits.map_mul, toUnits_scalarUnitary]
  change LinearMap.trace ℂ _ ((rationalWeylRep ℂ N l (
      _root_.Matrix.GeneralLinearGroup.scalar (Fin N) (Circle.toUnits z) *
        Unitary.toUnits (suToUHom N V)) : _ →ₗ[ℂ] _)) = _
  have hmap : (rationalWeylRep ℂ N l (
      _root_.Matrix.GeneralLinearGroup.scalar (Fin N) (Circle.toUnits z) *
        Unitary.toUnits (suToUHom N V)) : _ →ₗ[ℂ] _) =
      ((z : ℂ) ^ (∑ i : Fin N, l.val i)) •
        (rationalWeylRep ℂ N l (Unitary.toUnits (suToUHom N V)) : _ →ₗ[ℂ] _) := by
    ext v
    rw [map_mul, _root_.mul_apply_eq_comp, LinearMap.smul_apply,
      apply_scalar_eq_zpow_smul_of_weightSpace_ne_bot
        (weightSpace_rationalWeylRep_self_ne_bot ℂ l) (Circle.toUnits z),
      Units.val_zpow_eq_zpow_val, coe_toUnits_circle]
  rw [hmap, map_smul, smul_eq_mul]
  rfl

end SpecialUnitaryCharacters

/-! ### Irreducibility, inequivalence, and Schur orthogonality on `SU(N)` -/

section SchurOrthogonality

/-- **Irreducibility under restriction from `GL(N, ℂ)` to `SU(N)`**: every irreducible rational
representation of `GL(N, ℂ)` remains irreducible when restricted continuously to
`Matrix.specialUnitaryGroup (Fin N) ℂ`. -/
theorem isIrreducible_rationalToSpecialUnitaryContRep {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ)
    [hirr : ρ.IsIrreducible] :
    Representation.IsIrreducible (rationalToSpecialUnitaryContRep hρ).toRepresentation := by
  have : Module.Finite ℂ W := hρ.finite
  have : Nontrivial W := Representation.IsIrreducible.nontrivial hirr
  let T := rationalToEuclideanEquiv' hρ
  have : Nontrivial (EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) :=
    Function.Injective.nontrivial T.injective
  obtain ⟨a, ha, -⟩ := hρ.existsUnique_forall_apply_scalar_eq_zpow_smul
  refine ⟨fun S ↦ ?_⟩
  let S'u : Subrepresentation
      (ρ.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ)) :=
    { toSubmodule := S.toSubmodule.comap T.toLinearMap
      apply_mem_toSubmodule U w hw := by
        obtain ⟨⟨z, V⟩, rfl⟩ := circleProdSpecialUnitary_surjective U
        simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, MonoidHom.comp_apply,
          circleProdSpecialUnitary_eq_scalarUnitary_mul_suToUHom, map_mul,
          toUnits_scalarUnitary, _root_.mul_apply_eq_comp] at hw ⊢
        have hVmem : T (ρ (Unitary.toUnits (suToUHom N V)) w) ∈ S.toSubmodule := by
          rw [← rationalToSpecialUnitaryContRep_apply hρ V w]
          exact S.apply_mem_toSubmodule V hw
        rw [ha (Circle.toUnits z) _, T.map_smul]
        exact S.toSubmodule.smul_mem _ hVmem }
  let S' : Subrepresentation ρ := hρ.subrepresentationOrderIso S'u
  have hS'_sub : S'.toSubmodule = S.toSubmodule.comap T.toLinearMap :=
    hρ.subrepresentationOrderIso_apply_toSubmodule S'u
  rcases eq_bot_or_eq_top S' with hbot | htop
  · left
    apply Subrepresentation.toSubmodule_injective
    ext x
    have hx : T.symm x ∈ S'.toSubmodule ↔ x ∈ S.toSubmodule := by
      rw [hS'_sub, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, T.apply_symm_apply]
    rw [congrArg Subrepresentation.toSubmodule hbot] at hx
    simp only [Subrepresentation.toSubmodule_bot, Submodule.mem_bot,
      EmbeddingLike.map_eq_zero_iff] at hx
    simp [hx]
  · right
    apply Subrepresentation.toSubmodule_injective
    ext x
    have hx : T.symm x ∈ S'.toSubmodule ↔ x ∈ S.toSubmodule := by
      rw [hS'_sub, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, T.apply_symm_apply]
    rw [congrArg Subrepresentation.toSubmodule htop] at hx
    simp only [Subrepresentation.toSubmodule_top, Submodule.mem_top, true_iff] at hx
    simp [hx]

private theorem isRationalRep_charTwist_det_zpow {N : ℕ} (t : ℤ) {W : Type} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    IsRationalRep
      (Representation.charTwist
        ((_root_.Matrix.GeneralLinearGroup.det : GL (Fin N) ℂ →* ℂˣ) ^ t) ρ) := by
  have htprod : IsRationalRep ((detPowerRep ℂ N t).tprod ρ) :=
    (isRationalRep_detPowerRep t).tprod hρ
  rw [detPowerRep_def] at htprod
  let e := Representation.tprodEquivCharTwist
    ((_root_.Matrix.GeneralLinearGroup.det : GL (Fin N) ℂ →* ℂˣ) ^ t) ρ
  exact htprod.of_surjective e.toIntertwiningMap e.toLinearEquiv.surjective

/-- **Inequivalence of `SU(N)`-normalized rational Weyl representations**: distinct `SU(N)`
dominant weights `l ≠ m` yield non-isomorphic continuous representations of `SU(N)`. -/
theorem isEmpty_equiv_rationalToSpecialUnitaryContRep {N : ℕ} {l m : DominantWeight N}
    (hl : IsSUDominantWeight N l) (hm : IsSUDominantWeight N m) (hne : l ≠ m) :
    IsEmpty
      ((rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l)).Equiv
        (rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N m))) := by
  refine ⟨fun e ↦ ?_⟩
  cases N with
  | zero => exact hne (Subsingleton.elim l m)
  | succ n =>
    have hρl := isRationalRep_rationalWeylRep (n + 1) l
    have hρm := isRationalRep_rationalWeylRep (n + 1) m
    have : Module.Finite ℂ _ := hρl.finite
    have : Module.Finite ℂ _ := hρm.finite
    let Tl := rationalToEuclideanEquiv' hρl
    let Tm := rationalToEuclideanEquiv' hρm
    let ψ : ↥(weylModuleOfShape ℂ (n + 1) l.detShiftShape).toSubmodule ≃ₗ[ℂ]
        ↥(weylModuleOfShape ℂ (n + 1) m.detShiftShape).toSubmodule :=
      Tl.trans (e.toLinearEquiv.trans Tm.symm)
    have hψ_su : ∀ (V : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ) (w),
        ψ (rationalWeylRep ℂ (n + 1) l (Unitary.toUnits (suToUHom (n + 1) V)) w) =
          rationalWeylRep ℂ (n + 1) m (Unitary.toUnits (suToUHom (n + 1) V)) (ψ w) := by
      intro V w
      have h1 : e (rationalToSpecialUnitaryContRep hρl V (Tl w)) =
          rationalToSpecialUnitaryContRep hρm V (e (Tl w)) :=
        congr($(e.isIntertwining V) (Tl w))
      calc ψ (rationalWeylRep ℂ (n + 1) l (Unitary.toUnits (suToUHom (n + 1) V)) w)
          = Tm.symm (e (Tl (rationalWeylRep ℂ (n + 1) l
              (Unitary.toUnits (suToUHom (n + 1) V)) w))) := rfl
        _ = Tm.symm (e (rationalToSpecialUnitaryContRep hρl V (Tl w))) := by
            rw [rationalToSpecialUnitaryContRep_apply]
        _ = Tm.symm (rationalToSpecialUnitaryContRep hρm V (e (Tl w))) := by rw [h1]
        _ = Tm.symm (rationalToSpecialUnitaryContRep hρm V (Tm (ψ w))) := by
            simp only [ψ, LinearEquiv.trans_apply, Tm.apply_symm_apply,
              ContinuousLinearEquiv.coe_toLinearEquiv,
              ContRepresentation.Equiv.toContinuousLinearEquiv_apply,
              ContRepresentation.Equiv.coe_toContIntertwiningMap]
        _ = rationalWeylRep ℂ (n + 1) m (Unitary.toUnits (suToUHom (n + 1) V)) (ψ w) := by
            rw [rationalToSpecialUnitaryContRep_apply, Tm.symm_apply_apply]
    have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (n + 1 : ℕ))) (n + 1) :=
      Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
    let z₀ : Circle := Circle.exp (2 * Real.pi / (n + 1 : ℝ))
    have hz₀_coe : (z₀ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (n + 1 : ℕ)) := by
      simp [z₀, Circle.coe_exp]; ring_nf
    have hz₀_prim : IsPrimitiveRoot (Circle.toUnits z₀) (n + 1) := by
      rw [← IsPrimitiveRoot.coe_units_iff, coe_toUnits_circle, hz₀_coe]
      exact hζ
    have hz₀_det : (scalarUnitary (n + 1) z₀ :
        _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).det = 1 := by
      rw [coe_scalarUnitary, _root_.Matrix.det_smul, _root_.Matrix.det_one, Fintype.card_fin,
        mul_one, hz₀_coe, hζ.pow_eq_one]
    let V₀ : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ :=
      ⟨scalarUnitary (n + 1) z₀,
        _root_.Matrix.mem_specialUnitaryGroup_iff.mpr ⟨(scalarUnitary (n +
            1) z₀).property, hz₀_det⟩⟩
    have hV₀_su : suToUHom (n + 1) V₀ = scalarUnitary (n + 1) z₀ := Subtype.ext rfl
    have hdiv : (n + 1 : ℤ) ∣ (∑ i, m.val i) - (∑ i, l.val i) := by
      obtain ⟨w₀, _, hw₀⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (weightSpace_rationalWeylRep_self_ne_bot ℂ l)
      have hψw₀ : ψ w₀ ≠ 0 := fun h ↦ hw₀ (ψ.injective (h.trans (map_zero ψ).symm))
      have hact := hψ_su V₀ w₀
      rw [hV₀_su, toUnits_scalarUnitary,
        apply_scalar_eq_zpow_smul_of_weightSpace_ne_bot
          (weightSpace_rationalWeylRep_self_ne_bot ℂ l),
        apply_scalar_eq_zpow_smul_of_weightSpace_ne_bot
          (weightSpace_rationalWeylRep_self_ne_bot ℂ m),
        map_smul] at hact
      have heq : (Circle.toUnits z₀) ^ (∑ i, l.val i) = (Circle.toUnits z₀) ^ (∑ i, m.val i) :=
        Units.ext (smul_left_injective ℂ hψw₀ hact)
      rw [← Nat.cast_succ, ← hz₀_prim.zpow_eq_one_iff_dvd, zpow_sub, heq, mul_inv_cancel]
    obtain ⟨t, ht⟩ := hdiv
    have hsum_eq : ∑ i, m.val i = ∑ i, l.val i + (n + 1 : ℤ) * t := by omega
    let ρt := Representation.charTwist
      ((_root_.Matrix.GeneralLinearGroup.det : GL (Fin (n + 1)) ℂ →* ℂˣ) ^ t)
      (rationalWeylRep ℂ (n + 1) l)
    have hρt : IsRationalRep ρt := isRationalRep_charTwist_det_zpow t hρl
    have hψ_u : Representation.IsIntertwiningMap
        (ρt.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin (n + 1)) ℂ →* GL (Fin (n + 1)) ℂ))
        ((rationalWeylRep ℂ (n + 1) m).comp Unitary.toUnits) ψ.toLinearMap := by
      refine ⟨fun U w ↦ ?_⟩
      obtain ⟨⟨z, V⟩, rfl⟩ := circleProdSpecialUnitary_surjective U
      simp only [MonoidHom.comp_apply, LinearEquiv.coe_toLinearMap,
        circleProdSpecialUnitary_eq_scalarUnitary_mul_suToUHom,
        map_mul, toUnits_scalarUnitary, _root_.mul_apply_eq_comp]
      have hdetV : _root_.Matrix.GeneralLinearGroup.det (Unitary.toUnits (suToUHom (n + 1) V)) =
          1 := Units.ext <| by
        simpa using (_root_.Matrix.mem_specialUnitaryGroup_iff.mp V.property).2
      have hρt_V : ρt (Unitary.toUnits (suToUHom (n + 1) V)) w =
          rationalWeylRep ℂ (n + 1) l (Unitary.toUnits (suToUHom (n + 1) V)) w := by
        simp [ρt, hdetV]
      have hρt_z : ∀ v, ρt (_root_.Matrix.GeneralLinearGroup.scalar (Fin (n + 1))
          (Circle.toUnits z)) v =
          ((Circle.toUnits z ^ (∑ i, m.val i) : ℂˣ) : ℂ) • v := fun v ↦ by
        simp only [ρt, Representation.charTwist_apply_apply, MonoidHom.zpow_apply,
          _root_.Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
          apply_scalar_eq_zpow_smul_of_weightSpace_ne_bot
            (weightSpace_rationalWeylRep_self_ne_bot ℂ l),
          smul_smul, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 3
        push_cast at hsum_eq ⊢
        omega
      rw [hρt_z, map_smul, hρt_V, hψ_su V w,
        apply_scalar_eq_zpow_smul_of_weightSpace_ne_bot
          (weightSpace_rationalWeylRep_self_ne_bot ℂ m)]
    have hψ_gl := hρt.isIntertwiningMap_of_comp_toUnits hρm hψ_u
    let e_gl : ρt.Equiv (rationalWeylRep ℂ (n + 1) m) :=
      Representation.Equiv.mk ψ fun g ↦ LinearMap.ext (hψ_gl.isIntertwining g)
    have hchar_eq : ∀ u : Fin (n + 1) → ℂˣ,
        (rationalWeylRep ℂ (n + 1) (l.shift t)).character
          (_root_.Matrix.GeneralLinearGroup.diagonal u) =
          (rationalWeylRep ℂ (n + 1) m).character
            (_root_.Matrix.GeneralLinearGroup.diagonal u) := fun u ↦ by
      rw [char_rationalWeylRep_shift_diagonal ℂ (n + 1) l t u,
        ← congrFun (Representation.char_iso e_gl) (_root_.Matrix.GeneralLinearGroup.diagonal u)]
      simp [ρt, Representation.char_charTwist, det_diagGL]
    have hshift_rat := isRationalRep_rationalWeylRep (n + 1) (l.shift t)
    obtain ⟨e_shift⟩ := hshift_rat.nonempty_equiv_of_forall_character_diagGL_eq hρm hchar_eq
    have hlshift : l.shift t = m := (nonempty_equiv_rationalWeylRep_iff ℂ).mp ⟨e_shift⟩
    have ht0 : t = 0 := by
      have hd := congrArg DominantWeight.detShift hlshift
      rw [DominantWeight.detShift_shift, isSUDominantWeight_iff.mp hl,
        isSUDominantWeight_iff.mp hm, zero_add] at hd
      exact hd
    rw [ht0, DominantWeight.shift_zero] at hlshift
    exact hne hlshift

/-- **Schur orthogonality for `SU(N)` Weyl characters (conjugate form)**: for `SU(N)` dominant
weights `l` and `m`, the Haar inner product of `specialUnitaryWeylChar N l` and
`specialUnitaryWeylChar N m` is `1` if `l = m` and `0` otherwise. -/
theorem integral_haarProb_specialUnitaryGroup_char_mul_conj {N : ℕ} {l m : DominantWeight N}
    (hl : IsSUDominantWeight N l) (hm : IsSUDominantWeight N m) :
    ∫ V, specialUnitaryWeylChar N l V * starRingEnd ℂ (specialUnitaryWeylChar N m V)
        ∂haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ) =
      if l = m then 1 else 0 := by
  by_cases hlm : l = m
  · subst hlm
    rw [ite_eq_left rfl]
    let π := rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l)
    have hπ := continuous_rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l)
    obtain ⟨e, -⟩ := π.exists_isUnitary_congr hπ
    let ρ := ContinuousLinearEquiv.congr e π
    have hρ : Continuous ρ := ContinuousLinearEquiv.continuous_congr e hπ
    have hirr : Representation.IsIrreducible ρ.toRepresentation :=
      ContinuousLinearEquiv.isIrreducible_congr e
        (isIrreducible_rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l))
    have hchar : ContRepresentation.character ρ hρ = specialUnitaryWeylChar N l := by
      ext V
      rw [ContRepresentation.coe_character, specialUnitaryWeylChar_def,
        ContRepresentation.coe_character]
      exact (congrFun (Representation.char_iso (contEquivToRepEquiv (π.congrEquiv e))) V).symm
    have hinner : ⟪ContRepresentation.characterLp ρ hρ,
        ContRepresentation.characterLp ρ hρ⟫_ℂ =
        ∫ V, specialUnitaryWeylChar N l V * starRingEnd ℂ (specialUnitaryWeylChar N l V)
          ∂haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ) := by
      rw [ContRepresentation.characterLp_def, ContinuousMap.inner_toLp, hchar]
    rw [← hinner]
    exact ContRepresentation.character_orthonormal_self ρ hρ hirr
  · rw [ite_eq_right hlm]
    let πl := rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l)
    let πm := rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N m)
    have hπl := continuous_rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l)
    have hπm := continuous_rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N m)
    obtain ⟨el, -⟩ := πl.exists_isUnitary_congr hπl
    obtain ⟨em, -⟩ := πm.exists_isUnitary_congr hπm
    let ρl := ContinuousLinearEquiv.congr el πl
    let ρm := ContinuousLinearEquiv.congr em πm
    have hρl : Continuous ρl := ContinuousLinearEquiv.continuous_congr el hπl
    have hρm : Continuous ρm := ContinuousLinearEquiv.continuous_congr em hπm
    have hirrl : Representation.IsIrreducible ρl.toRepresentation :=
      ContinuousLinearEquiv.isIrreducible_congr el
        (isIrreducible_rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N l))
    have hirrm : Representation.IsIrreducible ρm.toRepresentation :=
      ContinuousLinearEquiv.isIrreducible_congr em
        (isIrreducible_rationalToSpecialUnitaryContRep (isRationalRep_rationalWeylRep N m))
    have hchar_l : ContRepresentation.character ρl hρl = specialUnitaryWeylChar N l := by
      ext V
      rw [ContRepresentation.coe_character, specialUnitaryWeylChar_def,
        ContRepresentation.coe_character]
      exact (congrFun (Representation.char_iso (contEquivToRepEquiv (πl.congrEquiv el))) V).symm
    have hchar_m : ContRepresentation.character ρm hρm = specialUnitaryWeylChar N m := by
      ext V
      rw [ContRepresentation.coe_character, specialUnitaryWeylChar_def,
        ContRepresentation.coe_character]
      exact (congrFun (Representation.char_iso (contEquivToRepEquiv (πm.congrEquiv em))) V).symm
    have hinner : ⟪ContRepresentation.characterLp ρm hρm,
        ContRepresentation.characterLp ρl hρl⟫_ℂ =
        ∫ V, specialUnitaryWeylChar N l V * starRingEnd ℂ (specialUnitaryWeylChar N m V)
          ∂haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ) := by
      rw [ContRepresentation.characterLp_def, ContRepresentation.characterLp_def,
        ContinuousMap.inner_toLp, hchar_l, hchar_m]
    rw [← hinner]
    have hne_equiv : IsEmpty (ρl.Equiv ρm) := by
      have h0 := isEmpty_equiv_rationalToSpecialUnitaryContRep hl hm hlm
      exact ⟨fun φ ↦ h0.false ((πl.congrEquiv el).trans (φ.trans (πm.congrEquiv em).symm))⟩
    exact ContRepresentation.character_orthonormal_distinct ρm hρm ρl hρl
      fun f ↦ congrArg ContIntertwiningMap.toContinuousLinearMap
        (ContRepresentation.eq_zero_of_isEmpty_equiv hirrl hirrm hne_equiv f)

/-- **Schur orthogonality for `SU(N)` Weyl characters (inverse form)**: for `SU(N)` dominant
weights `l` and `m`, the Haar integral of
`specialUnitaryWeylChar N l V * specialUnitaryWeylChar N m V⁻¹` is `1` if `l = m` and `0` otherwise.
-/
theorem integral_haarProb_specialUnitaryGroup_char_mul_inv {N : ℕ} {l m : DominantWeight N}
    (hl : IsSUDominantWeight N l) (hm : IsSUDominantWeight N m) :
    ∫ V, specialUnitaryWeylChar N l V * specialUnitaryWeylChar N m V⁻¹
        ∂haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ) =
      if l = m then 1 else 0 := by
  simp_rw [specialUnitaryWeylChar_inv]
  exact integral_haarProb_specialUnitaryGroup_char_mul_conj hl hm

/-- **Haar integral of a single `SU(N)` Weyl character**: for any `SU(N)` dominant weight `l`,
$\int_{\mathrm{SU}(N)} \chi_l(V)\,dV = \delta_{l, 0}$. -/
theorem integral_haarProb_specialUnitaryGroup_char_eq {N : ℕ} {l : DominantWeight N}
    (hl : IsSUDominantWeight N l) :
    ∫ V, specialUnitaryWeylChar N l V ∂haarProb (Matrix.specialUnitaryGroup (Fin N) ℂ) =
      if l.val = 0 then 1 else 0 := by
  let l₀ : DominantWeight N := ⟨0, antitone_const⟩
  have hl₀ : IsSUDominantWeight N l₀ := by
    cases N with
    | zero => exact isSUDominantWeight_zero _
    | succ m => rw [isSUDominantWeight_succ_iff]; rfl
  have hchar0 : ∀ V : Matrix.specialUnitaryGroup (Fin N) ℂ,
      specialUnitaryWeylChar N l₀ V = 1 := fun V ↦ by
    rw [specialUnitaryWeylChar_eq_unitaryWeylChar, unitaryWeylChar_eq_one_of_zero rfl]
  have h := integral_haarProb_specialUnitaryGroup_char_mul_conj hl hl₀
  simp only [hchar0, map_one, mul_one] at h
  rw [h]
  have hiff : l = l₀ ↔ l.val = 0 := ⟨fun heq ↦ congrArg Subtype.val heq, fun heq ↦ Subtype.ext heq⟩
  have hl0 : l₀.val = 0 := rfl
  by_cases hz : l.val = 0
  · simp [hiff.mpr hz, hl0]
  · simp [hz, mt hiff.mp hz]

private theorem specialUnitaryWeylChar_stdWeightTwo_eq_trace
    (V : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    specialUnitaryWeylChar 2 stdWeightTwo V = (V : _root_.Matrix (Fin 2) (Fin 2) ℂ).trace := by
  rw [specialUnitaryWeylChar_eq_unitaryWeylChar]
  obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom (suToUHom 2 V)
  obtain ⟨C, hC⟩ := isConj_iff.mp hz
  have htr : ((suToUHom 2 V : Matrix.unitaryGroup (Fin 2) ℂ) :
      _root_.Matrix (Fin 2) (Fin 2) ℂ).trace =
      ((unitaryTorusHom (Fin 2) z : Matrix.unitaryGroup (Fin 2) ℂ) :
        _root_.Matrix (Fin 2) (Fin 2) ℂ).trace := by
    have hCmat := congrArg Subtype.val hC
    rw [Submonoid.coe_mul, Submonoid.coe_mul] at hCmat
    calc ((suToUHom 2 V : Matrix.unitaryGroup (Fin 2) ℂ) :
            _root_.Matrix (Fin 2) (Fin 2) ℂ).trace
        = ((C : _root_.Matrix (Fin 2) (Fin 2) ℂ) *
            (suToUHom 2 V : _root_.Matrix (Fin 2) (Fin 2) ℂ) *
            ((C⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) :
              _root_.Matrix (Fin 2) (Fin 2) ℂ)).trace := by
          rw [_root_.Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel,
            Submonoid.coe_one, one_mul]
      _ = _ := congrArg _root_.Matrix.trace hCmat
  rw [← coe_suToUHom 2 V, htr,
    (isClassFunction_unitaryWeylChar 2 stdWeightTwo).apply_eq_of_isConj hz,
    unitaryWeylChar_apply, toUnits_unitaryTorusHom, coe_unitaryTorusHom,
    _root_.Matrix.trace_diagonal, Fin.sum_univ_two]
  change (rationalWeylFDRep ℂ 2 stdWeightTwo).character _ = _
  rw [char_rationalWeylFDRep_stdWeightTwo_diagGL]
  simp

/-- Rank-`2` trace witness on `SU(2)`: $\int_{\mathrm{SU}(2)} \mathrm{tr}(V)\,dV = 0$. -/
theorem integral_haarProb_specialUnitaryGroup_two_trace :
    ∫ V : Matrix.specialUnitaryGroup (Fin 2) ℂ, (V : _root_.Matrix (Fin 2) (Fin 2) ℂ).trace
        ∂haarProb (Matrix.specialUnitaryGroup (Fin 2) ℂ) = 0 := by
  have hsu : IsSUDominantWeight 2 stdWeightTwo := by
    rw [isSUDominantWeight_succ_iff]; rfl
  simp_rw [← specialUnitaryWeylChar_stdWeightTwo_eq_trace,
    integral_haarProb_specialUnitaryGroup_char_eq hsu]
  exact ite_eq_right fun h ↦ by have := congrFun h 0; simp at this

/-- Rank-`2` second-moment trace witness on `SU(2)`:
$\int_{\mathrm{SU}(2)} |\mathrm{tr}(V)|^2\,dV = 1$. -/
theorem integral_haarProb_specialUnitaryGroup_two_norm_sq_trace :
    ∫ V : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ‖(V : _root_.Matrix (Fin 2) (Fin 2) ℂ).trace‖ ^ 2
        ∂haarProb (Matrix.specialUnitaryGroup (Fin 2) ℂ) = 1 := by
  have hsu : IsSUDominantWeight 2 stdWeightTwo := by
    rw [isSUDominantWeight_succ_iff]; rfl
  have hC : ((∫ V : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ‖(V : _root_.Matrix (Fin 2) (Fin 2) ℂ).trace‖ ^ 2
        ∂haarProb (Matrix.specialUnitaryGroup (Fin 2) ℂ) : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    have hpt : ∀ V : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ((‖(V : _root_.Matrix (Fin 2) (Fin 2) ℂ).trace‖ ^ 2 : ℝ) : ℂ) =
          specialUnitaryWeylChar 2 stdWeightTwo V *
            starRingEnd ℂ (specialUnitaryWeylChar 2 stdWeightTwo V) := fun V ↦ by
      rw [specialUnitaryWeylChar_stdWeightTwo_eq_trace V, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hpt]
    rw [integral_haarProb_specialUnitaryGroup_char_mul_conj hsu hsu, ite_eq_left rfl]
  exact_mod_cast hC

end SchurOrthogonality

end TauCeti
