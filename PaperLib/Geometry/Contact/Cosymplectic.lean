module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Contact.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ShortExact
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Manifold.Flat

import PaperLib.Geometry.Manifold.CartanCalculus
import TauCeti.Geometry.Contact.Volume
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Symplectic.Manifold.Volume

/-!
# Cosymplectic Manifolds and Cosymplectic Hamiltonian Dynamics

On a smooth manifold `M` of dimension `2n + 1`, an **almost cosymplectic structure** consists of a
smooth `2`-form `Ω` and a smooth `1`-form `η` such that `Ωⁿ ∧ η` vanishes nowhere on `M`. When
both `Ω` and `η` are closed, the pair `(Ω, η)` is a **cosymplectic structure**
(`CosymplecticGeometry.CosymplecticStructure`).

This module develops the intrinsic coordinate-free geometry and Hamiltonian dynamics of
cosymplectic manifolds, together with the canonical extended cotangent bundle and Euclidean
Darboux models:

1. **Musical isomorphism and Reeb vector field**: the bundle map
   `CosymplecticStructure.flatAt x v = ι_v Ω_x + η_x(v) η_x` is a linear isomorphism at every
   point (`CosymplecticStructure.isInvertible_flatAt`), yielding a smooth bundle equivalence
   `CosymplecticStructure.flatEquiv` with inverse `sharpAt`. The unique **Reeb vector field**
   `CosymplecticStructure.reeb` satisfies `ι_R Ω = 0` and `η(R) = 1`
   (`CosymplecticStructure.eq_reebAt_iff`), and splits `T_x M = ker η_x ⊕ ℝ R(x)`
   (`CosymplecticStructure.isCompl_ker_span_reebAt`).
2. **Cosymplectic Hamiltonian formalism**: for any smooth Hamiltonian `H : C^∞⟮I, M; ℝ⟯`, the
   gradient vector field `grad H = ♯(dH)`, Hamiltonian vector field `X_H = grad H - R(H) R`, and
   evolution vector field `E_H = X_H + R` satisfy `ι_{E_H} Ω = dH - R(H) η` and `η(E_H) = 1`.
3. **Extended cotangent bundle and Darboux model**: on `T*Q × ℝ`, the pair `(π₁^* ω_Q, π₂^* dz)`
   defines a canonical **cosymplectic structure**
   (`CosymplecticGeometry.extendedCotangentCosymplectic`). On the coordinate model
   `(Fin n → ℝ) × (Fin n → ℝ) × ℝ` (`CosymplecticGeometry.stdCosymplectic`), integral curves
   `(q(t), p(t), z(t))` of `E_H` satisfy Hamilton's time-dependent equations
   `dq^i/dt = ∂H/∂p_i`, `dp_i/dt = -∂H/∂q^i`, and `dz/dt = 1`.

## Main declarations

- `CosymplecticGeometry.IsAlmostCosymplectic`, `CosymplecticGeometry.isAlmostCosymplectic_iff_ker`:
  the nondegeneracy condition `Ωⁿ ∧ η ≠ 0` and its kernel characterization.
- `CosymplecticGeometry.CosymplecticStructure`: closed almost cosymplectic structures on
  `(2n + 1)`-manifolds.
- `CosymplecticGeometry.CosymplecticStructure.flatAt`,
  `CosymplecticGeometry.CosymplecticStructure.isInvertible_flatAt`,
  `CosymplecticGeometry.CosymplecticStructure.sharpAt`,
  `CosymplecticGeometry.CosymplecticStructure.flatEquiv`: the musical isomorphism `TM ≃ T*M`.
- `CosymplecticGeometry.CosymplecticStructure.reebAt`,
  `CosymplecticGeometry.CosymplecticStructure.reeb`,
  `CosymplecticGeometry.CosymplecticStructure.eq_reebAt_iff`,
  `CosymplecticGeometry.CosymplecticStructure.isCompl_ker_span_reebAt`: the Reeb vector field.
- `CosymplecticGeometry.CosymplecticStructure.gradAt`,
  `CosymplecticGeometry.CosymplecticStructure.hamiltonianVectorFieldAt`,
  `CosymplecticGeometry.CosymplecticStructure.evolutionVectorFieldAt`: gradient, Hamiltonian, and
  evolution vector fields of a smooth Hamiltonian.
- `CosymplecticGeometry.extendedCotangentCosymplectic`: canonical cosymplectic structure on
  `T*Q × ℝ`.
- `CosymplecticGeometry.stdCosymplectic`,
  `CosymplecticGeometry.stdCosymplectic_integralCurve_equations`: standard Darboux cosymplectic
  structure on `(Fin n → ℝ) × (Fin n → ℝ) × ℝ` and Hamilton's time-dependent equations.

## References

- P. Libermann, C.-M. Marle, *Symplectic Geometry and Analytical Mechanics*, Reidel, 1987, Ch. VI.
- M. de León, P. R. Rodrigues, *Methods of Differential Geometry in Analytical Mechanics*,
  North-Holland, 1989, Section 6.5.
- C. Albert, *Le théorème de réduction de Marsden–Weinstein en géométrie cosymplectique et de
  contact*, J. Geom. Phys. 6 (1989), 627–649.
- F. Cantrijn, M. de León, E. A. Lacomba, *Gradient vector fields on cosymplectic manifolds*,
  J. Phys. A: Math. Gen. 25 (1992), 175–188.
* Manuel de León, Jaime Bajo, *A geometric description of some thermodynamical systems*,
  arXiv:2412.18478 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Manifold Module Set
open scoped ContDiff Manifold Topology

namespace CosymplecticGeometry

section AlmostCosymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- An **almost cosymplectic condition** of rank `n` for a smooth `2`-form `Ω` and a smooth
`1`-form `η`: the top-degree form `Ωⁿ ∧ η` vanishes nowhere on `M`. -/
def IsAlmostCosymplectic (Ω : TauCeti.SmoothForm I M ℝ 2) (η : TauCeti.SmoothForm I M ℝ 1)
    (n : ℕ) : Prop :=
  ∀ x : M, ((Ω.wedgePow n).wedge η).val x ≠ 0

/-- Defining characterization of `IsAlmostCosymplectic`. -/
theorem isAlmostCosymplectic_def (Ω : TauCeti.SmoothForm I M ℝ 2)
    (η : TauCeti.SmoothForm I M ℝ 1) (n : ℕ) :
    IsAlmostCosymplectic Ω η n ↔ ∀ x : M, ((Ω.wedgePow n).wedge η).val x ≠ 0 :=
  Iff.rfl

/-- At each point, `Ωⁿ ∧ η` and `η ∧ Ωⁿ` differ only by the coordinate permutation `Fin.cast`,
so one vanishes iff the other does. -/
theorem wedgePow_wedge_ne_zero_iff_wedge_wedgePow_ne_zero
    (Ω : TauCeti.SmoothForm I M ℝ 2) (η : TauCeti.SmoothForm I M ℝ 1) (n : ℕ) (x : M) :
    ((Ω.wedgePow n).wedge η).val x ≠ 0 ↔ (η.wedge (Ω.wedgePow n)).val x ≠ 0 := by
  constructor
  · intro h h0
    apply h
    ext v
    rw [TauCeti.SmoothForm.wedge_comm, h0]
    simp
  · intro h h0
    apply h
    ext v
    rw [TauCeti.SmoothForm.wedge_comm, h0]
    simp

/-- **Pointwise kernel characterization of almost cosymplectic pairs.** On a manifold of dimension
`2n + 1`, `Ωⁿ ∧ η ≠ 0` at `x` if and only if `η_x ≠ 0` and `Ω_x` is nondegenerate on `ker η_x`. -/
theorem isAlmostCosymplectic_iff_ker [FiniteDimensional ℝ E] {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1)
    (Ω : TauCeti.SmoothForm I M ℝ 2) (η : TauCeti.SmoothForm I M ℝ 1) :
    IsAlmostCosymplectic Ω η n ↔
      ∀ x : M, (∃ v : TangentSpace I x, η.val x ![v] ≠ 0) ∧
        ∀ v : TangentSpace I x, η.val x ![v] = 0 →
          (∀ w : TangentSpace I x, η.val x ![w] = 0 → Ω.val x ![v, w] = 0) → v = 0 := by
  refine forall_congr' fun x ↦ ?_
  rw [wedgePow_wedge_ne_zero_iff_wedge_wedgePow_ne_zero]
  simp only [TauCeti.SmoothForm.coe_wedge, TauCeti.RoughForm.wedge_def,
    TauCeti.RoughForm.wedgeWith_apply', TauCeti.SmoothForm.wedgePow_apply]
  refine (ContinuousAlternatingMap.pairedWedge_wedgePow_ne_zero_iff hn (η.val x) (Ω.val x)).trans ?_
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hη
    by_contra! hzero
    apply hη
    ext v
    have hv : v = ![v 0] := by
      ext i
      fin_cases i
      rfl
    rw [hv, hzero]
    rfl
  · rintro ⟨v, hv⟩ hη
    exact hv (by rw [hη]; rfl)

/-- Every contact form `η` on a `(2n + 1)`-manifold induces an almost cosymplectic pair
`(dη, η)`. -/
theorem isAlmostCosymplectic_of_isContactForm [FiniteDimensional ℝ E] {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) {η : TauCeti.SmoothForm I M ℝ 1} (hη : η.IsContactForm) :
    IsAlmostCosymplectic (TauCeti.mextDerivₗ I 1 η) η n := by
  intro x
  rw [wedgePow_wedge_ne_zero_iff_wedge_wedgePow_ne_zero]
  exact (TauCeti.SmoothForm.isContactForm_iff_wedge_wedgePow_apply_ne_zero hn η).1 hη x

end AlmostCosymplectic

section CosymplecticDef

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- A **cosymplectic structure** of rank `n` on a smooth manifold `M` is a pair `(Ω, η)` of a
closed `2`-form `Ω` and a closed `1`-form `η` such that `Ωⁿ ∧ η` vanishes nowhere on `M`. -/
@[ext]
structure CosymplecticStructure (n : ℕ) where
  /-- The structure `2`-form `Ω`. -/
  twoForm : TauCeti.SmoothForm I M ℝ 2
  /-- The structure `1`-form `η`. -/
  oneForm : TauCeti.SmoothForm I M ℝ 1
  /-- Closedness `dΩ = 0`. -/
  closed_twoForm : twoForm.IsClosed
  /-- Closedness `dη = 0`. -/
  closed_oneForm : oneForm.IsClosed
  /-- Nondegeneracy `Ωⁿ ∧ η ≠ 0` at every point. -/
  nondegenerate : IsAlmostCosymplectic twoForm oneForm n

end CosymplecticDef

namespace CosymplecticStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {n : ℕ} (S : CosymplecticStructure I M n)

include S

/-! ### Musical isomorphism and Reeb vector field -/

private def flatTwoAt (x : M) : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousAlternatingMap.flatL ℝ E ℝ (S.twoForm.val x)

/-- The **musical flat map** `♭_x : T_x M → T_x^* M` of a cosymplectic structure at `x`, defined by
`♭_x(v) = ι_v Ω_x + η_x(v) η_x`. -/
def flatAt (x : M) : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  S.flatTwoAt x +
    (TauCeti.SmoothForm.degreeOneEquiv S.oneForm x).smulRight
      (TauCeti.SmoothForm.degreeOneEquiv S.oneForm x)

omit S in
private theorem degreeOneEquiv_apply (φ : TauCeti.SmoothForm I M ℝ 1) (x : M)
    (v : TangentSpace I x) :
    TauCeti.SmoothForm.degreeOneEquiv φ x v = φ.val x ![v] := by
  rw [TauCeti.SmoothForm.degreeOneEquiv_apply_apply]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem twoForm_add_left (x : M) (v₁ v₂ w : TangentSpace I x) :
    S.twoForm.val x ![v₁ + v₂, w] = S.twoForm.val x ![v₁, w] + S.twoForm.val x ![v₂, w] := by
  have h0 : (![v₁ + v₂, w] : Fin 2 → TangentSpace I x) =
      Function.update ![v₁, w] 0 (v₁ + v₂) := by
    ext i
    fin_cases i <;> rfl
  have h1 : Function.update (![v₁, w] : Fin 2 → TangentSpace I x) 0 v₁ = ![v₁, w] := by
    ext i
    fin_cases i <;> rfl
  have h2 : Function.update (![v₁, w] : Fin 2 → TangentSpace I x) 0 v₂ = ![v₂, w] := by
    ext i
    fin_cases i <;> rfl
  rw [h0, (S.twoForm.val x).map_update_add, h1, h2]

private theorem twoForm_sub_left (x : M) (v₁ v₂ w : TangentSpace I x) :
    S.twoForm.val x ![v₁ - v₂, w] = S.twoForm.val x ![v₁, w] - S.twoForm.val x ![v₂, w] := by
  have h0 : (![v₁ - v₂, w] : Fin 2 → TangentSpace I x) =
      Function.update ![v₁, w] 0 (v₁ - v₂) := by
    ext i
    fin_cases i <;> rfl
  have h1 : Function.update (![v₁, w] : Fin 2 → TangentSpace I x) 0 v₁ = ![v₁, w] := by
    ext i
    fin_cases i <;> rfl
  have h2 : Function.update (![v₁, w] : Fin 2 → TangentSpace I x) 0 v₂ = ![v₂, w] := by
    ext i
    fin_cases i <;> rfl
  rw [h0, (S.twoForm.val x).map_update_sub, h1, h2]

private theorem twoForm_smul_left (x : M) (c : ℝ) (v w : TangentSpace I x) :
    S.twoForm.val x ![c • v, w] = c * S.twoForm.val x ![v, w] := by
  have h0 : (![c • v, w] : Fin 2 → TangentSpace I x) =
      Function.update ![v, w] 0 (c • v) := by
    ext i
    fin_cases i <;> rfl
  have h1 : Function.update (![v, w] : Fin 2 → TangentSpace I x) 0 v = ![v, w] := by
    ext i
    fin_cases i <;> rfl
  rw [h0, (S.twoForm.val x).map_update_smul, h1, smul_eq_mul]

/-- Pointwise evaluation formula `♭_x(v)(w) = Ω_x(v, w) + η_x(v) η_x(w)`. -/
@[simp, grind =]
theorem flatAt_apply (x : M) (v w : TangentSpace I x) :
    S.flatAt x v w = S.twoForm.val x ![v, w] + S.oneForm.val x ![v] * S.oneForm.val x ![w] := by
  simp only [flatAt, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    degreeOneEquiv_apply]
  exact congrArg (· + S.oneForm.val x ![v] * S.oneForm.val x ![w])
    (ContinuousAlternatingMap.flatL_apply_apply (E := E) (S.twoForm.val x) v w)

/-- The musical flat map `♭_x` is injective at every point of a `(2n + 1)`-dimensional
cosymplectic manifold. -/
theorem injective_flatAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1) (x : M) :
    Injective (S.flatAt x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hvv : S.flatAt x v v = 0 := by rw [hv, zero_apply]
  rw [flatAt_apply, (S.twoForm.val x).map_eq_zero_of_eq _ (by simp) Fin.zero_ne_one, zero_add,
    mul_self_eq_zero] at hvv
  have hker := (isAlmostCosymplectic_iff_ker hn S.twoForm S.oneForm).1 S.nondegenerate x
  refine hker.2 v hvv fun w hw ↦ ?_
  have hvw : S.flatAt x v w = 0 := by rw [hv, zero_apply]
  rw [flatAt_apply, hvv, zero_mul, add_zero] at hvw
  exact hvw

/-- At every point `x` of a `(2n + 1)`-dimensional cosymplectic manifold, `♭_x` is an invertible
continuous linear map. -/
theorem isInvertible_flatAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1) (x : M) :
    (S.flatAt x).IsInvertible := by
  have hfin : finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = finrank ℝ (TangentSpace I x) :=
    (LinearMap.toContinuousLinearMap :
      (TangentSpace I x →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).symm.finrank_eq.trans
      Subspace.dual_finrank_eq
  have hsurj : Surjective (S.flatAt x).toLinearMap :=
    LinearMap.range_eq_top.mp <| Submodule.eq_top_of_finrank_eq <|
      (LinearMap.finrank_range_of_inj (S.injective_flatAt hn x)).trans hfin.symm
  exact ⟨(LinearEquiv.ofBijective (S.flatAt x).toLinearMap
    ⟨S.injective_flatAt hn x, hsurj⟩).toContinuousLinearEquiv, rfl⟩

/-- The **musical sharp map** `♯_x = (♭_x)⁻¹ : T_x^* M → T_x M`. -/
def sharpAt (x : M) : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x :=
  (S.flatAt x).inverse

/-- `♭_x (♯_x α) = α` for every covector `α ∈ T_x^* M`. -/
@[simp]
theorem flatAt_sharpAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    S.flatAt x (S.sharpAt x α) = α :=
  (S.isInvertible_flatAt hn x).self_apply_inverse α

/-- `♯_x (♭_x v) = v` for every tangent vector `v ∈ T_x M`. -/
@[simp]
theorem sharpAt_flatAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1) (x : M)
    (v : TangentSpace I x) :
    S.sharpAt x (S.flatAt x v) = v :=
  (S.isInvertible_flatAt hn x).inverse_apply_self v

/-- The **Reeb tangent vector** `R(x) = ♯_x(η_x)` at `x ∈ M`. -/
def reebAt (x : M) : TangentSpace I x :=
  S.sharpAt x (TauCeti.SmoothForm.degreeOneEquiv S.oneForm x)

/-- `♭_x(R(x)) = η_x`. -/
@[simp]
theorem flatAt_reebAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1) (x : M) :
    S.flatAt x (S.reebAt x) = TauCeti.SmoothForm.degreeOneEquiv S.oneForm x :=
  S.flatAt_sharpAt hn x _

/-- The Reeb vector field satisfies `η(R) = 1` at every point. -/
@[simp]
theorem oneForm_reebAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1) (x : M) :
    S.oneForm.val x ![S.reebAt x] = 1 := by
  have h1 : S.flatAt x (S.reebAt x) (S.reebAt x) = S.oneForm.val x ![S.reebAt x] := by
    rw [S.flatAt_reebAt hn x, degreeOneEquiv_apply]
  rw [flatAt_apply, (S.twoForm.val x).map_eq_zero_of_eq _ (by simp) Fin.zero_ne_one, zero_add] at h1
  have hsq : S.oneForm.val x ![S.reebAt x] * (S.oneForm.val x ![S.reebAt x] - 1) = 0 := by
    linarith
  rcases mul_eq_zero.mp hsq with h0 | hsub
  · exfalso
    have hker := (isAlmostCosymplectic_iff_ker hn S.twoForm S.oneForm).1 S.nondegenerate x
    have hΩw : ∀ w : TangentSpace I x, S.twoForm.val x ![S.reebAt x, w] = S.oneForm.val x ![w] := by
      intro w
      have h1w : S.flatAt x (S.reebAt x) w = S.oneForm.val x ![w] := by
        rw [S.flatAt_reebAt hn x, degreeOneEquiv_apply]
      rw [flatAt_apply, h0, zero_mul, add_zero] at h1w
      exact h1w
    have hR0 : S.reebAt x = 0 :=
      hker.2 (S.reebAt x) h0 fun w hw ↦ (hΩw w).trans hw
    obtain ⟨v, hv⟩ := hker.1
    apply hv
    rw [← hΩw v, hR0]
    have hzero : S.twoForm.val x ![(0 : ℝ) • v, v] = 0 := by
      rw [S.twoForm_smul_left, zero_mul]
    simpa using hzero
  · exact sub_eq_zero.mp hsub

/-- The Reeb vector field lies in the kernel of `Ω`: `ι_R Ω = 0`. -/
@[simp]
theorem twoForm_reebAt_left [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (x : M) (w : TangentSpace I x) :
    S.twoForm.val x ![S.reebAt x, w] = 0 := by
  have h1 : S.flatAt x (S.reebAt x) w = S.oneForm.val x ![w] := by
    rw [S.flatAt_reebAt hn x, degreeOneEquiv_apply]
  rw [flatAt_apply, S.oneForm_reebAt hn x, one_mul] at h1
  linarith

/-- Skew-symmetric counterpart `Ω_x(w, R(x)) = 0`. -/
@[simp]
theorem twoForm_reebAt_right [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (x : M) (w : TangentSpace I x) :
    S.twoForm.val x ![w, S.reebAt x] = 0 := by
  have hswap : S.twoForm.val x (![w, S.reebAt x] ∘ Equiv.swap (0 : Fin 2) 1) =
      -S.twoForm.val x ![w, S.reebAt x] :=
    (S.twoForm.val x).map_swap ![w, S.reebAt x] Fin.zero_ne_one
  have hvec : (![w, S.reebAt x] ∘ Equiv.swap (0 : Fin 2) 1) = ![S.reebAt x, w] := by
    ext i
    fin_cases i <;> rfl
  rw [hvec, S.twoForm_reebAt_left hn x w] at hswap
  exact neg_eq_zero.mp hswap.symm

/-- **Uniqueness of the Reeb vector field**: `v = R(x)` if and only if `ι_v Ω_x = 0` and
`η_x(v) = 1`. -/
theorem eq_reebAt_iff [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) {x : M} {v : TangentSpace I x} :
    v = S.reebAt x ↔
      (∀ w : TangentSpace I x, S.twoForm.val x ![v, w] = 0) ∧ S.oneForm.val x ![v] = 1 := by
  constructor
  · rintro rfl
    exact ⟨S.twoForm_reebAt_left hn x, S.oneForm_reebAt hn x⟩
  · rintro ⟨hΩ, hη⟩
    apply S.injective_flatAt hn x
    ext w
    rw [flatAt_apply, hΩ w, hη, one_mul, zero_add, S.flatAt_reebAt hn x, degreeOneEquiv_apply]

/-- The Reeb vector field vanishes nowhere. -/
theorem reebAt_ne_zero [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (x : M) :
    S.reebAt x ≠ 0 := by
  intro h0
  have h1 := S.oneForm_reebAt hn x
  rw [h0, ← degreeOneEquiv_apply, map_zero] at h1
  exact zero_ne_one h1

/-- At every point `x ∈ M`, the tangent space splits as `T_x M = ker η_x ⊕ ℝ R(x)`. -/
theorem isCompl_ker_span_reebAt [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (x : M) :
    IsCompl (S.oneForm.kerDistribution x) (ℝ ∙ S.reebAt x) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, TauCeti.SmoothForm.mem_kerDistribution,
      Submodule.mem_span_singleton] at hv
    obtain ⟨hker, c, rfl⟩ := hv
    rw [← degreeOneEquiv_apply, map_smul, degreeOneEquiv_apply, S.oneForm_reebAt hn x,
      smul_eq_mul, mul_one] at hker
    rw [hker, zero_smul]
  · rw [eq_top_iff]
    intro v _
    rw [Submodule.mem_sup]
    refine ⟨v - S.oneForm.val x ![v] • S.reebAt x, ?_, S.oneForm.val x ![v] • S.reebAt x,
      Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, sub_add_cancel _ _⟩
    rw [TauCeti.SmoothForm.mem_kerDistribution, ← degreeOneEquiv_apply, map_sub, map_smul,
      degreeOneEquiv_apply, degreeOneEquiv_apply, S.oneForm_reebAt hn x,
      smul_eq_mul, mul_one, sub_self]

/-! ### Gradient, Hamiltonian, and evolution vector fields -/

/-- The **cosymplectic gradient** `grad H = ♯(dH)` at `x ∈ M`. -/
def gradAt (H : C^∞⟮I, M; ℝ⟯) (x : M) : TangentSpace I x :=
  S.sharpAt x (mvfderiv I H x)

/-- The **cosymplectic Hamiltonian vector field** `X_H = grad H - R(H) R` at `x ∈ M`. -/
def hamiltonianVectorFieldAt (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    TangentSpace I x :=
  S.gradAt H x - mvfderiv I H x (S.reebAt x) • S.reebAt x

/-- The **cosymplectic evolution vector field** `E_H = X_H + R` at `x ∈ M`. -/
def evolutionVectorFieldAt (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    TangentSpace I x :=
  S.hamiltonianVectorFieldAt H x + S.reebAt x

/-- Defining equation `♭(grad H) = dH`. -/
@[simp]
theorem flatAt_gradAt [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    S.flatAt x (S.gradAt H x) = mvfderiv I H x :=
  S.flatAt_sharpAt hn x (mvfderiv I H x)

/-- Along `grad H`, `η(grad H) = dH(R)`. -/
@[simp]
theorem oneForm_gradAt [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    S.oneForm.val x ![S.gradAt H x] = mvfderiv I H x (S.reebAt x) := by
  have h1 := congrArg (fun α : TangentSpace I x →L[ℝ] ℝ ↦ α (S.reebAt x))
    (S.flatAt_gradAt hn H x)
  rw [flatAt_apply, S.twoForm_reebAt_right hn x, S.oneForm_reebAt hn x, mul_one, zero_add] at h1
  exact h1

/-- Contraction of `Ω` with `grad H`: `Ω(grad H, w) = dH(w) - dH(R) η(w)`. -/
theorem twoForm_gradAt [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (x : M) (w : TangentSpace I x) :
    S.twoForm.val x ![S.gradAt H x, w] =
      mvfderiv I H x w - mvfderiv I H x (S.reebAt x) * S.oneForm.val x ![w] := by
  have h1 := congrArg (fun α : TangentSpace I x →L[ℝ] ℝ ↦ α w) (S.flatAt_gradAt hn H x)
  rw [flatAt_apply, S.oneForm_gradAt hn H x] at h1
  linarith

/-- The Hamiltonian vector field lies in `ker η`: `η(X_H) = 0`. -/
@[simp]
theorem oneForm_hamiltonianVectorFieldAt [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    S.oneForm.val x ![S.hamiltonianVectorFieldAt H x] = 0 := by
  rw [hamiltonianVectorFieldAt, ← degreeOneEquiv_apply, map_sub, map_smul,
    degreeOneEquiv_apply, degreeOneEquiv_apply,
    S.oneForm_gradAt hn H x, S.oneForm_reebAt hn x, smul_eq_mul, mul_one, sub_self]

/-- Characteristic equations of `X_H`: `ι_{X_H} Ω = dH - dH(R) η`. -/
theorem twoForm_hamiltonianVectorFieldAt [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (x : M) (w : TangentSpace I x) :
    S.twoForm.val x ![S.hamiltonianVectorFieldAt H x, w] =
      mvfderiv I H x w - mvfderiv I H x (S.reebAt x) * S.oneForm.val x ![w] := by
  rw [hamiltonianVectorFieldAt, S.twoForm_sub_left, S.twoForm_smul_left,
    S.twoForm_gradAt hn H x w, S.twoForm_reebAt_left hn x w, mul_zero, sub_zero]

/-- The evolution vector field satisfies `η(E_H) = 1`. -/
@[simp]
theorem oneForm_evolutionVectorFieldAt [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    S.oneForm.val x ![S.evolutionVectorFieldAt H x] = 1 := by
  rw [evolutionVectorFieldAt, ← degreeOneEquiv_apply, map_add,
    degreeOneEquiv_apply, degreeOneEquiv_apply,
    S.oneForm_hamiltonianVectorFieldAt hn H x, S.oneForm_reebAt hn x, zero_add]

/-- Characteristic equations of `E_H`: `ι_{E_H} Ω = dH - dH(R) η`. -/
theorem twoForm_evolutionVectorFieldAt [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (x : M) (w : TangentSpace I x) :
    S.twoForm.val x ![S.evolutionVectorFieldAt H x, w] =
      mvfderiv I H x w - mvfderiv I H x (S.reebAt x) * S.oneForm.val x ![w] := by
  rw [evolutionVectorFieldAt, S.twoForm_add_left,
    S.twoForm_hamiltonianVectorFieldAt hn H x w, S.twoForm_reebAt_left hn x w, add_zero]

/-- Musical flat image of the evolution vector field: `♭(E_H) = dH + (1 - dH(R)) η`. -/
theorem flatAt_evolutionVectorFieldAt [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    S.flatAt x (S.evolutionVectorFieldAt H x) =
      mvfderiv I H x +
        (1 - mvfderiv I H x (S.reebAt x)) • TauCeti.SmoothForm.degreeOneEquiv S.oneForm x := by
  ext w
  rw [flatAt_apply, S.twoForm_evolutionVectorFieldAt hn H x w,
    S.oneForm_evolutionVectorFieldAt hn H x, one_mul]
  change mvfderiv I H x w - mvfderiv I H x (S.reebAt x) * S.oneForm.val x ![w] +
      S.oneForm.val x ![w] =
    mvfderiv I H x w +
      (1 - mvfderiv I H x (S.reebAt x)) * TauCeti.SmoothForm.degreeOneEquiv S.oneForm x w
  rw [degreeOneEquiv_apply]
  ring

section SmoothSections

variable [IsManifold I ∞ M]

/-- The musical flat map as a smooth section of `Hom(TM, T*M)`. -/
def flatSection :
    Cₛ^∞⟮I; E →L[ℝ] (E →L[ℝ] ℝ),
      fun x : M ↦ TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)⟯ where
  toFun := S.flatAt
  contMDiff_toFun := by
    intro x₀
    let ηSec := TauCeti.SmoothForm.degreeOneEquiv S.oneForm
    have hΩ₀ := (contMDiffAt_hom_bundle (f := fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
      (TauCeti.SmoothTwoForm.flat S.twoForm x)).mp
      (TauCeti.SmoothTwoForm.contMDiff_flat S.twoForm x₀)).2
    have hη₀ := (contMDiffAt_hom_bundle (f := fun x : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (ηSec x)).mp (ηSec.contMDiff x₀)).2
    let e₁ := trivializationAt E (TangentSpace I) x₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, (hΩ₀.add
      ((((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E (E →L[ℝ] ℝ)).flip.contDiff).comp_contMDiffAt
        hη₀).clm_apply hη₀)).congr_of_eventuallyEq ?_⟩
    filter_upwards [e₁.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hx
    ext v w
    simp only [Pi.add_apply, Function.comp_apply, add_apply]
    rw [inCoordinates_apply_eq₂ (E₃ := Trivial M ℝ) (ϕ := S.flatAt x) hx hx (Set.mem_univ _),
      inCoordinates_apply_eq₂ (E₃ := Trivial M ℝ)
        (ϕ := TauCeti.SmoothTwoForm.flat S.twoForm x) hx hx (Set.mem_univ _)]
    simp only [ηSec, ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Trivial.fiberBundle_trivializationAt',
      Trivial.linearMapAt_trivialization, Trivial.continuousLinearMapAt_trivialization,
      LinearMap.id_coe, id_eq,
      Trivialization.symmL_apply (trivializationAt E (TangentSpace I) x₀) hx,
      flatAt_apply, TauCeti.SmoothTwoForm.flat_apply, TauCeti.SmoothBundleForm.eval₂_apply,
      degreeOneEquiv_apply]

/-- The musical flat map on smooth vector fields, `X ↦ ι_X Ω + η(X) η`. -/
def flat (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) : TauCeti.SmoothForm I M ℝ 1 :=
  TauCeti.SmoothTwoForm.interiorₗ S.twoForm X +
    (TauCeti.SmoothForm.evalVectorField S.oneForm X) • S.oneForm

/-- Pointwise evaluation of `S.flat X`. -/
@[simp]
theorem flat_apply (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (x : M)
    (w : Fin 1 → TangentSpace I x) :
    (S.flat X).val x w = S.flatAt x (X x) (w 0) := by
  have hw : w = ![w 0] := by
    ext i
    fin_cases i
    rfl
  rw [hw]
  change (TauCeti.SmoothTwoForm.interiorₗ S.twoForm X).val x ![w 0] +
    ((TauCeti.SmoothForm.evalVectorField S.oneForm X) • S.oneForm).val x ![w 0] =
    S.flatAt x (X x) (w 0)
  simp only [TauCeti.SmoothTwoForm.coe_interiorₗ, TauCeti.RoughForm.interior_apply,
    TauCeti.SmoothForm.smul_contMDiffMap_apply, TauCeti.SmoothForm.evalVectorField_apply,
    degreeOneEquiv_apply, smul_eq_mul]
  rw [flatAt_apply]

/-- As a covector field, `S.flat X` is `S.flatAt` applied to `X`. -/
@[simp]
theorem degreeOneEquiv_flat (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (x : M) :
    TauCeti.SmoothForm.degreeOneEquiv (S.flat X) x = S.flatAt x (X x) := by
  ext w
  rw [degreeOneEquiv_apply, flat_apply]
  rfl

/-- The musical sharp map on smooth `1`-forms, `α ↦ ♯ α`. -/
def sharp [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1)
    (α : TauCeti.SmoothForm I M ℝ 1) : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ where
  toFun x := S.sharpAt x (TauCeti.SmoothForm.degreeOneEquiv α x)
  contMDiff_toFun := by
    have hflat : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (S.flatAt x)) :=
      S.flatSection.contMDiff
    exact (hflat.clm_bundle_inverse (S.isInvertible_flatAt hn)).clm_bundle_apply
      (TauCeti.SmoothForm.degreeOneEquiv α).contMDiff

/-- The musical isomorphism `S.flatEquiv : Γ(TM) ≃ₗ[ℝ] Ω¹(M)`. -/
def flatEquiv [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1) :
    Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ ≃ₗ[ℝ] TauCeti.SmoothForm I M ℝ 1 where
  toFun := S.flat
  invFun := S.sharp hn
  map_add' X Y := TauCeti.SmoothForm.degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ by
    simp only [map_add, degreeOneEquiv_flat, ContMDiffSection.coe_add, Pi.add_apply]
  map_smul' c X := TauCeti.SmoothForm.degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ by
    simp only [map_smul, degreeOneEquiv_flat, ContMDiffSection.coe_smul, Pi.smul_apply,
      RingHom.id_apply]
  left_inv X := ContMDiffSection.ext fun x ↦ by
    simp only [sharp, ContMDiffSection.coeFn_mk, degreeOneEquiv_flat, S.sharpAt_flatAt hn]
  right_inv α := TauCeti.SmoothForm.degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ by
    rw [degreeOneEquiv_flat]
    exact S.flatAt_sharpAt hn x _

/-- The **Reeb vector field** `R = ♯(η)` as a smooth vector field on `M`. -/
def reeb [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1) :
    Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
  S.sharp hn S.oneForm

@[simp]
theorem reeb_apply [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1) (x : M) :
    S.reeb hn x = S.reebAt x := by
  apply S.injective_flatAt hn x
  rw [← degreeOneEquiv_flat, reeb]
  change TauCeti.SmoothForm.degreeOneEquiv (S.flatEquiv hn ((S.flatEquiv hn).symm S.oneForm)) x =
    S.flatAt x (S.reebAt x)
  rw [(S.flatEquiv hn).apply_symm_apply, S.flatAt_reebAt hn x]

/-- The **cosymplectic gradient vector field** `grad H = ♯(dH)`. -/
def grad [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1)
    (H : C^∞⟮I, M; ℝ⟯) :
    Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
  S.sharp hn (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction H))

/-- The **cosymplectic Hamiltonian vector field** `X_H = grad H - R(H) R`. -/
def hamiltonianVectorField [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1)
    (H : C^∞⟮I, M; ℝ⟯) : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
  S.grad hn H -
    (TauCeti.SmoothForm.evalVectorField
      (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction H)) (S.reeb hn)) • S.reeb hn

/-- The **cosymplectic evolution vector field** `E_H = X_H + R`. -/
def evolutionVectorField [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 1)
    (H : C^∞⟮I, M; ℝ⟯) : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
  S.hamiltonianVectorField hn H + S.reeb hn

@[simp]
theorem grad_apply [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    S.grad hn H x = S.gradAt H x := by
  change S.sharpAt x (TauCeti.SmoothForm.degreeOneEquiv
    (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction H)) x) = S.gradAt H x
  rw [TauCeti.SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
  rfl

@[simp]
theorem hamiltonianVectorField_apply [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    S.hamiltonianVectorField hn H x = S.hamiltonianVectorFieldAt H x := by
  simp [hamiltonianVectorField, S.grad_apply hn, TauCeti.SmoothForm.evalVectorField_apply,
    S.reeb_apply hn]
  rfl

@[simp]
theorem evolutionVectorField_apply [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    S.evolutionVectorField hn H x = S.evolutionVectorFieldAt H x := by
  change S.hamiltonianVectorField hn H x + S.reeb hn x = S.evolutionVectorFieldAt H x
  rw [S.hamiltonianVectorField_apply hn, S.reeb_apply hn]
  rfl

end SmoothSections

end CosymplecticStructure

section ExtendedCotangent

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

/-- On the extended cotangent bundle `T*Q × ℝ` of an `n`-dimensional configuration manifold `Q`,
the pullback of the canonical symplectic `2`-form `ω_Q` and the coordinate `1`-form `dz` form a
canonical **cosymplectic structure** `(π₁^* ω_Q, π₂^* dz)`. -/
def extendedCotangentCosymplectic {n : ℕ} (hn : finrank ℝ E = n) :
    CosymplecticStructure ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ))
      (TauCeti.CotangentBundle I Q × ℝ) n where
  twoForm :=
    TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst (TauCeti.CotangentBundle.symplecticForm I Q)
  oneForm :=
    TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd TauCeti.SmoothForm.realLineCoordForm
  closed_twoForm :=
    (TauCeti.CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)).isClosed.mpullback
      Prod.fst contMDiff_fst
  closed_oneForm :=
    TauCeti.SmoothForm.isClosed_realLineCoordForm.mpullback Prod.snd contMDiff_snd
  nondegenerate := by
    have hdual : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E :=
      (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).symm.finrank_eq.trans
        Subspace.dual_finrank_eq
    have hdim : finrank ℝ ((E × (E →L[ℝ] ℝ)) × ℝ) = 2 * n + 1 := by
      simp only [Module.finrank_prod, Module.finrank_self, hdual, hn]
      ring
    rw [isAlmostCosymplectic_iff_ker hdim]
    rintro ⟨z, t⟩
    have hproj1 : mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        Prod.fst (z, t) = ContinuousLinearMap.fst ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z)
          (TangentSpace 𝓘(ℝ, ℝ) t) := mfderiv_fst
    have hproj2 : mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        Prod.snd (z, t) = ContinuousLinearMap.snd ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z)
          (TangentSpace 𝓘(ℝ, ℝ) t) := mfderiv_snd
    let oneT : TangentSpace 𝓘(ℝ, ℝ) (z, t).2 := (1 : ℝ)
    let zeroT : TangentSpace 𝓘(ℝ, ℝ) (z, t).2 := (0 : ℝ)
    refine ⟨⟨((0 : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z), oneT), ?_⟩, ?_⟩
    · rw [TauCeti.SmoothForm.mpullback_apply]
      have hvec : (fun i : Fin 1 ↦
          mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd (z, t)
            ((![((0 : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z), oneT)] :
              Fin 1 → TangentSpace ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) (z, t)) i)) =
          ![oneT] := by
        ext i
        fin_cases i
        rw [hproj2]
        rfl
      rw [hvec, TauCeti.SmoothForm.realLineCoordForm_apply]
      exact one_ne_zero
    · intro v hv hΩ
      rw [TauCeti.SmoothForm.mpullback_apply] at hv
      let v₁ : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z := v.1
      let v₂ : TangentSpace 𝓘(ℝ, ℝ) (z, t).2 := v.2
      have hv2 : (v₂ : ℝ) = 0 := by
        have hvec : (fun i : Fin 1 ↦
            mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd (z, t)
              ((![v] : Fin 1 → TangentSpace ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) (z, t)) i)) =
            ![v₂] := by
          ext i
          fin_cases i
          rw [hproj2]
          rfl
        rw [hvec, TauCeti.SmoothForm.realLineCoordForm_apply] at hv
        exact hv
      have hv1 : v₁ = 0 := by
        refine (TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft.1
          (TauCeti.CotangentBundle.isSymplectic_symplecticForm
            (I := I) (M := Q)).isNondegenerate) z v₁ fun w₁ ↦ ?_
        let w : TangentSpace ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) (z, t) := (w₁, zeroT)
        have hw : (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd
            TauCeti.SmoothForm.realLineCoordForm).val (z, t) ![w] = 0 := by
          rw [TauCeti.SmoothForm.mpullback_apply]
          have hvec : (fun i : Fin 1 ↦
              mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd (z, t)
                ((![w] : Fin 1 → TangentSpace ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) (z, t)) i)) =
              ![zeroT] := by
            ext i
            fin_cases i
            rw [hproj2]
            rfl
          rw [hvec, TauCeti.SmoothForm.realLineCoordForm_apply]
          rfl
        have h0 := hΩ w hw
        rw [TauCeti.SmoothForm.mpullback_apply] at h0
        have hvec2 : (fun i : Fin 2 ↦
            mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
              Prod.fst (z, t)
              ((![v, w] : Fin 2 → TangentSpace ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) (z, t)) i)) =
            ![v₁, w₁] := by
          ext i
          fin_cases i <;> rw [hproj1] <;> rfl
        rw [hvec2] at h0
        dsimp only at h0
        rw [TauCeti.SmoothBundleForm.eval₂_apply]
        exact h0
      exact Prod.ext hv1 hv2

end ExtendedCotangent

section DarbouxModel

/-- Standard Darboux phase space `(Fin n → ℝ) × (Fin n → ℝ) × ℝ` with coordinates `(q, p, z)`. -/
abbrev DarbouxSpace (n : ℕ) : Type :=
  (Fin n → ℝ) × (Fin n → ℝ) × ℝ

/-- Alternating bilinear form `∑ i, (δq^i δp'_i - δq'^i δp_i)` on `DarbouxSpace n`. -/
def stdDarbouxAltMap (n : ℕ) : DarbouxSpace n [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := ∑ i : Fin n, ((v 0).1 i * (v 1).2.1 i - (v 1).1 i * (v 0).2.1 i)
  map_update_add' v i x y := by
    fin_cases i <;> simp [Finset.sum_add_distrib, add_mul, mul_add] <;> ring
  map_update_smul' v i c x := by
    fin_cases i <;>
      simp [smul_eq_mul, Finset.mul_sum, mul_sub, mul_left_comm, mul_assoc]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j <;> simp_all [sub_self]
  cont := by fun_prop

/-- Standard Darboux symplectic `2`-form `Ω = ∑ i, dq^i ∧ dp_i` on
`(Fin n → ℝ) × (Fin n → ℝ) × ℝ`. -/
def stdDarbouxTwoForm (n : ℕ) :
    TauCeti.SmoothForm (modelWithCornersSelf ℝ (DarbouxSpace n)) (DarbouxSpace n) ℝ 2 :=
  TauCeti.SmoothForm.const (stdDarbouxAltMap n)

/-- Standard Darboux `1`-form `η = dz` on `(Fin n → ℝ) × (Fin n → ℝ) × ℝ`. -/
def stdDarbouxOneForm (n : ℕ) :
    TauCeti.SmoothForm (modelWithCornersSelf ℝ (DarbouxSpace n)) (DarbouxSpace n) ℝ 1 :=
  TauCeti.SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ (DarbouxSpace n) ℝ 0
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))))

@[simp]
theorem stdDarbouxTwoForm_apply (n : ℕ) (x : DarbouxSpace n)
    (v : Fin 2 → TangentSpace (modelWithCornersSelf ℝ (DarbouxSpace n)) x) :
    (stdDarbouxTwoForm n).val x v =
      ∑ i : Fin n, ((v 0).1 i * (v 1).2.1 i - (v 1).1 i * (v 0).2.1 i) := by
  change (TauCeti.SmoothForm.const (stdDarbouxAltMap n)).val x v = _
  rw [TauCeti.SmoothForm.const_apply]
  rfl

@[simp]
theorem stdDarbouxOneForm_apply (n : ℕ) (x : DarbouxSpace n)
    (v : Fin 1 → TangentSpace (modelWithCornersSelf ℝ (DarbouxSpace n)) x) :
    (stdDarbouxOneForm n).val x v = (v 0).2.2 := by
  change (TauCeti.SmoothForm.const _).val x v = _
  rw [TauCeti.SmoothForm.const_apply]
  rfl

theorem finrank_darbouxSpace (n : ℕ) :
    finrank ℝ (DarbouxSpace n) = 2 * n + 1 := by
  simp only [DarbouxSpace, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin]
  ring

/-- Standard **Darboux cosymplectic structure** `(∑ i dq^i ∧ dp_i, dz)` on
`(Fin n → ℝ) × (Fin n → ℝ) × ℝ`. -/
def stdCosymplectic (n : ℕ) :
    CosymplecticStructure (modelWithCornersSelf ℝ (DarbouxSpace n)) (DarbouxSpace n) n where
  twoForm := stdDarbouxTwoForm n
  oneForm := stdDarbouxOneForm n
  closed_twoForm := TauCeti.SmoothForm.isClosed_const _
  closed_oneForm := TauCeti.SmoothForm.isClosed_const _
  nondegenerate := by
    rw [isAlmostCosymplectic_iff_ker (finrank_darbouxSpace n)]
    intro x
    refine ⟨⟨((0, 0, 1) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x), by simp⟩, ?_⟩
    intro v hv hΩ
    simp only [stdDarbouxOneForm_apply] at hv
    have hv1 : (v : DarbouxSpace n).1 = 0 := by
      ext i
      have h0 := hΩ ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) (by simp)
      rw [stdDarbouxTwoForm_apply] at h0
      change ∑ j : Fin n, ((v : DarbouxSpace n).1 j * (Pi.single i (1 : ℝ) : Fin n → ℝ) j -
        (0 : Fin n → ℝ) j * (v : DarbouxSpace n).2.1 j) = 0 at h0
      simp only [Pi.zero_apply, zero_mul, sub_zero, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact h0
    have hv21 : (v : DarbouxSpace n).2.1 = 0 := by
      ext i
      have h0 := hΩ ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) (by simp)
      rw [stdDarbouxTwoForm_apply] at h0
      change ∑ j : Fin n, ((v : DarbouxSpace n).1 j * (0 : Fin n → ℝ) j -
        (Pi.single i (1 : ℝ) : Fin n → ℝ) j * (v : DarbouxSpace n).2.1 j) = 0 at h0
      simp only [Pi.zero_apply, mul_zero, zero_sub, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        neg_eq_zero] at h0
      exact h0
    exact Prod.ext hv1 (Prod.ext hv21 hv)

/-- On the Darboux space, the Reeb vector field is `(0, 0, 1)`. -/
@[simp]
theorem stdCosymplectic_reebAt (n : ℕ) (x : DarbouxSpace n) :
    (stdCosymplectic n).reebAt x =
      ((0, 0, 1) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) := by
  refine Eq.symm ?_
  rw [(stdCosymplectic n).eq_reebAt_iff (finrank_darbouxSpace n)
    (v := ((0, 0, 1) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x))]
  refine ⟨fun w ↦ ?_, by simp [stdCosymplectic]⟩
  simp [stdCosymplectic]

/-- Coordinate formula for the cosymplectic evolution vector field `E_H` on the Darboux space:
`E_H(q, p, z) = (∂H/∂p, -∂H/∂q, 1)`. -/
theorem stdCosymplectic_evolutionVectorFieldAt (n : ℕ)
    (H : C^∞⟮modelWithCornersSelf ℝ (DarbouxSpace n), DarbouxSpace n; ℝ⟯)
    (x : DarbouxSpace n) :
    (stdCosymplectic n).evolutionVectorFieldAt H x =
      ((fun i : Fin n ↦ mvfderiv (modelWithCornersSelf ℝ (DarbouxSpace n)) H x
          ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
        fun i : Fin n ↦ -mvfderiv (modelWithCornersSelf ℝ (DarbouxSpace n)) H x
          ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
        1) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) := by
  have hn := finrank_darbouxSpace n
  let bq : Fin n → TangentSpace 𝓘(ℝ, DarbouxSpace n) x := fun i ↦ (Pi.single i 1, 0, 0)
  let bp : Fin n → TangentSpace 𝓘(ℝ, DarbouxSpace n) x := fun i ↦ (0, Pi.single i 1, 0)
  let bz : TangentSpace 𝓘(ℝ, DarbouxSpace n) x := (0, 0, 1)
  let vE : TangentSpace 𝓘(ℝ, DarbouxSpace n) x :=
    (fun i : Fin n ↦ mvfderiv 𝓘(ℝ, DarbouxSpace n) H x (bp i),
      fun i : Fin n ↦ -mvfderiv 𝓘(ℝ, DarbouxSpace n) H x (bq i),
      1)
  change (stdCosymplectic n).evolutionVectorFieldAt H x = vE
  apply (stdCosymplectic n).injective_flatAt hn x
  ext w
  rw [(stdCosymplectic n).flatAt_evolutionVectorFieldAt hn H x,
    (stdCosymplectic n).flatAt_apply]
  change mvfderiv 𝓘(ℝ, DarbouxSpace n) H x w +
    (1 - mvfderiv 𝓘(ℝ, DarbouxSpace n) H x ((stdCosymplectic n).reebAt x)) *
      TauCeti.SmoothForm.degreeOneEquiv (stdCosymplectic n).oneForm x w =
    (stdCosymplectic n).twoForm.val x ![vE, w] +
      (stdCosymplectic n).oneForm.val x ![vE] * (stdCosymplectic n).oneForm.val x ![w]
  rw [TauCeti.SmoothForm.degreeOneEquiv_apply_apply, stdCosymplectic_reebAt]
  simp only [stdCosymplectic, stdDarbouxTwoForm_apply, stdDarbouxOneForm_apply]
  let w₀ : DarbouxSpace n := w
  have hw_split : w = (∑ i : Fin n, w₀.1 i • bq i) + (∑ i : Fin n, w₀.2.1 i • bp i) +
      w₀.2.2 • bz := by
    change w₀ = ((∑ i : Fin n, w₀.1 i • (Pi.single i 1, (0 : Fin n → ℝ), (0 : ℝ)) :
        DarbouxSpace n) +
      (∑ i : Fin n, w₀.2.1 i • ((0 : Fin n → ℝ), Pi.single i 1, (0 : ℝ)) :
        DarbouxSpace n) +
      w₀.2.2 • ((0 : Fin n → ℝ), (0 : Fin n → ℝ), (1 : ℝ)))
    ext i <;>
      simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
  have hlin : mvfderiv 𝓘(ℝ, DarbouxSpace n) H x w =
      (∑ i : Fin n, w₀.1 i * mvfderiv 𝓘(ℝ, DarbouxSpace n) H x (bq i)) +
      (∑ i : Fin n, w₀.2.1 i * mvfderiv 𝓘(ℝ, DarbouxSpace n) H x (bp i)) +
      w₀.2.2 * mvfderiv 𝓘(ℝ, DarbouxSpace n) H x bz := by
    rw [hw_split]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
  rw [hlin]
  change (∑ i : Fin n, w₀.1 i * mvfderiv 𝓘(ℝ, DarbouxSpace n) H x (bq i)) +
    (∑ i : Fin n, w₀.2.1 i * mvfderiv 𝓘(ℝ, DarbouxSpace n) H x (bp i)) +
    w₀.2.2 * mvfderiv 𝓘(ℝ, DarbouxSpace n) H x bz +
    (1 - mvfderiv 𝓘(ℝ, DarbouxSpace n) H x bz) * w₀.2.2 =
    (∑ i : Fin n,
      (mvfderiv 𝓘(ℝ, DarbouxSpace n) H x (bp i) * w₀.2.1 i -
        w₀.1 i * (-mvfderiv 𝓘(ℝ, DarbouxSpace n) H x (bq i)))) +
    1 * w₀.2.2
  simp only [mul_neg, sub_neg_eq_add, Finset.sum_add_distrib, mul_comm]
  ring

/-- **Hamilton's time-dependent equations**: every integral curve `γ(t) = (q(t), p(t), z(t))` of
the Darboux evolution vector field `E_H` on `s ⊆ ℝ` satisfies `dq^i/dt = ∂H/∂p_i`,
`dp_i/dt = -∂H/∂q^i`, and `dz/dt = 1` within `s`. -/
theorem stdCosymplectic_integralCurve_equations (n : ℕ)
    (H : C^∞⟮modelWithCornersSelf ℝ (DarbouxSpace n), DarbouxSpace n; ℝ⟯)
    {γ : ℝ → DarbouxSpace n} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ
      ((stdCosymplectic n).evolutionVectorField (finrank_darbouxSpace n) H) s)
    {t : ℝ} (ht : t ∈ s) :
    (∀ i : Fin n, HasDerivWithinAt (fun τ ↦ (γ τ).1 i)
        (mvfderiv (modelWithCornersSelf ℝ (DarbouxSpace n)) H (γ t)
          ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) (γ t))) s t) ∧
      (∀ i : Fin n, HasDerivWithinAt (fun τ ↦ (γ τ).2.1 i)
        (-mvfderiv (modelWithCornersSelf ℝ (DarbouxSpace n)) H (γ t)
          ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) (γ t))) s t) ∧
      HasDerivWithinAt (fun τ ↦ (γ τ).2.2) 1 s t := by
  have hm := TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hγ t ht
  dsimp only at hm
  rw [CosymplecticStructure.evolutionVectorField_apply,
    stdCosymplectic_evolutionVectorFieldAt] at hm
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hproj : HasFDerivAt (fun x : DarbouxSpace n ↦ x.1 i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ)
          ((Fin n → ℝ) × ℝ))) (γ t) :=
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ)
        ((Fin n → ℝ) × ℝ))).hasFDerivAt
    exact hproj.comp_hasDerivWithinAt t hm
  · have hproj : HasFDerivAt (fun x : DarbouxSpace n ↦ x.2.1 i)
        ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))) (γ t) :=
      ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))).hasFDerivAt
    exact hproj.comp_hasDerivWithinAt t hm
  · have hproj : HasFDerivAt (fun x : DarbouxSpace n ↦ x.2.2)
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))) (γ t) :=
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).hasFDerivAt
    exact hproj.comp_hasDerivWithinAt t hm

/-- **Hamilton's time-dependent equations on an open interval**: when `s` is open, `HasDerivAt`
holds at every `t ∈ s`. -/
theorem stdCosymplectic_integralCurve_equations_of_isOpen (n : ℕ)
    (H : C^∞⟮modelWithCornersSelf ℝ (DarbouxSpace n), DarbouxSpace n; ℝ⟯)
    {γ : ℝ → DarbouxSpace n} {s : Set ℝ} (hs : IsOpen s)
    (hγ : IsMIntegralCurveOn γ
      ((stdCosymplectic n).evolutionVectorField (finrank_darbouxSpace n) H) s)
    {t : ℝ} (ht : t ∈ s) :
    (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).1 i)
        (mvfderiv (modelWithCornersSelf ℝ (DarbouxSpace n)) H (γ t)
          ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) (γ t))) t) ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.1 i)
        (-mvfderiv (modelWithCornersSelf ℝ (DarbouxSpace n)) H (γ t)
          ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) (γ t))) t) ∧
      HasDerivAt (fun τ ↦ (γ τ).2.2) 1 t := by
  obtain ⟨hq, hp, hz⟩ := stdCosymplectic_integralCurve_equations n H hγ ht
  exact ⟨fun i ↦ (hq i).hasDerivAt (hs.mem_nhds ht),
    fun i ↦ (hp i).hasDerivAt (hs.mem_nhds ht), hz.hasDerivAt (hs.mem_nhds ht)⟩

end DarbouxModel

end CosymplecticGeometry
