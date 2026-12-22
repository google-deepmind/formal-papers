module

public import PaperLib.Geometry.Symplectic.KashiwaraIndex
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
public import TauCeti.LinearAlgebra.Matrix.Signature

/-!
# The Meyer Signature 2-Cocycle

Coordinate-free construction of Meyer's signature 2-cocycle `τ_ω(A, B) ∈ ℤ` on linear
symplectomorphisms of a real symplectic vector space `(V, ω)`, its identification with the
Kashiwara–Maslov triple index of symplectomorphism graphs in the twisted product `(V × V, ω ⊖ ω)`,
its cocycle, symmetry, conjugation, and dimension-bound identities (Meyer 1973, Turaev 1984,
Endo 2000), Gram-matrix evaluation on finite spanning families, and the specialization to the real
symplectic matrix group `Matrix.symplecticGroup l ℝ` with sharp witnesses in every dimension.

## Main declarations

* `TauCeti.SymplecticForm.meyerSubspace`, `meyerBilin`, `isSymm_meyerBilin`, `meyerForm`,
  `polar_meyerForm`, `meyerCocycle`.
* `TauCeti.SymplecticForm.meyerCocycle_eq_maslovTripleIndex`,
  `meyerCocycle_eq_maslovTripleIndex_shift`, `meyerCocycle_cocycle`, `meyerCocycle_comm`,
  `meyerCocycle_one_left`, `meyerCocycle_one_right`, `meyerCocycle_self_inv`,
  `meyerCocycle_inv_self`, `meyerCocycle_inv`, `IsSymplectomorphism.meyerCocycle_map`,
  `meyerCocycle_conj`, `meyerCocycle_mul_inv_self`, `meyerCocycle_mul_inv_right`,
  `meyerCocycle_cyclic`, `abs_meyerCocycle_le`.
* `TauCeti.SymplecticForm.meyerCocycle_eq_matrix_signature_of_span`,
  `meyerCocycle_eq_matrix_signature`.
* `Matrix.symplecticGroup.stdSymplecticForm`, `toLinearEquiv`,
  `isSymplectomorphism_toLinearEquiv`, `meyerCocycle`, `meyerCocycle_cocycle`,
  `meyerCocycle_comm`, `meyerCocycle_one_left`, `meyerCocycle_one_right`, `meyerCocycle_self_inv`,
  `meyerCocycle_inv_self`, `meyerCocycle_inv`, `meyerCocycle_conj`, `meyerCocycle_mul_inv_self`,
  `meyerCocycle_mul_inv_right`, `meyerCocycle_cyclic`, `abs_meyerCocycle_le`,
  `meyerCocycle_eq_signature_of_span`, `meyerCocycle_symJ_self`, `meyerCocycle_symJ_inv_self`,
  `unitShear`, `meyerCocycle_unitShear_self`.

## References

* Dan Xie, *On rank two theories with eight supercharges part II: Lefschetz pencils*,
  arXiv:2311.15986 (2023) (source licensed under CC BY 4.0).
-/

public section

open Module QuadraticMap

namespace TauCeti.SymplecticForm

section MeyerDefs

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- The **Meyer subspace** `V_{A, B} = {(x, y) ∈ V × V | (x - A⁻¹ x) + (y - B y) = 0}`,
defined via the nondegenerate pairing `ω` as the kernel of
`(x, y) ↦ ω ((x - A⁻¹ x) + (y - B y), ·)`. -/
def meyerSubspace (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) : Submodule ℝ (V × V) :=
  LinearMap.ker <|
    LinearMap.comp ω.toBilinForm
      (((LinearMap.id - A.symm.toLinearMap).comp (LinearMap.fst ℝ V V)) +
        ((LinearMap.id - B.toLinearMap).comp (LinearMap.snd ℝ V V)))

/-- Defining formula for `TauCeti.SymplecticForm.meyerSubspace`. -/
theorem meyerSubspace_def (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) :
    ω.meyerSubspace A B = LinearMap.ker (LinearMap.comp ω.toBilinForm
      (((LinearMap.id - A.symm.toLinearMap).comp (LinearMap.fst ℝ V V)) +
        ((LinearMap.id - B.toLinearMap).comp (LinearMap.snd ℝ V V)))) := by rfl

/-- Membership in `ω.meyerSubspace A B` is the linear relation `(x - A⁻¹ x) + (y - B y) = 0`. -/
@[simp, grind =]
theorem mem_meyerSubspace_iff (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) (p : V × V) :
    p ∈ ω.meyerSubspace A B ↔ (p.1 - A.symm p.1) + (p.2 - B p.2) = 0 := by
  simp only [meyerSubspace, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearEquiv.coe_toLinearMap]
  exact ⟨fun h ↦ ω.separatingLeft _ fun w ↦ by simpa using LinearMap.congr_fun h w,
    fun h ↦ by rw [h, map_zero]⟩

/-- The **Meyer bilinear form** `((x₁, y₁), (x₂, y₂)) ↦ ω(x₁ + y₁, y₂ - B y₂)` on
`ω.meyerSubspace A B`. -/
def meyerBilin (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) :
    LinearMap.BilinForm ℝ (ω.meyerSubspace A B) :=
  let s := (ω.meyerSubspace A B).subtype
  ω.toBilinForm.comp ((LinearMap.fst ℝ V V + LinearMap.snd ℝ V V).comp s)
    (((LinearMap.id - B.toLinearMap).comp (LinearMap.snd ℝ V V)).comp s)

/-- Defining formula for `TauCeti.SymplecticForm.meyerBilin`. -/
theorem meyerBilin_def (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) :
    ω.meyerBilin A B =
      let s := (ω.meyerSubspace A B).subtype
      ω.toBilinForm.comp ((LinearMap.fst ℝ V V + LinearMap.snd ℝ V V).comp s)
        (((LinearMap.id - B.toLinearMap).comp (LinearMap.snd ℝ V V)).comp s) := by rfl

/-- Evaluation of `meyerBilin` on two vectors in `ω.meyerSubspace A B`. -/
@[simp, grind =]
theorem meyerBilin_apply (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) (u v : ω.meyerSubspace A B) :
    ω.meyerBilin A B u v = ω (u.val.1 + u.val.2) (v.val.2 - B v.val.2) := by rfl

/-- For linear symplectomorphisms `A` and `B`, `ω.meyerBilin A B` is symmetric. -/
theorem isSymm_meyerBilin (ω : SymplecticForm V) {A B : V ≃ₗ[ℝ] V}
    (hA : IsSymplectomorphism ω ω A) (hB : IsSymplectomorphism ω ω B) :
    (ω.meyerBilin A B).IsSymm := ⟨fun u v ↦ by
  have hu : u.val.1 - A.symm u.val.1 = -(u.val.2 - B u.val.2) :=
    eq_neg_of_add_eq_zero_left ((ω.mem_meyerSubspace_iff A B u.val).mp u.property)
  have hv : v.val.1 - A.symm v.val.1 = -(v.val.2 - B v.val.2) :=
    eq_neg_of_add_eq_zero_left ((ω.mem_meyerSubspace_iff A B v.val).mp v.property)
  have hdiffB : ω (u.val.2 - B u.val.2) (v.val.2 - B v.val.2) =
      ω u.val.2 (v.val.2 - B v.val.2) - ω v.val.2 (u.val.2 - B u.val.2) := by
    simp only [map_sub, LinearMap.sub_apply]
    linarith [hB.apply u.val.2 v.val.2, ω.neg_eq (B u.val.2) v.val.2, ω.neg_eq u.val.2 v.val.2]
  have hdiffA : ω (u.val.1 - A.symm u.val.1) (v.val.1 - A.symm v.val.1) =
      ω u.val.1 (v.val.1 - A.symm v.val.1) - ω v.val.1 (u.val.1 - A.symm u.val.1) := by
    simp only [map_sub, LinearMap.sub_apply]
    linarith [hA.symm.apply u.val.1 v.val.1, ω.neg_eq (A.symm u.val.1) v.val.1,
      ω.neg_eq u.val.1 v.val.1]
  rw [hu, hv] at hdiffA
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at hdiffA
  simp only [meyerBilin_apply, map_add, LinearMap.add_apply]
  linarith⟩

/-- The **Meyer quadratic form** `(x, y) ↦ ω(x + y, y - B y)` on `ω.meyerSubspace A B`. -/
def meyerForm (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) :
    _root_.QuadraticForm ℝ (ω.meyerSubspace A B) :=
  LinearMap.BilinMap.toQuadraticMap (ω.meyerBilin A B)

/-- Defining formula for `TauCeti.SymplecticForm.meyerForm`. -/
theorem meyerForm_def (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) :
    ω.meyerForm A B = LinearMap.BilinMap.toQuadraticMap (ω.meyerBilin A B) := by rfl

/-- Evaluation of `meyerForm` on `(x, y) ∈ ω.meyerSubspace A B`. -/
@[simp, grind =]
theorem meyerForm_apply (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) (u : ω.meyerSubspace A B) :
    ω.meyerForm A B u = ω (u.val.1 + u.val.2) (u.val.2 - B u.val.2) := by rfl

/-- Polarization of `meyerForm` for symplectomorphisms `A` and `B`. -/
theorem polar_meyerForm (ω : SymplecticForm V) {A B : V ≃ₗ[ℝ] V}
    (hA : IsSymplectomorphism ω ω A) (hB : IsSymplectomorphism ω ω B)
    (u v : ω.meyerSubspace A B) :
    QuadraticMap.polar (ω.meyerForm A B) u v = 2 * ω.meyerBilin A B u v := by
  have hsym := (ω.isSymm_meyerBilin hA hB).eq u v
  simp only [QuadraticMap.polar, meyerForm_def, LinearMap.BilinMap.toQuadraticMap_apply, map_add,
    LinearMap.add_apply]
  linarith

/-- The **Meyer signature 2-cocycle** `τ_ω(A, B) ∈ ℤ`, defined as the integer signature of
`ω.meyerForm A B` on `ω.meyerSubspace A B`. -/
noncomputable def meyerCocycle (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) : ℤ :=
  QuadraticForm.signature (ω.meyerForm A B)

/-- Defining formula for `TauCeti.SymplecticForm.meyerCocycle`. -/
theorem meyerCocycle_def (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) :
    ω.meyerCocycle A B = QuadraticForm.signature (ω.meyerForm A B) := by rfl

/-- `meyerCocycle` vanishes when the first argument is `1`. -/
@[simp, grind =]
theorem meyerCocycle_one_left (ω : SymplecticForm V) (B : V ≃ₗ[ℝ] V) :
    ω.meyerCocycle 1 B = 0 := by
  rw [meyerCocycle_def, show ω.meyerForm 1 B = 0 by
    ext u
    have h := (ω.mem_meyerSubspace_iff 1 B u.val).mp u.property
    change (u.val.1 - u.val.1) + (u.val.2 - B u.val.2) = 0 at h
    have hu : u.val.2 - B u.val.2 = 0 := by simpa using h
    simp [hu], QuadraticForm.signature_zero]

/-- `meyerCocycle` vanishes when the second argument is `1`. -/
@[simp, grind =]
theorem meyerCocycle_one_right (ω : SymplecticForm V) (A : V ≃ₗ[ℝ] V) :
    ω.meyerCocycle A 1 = 0 := by
  rw [meyerCocycle_def, show ω.meyerForm A 1 = 0 by ext u; simp, QuadraticForm.signature_zero]

/-- **Commutativity** of Meyer's cocycle: `τ_ω(A, B) = τ_ω(B, A)`. -/
theorem meyerCocycle_comm (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) :
    ω.meyerCocycle A B = ω.meyerCocycle B A := by
  let iso : (ω.meyerForm A B).IsometryEquiv (ω.meyerForm B A) :=
    { toFun u := ⟨(-(B u.val.2), -(A.symm u.val.1)), (ω.mem_meyerSubspace_iff B A _).mpr <| by
        have h := (ω.mem_meyerSubspace_iff A B u.val).mp u.property
        simp only [map_neg, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
          sub_neg_eq_add]
        rw [show -(B u.val.2) + u.val.2 + (-(A.symm u.val.1) + u.val.1) =
          (u.val.1 - A.symm u.val.1) + (u.val.2 - B u.val.2) by abel, h]⟩
      invFun v := ⟨(-(A v.val.2), -(B.symm v.val.1)), (ω.mem_meyerSubspace_iff A B _).mpr <| by
        have h := (ω.mem_meyerSubspace_iff B A v.val).mp v.property
        simp only [map_neg, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
          sub_neg_eq_add]
        rw [show -(A v.val.2) + v.val.2 + (-(B.symm v.val.1) + v.val.1) =
          (v.val.1 - B.symm v.val.1) + (v.val.2 - A v.val.2) by abel, h]⟩
      map_add' _ _ := by
        ext <;> (simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add]; abel)
      map_smul' _ _ := by ext <;> simp
      left_inv _ := by ext <;> simp
      right_inv _ := by ext <;> simp
      map_app' u := by
        have h := (ω.mem_meyerSubspace_iff A B u.val).mp u.property
        have hsum : -(B u.val.2) + -(A.symm u.val.1) = -(u.val.1 + u.val.2) := by
          rw [← sub_eq_zero]
          calc -(B u.val.2) + -(A.symm u.val.1) - -(u.val.1 + u.val.2)
              = (u.val.1 - A.symm u.val.1) + (u.val.2 - B u.val.2) := by abel
            _ = 0 := h
        have hdiff : -(A.symm u.val.1) - A (-(A.symm u.val.1)) = -(u.val.2 - B u.val.2) := by
          rw [map_neg, LinearEquiv.apply_symm_apply, sub_neg_eq_add,
            show -(A.symm u.val.1) + u.val.1 = u.val.1 - A.symm u.val.1 by abel]
          exact eq_neg_of_add_eq_zero_left h
        rw [meyerForm_apply, meyerForm_apply]
        dsimp only
        rw [hsum, hdiff]
        simp only [map_neg, LinearMap.neg_apply, neg_neg] }
  exact QuadraticForm.signature_eq_of_equiv ⟨iso⟩

/-- **Inversion skew-symmetry** of Meyer's cocycle: `τ_ω(A⁻¹, B⁻¹) = -τ_ω(A, B)`. -/
@[simp, grind =]
theorem meyerCocycle_inv (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) :
    ω.meyerCocycle A⁻¹ B⁻¹ = -ω.meyerCocycle A B := by
  let iso : (-ω.meyerForm A B).IsometryEquiv (ω.meyerForm A⁻¹ B⁻¹) :=
    { toFun u := ⟨(A.symm u.val.1, B u.val.2), (ω.mem_meyerSubspace_iff A⁻¹ B⁻¹ _).mpr <| by
        have h := (ω.mem_meyerSubspace_iff A B u.val).mp u.property
        change (A.symm u.val.1 - A (A.symm u.val.1)) + (B u.val.2 - B.symm (B u.val.2)) = 0
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
          show (A.symm u.val.1 - u.val.1) + (B u.val.2 - u.val.2) =
            -((u.val.1 - A.symm u.val.1) + (u.val.2 - B u.val.2)) by abel, h, neg_zero]⟩
      invFun v := ⟨(A v.val.1, B.symm v.val.2), (ω.mem_meyerSubspace_iff A B _).mpr <| by
        have h := (ω.mem_meyerSubspace_iff A⁻¹ B⁻¹ v.val).mp v.property
        change (v.val.1 - A v.val.1) + (v.val.2 - B.symm v.val.2) = 0 at h
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
          show (A v.val.1 - v.val.1) + (B.symm v.val.2 - v.val.2) =
            -((v.val.1 - A v.val.1) + (v.val.2 - B.symm v.val.2)) by abel, h, neg_zero]⟩
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp
      left_inv _ := by ext <;> simp
      right_inv _ := by ext <;> simp
      map_app' u := by
        have h := (ω.mem_meyerSubspace_iff A B u.val).mp u.property
        have hsum : A.symm u.val.1 + B u.val.2 = u.val.1 + u.val.2 := by
          rw [← sub_eq_zero]
          calc A.symm u.val.1 + B u.val.2 - (u.val.1 + u.val.2)
              = -((u.val.1 - A.symm u.val.1) + (u.val.2 - B u.val.2)) := by abel
            _ = 0 := by rw [h, neg_zero]
        rw [meyerForm_apply, neg_apply, meyerForm_apply]
        change ω.toBilinForm (A.symm u.val.1 + B u.val.2) (B u.val.2 - B.symm (B u.val.2)) =
          -ω.toBilinForm (u.val.1 + u.val.2) (u.val.2 - B u.val.2)
        rw [hsum, LinearEquiv.symm_apply_apply,
          show B u.val.2 - u.val.2 = -(u.val.2 - B u.val.2) by abel, map_neg] }
  rw [meyerCocycle_def, meyerCocycle_def, ← QuadraticForm.signature_neg]
  exact (QuadraticForm.signature_eq_of_equiv ⟨iso⟩).symm

/-- `meyerCocycle` vanishes on `(A, A⁻¹)`. -/
@[simp, grind =]
theorem meyerCocycle_self_inv (ω : SymplecticForm V) (A : V ≃ₗ[ℝ] V) :
    ω.meyerCocycle A A⁻¹ = 0 := by
  have h1 : ω.meyerCocycle A⁻¹ A = -ω.meyerCocycle A A⁻¹ := by
    simpa only [inv_inv] using ω.meyerCocycle_inv A A⁻¹
  have h2 := ω.meyerCocycle_comm A A⁻¹
  omega

/-- `meyerCocycle` vanishes on `(A⁻¹, A)`. -/
@[simp, grind =]
theorem meyerCocycle_inv_self (ω : SymplecticForm V) (A : V ≃ₗ[ℝ] V) :
    ω.meyerCocycle A⁻¹ A = 0 := by
  rw [ω.meyerCocycle_comm, ω.meyerCocycle_self_inv]

/-- **Symplectomorphism invariance**: transporting `A, B` along a linear symplectomorphism
`e : (V, ω) ≃ (V', ω')` preserves `meyerCocycle`. -/
theorem IsSymplectomorphism.meyerCocycle_map {ω : SymplecticForm V} {ω' : SymplecticForm V'}
    {e : V ≃ₗ[ℝ] V'} (he : IsSymplectomorphism ω ω' e) (A B : V ≃ₗ[ℝ] V) :
    ω'.meyerCocycle (e.symm.trans (A.trans e)) (e.symm.trans (B.trans e)) =
      ω.meyerCocycle A B := by
  let iso : (ω.meyerForm A B).IsometryEquiv
      (ω'.meyerForm (e.symm.trans (A.trans e)) (e.symm.trans (B.trans e))) :=
    { toFun u := ⟨(e u.val.1, e u.val.2), (ω'.mem_meyerSubspace_iff _ _ _).mpr <| by
        have h := (ω.mem_meyerSubspace_iff A B u.val).mp u.property
        simp only [LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply, LinearEquiv.symm_symm]
        rw [← map_sub, ← map_sub, ← map_add, h, map_zero]⟩
      invFun v := ⟨(e.symm v.val.1, e.symm v.val.2), (ω.mem_meyerSubspace_iff A B _).mpr <| by
        have h := (ω'.mem_meyerSubspace_iff _ _ v.val).mp v.property
        simp only [LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply] at h
        apply e.injective
        rw [map_add, map_sub, map_sub, map_zero, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
        exact h⟩
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp
      left_inv _ := by ext <;> simp
      right_inv _ := by ext <;> simp
      map_app' u := by
        rw [meyerForm_apply, meyerForm_apply]
        change ω' (e u.val.1 + e u.val.2) (e u.val.2 - e (B (e.symm (e u.val.2)))) =
          ω (u.val.1 + u.val.2) (u.val.2 - B u.val.2)
        rw [LinearEquiv.symm_apply_apply, ← map_add, ← map_sub, he.apply] }
  exact (QuadraticForm.signature_eq_of_equiv ⟨iso⟩).symm

/-- **Conjugation invariance** of Meyer's cocycle under any symplectomorphism `C` of `ω`. -/
theorem meyerCocycle_conj (ω : SymplecticForm V) {A B C : V ≃ₗ[ℝ] V}
    (hC : IsSymplectomorphism ω ω C) :
    ω.meyerCocycle (C * A * C⁻¹) (C * B * C⁻¹) = ω.meyerCocycle A B :=
  hC.meyerCocycle_map A B

private lemma isSymplectomorphism_twistedProd_prodCongr {ω : SymplecticForm V} {P Q : V ≃ₗ[ℝ] V}
    (hP : IsSymplectomorphism ω ω P) (hQ : IsSymplectomorphism ω ω Q) :
    IsSymplectomorphism (ω.twistedProd ω) (ω.twistedProd ω) (P.prodCongr Q) :=
  isSymplectomorphism_iff.mpr fun p q ↦ by
    simp only [twistedProd_apply, LinearEquiv.prodCongr_apply, hP.apply, hQ.apply]

private lemma map_prodCongr_graph (P Q X : V ≃ₗ[ℝ] V) :
    X.toLinearMap.graph.map (P.prodCongr Q).toLinearMap = (Q * X * P⁻¹).toLinearMap.graph := by
  ext ⟨u, v⟩
  simp only [Submodule.mem_map, Prod.exists, LinearMap.mem_graph_iff, LinearEquiv.coe_toLinearMap,
    LinearEquiv.prodCongr_apply, Prod.mk.injEq]
  exact ⟨fun ⟨a, _, h, hu, hv⟩ ↦ by
      subst h hu hv; change Q (X a) = Q (X (P.symm (P a))); simp,
    fun hv ↦ ⟨P.symm u, X (P.symm u), rfl, P.apply_symm_apply u, hv.symm⟩⟩

end MeyerDefs

section MaslovAndCocycle

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Meyer–Kashiwara–Maslov identification**: on a finite-dimensional symplectic space `(V, ω)`,
Meyer's cocycle equals the Kashiwara–Maslov triple index of the graphs `(Γ_{A⁻¹}, Δ, Γ_B)` in
the twisted product `(V × V, ω ⊖ ω)`. -/
theorem meyerCocycle_eq_maslovTripleIndex (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V) :
    ω.meyerCocycle A B =
      (ω.twistedProd ω).maslovTripleIndex
        A⁻¹.toLinearMap.graph (LinearMap.id : V →ₗ[ℝ] V).graph B.toLinearMap.graph := by
  set Ω := ω.twistedProd ω
  set L₁ := A⁻¹.toLinearMap.graph
  set L₂ := (LinearMap.id : V →ₗ[ℝ] V).graph
  set L₃ := B.toLinearMap.graph
  let Φ : (V × V × V) ≃ₗ[ℝ] (L₁ × L₂ × L₃) :=
    { toFun p :=
        (⟨(p.1, A.symm p.1), by simp [L₁, LinearMap.mem_graph_iff]⟩,
         ⟨(p.2.1, p.2.1), by simp [L₂, LinearMap.mem_graph_iff]⟩,
         ⟨(-p.2.2, -(B p.2.2)), by simp [L₃, LinearMap.mem_graph_iff]⟩)
      invFun q := (q.1.val.1, q.2.1.val.1, -q.2.2.val.1)
      map_add' _ _ := by
        ext <;> simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add, neg_add]
      map_smul' _ _ := by ext <;> simp
      left_inv _ := by ext <;> simp
      right_inv q := Prod.ext
        (Subtype.ext (Prod.ext rfl ((LinearMap.mem_graph_iff _ _).mp q.1.property).symm))
        (Prod.ext
          (Subtype.ext (Prod.ext rfl ((LinearMap.mem_graph_iff _ _).mp q.2.1.property).symm))
          (Subtype.ext (Prod.ext (neg_neg _) <| by
            dsimp only; rw [map_neg, neg_neg]
            exact ((LinearMap.mem_graph_iff _ _).mp q.2.2.property).symm))) }
  let Q' : _root_.QuadraticForm ℝ (V × V × V) := (Ω.kashiwaraForm L₁ L₂ L₃).comp Φ.toLinearMap
  have hQ' (p : V × V × V) :
      Q' p = ω ((p.1 - A.symm p.1) + (p.2.2 - B p.2.2)) p.2.1 +
        ω p.1 p.2.2 + ω (B p.2.2) (A.symm p.1) := by
    change Ω (p.1, A.symm p.1) (p.2.1, p.2.1) + Ω (p.2.1, p.2.1) (-p.2.2, -(B p.2.2)) +
      Ω (-p.2.2, -(B p.2.2)) (p.1, A.symm p.1) = _
    simp only [Ω, twistedProd_apply, map_add, map_sub, map_neg, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.neg_apply]
    linarith [ω.neg_eq p.2.1 p.2.2, ω.neg_eq p.2.1 (B p.2.2), ω.neg_eq p.2.2 p.1]
  let embN : V →ₗ[ℝ] (V × V × V) :=
    (0 : V →ₗ[ℝ] V).prod ((LinearMap.id : V →ₗ[ℝ] V).prod (0 : V →ₗ[ℝ] V))
  set N : Submodule ℝ (V × V × V) := LinearMap.range embN
  have hN_iso : Q'.IsTotallyIsotropic N := isTotallyIsotropic_iff.mpr <| by
    rintro _ ⟨z, rfl⟩; simp [hQ', embN]
  have hpolN (w : V) (p : V × V × V) :
      QuadraticMap.polar Q' (embN w) p = ω ((p.1 - A.symm p.1) + (p.2.2 - B p.2.2)) w := by
    change Q' ((0, w, 0) + p) - Q' (0, w, 0) - Q' p = _
    rw [hQ', hQ', hQ']
    simp only [Prod.fst_add, Prod.snd_add, zero_add, map_zero, LinearMap.zero_apply, sub_self,
      add_zero, map_add, LinearMap.add_apply]
    ring
  let O := LinearMap.BilinForm.orthogonal Q'.polarBilin N
  have hmemO (p : V × V × V) : p ∈ O ↔ (p.1, p.2.2) ∈ ω.meyerSubspace A B := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff, ω.mem_meyerSubspace_iff]
    refine ⟨fun hp ↦ ω.separatingLeft _ fun w ↦ by
        simpa [QuadraticMap.polarBilin_apply_apply, hpolN] using hp (embN w) ⟨w, rfl⟩,
      fun hp _ ⟨w, hw⟩ ↦ ?_⟩
    subst hw
    simp only [QuadraticMap.polarBilin_apply_apply, hpolN, hp, map_zero, LinearMap.zero_apply]
  let proj : O →ₗ[ℝ] ω.meyerSubspace A B :=
    { toFun p := ⟨(p.val.1, p.val.2.2), (hmemO p.val).mp p.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hproj_surj : Function.Surjective proj := fun u ↦
    ⟨⟨(u.val.1, 0, u.val.2), (hmemO _).mpr u.property⟩, rfl⟩
  have hcomp (p : O) : ω.meyerForm A B (proj p) = Q'.restrict O p := by
    have hp : (p.val.1 - A.symm p.val.1) + (p.val.2.2 - B p.val.2.2) = 0 :=
      (ω.mem_meyerSubspace_iff A B _).mp ((hmemO p.val).mp p.property)
    have hAsymm : A.symm p.val.1 = p.val.1 + p.val.2.2 - B p.val.2.2 := by
      rw [← sub_eq_zero]
      calc A.symm p.val.1 - (p.val.1 + p.val.2.2 - B p.val.2.2)
          = -((p.val.1 - A.symm p.val.1) + (p.val.2.2 - B p.val.2.2)) := by abel
        _ = 0 := by rw [hp, neg_zero]
    rw [QuadraticMap.restrict_apply, hQ', meyerForm_apply]
    dsimp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hp, map_zero, LinearMap.zero_apply, zero_add, hAsymm]
    simp only [map_add, map_sub, LinearMap.add_apply]
    linarith [ω.self_eq_zero p.val.2.2, ω.self_eq_zero (B p.val.2.2),
      ω.neg_eq (B p.val.2.2) p.val.1, ω.neg_eq (B p.val.2.2) p.val.2.2]
  let isoQ : Q'.IsometryEquiv (Ω.kashiwaraForm L₁ L₂ L₃) :=
    { toLinearEquiv := Φ, map_app' := fun _ ↦ rfl }
  rw [meyerCocycle_def, maslovTripleIndex_def, ← QuadraticForm.signature_eq_of_equiv ⟨isoQ⟩,
    ← QuadraticForm.signature_restrict_orthogonal_eq Q' hN_iso]
  exact (QuadraticForm.signature_eq_of_comp_surjective proj hproj_surj hcomp).symm

/-- **Shifted graph formula**: for a symplectomorphism `A` of `ω`,
`τ_ω(A, B) = τ_{ω ⊖ ω}(Δ, Γ_A, Γ_{A * B})`. -/
theorem meyerCocycle_eq_maslovTripleIndex_shift (ω : SymplecticForm V) {A B : V ≃ₗ[ℝ] V}
    (hA : IsSymplectomorphism ω ω A) :
    ω.meyerCocycle A B =
      (ω.twistedProd ω).maslovTripleIndex
        (LinearMap.id : V →ₗ[ℝ] V).graph A.toLinearMap.graph (A * B).toLinearMap.graph := by
  have h1 : IsSymplectomorphism ω ω (1 : V ≃ₗ[ℝ] V) := IsSymplectomorphism.refl ω
  rw [ω.meyerCocycle_eq_maslovTripleIndex A B,
    ← (isSymplectomorphism_twistedProd_prodCongr h1 hA).maslovTripleIndex_map,
    show (LinearMap.id : V →ₗ[ℝ] V) = (1 : V ≃ₗ[ℝ] V).toLinearMap from rfl,
    map_prodCongr_graph, map_prodCongr_graph, map_prodCongr_graph]
  simp only [mul_inv_cancel, inv_one, mul_one, LinearEquiv.coe_toLinearMap_one]

/-- **Meyer's 2-cocycle identity**: for symplectomorphisms `A, B, C` of `(V, ω)`,
`τ_ω(A, B) + τ_ω(A * B, C) = τ_ω(A, B * C) + τ_ω(B, C)`. -/
theorem meyerCocycle_cocycle (ω : SymplecticForm V) {A B C : V ≃ₗ[ℝ] V}
    (hA : IsSymplectomorphism ω ω A) (hB : IsSymplectomorphism ω ω B)
    (hC : IsSymplectomorphism ω ω C) :
    ω.meyerCocycle A B + ω.meyerCocycle (A * B) C =
      ω.meyerCocycle A (B * C) + ω.meyerCocycle B C := by
  have hAB : IsSymplectomorphism ω ω (A * B) := hB.trans hA
  have hABC : IsSymplectomorphism ω ω (A * B * C) := hC.trans hAB
  have hcoc := (ω.twistedProd ω).maslovTripleIndex_cocycle
    ω.isLagrangian_diagonal hA.isLagrangian_graph hAB.isLagrangian_graph hABC.isLagrangian_graph
  have h1 : (ω.twistedProd ω).maslovTripleIndex
      A.toLinearMap.graph (A * B).toLinearMap.graph (A * B * C).toLinearMap.graph =
        ω.meyerCocycle B C := by
    have hone : IsSymplectomorphism ω ω (1 : V ≃ₗ[ℝ] V) := IsSymplectomorphism.refl ω
    rw [ω.meyerCocycle_eq_maslovTripleIndex_shift hB,
      ← (isSymplectomorphism_twistedProd_prodCongr hone hA.symm).maslovTripleIndex_map,
      map_prodCongr_graph, map_prodCongr_graph, map_prodCongr_graph]
    change (ω.twistedProd ω).maslovTripleIndex
        (A⁻¹ * A * 1⁻¹).toLinearMap.graph (A⁻¹ * (A * B) * 1⁻¹).toLinearMap.graph
        (A⁻¹ * (A * B * C) * 1⁻¹).toLinearMap.graph = _
    simp only [inv_one, mul_one, inv_mul_cancel, inv_mul_cancel_left,
      show A⁻¹ * (A * B * C) = B * C by rw [mul_assoc, inv_mul_cancel_left],
      LinearEquiv.coe_toLinearMap_one]
  have h2 := ω.meyerCocycle_eq_maslovTripleIndex_shift (B := C) hAB
  have h3 := ω.meyerCocycle_eq_maslovTripleIndex_shift (B := B * C) hA
  have h4 := ω.meyerCocycle_eq_maslovTripleIndex_shift (B := B) hA
  rw [← mul_assoc] at h3
  change (ω.twistedProd ω).maslovTripleIndex
      A.toLinearMap.graph (A * B).toLinearMap.graph (A * B * C).toLinearMap.graph -
    (ω.twistedProd ω).maslovTripleIndex
      (LinearMap.id : V →ₗ[ℝ] V).graph (A * B).toLinearMap.graph (A * B * C).toLinearMap.graph +
    (ω.twistedProd ω).maslovTripleIndex
      (LinearMap.id : V →ₗ[ℝ] V).graph A.toLinearMap.graph (A * B * C).toLinearMap.graph -
    (ω.twistedProd ω).maslovTripleIndex
      (LinearMap.id : V →ₗ[ℝ] V).graph A.toLinearMap.graph (A * B).toLinearMap.graph = 0 at hcoc
  linarith

/-- Product-inverse identity `τ_ω(A * B, B⁻¹) = -τ_ω(A, B)`. -/
theorem meyerCocycle_mul_inv_self (ω : SymplecticForm V) {A B : V ≃ₗ[ℝ] V}
    (hA : IsSymplectomorphism ω ω A) (hB : IsSymplectomorphism ω ω B) :
    ω.meyerCocycle (A * B) B⁻¹ = -ω.meyerCocycle A B := by
  have h := ω.meyerCocycle_cocycle (C := B⁻¹) hA hB hB.symm
  simp only [mul_inv_cancel, meyerCocycle_one_right, meyerCocycle_self_inv, add_zero] at h
  omega

/-- Product-inverse identity `τ_ω(A * B, A⁻¹) = -τ_ω(A, B)`. -/
theorem meyerCocycle_mul_inv_right (ω : SymplecticForm V) {A B : V ≃ₗ[ℝ] V}
    (hA : IsSymplectomorphism ω ω A) (hB : IsSymplectomorphism ω ω B) :
    ω.meyerCocycle (A * B) A⁻¹ = -ω.meyerCocycle A B := by
  have hconj := ω.meyerCocycle_conj (A := A * B) (B := A⁻¹) (C := A⁻¹) hA.symm
  have h1 : A⁻¹ * (A * B) * A⁻¹⁻¹ = B * A := by simp
  have h2 : A⁻¹ * A⁻¹ * A⁻¹⁻¹ = A⁻¹ := by simp
  rw [h1, h2] at hconj
  rw [← hconj, ω.meyerCocycle_mul_inv_self hB hA, ω.meyerCocycle_comm]

/-- **Cyclic symmetry on a pair of pants**: if `A * B * C = 1`, then `τ_ω(A, B) = τ_ω(B, C)`. -/
theorem meyerCocycle_cyclic (ω : SymplecticForm V) {A B C : V ≃ₗ[ℝ] V}
    (hA : IsSymplectomorphism ω ω A) (hB : IsSymplectomorphism ω ω B) (hABC : A * B * C = 1) :
    ω.meyerCocycle A B = ω.meyerCocycle B C := by
  rw [eq_inv_of_mul_eq_one_right hABC, ← neg_neg (ω.meyerCocycle B (A * B)⁻¹),
    ← ω.meyerCocycle_inv, inv_inv, ω.meyerCocycle_comm B⁻¹ (A * B),
    ω.meyerCocycle_mul_inv_self hA hB, neg_neg]

/-- **Dimension bound**: `|τ_ω(A, B)| ≤ finrank ℝ V` for any symplectomorphisms `A, B` of `ω`. -/
theorem abs_meyerCocycle_le (ω : SymplecticForm V) {A B : V ≃ₗ[ℝ] V}
    (hA : IsSymplectomorphism ω ω A) (hB : IsSymplectomorphism ω ω B) :
    |ω.meyerCocycle A B| ≤ finrank ℝ V := by
  rw [ω.meyerCocycle_eq_maslovTripleIndex A B]
  have hdim : finrank ℝ (V × V) = 2 * finrank ℝ V := by rw [Module.finrank_prod, two_mul]
  exact (ω.twistedProd ω).abs_maslovTripleIndex_le_of_finrank_eq_two_mul hdim
    hA.symm.isLagrangian_graph ω.isLagrangian_diagonal hB.isLagrangian_graph

end MaslovAndCocycle

section GramMatrix

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Gram-matrix evaluation on a spanning family**: if `v : ι → ω.meyerSubspace A B` spans
`ω.meyerSubspace A B`, then `τ_ω(A, B)` equals the signature of the Gram matrix
`G_{i, j} = ω.meyerBilin A B (v i) (v j)`. -/
theorem meyerCocycle_eq_matrix_signature_of_span (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V)
    {ι : Type*} [Fintype ι] (v : ι → ω.meyerSubspace A B)
    (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    ω.meyerCocycle A B =
      Matrix.signature (Matrix.of fun i j ↦ ω.meyerBilin A B (v i) (v j)) := by
  classical
  let G : Matrix ι ι ℝ := Matrix.of fun i j ↦ ω.meyerBilin A B (v i) (v j)
  let f : (ι → ℝ) →ₗ[ℝ] ω.meyerSubspace A B := Fintype.linearCombination ℝ v
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv]
  have hQ (c : ι → ℝ) : ω.meyerForm A B (f c) = G.toQuadraticForm' c := by
    rw [Matrix.toQuadraticForm'_apply, meyerForm_def, LinearMap.BilinMap.toQuadraticMap_apply]
    simp only [f, Fintype.linearCombination_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, G,
      Matrix.of_apply]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [meyerCocycle_def, Matrix.signature_def, ← QuadraticForm.signature_def]
  exact (QuadraticForm.signature_eq_of_comp_surjective f hf hQ).symm

/-- **Gram-matrix evaluation via a surjection**: if `f : (ι → ℝ) →ₗ[ℝ] ω.meyerSubspace A B` is
surjective, then `τ_ω(A, B)` equals the signature of
`G_{i, j} = ω.meyerBilin A B (f (Pi.single i 1)) (f (Pi.single j 1))`. -/
theorem meyerCocycle_eq_matrix_signature (ω : SymplecticForm V) (A B : V ≃ₗ[ℝ] V)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) →ₗ[ℝ] ω.meyerSubspace A B)
    (hf : Function.Surjective f) :
    ω.meyerCocycle A B =
      Matrix.signature (Matrix.of fun i j ↦
        ω.meyerBilin A B (f (Pi.single i 1)) (f (Pi.single j 1))) := by
  refine ω.meyerCocycle_eq_matrix_signature_of_span A B (fun i ↦ f (Pi.single i 1)) ?_
  rw [eq_top_iff]; intro u _; obtain ⟨c, rfl⟩ := hf u
  rw [show c = ∑ i : ι, c i • Pi.single i (1 : ℝ) from pi_eq_sum_univ' c, map_sum]
  exact Submodule.sum_mem _ fun i _ ↦ by
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end GramMatrix

end TauCeti.SymplecticForm

namespace Matrix.symplecticGroup

private lemma toLinearMap₂'_J_isAlt (l : Type*) [Fintype l] [DecidableEq l] :
    (Matrix.toLinearMap₂' ℝ (Matrix.J l ℝ) : LinearMap.BilinForm ℝ (l ⊕ l → ℝ)).IsAlt := fun u ↦ by
  have h1 : u ⬝ᵥ Matrix.J l ℝ *ᵥ u = (Matrix.J l ℝ)ᵀ *ᵥ u ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [Matrix.toLinearMap₂'_apply']
  rw [Matrix.J_transpose, Matrix.neg_mulVec, neg_dotProduct,
    dotProduct_comm (Matrix.J l ℝ *ᵥ u)] at h1
  linarith

/-- The standard symplectic form on `l ⊕ l → ℝ` defined by the canonical skew-symmetric matrix
`Matrix.J l ℝ`: `(u, v) ↦ u ⬝ᵥ (Matrix.J l ℝ *ᵥ v)`. -/
def stdSymplecticForm (l : Type*) [Fintype l] [DecidableEq l] :
    TauCeti.SymplecticForm (l ⊕ l → ℝ) where
  toBilinForm := Matrix.toLinearMap₂' ℝ (Matrix.J l ℝ)
  isAlt := toLinearMap₂'_J_isAlt l
  nondegenerate := by
    refine (toLinearMap₂'_J_isAlt l).isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦ ?_
    have h0 := hu (Matrix.J l ℝ *ᵥ u)
    rw [Matrix.toLinearMap₂'_apply', Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec,
      Matrix.one_mulVec, dotProduct_neg, neg_eq_zero] at h0
    funext i
    exact mul_self_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (u j)).mp
        h0 i (Finset.mem_univ i)

/-- Defining formula for `Matrix.symplecticGroup.stdSymplecticForm`. -/
theorem stdSymplecticForm_def (l : Type*) [Fintype l] [DecidableEq l] :
    (stdSymplecticForm l).toBilinForm = Matrix.toLinearMap₂' ℝ (Matrix.J l ℝ) := by rfl

section MatrixSpecialization

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- Evaluation of `Matrix.symplecticGroup.stdSymplecticForm` on two vectors in `l ⊕ l → ℝ`. -/
@[simp, grind =]
theorem stdSymplecticForm_apply (u v : l ⊕ l → ℝ) :
    stdSymplecticForm l u v = u ⬝ᵥ Matrix.J l ℝ *ᵥ v :=
  Matrix.toLinearMap₂'_apply' (Matrix.J l ℝ) u v

/-- The linear automorphism of `l ⊕ l → ℝ` induced by left multiplication by `A`. -/
def toLinearEquiv (A : Matrix.symplecticGroup l ℝ) : (l ⊕ l → ℝ) ≃ₗ[ℝ] (l ⊕ l → ℝ) where
  toLinearMap := (A : Matrix (l ⊕ l) (l ⊕ l) ℝ).mulVecLin
  invFun := (↑A⁻¹ : Matrix (l ⊕ l) (l ⊕ l) ℝ).mulVecLin
  left_inv v := by
    change (↑A⁻¹ : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ ((A : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec,
      show (↑A⁻¹ : Matrix (l ⊕ l) (l ⊕ l) ℝ) * (A : Matrix (l ⊕ l) (l ⊕ l) ℝ) = 1 from
        congrArg Subtype.val (inv_mul_cancel A), Matrix.one_mulVec]
  right_inv v := by
    change (A : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ ((↑A⁻¹ : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec,
      show (A : Matrix (l ⊕ l) (l ⊕ l) ℝ) * (↑A⁻¹ : Matrix (l ⊕ l) (l ⊕ l) ℝ) = 1 from
        congrArg Subtype.val (mul_inv_cancel A), Matrix.one_mulVec]

/-- Applying `toLinearEquiv A` multiplies a vector on the left by `A`. -/
@[simp, grind =]
theorem toLinearEquiv_apply (A : Matrix.symplecticGroup l ℝ) (v : l ⊕ l → ℝ) :
    toLinearEquiv A v = (A : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ v := by rfl

/-- Applying `(toLinearEquiv A).symm` multiplies a vector on the left by `A⁻¹`. -/
@[simp, grind =]
theorem toLinearEquiv_symm_apply (A : Matrix.symplecticGroup l ℝ) (v : l ⊕ l → ℝ) :
    (toLinearEquiv A).symm v = (↑A⁻¹ : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ v := by rfl

/-- `toLinearEquiv` sends `1` to `1`. -/
@[simp, grind =]
theorem toLinearEquiv_one : toLinearEquiv (1 : Matrix.symplecticGroup l ℝ) = 1 := by
  ext v; simp

/-- `toLinearEquiv` preserves multiplication. -/
@[simp, grind =]
theorem toLinearEquiv_mul (A B : Matrix.symplecticGroup l ℝ) :
    toLinearEquiv (A * B) = toLinearEquiv A * toLinearEquiv B :=
  LinearEquiv.ext fun v ↦ (Matrix.mulVec_mulVec v A.val B.val).symm

/-- `toLinearEquiv` preserves inversion. -/
@[simp, grind =]
theorem toLinearEquiv_inv (A : Matrix.symplecticGroup l ℝ) :
    toLinearEquiv A⁻¹ = (toLinearEquiv A)⁻¹ := by
  ext v; rfl

/-- Every symplectic matrix `A ∈ Matrix.symplecticGroup l ℝ` acts as a symplectomorphism of
`stdSymplecticForm l`. -/
theorem isSymplectomorphism_toLinearEquiv (A : Matrix.symplecticGroup l ℝ) :
    TauCeti.SymplecticForm.IsSymplectomorphism (stdSymplecticForm l) (stdSymplecticForm l)
      (toLinearEquiv A) :=
  TauCeti.SymplecticForm.isSymplectomorphism_iff.mpr fun u v ↦ by
    simp only [stdSymplecticForm_apply, toLinearEquiv_apply]
    nth_rw 1 [← Matrix.transpose_transpose (A : Matrix (l ⊕ l) (l ⊕ l) ℝ)]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, SymplecticGroup.mem_iff'.mp A.property]

/-- The **Meyer signature 2-cocycle** `τ(A, B) ∈ ℤ` on `Matrix.symplecticGroup l ℝ`. -/
noncomputable def meyerCocycle (A B : Matrix.symplecticGroup l ℝ) : ℤ :=
  (stdSymplecticForm l).meyerCocycle (toLinearEquiv A) (toLinearEquiv B)

/-- Defining formula for `Matrix.symplecticGroup.meyerCocycle`. -/
theorem meyerCocycle_def (A B : Matrix.symplecticGroup l ℝ) :
    meyerCocycle A B =
      (stdSymplecticForm l).meyerCocycle (toLinearEquiv A) (toLinearEquiv B) := by rfl

/-- **Meyer's 2-cocycle identity** on `Matrix.symplecticGroup l ℝ`. -/
theorem meyerCocycle_cocycle (A B C : Matrix.symplecticGroup l ℝ) :
    meyerCocycle A B + meyerCocycle (A * B) C =
      meyerCocycle A (B * C) + meyerCocycle B C := by
  simp only [meyerCocycle_def, toLinearEquiv_mul]
  exact (stdSymplecticForm l).meyerCocycle_cocycle (isSymplectomorphism_toLinearEquiv A)
    (isSymplectomorphism_toLinearEquiv B) (isSymplectomorphism_toLinearEquiv C)

/-- **Commutativity** of Meyer's cocycle on `Matrix.symplecticGroup l ℝ`. -/
theorem meyerCocycle_comm (A B : Matrix.symplecticGroup l ℝ) :
    meyerCocycle A B = meyerCocycle B A :=
  (stdSymplecticForm l).meyerCocycle_comm (toLinearEquiv A) (toLinearEquiv B)

/-- `meyerCocycle` vanishes when the left matrix is `1`. -/
@[simp, grind =]
theorem meyerCocycle_one_left (B : Matrix.symplecticGroup l ℝ) :
    meyerCocycle (1 : Matrix.symplecticGroup l ℝ) B = 0 := by simp [meyerCocycle_def]

/-- `meyerCocycle` vanishes when the right matrix is `1`. -/
@[simp, grind =]
theorem meyerCocycle_one_right (A : Matrix.symplecticGroup l ℝ) :
    meyerCocycle A 1 = 0 := by simp [meyerCocycle_def]

/-- `meyerCocycle` vanishes on `(A, A⁻¹)`. -/
@[simp, grind =]
theorem meyerCocycle_self_inv (A : Matrix.symplecticGroup l ℝ) :
    meyerCocycle A A⁻¹ = 0 := by simp [meyerCocycle_def]

/-- `meyerCocycle` vanishes on `(A⁻¹, A)`. -/
@[simp, grind =]
theorem meyerCocycle_inv_self (A : Matrix.symplecticGroup l ℝ) :
    meyerCocycle A⁻¹ A = 0 := by simp [meyerCocycle_def]

/-- **Inversion skew-symmetry** on `Matrix.symplecticGroup l ℝ`. -/
@[simp, grind =]
theorem meyerCocycle_inv (A B : Matrix.symplecticGroup l ℝ) :
    meyerCocycle A⁻¹ B⁻¹ = -meyerCocycle A B := by simp [meyerCocycle_def]

/-- **Conjugation invariance** on `Matrix.symplecticGroup l ℝ`. -/
theorem meyerCocycle_conj (A B C : Matrix.symplecticGroup l ℝ) :
    meyerCocycle (C * A * C⁻¹) (C * B * C⁻¹) = meyerCocycle A B := by
  simp only [meyerCocycle_def, toLinearEquiv_mul, toLinearEquiv_inv]
  exact (stdSymplecticForm l).meyerCocycle_conj (isSymplectomorphism_toLinearEquiv C)

/-- Product-inverse identity `τ(A * B, B⁻¹) = -τ(A, B)` on `Matrix.symplecticGroup l ℝ`. -/
theorem meyerCocycle_mul_inv_self (A B : Matrix.symplecticGroup l ℝ) :
    meyerCocycle (A * B) B⁻¹ = -meyerCocycle A B := by
  simp only [meyerCocycle_def, toLinearEquiv_mul, toLinearEquiv_inv]
  exact (stdSymplecticForm l).meyerCocycle_mul_inv_self
    (isSymplectomorphism_toLinearEquiv A) (isSymplectomorphism_toLinearEquiv B)

/-- Product-inverse identity `τ(A * B, A⁻¹) = -τ(A, B)` on `Matrix.symplecticGroup l ℝ`. -/
theorem meyerCocycle_mul_inv_right (A B : Matrix.symplecticGroup l ℝ) :
    meyerCocycle (A * B) A⁻¹ = -meyerCocycle A B := by
  simp only [meyerCocycle_def, toLinearEquiv_mul, toLinearEquiv_inv]
  exact (stdSymplecticForm l).meyerCocycle_mul_inv_right
    (isSymplectomorphism_toLinearEquiv A) (isSymplectomorphism_toLinearEquiv B)

/-- **Cyclic symmetry** on `Matrix.symplecticGroup l ℝ`: if `A * B * C = 1`, then
`τ(A, B) = τ(B, C)`. -/
theorem meyerCocycle_cyclic {A B C : Matrix.symplecticGroup l ℝ} (hABC : A * B * C = 1) :
    meyerCocycle A B = meyerCocycle B C := by
  simp only [meyerCocycle_def]
  exact (stdSymplecticForm l).meyerCocycle_cyclic (isSymplectomorphism_toLinearEquiv A)
    (isSymplectomorphism_toLinearEquiv B)
    (by rw [← toLinearEquiv_mul, ← toLinearEquiv_mul, hABC, toLinearEquiv_one])

/-- **Sharp dimension bound** on `Matrix.symplecticGroup l ℝ`:
`|τ(A, B)| ≤ 2 * Fintype.card l`. -/
theorem abs_meyerCocycle_le (A B : Matrix.symplecticGroup l ℝ) :
    |meyerCocycle A B| ≤ 2 * Fintype.card l := by
  have h := (stdSymplecticForm l).abs_meyerCocycle_le
    (isSymplectomorphism_toLinearEquiv A) (isSymplectomorphism_toLinearEquiv B)
  rw [Module.finrank_pi, Fintype.card_sum, ← two_mul] at h
  simpa [meyerCocycle_def] using h

/-- **Concrete Gram-matrix evaluation** for `Matrix.symplecticGroup l ℝ`. -/
theorem meyerCocycle_eq_signature_of_span (A B : Matrix.symplecticGroup l ℝ)
    {ι : Type*} [Fintype ι] (x y : ι → (l ⊕ l → ℝ))
    (hmem : ∀ i, (x i - (↑A⁻¹ : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ x i) +
      (y i - (B : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ y i) = 0)
    (hspan : ∀ u v : l ⊕ l → ℝ, (u - (↑A⁻¹ : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ u) +
      (v - (B : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ v) = 0 →
      ∃ c : ι → ℝ, ∑ i, c i • x i = u ∧ ∑ i, c i • y i = v) :
    meyerCocycle A B = Matrix.signature (Matrix.of fun i j ↦
      (x i + y i) ⬝ᵥ Matrix.J l ℝ *ᵥ (y j - (B : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ y j)) := by
  let v : ι → (stdSymplecticForm l).meyerSubspace (toLinearEquiv A) (toLinearEquiv B) :=
    fun i ↦ ⟨(x i, y i), ((stdSymplecticForm l).mem_meyerSubspace_iff _ _ _).mpr (hmem i)⟩
  have hv : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨⟨u, w⟩, huw⟩ _
    obtain ⟨c, hcx, hcy⟩ := hspan u w (((stdSymplecticForm l).mem_meyerSubspace_iff _ _ _).mp huw)
    have heq : (⟨(u, w), huw⟩ :
        (stdSymplecticForm l).meyerSubspace (toLinearEquiv A) (toLinearEquiv B)) =
        ∑ i, c i • v i := Subtype.ext <| by
      rw [Submodule.coe_sum]
      exact Prod.ext (by simpa [v, Prod.fst_sum] using hcx.symm)
        (by simpa [v, Prod.snd_sum] using hcy.symm)
    rw [heq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  simpa [meyerCocycle_def, v] using (stdSymplecticForm l).meyerCocycle_eq_matrix_signature_of_span
    (toLinearEquiv A) (toLinearEquiv B) v hv

end MatrixSpecialization

/-- **Sharp upper-bound witness**: for any finite `l`, `τ(J, J) = 2 * Fintype.card l`. -/
theorem meyerCocycle_symJ_self (l : Type*) [Fintype l] [DecidableEq l] :
    meyerCocycle (SymplecticGroup.symJ l ℝ) (SymplecticGroup.symJ l ℝ) = 2 * Fintype.card l := by
  have hinv : (↑(SymplecticGroup.symJ l ℝ)⁻¹ : Matrix (l ⊕ l) (l ⊕ l) ℝ) = -Matrix.J l ℝ := by
    rw [SymplecticGroup.coe_inv', SymplecticGroup.coe_J, Matrix.J_inv]
  have h1mJ : (1 - Matrix.J l ℝ) * Matrix.J l ℝ = Matrix.J l ℝ + 1 := by
    rw [sub_mul, one_mul, Matrix.J_squared, sub_neg_eq_add]
  have hspec := meyerCocycle_eq_signature_of_span (SymplecticGroup.symJ l ℝ)
    (SymplecticGroup.symJ l ℝ) (ι := l ⊕ l) (fun i ↦ Matrix.J l ℝ *ᵥ Pi.single i (1 : ℝ))
    (fun i ↦ Pi.single i (1 : ℝ))
    (fun i ↦ by
      rw [hinv, SymplecticGroup.coe_J, Matrix.neg_mulVec, sub_neg_eq_add, Matrix.mulVec_mulVec,
        Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec]; abel)
    (fun u v huv ↦ by
      rw [hinv, SymplecticGroup.coe_J, Matrix.neg_mulVec, sub_neg_eq_add] at huv
      have hu : u = Matrix.J l ℝ *ᵥ v := by
        have hmul := congrArg (fun w ↦ (1 - Matrix.J l ℝ) *ᵥ w) huv
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_mulVec, h1mJ, Matrix.add_mulVec, Matrix.mulVec_zero] at hmul
        have h2 : (2 : ℝ) • (u - Matrix.J l ℝ *ᵥ v) = 0 := by
          calc (2 : ℝ) • (u - Matrix.J l ℝ *ᵥ v)
              = (u - Matrix.J l ℝ *ᵥ u + (Matrix.J l ℝ *ᵥ u + u)) +
                  (v - Matrix.J l ℝ *ᵥ v - (Matrix.J l ℝ *ᵥ v + v)) := by module
            _ = 0 := hmul
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
      refine ⟨v, ?_, (pi_eq_sum_univ' v).symm⟩
      simp_rw [← Matrix.mulVec_smul]; rw [← Matrix.mulVec_sum, ← pi_eq_sum_univ' v, hu])
  have hgram : (Matrix.of fun i j : l ⊕ l ↦
      (Matrix.J l ℝ *ᵥ Pi.single i (1 : ℝ) + Pi.single i (1 : ℝ)) ⬝ᵥ Matrix.J l ℝ *ᵥ
        (Pi.single j (1 : ℝ) -
          (SymplecticGroup.symJ l ℝ : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ Pi.single j (1 : ℝ))) =
      Matrix.diagonal (fun _ : l ⊕ l ↦ (2 : ℝ)) := by
    ext i j; simp only [Matrix.of_apply, SymplecticGroup.coe_J, Matrix.diagonal_apply]
    have hL : Matrix.J l ℝ *ᵥ Pi.single i (1 : ℝ) + Pi.single i (1 : ℝ) =
        (1 + Matrix.J l ℝ) *ᵥ Pi.single i (1 : ℝ) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_comm]
    have hR : Matrix.J l ℝ *ᵥ (Pi.single j (1 : ℝ) - Matrix.J l ℝ *ᵥ Pi.single j (1 : ℝ)) =
        (Matrix.J l ℝ + 1) *ᵥ Pi.single j (1 : ℝ) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec,
        Matrix.one_mulVec, sub_neg_eq_add, Matrix.add_mulVec, Matrix.one_mulVec]
    rw [hL, hR, ← Matrix.transpose_transpose (1 + Matrix.J l ℝ), Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.J_transpose,
      show (1 + -Matrix.J l ℝ) * (Matrix.J l ℝ + 1) = (2 : ℝ) • (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ) by
        rw [add_mul, mul_add, mul_add, one_mul, mul_one, Matrix.neg_mul, Matrix.neg_mul, mul_one,
          Matrix.J_squared, neg_neg, two_smul]; abel,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_single, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [hspec, hgram, Matrix.signature_diagonal]
  simp only [show (0 : ℝ) < 2 by norm_num, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_sum, nsmul_eq_mul, mul_one, Nat.cast_add, two_mul]

/-- **Sharp lower-bound witness**: `τ(J⁻¹, J⁻¹) = -(2 * Fintype.card l)`. -/
theorem meyerCocycle_symJ_inv_self (l : Type*) [Fintype l] [DecidableEq l] :
    meyerCocycle (SymplecticGroup.symJ l ℝ)⁻¹ (SymplecticGroup.symJ l ℝ)⁻¹ =
      -(2 * Fintype.card l) := by
  rw [meyerCocycle_inv, meyerCocycle_symJ_self]

/-- The canonical unit symplectic shear `fromBlocks 1 1 0 1` in `Matrix.symplecticGroup l ℝ`. -/
def unitShear (l : Type*) [Fintype l] [DecidableEq l] : Matrix.symplecticGroup l ℝ :=
  ⟨Matrix.fromBlocks (1 : Matrix l l ℝ) 1 0 1,
    SymplecticGroup.fromBlocks_mem_iff.mpr ⟨by simp, by simp, by simp⟩⟩

/-- **Unit shear evaluation**: `τ(unitShear l, unitShear l) = -Fintype.card l`, showing in
particular that odd values (`-1` when `l = Fin 1`) are attained. -/
theorem meyerCocycle_unitShear_self (l : Type*) [Fintype l] [DecidableEq l] :
    meyerCocycle (unitShear l) (unitShear l) = -(Fintype.card l : ℤ) := by
  have hT : (unitShear l : Matrix (l ⊕ l) (l ⊕ l) ℝ) = Matrix.fromBlocks 1 1 0 1 := rfl
  have hTinv : (↑(unitShear l)⁻¹ : Matrix (l ⊕ l) (l ⊕ l) ℝ) = Matrix.fromBlocks 1 (-1) 0 1 := by
    have hmul : Matrix.fromBlocks (1 : Matrix l l ℝ) (-1) 0 (1 : Matrix l l ℝ) *
        Matrix.fromBlocks (1 : Matrix l l ℝ) 1 0 (1 : Matrix l l ℝ) = 1 := by
      rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
    have h : Matrix.fromBlocks (1 : Matrix l l ℝ) (-1) 0 (1 : Matrix l l ℝ) *
        ((unitShear l : Matrix (l ⊕ l) (l ⊕ l) ℝ) *
          (↑(unitShear l)⁻¹ : Matrix (l ⊕ l) (l ⊕ l) ℝ)) =
        Matrix.fromBlocks (1 : Matrix l l ℝ) (-1) 0 (1 : Matrix l l ℝ) * 1 :=
      congrArg (fun M ↦ Matrix.fromBlocks (1 : Matrix l l ℝ) (-1) 0 (1 : Matrix l l ℝ) * M)
        (congrArg Subtype.val (mul_inv_cancel (unitShear l)))
    rw [hT, ← Matrix.mul_assoc, hmul, one_mul, mul_one] at h; exact h
  have hsubT (w : l ⊕ l → ℝ) :
      w - (unitShear l : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ w = Sum.elim (-(w ∘ Sum.inr)) 0 := by
    rw [hT]; conv_lhs => rw [← Sum.elim_comp_inl_inr w]
    rw [Matrix.fromBlocks_mulVec]; ext (a | a) <;> simp
  have hsubTinv (w : l ⊕ l → ℝ) :
      w - (↑(unitShear l)⁻¹ : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ w = Sum.elim (w ∘ Sum.inr) 0 := by
    rw [hTinv]; conv_lhs => rw [← Sum.elim_comp_inl_inr w]
    rw [Matrix.fromBlocks_mulVec]; ext (a | a) <;> simp [Matrix.neg_mulVec]
  let x : (l ⊕ l) ⊕ l → (l ⊕ l → ℝ) :=
    Sum.elim (Sum.elim (fun a ↦ Pi.single (Sum.inl a) 1) (fun _ ↦ 0))
      (fun a ↦ Pi.single (Sum.inr a) 1)
  let y : (l ⊕ l) ⊕ l → (l ⊕ l → ℝ) :=
    Sum.elim (Sum.elim (fun _ ↦ 0) (fun a ↦ Pi.single (Sum.inl a) 1))
      (fun a ↦ Pi.single (Sum.inr a) 1)
  have hspec := meyerCocycle_eq_signature_of_span (unitShear l) (unitShear l) x y
    (fun i ↦ by rw [hsubTinv, hsubT]; rcases i with (a | a) | a <;> ext (b | b) <;>
      simp [x, y, Pi.single_apply])
    (fun u v huv ↦ by
      rw [hsubTinv, hsubT] at huv
      have hsr : ∀ a, u (Sum.inr a) = v (Sum.inr a) := fun a ↦ by
        have h := congrFun huv (Sum.inl a)
        simp only [Pi.add_apply, Sum.elim_inl, Function.comp_apply, Pi.neg_apply,
          Pi.zero_apply] at h
        linarith
      refine ⟨Sum.elim (Sum.elim (u ∘ Sum.inl) (v ∘ Sum.inl)) (u ∘ Sum.inr), ?_, ?_⟩
      · ext (b | b) <;> simp [x, Fintype.sum_sum_type, Pi.single_apply]
      · ext (b | b) <;> simp [y, Fintype.sum_sum_type, Pi.single_apply, hsr])
  have hgram : (Matrix.of fun i j : (l ⊕ l) ⊕ l ↦ (x i + y i) ⬝ᵥ Matrix.J l ℝ *ᵥ
      (y j - (unitShear l : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ y j)) =
      Matrix.diagonal (Sum.elim (fun _ : l ⊕ l ↦ (0 : ℝ)) (fun _ : l ↦ (-2 : ℝ))) := by
    ext i j; rw [Matrix.of_apply, hsubT, Matrix.diagonal_apply]
    rcases j with (b | b) | b
    · have h0 : Sum.elim (-(y (Sum.inl (Sum.inl b)) ∘ Sum.inr)) (0 : l → ℝ) = 0 := by
        ext (c | c) <;> simp [y]
      rw [h0, Matrix.mulVec_zero, dotProduct_zero]; rcases i with (a | a) | a <;> simp
    · have h0 : Sum.elim (-(y (Sum.inl (Sum.inr b)) ∘ Sum.inr)) (0 : l → ℝ) = 0 := by
        ext (c | c) <;> simp [y]
      rw [h0, Matrix.mulVec_zero, dotProduct_zero]; rcases i with (a | a) | a <;> simp
    · have hJv : Matrix.J l ℝ *ᵥ Sum.elim (-(y (Sum.inr b) ∘ Sum.inr)) (0 : l → ℝ) =
          -Pi.single (Sum.inr b) (1 : ℝ) := by
        rw [Matrix.J, Matrix.fromBlocks_mulVec]; ext (c | c) <;> simp [y, Pi.single_apply]
      rw [hJv, dotProduct_neg, dotProduct_single]
      rcases i with (a | a) | a
      · simp [x, y]
      · simp [x, y]
      · by_cases hab : a = b
        · subst hab; simp [x, y]; norm_num
        · simp [x, y, hab, Ne.symm hab]
  rw [hspec, hgram, Matrix.signature_diagonal]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, lt_self_iff_false, ↓reduceIte,
    Finset.sum_const_zero, zero_add, show ¬((0 : ℝ) < -2) by norm_num,
    show (-2 : ℝ) < 0 by norm_num, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg,
    mul_one]

end Matrix.symplecticGroup
