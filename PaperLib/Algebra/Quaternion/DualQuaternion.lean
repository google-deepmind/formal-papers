module

public import PaperLib.Algebra.DualNumber.Basic
public import PaperLib.Algebra.Quaternion.Basic
public import Mathlib.Algebra.DualQuaternion

/-!
# Dual Quaternion Algebras, Klein-Four Involutions, and Study's Quadric

This module develops three-parameter and two-parameter dual quaternion algebras over a commutative
ring `R`, building on `Mathlib.Algebra.DualQuaternion`, `PaperLib.Algebra.Quaternion.Basic`, and
`PaperLib.Algebra.DualNumber.Basic`:

1. **Dual quaternion equivalences**: `QuaternionAlgebra.dualNumberEquiv`
   (`ℍ[R[ε],inl c₁,inl c₂,inl c₃] ≃ₐ[R] ℍ[R,c₁,c₂,c₃][ε]`),
   `QuaternionAlgebra.dualNumberEquivTwoParams` on `ℍ[R[ε],inl a,0,inl b]`, and agreement with
   `Quaternion.dualNumberEquiv` at `(-1, 0, -1)`.
2. **Klein four-group of involutions**: `QuaternionAlgebra.dualConj`,
   `QuaternionAlgebra.screwConj`, `QuaternionAlgebra.screwStar`,
   `QuaternionAlgebra.screwStarLinearEquiv`, `QuaternionAlgebra.screwStarTwoParams`, and the
   Klein-four homomorphism `QuaternionAlgebra.kleinFourHom` (injective when `(2 : R) ≠ 0`).
3. **Dual reduced trace and norm, invertibility, and Study's quadric**: dual-number expansions of
   `reducedTrace` and `normForm`, invertibility criteria and explicit unit inverse
   `p⁻¹ - ε p⁻¹ d p⁻¹` (`QuaternionAlgebra.fst_dualNumberEquiv_val_inv`,
   `QuaternionAlgebra.snd_dualNumberEquiv_val_inv`), and Study's quadric on
   `ℍ[R[ε],inl c₁,inl c₂,inl c₃]`, `ℍ[R[ε],inl a,0,inl b]`, and `ℍ[R[ε]]`.

Rigid-body screw actions and the semidirect-product isomorphism on unit dual quaternions are
developed in `PaperLib.Algebra.Quaternion.RigidScrew`.

## Main declarations

- `QuaternionAlgebra.dualNumberEquiv`, `QuaternionAlgebra.dualNumberEquivTwoParams`,
  `QuaternionAlgebra.dualNumberEquiv_neg_one_zero_neg_one`.
- `QuaternionAlgebra.dualConj`, `QuaternionAlgebra.screwConj`, `QuaternionAlgebra.screwStar`,
  `QuaternionAlgebra.screwStarLinearEquiv`, `QuaternionAlgebra.screwStarTwoParams`,
  `QuaternionAlgebra.kleinFourHom`, `QuaternionAlgebra.kleinFourHom_injective`.
- `QuaternionAlgebra.fst_reducedTrace_dualNumber`, `QuaternionAlgebra.snd_reducedTrace_dualNumber`,
  `QuaternionAlgebra.fst_normForm_dualNumber`, `QuaternionAlgebra.snd_normForm_dualNumber`,
  `QuaternionAlgebra.isUnit_dualQuaternion_iff_isUnit_fst`,
  `QuaternionAlgebra.isUnit_dualQuaternion_iff`, `QuaternionAlgebra.fstUnit`,
  `QuaternionAlgebra.fst_dualNumberEquiv_val_inv`,
  `QuaternionAlgebra.snd_dualNumberEquiv_val_inv`,
  `QuaternionAlgebra.mem_unitary_dualQuaternion_iff`,
  `QuaternionAlgebra.mem_unitary_dualQuaternionTwoParams_iff`,
  `Quaternion.mem_unitary_dualNumber_iff`,
  `Quaternion.mem_unitary_dualNumber_iff_of_isRegular_two`.
- `Quaternion.unitary_dualNumber_rat_witness`, `Quaternion.not_unitary_dualNumber_int_witness`.

## References

* Johannes Siegele, Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism*,
  arXiv:2307.16546 (2023) (source licensed under CC BY 4.0).
-/

public section

open TrivSqZeroExt DualNumber QuadraticMap MulOpposite Multiplicative
open scoped Quaternion

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R]

/-! ### 1. Three-parameter dual quaternion algebra equivalence -/

section DualNumberEquiv

variable (c₁ c₂ c₃ : R)

/-- Explicit `R`-algebra isomorphism `ℍ[R[ε],inl c₁,inl c₂,inl c₃] ≃ₐ[R] ℍ[R,c₁,c₂,c₃][ε]`. -/
def dualNumberEquiv : ℍ[R[ε],inl c₁,inl c₂,inl c₃] ≃ₐ[R] ℍ[R,c₁,c₂,c₃][ε] where
  toFun q := (⟨q.re.fst, q.imI.fst, q.imJ.fst, q.imK.fst⟩,
    ⟨q.re.snd, q.imI.snd, q.imJ.snd, q.imK.snd⟩)
  invFun d := ⟨(d.fst.re, d.snd.re), (d.fst.imI, d.snd.imI),
    (d.fst.imJ, d.snd.imJ), (d.fst.imK, d.snd.imK)⟩
  map_mul' _ _ := by
    ext1; · rfl
    refine .trans ?_ (DualNumber.snd_mul _ _).symm; dsimp; ext <;> ring
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit forward formula for `QuaternionAlgebra.dualNumberEquiv`. -/
theorem dualNumberEquiv_def (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    dualNumberEquiv c₁ c₂ c₃ q = (⟨q.re.fst, q.imI.fst, q.imJ.fst, q.imK.fst⟩,
      ⟨q.re.snd, q.imI.snd, q.imJ.snd, q.imK.snd⟩) := by rfl

/-- Explicit inverse formula for `QuaternionAlgebra.dualNumberEquiv`. -/
theorem dualNumberEquiv_symm_def (d : ℍ[R,c₁,c₂,c₃][ε]) :
    (dualNumberEquiv c₁ c₂ c₃).symm d = ⟨(d.fst.re, d.snd.re), (d.fst.imI, d.snd.imI),
      (d.fst.imJ, d.snd.imJ), (d.fst.imK, d.snd.imK)⟩ := by rfl

variable {c₁ c₂ c₃}

/-- Primal quaternion component of `QuaternionAlgebra.dualNumberEquiv c₁ c₂ c₃ q`. -/
@[simp, grind =] theorem fst_dualNumberEquiv (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (dualNumberEquiv c₁ c₂ c₃ q).fst = ⟨q.re.fst, q.imI.fst, q.imJ.fst, q.imK.fst⟩ := by rfl

/-- Dual quaternion component of `QuaternionAlgebra.dualNumberEquiv c₁ c₂ c₃ q`. -/
@[simp, grind =] theorem snd_dualNumberEquiv (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (dualNumberEquiv c₁ c₂ c₃ q).snd = ⟨q.re.snd, q.imI.snd, q.imJ.snd, q.imK.snd⟩ := by rfl

/-- Scalar (`re`) dual-number coordinate of `(dualNumberEquiv c₁ c₂ c₃).symm d`. -/
@[simp, grind =] theorem re_dualNumberEquiv_symm (d : ℍ[R,c₁,c₂,c₃][ε]) :
    ((dualNumberEquiv c₁ c₂ c₃).symm d).re = (d.fst.re, d.snd.re) := by rfl

/-- First imaginary (`imI`) dual-number coordinate of `(dualNumberEquiv c₁ c₂ c₃).symm d`. -/
@[simp, grind =] theorem imI_dualNumberEquiv_symm (d : ℍ[R,c₁,c₂,c₃][ε]) :
    ((dualNumberEquiv c₁ c₂ c₃).symm d).imI = (d.fst.imI, d.snd.imI) := by rfl

/-- Second imaginary (`imJ`) dual-number coordinate of `(dualNumberEquiv c₁ c₂ c₃).symm d`. -/
@[simp, grind =] theorem imJ_dualNumberEquiv_symm (d : ℍ[R,c₁,c₂,c₃][ε]) :
    ((dualNumberEquiv c₁ c₂ c₃).symm d).imJ = (d.fst.imJ, d.snd.imJ) := by rfl

/-- Third imaginary (`imK`) dual-number coordinate of `(dualNumberEquiv c₁ c₂ c₃).symm d`. -/
@[simp, grind =] theorem imK_dualNumberEquiv_symm (d : ℍ[R,c₁,c₂,c₃][ε]) :
    ((dualNumberEquiv c₁ c₂ c₃).symm d).imK = (d.fst.imK, d.snd.imK) := by rfl

/-- Action of `QuaternionAlgebra.dualNumberEquiv` on a coerced dual-number scalar `z : R[ε]`. -/
@[simp, grind =] theorem dualNumberEquiv_coe (z : R[ε]) :
    dualNumberEquiv c₁ c₂ c₃ (z : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) =
      (⟨z.fst, 0, 0, 0⟩, ⟨z.snd, 0, 0, 0⟩) := by rfl

/-- Two-parameter specialization `ℍ[R[ε],inl a,0,inl b] ≃ₐ[R] ℍ[R,a,b][ε]`. -/
def dualNumberEquivTwoParams (a b : R) : ℍ[R[ε],inl a,0,inl b] ≃ₐ[R] ℍ[R,a,b][ε] where
  toFun q := (⟨q.re.fst, q.imI.fst, q.imJ.fst, q.imK.fst⟩,
    ⟨q.re.snd, q.imI.snd, q.imJ.snd, q.imK.snd⟩)
  invFun d := ⟨(d.fst.re, d.snd.re), (d.fst.imI, d.snd.imI),
    (d.fst.imJ, d.snd.imJ), (d.fst.imK, d.snd.imK)⟩
  map_mul' _ _ := by
    ext1; · rfl
    refine .trans ?_ (DualNumber.snd_mul _ _).symm; dsimp; ext <;> ring
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit forward formula for `QuaternionAlgebra.dualNumberEquivTwoParams`. -/
theorem dualNumberEquivTwoParams_def (a b : R) (q : ℍ[R[ε],inl a,0,inl b]) :
    dualNumberEquivTwoParams a b q = (⟨q.re.fst, q.imI.fst, q.imJ.fst, q.imK.fst⟩,
      ⟨q.re.snd, q.imI.snd, q.imJ.snd, q.imK.snd⟩) := by rfl

/-- Explicit inverse formula for `QuaternionAlgebra.dualNumberEquivTwoParams`. -/
theorem dualNumberEquivTwoParams_symm_def (a b : R) (d : ℍ[R,a,b][ε]) :
    (dualNumberEquivTwoParams a b).symm d = ⟨(d.fst.re, d.snd.re), (d.fst.imI, d.snd.imI),
      (d.fst.imJ, d.snd.imJ), (d.fst.imK, d.snd.imK)⟩ := by rfl

/-- Primal quaternion component of `QuaternionAlgebra.dualNumberEquivTwoParams a b q`. -/
@[simp, grind =] theorem fst_dualNumberEquivTwoParams {a b : R} (q : ℍ[R[ε],inl a,0,inl b]) :
    (dualNumberEquivTwoParams a b q).fst = ⟨q.re.fst, q.imI.fst, q.imJ.fst, q.imK.fst⟩ := by rfl

/-- Dual quaternion component of `QuaternionAlgebra.dualNumberEquivTwoParams a b q`. -/
@[simp, grind =] theorem snd_dualNumberEquivTwoParams {a b : R} (q : ℍ[R[ε],inl a,0,inl b]) :
    (dualNumberEquivTwoParams a b q).snd = ⟨q.re.snd, q.imI.snd, q.imJ.snd, q.imK.snd⟩ := by rfl

/-- Scalar (`re`) dual-number coordinate of `(dualNumberEquivTwoParams a b).symm d`. -/
@[simp, grind =] theorem re_dualNumberEquivTwoParams_symm {a b : R} (d : ℍ[R,a,b][ε]) :
    ((dualNumberEquivTwoParams a b).symm d).re = (d.fst.re, d.snd.re) := by rfl

/-- First imaginary (`imI`) dual-number coordinate of `(dualNumberEquivTwoParams a b).symm d`. -/
@[simp, grind =] theorem imI_dualNumberEquivTwoParams_symm {a b : R} (d : ℍ[R,a,b][ε]) :
    ((dualNumberEquivTwoParams a b).symm d).imI = (d.fst.imI, d.snd.imI) := by rfl

/-- Second imaginary (`imJ`) dual-number coordinate of `(dualNumberEquivTwoParams a b).symm d`. -/
@[simp, grind =] theorem imJ_dualNumberEquivTwoParams_symm {a b : R} (d : ℍ[R,a,b][ε]) :
    ((dualNumberEquivTwoParams a b).symm d).imJ = (d.fst.imJ, d.snd.imJ) := by rfl

/-- Third imaginary (`imK`) dual-number coordinate of `(dualNumberEquivTwoParams a b).symm d`. -/
@[simp, grind =] theorem imK_dualNumberEquivTwoParams_symm {a b : R} (d : ℍ[R,a,b][ε]) :
    ((dualNumberEquivTwoParams a b).symm d).imK = (d.fst.imK, d.snd.imK) := by rfl

/-- Action of `QuaternionAlgebra.dualNumberEquivTwoParams` on a coerced dual-number scalar. -/
@[simp, grind =] theorem dualNumberEquivTwoParams_coe {a b : R} (z : R[ε]) :
    dualNumberEquivTwoParams a b (z : ℍ[R[ε],inl a,0,inl b]) =
      (⟨z.fst, 0, 0, 0⟩, ⟨z.snd, 0, 0, 0⟩) := by rfl

/-- Agreement with `Quaternion.dualNumberEquiv` at parameters `(-1, 0, -1)`. -/
theorem dualNumberEquiv_neg_one_zero_neg_one :
    (AlgEquiv.cast (R := R) (A := fun c : R[ε] ↦ ℍ[R[ε],c,0,c])
      (i := (-1 : R[ε])) (j := inl (-1 : R)) (by ext <;> simp)).trans
      (dualNumberEquivTwoParams (-1 : R) (-1)) = Quaternion.dualNumberEquiv := by
  have hcast : ∀ {c : R[ε]} (h : (-1 : R[ε]) = c) (q : ℍ[R[ε]]),
      AlgEquiv.cast (R := R) (A := fun c : R[ε] ↦ ℍ[R[ε],c,0,c]) h q =
        ⟨q.re, q.imI, q.imJ, q.imK⟩ := by rintro _ rfl _; rfl
  apply AlgEquiv.ext; intro q; have hc : (-1 : R[ε]) = inl (-1 : R) := by ext <;> simp
  change dualNumberEquivTwoParams (-1 : R) (-1)
      (AlgEquiv.cast (R := R) (A := fun c : R[ε] ↦ ℍ[R[ε],c,0,c]) hc q) =
    Quaternion.dualNumberEquiv q
  rw [hcast]; rfl

end DualNumberEquiv

/-! ### 2. Klein four-group of dual quaternion involutions -/

section Involutions

/-- Quaternion `star` acts as `star` on the primal component of `dualNumberEquiv`. -/
@[grind =] theorem fst_dualNumberEquiv_star {c₁ c₂ c₃ : R}
    (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (dualNumberEquiv c₁ c₂ c₃ (star q)).fst = star (dualNumberEquiv c₁ c₂ c₃ q).fst := by
  ext <;> simp

/-- Quaternion `star` acts as `star` on the dual component of `dualNumberEquiv`. -/
@[grind =] theorem snd_dualNumberEquiv_star {c₁ c₂ c₃ : R}
    (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (dualNumberEquiv c₁ c₂ c₃ (star q)).snd = star (dualNumberEquiv c₁ c₂ c₃ q).snd := by
  ext <;> simp

/-- Quaternion `star` acts as `star` on the primal component of `dualNumberEquivTwoParams`. -/
@[grind =] theorem fst_dualNumberEquivTwoParams_star {a b : R}
    (q : ℍ[R[ε],inl a,0,inl b]) :
    (dualNumberEquivTwoParams a b (star q)).fst = star (dualNumberEquivTwoParams a b q).fst := by
  ext <;> simp

/-- Quaternion `star` acts as `star` on the dual component of `dualNumberEquivTwoParams`. -/
@[grind =] theorem snd_dualNumberEquivTwoParams_star {a b : R}
    (q : ℍ[R[ε],inl a,0,inl b]) :
    (dualNumberEquivTwoParams a b (star q)).snd = star (dualNumberEquivTwoParams a b q).snd := by
  ext <;> simp

/-- Under `(dualNumberEquiv c₁ c₂ c₃).symm`, quaternion `star` acts componentwise on primal and
dual parts. -/
@[simp, grind =] theorem dualNumberEquiv_symm_star_fst_star_snd {c₁ c₂ c₃ : R}
    (d : ℍ[R,c₁,c₂,c₃][ε]) :
    star ((dualNumberEquiv c₁ c₂ c₃).symm d) =
      (dualNumberEquiv c₁ c₂ c₃).symm (inl (star d.fst) + inr (star d.snd)) := by
  apply (dualNumberEquiv c₁ c₂ c₃).injective; ext1
  · rw [fst_dualNumberEquiv_star, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; simp
  · rw [snd_dualNumberEquiv_star, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; simp

variable (c₁ c₂ c₃ : R)

/-- Dual-number conjugation transported to `ℍ[R[ε],inl c₁,inl c₂,inl c₃]` as an `R`-algebra
automorphism, negating `ε` while fixing the primal quaternion part. -/
def dualConj : ℍ[R[ε],inl c₁,inl c₂,inl c₃] ≃ₐ[R] ℍ[R[ε],inl c₁,inl c₂,inl c₃] :=
  (dualNumberEquiv c₁ c₂ c₃).trans
    ((DualNumber.conjAlgEquiv R ℍ[R,c₁,c₂,c₃]).trans (dualNumberEquiv c₁ c₂ c₃).symm)

/-- Explicit definition of `QuaternionAlgebra.dualConj` via `DualNumber.conj`. -/
theorem dualConj_def (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    dualConj c₁ c₂ c₃ q =
      (dualNumberEquiv c₁ c₂ c₃).symm (DualNumber.conj (dualNumberEquiv c₁ c₂ c₃ q)) := by rfl

variable {c₁ c₂ c₃}

/-- `QuaternionAlgebra.dualNumberEquiv` intertwines `dualConj` with `DualNumber.conj`. -/
@[simp, grind =] theorem dualNumberEquiv_dualConj (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    dualNumberEquiv c₁ c₂ c₃ (dualConj c₁ c₂ c₃ q) =
      DualNumber.conj (dualNumberEquiv c₁ c₂ c₃ q) := (dualNumberEquiv c₁ c₂ c₃).apply_symm_apply _

/-- Primal quaternion component of `QuaternionAlgebra.dualConj c₁ c₂ c₃ q`. -/
@[grind =] theorem fst_dualNumberEquiv_dualConj (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (dualNumberEquiv c₁ c₂ c₃ (dualConj c₁ c₂ c₃ q)).fst =
      (dualNumberEquiv c₁ c₂ c₃ q).fst := by simp

/-- Dual quaternion component of `QuaternionAlgebra.dualConj c₁ c₂ c₃ q` is negated. -/
@[grind =] theorem snd_dualNumberEquiv_dualConj (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (dualNumberEquiv c₁ c₂ c₃ (dualConj c₁ c₂ c₃ q)).snd =
      -(dualNumberEquiv c₁ c₂ c₃ q).snd := by simp

/-- Scalar (`re`) dual-number coordinate of `QuaternionAlgebra.dualConj c₁ c₂ c₃ q`. -/
@[simp, grind =] theorem re_dualConj (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (dualConj c₁ c₂ c₃ q).re = DualNumber.conj q.re := by rfl

/-- First imaginary (`imI`) dual-number coordinate of `QuaternionAlgebra.dualConj c₁ c₂ c₃ q`. -/
@[simp, grind =] theorem imI_dualConj (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (dualConj c₁ c₂ c₃ q).imI = DualNumber.conj q.imI := by rfl

/-- Second imaginary (`imJ`) dual-number coordinate of `QuaternionAlgebra.dualConj c₁ c₂ c₃ q`. -/
@[simp, grind =] theorem imJ_dualConj (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (dualConj c₁ c₂ c₃ q).imJ = DualNumber.conj q.imJ := by rfl

/-- Third imaginary (`imK`) dual-number coordinate of `QuaternionAlgebra.dualConj c₁ c₂ c₃ q`. -/
@[simp, grind =] theorem imK_dualConj (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (dualConj c₁ c₂ c₃ q).imK = DualNumber.conj q.imK := by rfl

/-- `QuaternionAlgebra.dualConj` is involutive. -/
@[simp, grind =] theorem dualConj_apply_dualConj (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    dualConj c₁ c₂ c₃ (dualConj c₁ c₂ c₃ q) = q := by
  apply (dualNumberEquiv c₁ c₂ c₃).injective; simp

/-- `QuaternionAlgebra.dualConj` is its own inverse. -/
@[simp, grind =] theorem dualConj_symm (c₁ c₂ c₃ : R) :
    (dualConj c₁ c₂ c₃).symm = dualConj c₁ c₂ c₃ :=
  AlgEquiv.ext fun q ↦ (dualConj c₁ c₂ c₃).symm_apply_eq.mpr (dualConj_apply_dualConj q).symm

/-- Dual conjugation and quaternion `star` commute on `ℍ[R[ε],inl c₁,inl c₂,inl c₃]`. -/
@[simp, grind =] theorem dualConj_star (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    dualConj c₁ c₂ c₃ (star q) = star (dualConj c₁ c₂ c₃ q) := by
  apply (dualNumberEquiv c₁ c₂ c₃).injective; ext1 <;> ext <;> simp; ring

variable (c₁ c₂ c₃)

/-- Screw conjugation packaged as an `R`-algebra equivalence to the opposite algebra. -/
def screwConj : ℍ[R[ε],inl c₁,inl c₂,inl c₃] ≃ₐ[R] ℍ[R[ε],inl c₁,inl c₂,inl c₃]ᵐᵒᵖ :=
  (dualConj c₁ c₂ c₃).trans (starAe.restrictScalars R)

/-- Screw (total) conjugation on `ℍ[R[ε],inl c₁,inl c₂,inl c₃]` (`p + ε d ↦ star p - ε star d`). -/
def screwStar (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) : ℍ[R[ε],inl c₁,inl c₂,inl c₃] :=
  star (dualConj c₁ c₂ c₃ q)

variable {c₁ c₂ c₃}

/-- Forward formula `screwConj c₁ c₂ c₃ q = op (screwStar c₁ c₂ c₃ q)`. -/
@[simp, grind =] theorem screwConj_apply (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    screwConj c₁ c₂ c₃ q = op (screwStar c₁ c₂ c₃ q) := by rfl

/-- Inverse formula `(screwConj c₁ c₂ c₃).symm q = screwStar c₁ c₂ c₃ q.unop`. -/
@[simp, grind =] theorem screwConj_symm_apply (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]ᵐᵒᵖ) :
    (screwConj c₁ c₂ c₃).symm q = screwStar c₁ c₂ c₃ q.unop := by
  change (dualConj c₁ c₂ c₃).symm (star q.unop) = star (dualConj c₁ c₂ c₃ q.unop)
  rw [dualConj_symm, dualConj_star]

/-- `screwStar` equals `star` applied after `dualConj`. -/
theorem screwStar_eq_star_dualConj (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    screwStar c₁ c₂ c₃ q = star (dualConj c₁ c₂ c₃ q) := by rfl

/-- `screwStar` equals `dualConj` applied after `star`. -/
theorem screwStar_eq_dualConj_star (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    screwStar c₁ c₂ c₃ q = dualConj c₁ c₂ c₃ (star q) := (dualConj_star q).symm

/-- Primal quaternion component of `QuaternionAlgebra.screwStar c₁ c₂ c₃ q` is `star p`. -/
@[grind =] theorem fst_dualNumberEquiv_screwStar (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (dualNumberEquiv c₁ c₂ c₃ (screwStar c₁ c₂ c₃ q)).fst =
      star (dualNumberEquiv c₁ c₂ c₃ q).fst := by simp [screwStar_eq_star_dualConj]

/-- Dual quaternion component of `QuaternionAlgebra.screwStar c₁ c₂ c₃ q` is `-star d`. -/
@[grind =] theorem snd_dualNumberEquiv_screwStar (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (dualNumberEquiv c₁ c₂ c₃ (screwStar c₁ c₂ c₃ q)).snd =
      -star (dualNumberEquiv c₁ c₂ c₃ q).snd := by ext <;> simp [screwStar_eq_star_dualConj]; ring

/-- `screwStar` is an involution. -/
@[simp, grind =] theorem screwStar_screwStar (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    screwStar c₁ c₂ c₃ (screwStar c₁ c₂ c₃ q) = q := by
  rw [screwStar_eq_star_dualConj, screwStar_eq_star_dualConj, ← dualConj_star, star_star,
    dualConj_apply_dualConj]

/-- Klein-four relation `star (screwStar q) = dualConj q`. -/
@[simp, grind =] theorem star_screwStar (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    star (screwStar c₁ c₂ c₃ q) = dualConj c₁ c₂ c₃ q := star_star _

/-- Klein-four relation `screwStar (star q) = dualConj q`. -/
@[simp, grind =] theorem screwStar_star (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    screwStar c₁ c₂ c₃ (star q) = dualConj c₁ c₂ c₃ q := by
  rw [screwStar_eq_star_dualConj, dualConj_star, star_star]

/-- Klein-four relation `dualConj (screwStar q) = star q`. -/
@[simp, grind =] theorem dualConj_screwStar (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    dualConj c₁ c₂ c₃ (screwStar c₁ c₂ c₃ q) = star q := by
  rw [screwStar_eq_star_dualConj, ← dualConj_star, dualConj_apply_dualConj]

/-- Klein-four relation `screwStar (dualConj q) = star q`. -/
@[simp, grind =] theorem screwStar_dualConj (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    screwStar c₁ c₂ c₃ (dualConj c₁ c₂ c₃ q) = star q := by
  rw [screwStar_eq_star_dualConj, dualConj_apply_dualConj]

variable (c₁ c₂ c₃) in
/-- Screw conjugation packaged as a self-inverse `R`-linear equivalence. -/
def screwStarLinearEquiv : ℍ[R[ε],inl c₁,inl c₂,inl c₃] ≃ₗ[R] ℍ[R[ε],inl c₁,inl c₂,inl c₃] where
  toFun := screwStar c₁ c₂ c₃
  invFun := screwStar c₁ c₂ c₃
  left_inv := screwStar_screwStar
  right_inv := screwStar_screwStar
  map_add' q₁ q₂ := by
    rw [screwStar_eq_star_dualConj, map_add, star_add (_ : ℍ[R[ε],inl c₁,inl c₂,inl c₃]),
      screwStar_eq_star_dualConj, screwStar_eq_star_dualConj]
  map_smul' r q := by
    rw [RingHom.id_apply, screwStar_eq_star_dualConj, map_smul (dualConj c₁ c₂ c₃) r q,
      star_smul, screwStar_eq_star_dualConj]

/-- Evaluation formula `screwStarLinearEquiv c₁ c₂ c₃ q = screwStar c₁ c₂ c₃ q`. -/
@[simp, grind =] theorem screwStarLinearEquiv_apply (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    screwStarLinearEquiv c₁ c₂ c₃ q = screwStar c₁ c₂ c₃ q := by rfl

/-- `QuaternionAlgebra.screwStarLinearEquiv` is its own inverse. -/
@[simp, grind =] theorem screwStarLinearEquiv_symm (c₁ c₂ c₃ : R) :
    (screwStarLinearEquiv c₁ c₂ c₃).symm = screwStarLinearEquiv c₁ c₂ c₃ := by rfl

/-- `QuaternionAlgebra.screwStar` fixes `1`. -/
@[simp, grind =] theorem screwStar_one :
    screwStar c₁ c₂ c₃ (1 : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) = 1 := by
  rw [screwStar_eq_star_dualConj, map_one, star_one]

/-- `QuaternionAlgebra.screwStar` fixes `0`. -/
@[simp, grind =] theorem screwStar_zero :
    screwStar c₁ c₂ c₃ (0 : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) = 0 :=
  (screwStarLinearEquiv c₁ c₂ c₃).map_zero

/-- `QuaternionAlgebra.screwStar` distributes over addition. -/
@[simp, grind =] theorem screwStar_add (q₁ q₂ : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    screwStar c₁ c₂ c₃ (q₁ + q₂) = screwStar c₁ c₂ c₃ q₁ + screwStar c₁ c₂ c₃ q₂ :=
  (screwStarLinearEquiv c₁ c₂ c₃).map_add q₁ q₂

/-- `QuaternionAlgebra.screwStar` commutes with negation. -/
@[simp, grind =] theorem screwStar_neg (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    screwStar c₁ c₂ c₃ (-q) = -screwStar c₁ c₂ c₃ q := (screwStarLinearEquiv c₁ c₂ c₃).map_neg q

/-- `QuaternionAlgebra.screwStar` distributes over subtraction. -/
@[simp, grind =] theorem screwStar_sub (q₁ q₂ : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    screwStar c₁ c₂ c₃ (q₁ - q₂) = screwStar c₁ c₂ c₃ q₁ - screwStar c₁ c₂ c₃ q₂ :=
  (screwStarLinearEquiv c₁ c₂ c₃).map_sub q₁ q₂

/-- `QuaternionAlgebra.screwStar` commutes with `R`-scalar multiplication. -/
@[simp, grind =] theorem screwStar_smul (r : R) (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    screwStar c₁ c₂ c₃ (r • q) = r • screwStar c₁ c₂ c₃ q :=
  (screwStarLinearEquiv c₁ c₂ c₃).map_smul r q

/-- `screwStar` is anti-multiplicative (`screwStar (q₁ * q₂) = screwStar q₂ * screwStar q₁`). -/
@[simp, grind =] theorem screwStar_mul (q₁ q₂ : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    screwStar c₁ c₂ c₃ (q₁ * q₂) = screwStar c₁ c₂ c₃ q₂ * screwStar c₁ c₂ c₃ q₁ :=
  congrArg unop ((screwConj c₁ c₂ c₃).map_mul q₁ q₂)

/-- Two-parameter specialization of `QuaternionAlgebra.screwStar` on `ℍ[R[ε],inl a,0,inl b]`. -/
def screwStarTwoParams (a b : R) (q : ℍ[R[ε],inl a,0,inl b]) : ℍ[R[ε],inl a,0,inl b] :=
  star ((dualNumberEquivTwoParams a b).symm
    (DualNumber.conj (dualNumberEquivTwoParams a b q)))

/-- Explicit definition of `QuaternionAlgebra.screwStarTwoParams`. -/
theorem screwStarTwoParams_def (a b : R) (q : ℍ[R[ε],inl a,0,inl b]) :
    screwStarTwoParams a b q =
      star ((dualNumberEquivTwoParams a b).symm
        (DualNumber.conj (dualNumberEquivTwoParams a b q))) := by rfl

/-- Primal quaternion component of `QuaternionAlgebra.screwStarTwoParams a b q` is `star p`. -/
@[grind =] theorem fst_dualNumberEquivTwoParams_screwStarTwoParams {a b : R}
    (q : ℍ[R[ε],inl a,0,inl b]) :
    (dualNumberEquivTwoParams a b (screwStarTwoParams a b q)).fst =
      star (dualNumberEquivTwoParams a b q).fst := by
  rw [screwStarTwoParams_def, fst_dualNumberEquivTwoParams_star, AlgEquiv.apply_symm_apply]
  rfl

/-- Dual quaternion component of `QuaternionAlgebra.screwStarTwoParams a b q` is `-star d`. -/
@[grind =] theorem snd_dualNumberEquivTwoParams_screwStarTwoParams {a b : R}
    (q : ℍ[R[ε],inl a,0,inl b]) :
    (dualNumberEquivTwoParams a b (screwStarTwoParams a b q)).snd =
      -star (dualNumberEquivTwoParams a b q).snd := by
  rw [screwStarTwoParams_def, snd_dualNumberEquivTwoParams_star, AlgEquiv.apply_symm_apply]
  ext <;> simp

/-- `QuaternionAlgebra.screwStarTwoParams` fixes `1`. -/
@[simp, grind =] theorem screwStarTwoParams_one {a b : R} :
    screwStarTwoParams a b (1 : ℍ[R[ε],inl a,0,inl b]) = 1 := by
  apply (dualNumberEquivTwoParams a b).injective
  ext1
  · rw [fst_dualNumberEquivTwoParams_screwStarTwoParams, map_one, fst_one, star_one]
  · rw [snd_dualNumberEquivTwoParams_screwStarTwoParams, map_one, snd_one, star_zero, neg_zero]

/-- `QuaternionAlgebra.screwStarTwoParams` is an involution. -/
@[simp, grind =] theorem screwStarTwoParams_screwStarTwoParams {a b : R}
    (q : ℍ[R[ε],inl a,0,inl b]) :
    screwStarTwoParams a b (screwStarTwoParams a b q) = q := by
  apply (dualNumberEquivTwoParams a b).injective
  ext1
  · rw [fst_dualNumberEquivTwoParams_screwStarTwoParams,
      fst_dualNumberEquivTwoParams_screwStarTwoParams, star_star]
  · rw [snd_dualNumberEquivTwoParams_screwStarTwoParams,
      snd_dualNumberEquivTwoParams_screwStarTwoParams, star_neg, star_star, neg_neg]

/-- `QuaternionAlgebra.screwStarTwoParams` is anti-multiplicative. -/
@[simp, grind =] theorem screwStarTwoParams_mul {a b : R}
    (q₁ q₂ : ℍ[R[ε],inl a,0,inl b]) :
    screwStarTwoParams a b (q₁ * q₂) =
      screwStarTwoParams a b q₂ * screwStarTwoParams a b q₁ := by
  apply (dualNumberEquivTwoParams a b).injective
  ext1
  · rw [fst_dualNumberEquivTwoParams_screwStarTwoParams, map_mul, map_mul, fst_mul, fst_mul,
      fst_dualNumberEquivTwoParams_screwStarTwoParams,
      fst_dualNumberEquivTwoParams_screwStarTwoParams, star_mul]
  · rw [snd_dualNumberEquivTwoParams_screwStarTwoParams, map_mul, map_mul, DualNumber.snd_mul,
      DualNumber.snd_mul, fst_dualNumberEquivTwoParams_screwStarTwoParams,
      fst_dualNumberEquivTwoParams_screwStarTwoParams,
      snd_dualNumberEquivTwoParams_screwStarTwoParams,
      snd_dualNumberEquivTwoParams_screwStarTwoParams, star_add, star_mul, star_mul,
      neg_add_rev, mul_neg, neg_mul, add_comm]

private theorem zmod_two_ite_mul {G : Type*} [Group G] (f : G) (hf : f * f = 1) (a b : ZMod 2) :
    (if a + b = 0 then 1 else f) = (if a = 0 then 1 else f) * (if b = 0 then 1 else f) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · have ha1 : a = 1 := by fin_cases a <;> first | exact absurd rfl ha | rfl
    have hb1 : b = 1 := by fin_cases b <;> first | exact absurd rfl hb | rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    simp [ha1, hb1, h11, hf]

/-- Klein-four group homomorphism from `Multiplicative (ZMod 2 × ZMod 2)` into the `R`-linear
automorphism group of `ℍ[R[ε],inl c₁,inl c₂,inl c₃]`, sending `(0, 0) ↦ id`, `(1, 0) ↦ star`,
`(0, 1) ↦ dualConj`, and `(1, 1) ↦ screwStar`. -/
def kleinFourHom (c₁ c₂ c₃ : R) :
    Multiplicative (ZMod 2 × ZMod 2) →*
      (ℍ[R[ε],inl c₁,inl c₂,inl c₃] ≃ₗ[R] ℍ[R[ε],inl c₁,inl c₂,inl c₃]) where
  toFun g :=
    (if (toAdd g).1 = 0 then 1
      else (starLinearEquiv (inl c₁ : R[ε]) (inl c₂) (inl c₃)).restrictScalars R) *
    (if (toAdd g).2 = 0 then 1 else (dualConj c₁ c₂ c₃).toLinearEquiv)
  map_one' := by simp
  map_mul' g h := by
    let s := (starLinearEquiv (inl c₁ : R[ε]) (inl c₂) (inl c₃)).restrictScalars R
    let d := (dualConj c₁ c₂ c₃).toLinearEquiv
    have hs2 : s * s = 1 := by ext1 q; simp [s, mul_apply_eq_comp]
    have hd2 : d * d = 1 := by ext1 q; simp [d, mul_apply_eq_comp]
    have hcomm : Commute s d := by rw [commute_iff_eq]; ext1 q; simp [s, d, mul_apply_eq_comp]
    change (if (toAdd g).1 + (toAdd h).1 = 0 then 1 else s) *
        (if (toAdd g).2 + (toAdd h).2 = 0 then 1 else d) =
      ((if (toAdd g).1 = 0 then 1 else s) * (if (toAdd g).2 = 0 then 1 else d)) *
        ((if (toAdd h).1 = 0 then 1 else s) * (if (toAdd h).2 = 0 then 1 else d))
    rw [zmod_two_ite_mul s hs2, zmod_two_ite_mul d hd2]
    have hc' : Commute (if (toAdd g).2 = 0 then 1 else d) (if (toAdd h).1 = 0 then 1 else s) := by
      split_ifs <;> simp [hcomm.symm]
    calc ((if (toAdd g).1 = 0 then 1 else s) * (if (toAdd h).1 = 0 then 1 else s)) *
          ((if (toAdd g).2 = 0 then 1 else d) * (if (toAdd h).2 = 0 then 1 else d))
        = (if (toAdd g).1 = 0 then 1 else s) * (((if (toAdd h).1 = 0 then 1 else s) *
            (if (toAdd g).2 = 0 then 1 else d)) * (if (toAdd h).2 = 0 then 1 else d)) := by
          simp [mul_assoc]
      _ = ((if (toAdd g).1 = 0 then 1 else s) * (if (toAdd g).2 = 0 then 1 else d)) *
            ((if (toAdd h).1 = 0 then 1 else s) * (if (toAdd h).2 = 0 then 1 else d)) := by
          rw [← hc'.eq]; simp [mul_assoc]

/-- Explicit definition of `QuaternionAlgebra.kleinFourHom`. -/
theorem kleinFourHom_def (c₁ c₂ c₃ : R) (g : Multiplicative (ZMod 2 × ZMod 2)) :
    kleinFourHom c₁ c₂ c₃ g =
      (if (toAdd g).1 = 0 then 1
        else (starLinearEquiv (inl c₁ : R[ε]) (inl c₂) (inl c₃)).restrictScalars R) *
      (if (toAdd g).2 = 0 then 1 else (dualConj c₁ c₂ c₃).toLinearEquiv) := by rfl

/-- Image of `(0, 0)` under `QuaternionAlgebra.kleinFourHom` is the identity equivalence. -/
@[simp, grind =] theorem kleinFourHom_ofAdd_zero_zero (c₁ c₂ c₃ : R) :
    kleinFourHom c₁ c₂ c₃ (ofAdd (0, 0)) = LinearEquiv.refl R _ := by ext1 q; simp [kleinFourHom]

/-- Image of `(1, 0)` under `QuaternionAlgebra.kleinFourHom` is quaternion conjugation `star`. -/
@[simp, grind =] theorem kleinFourHom_ofAdd_one_zero (c₁ c₂ c₃ : R) :
    kleinFourHom c₁ c₂ c₃ (ofAdd (1, 0)) =
      (starLinearEquiv (inl c₁ : R[ε]) (inl c₂) (inl c₃)).restrictScalars R := by
  ext1 q; simp [kleinFourHom]

/-- Image of `(0, 1)` under `QuaternionAlgebra.kleinFourHom` is dual conjugation `dualConj`. -/
@[simp, grind =] theorem kleinFourHom_ofAdd_zero_one (c₁ c₂ c₃ : R) :
    kleinFourHom c₁ c₂ c₃ (ofAdd (0, 1)) = (dualConj c₁ c₂ c₃).toLinearEquiv := by
  ext1 q; simp [kleinFourHom]

/-- Image of `(1, 1)` under `QuaternionAlgebra.kleinFourHom` is screw conjugation `screwStar`. -/
@[simp, grind =] theorem kleinFourHom_ofAdd_one_one (c₁ c₂ c₃ : R) :
    kleinFourHom c₁ c₂ c₃ (ofAdd (1, 1)) = screwStarLinearEquiv c₁ c₂ c₃ := by
  ext1 q; simp [kleinFourHom, screwStar, mul_apply_eq_comp]

/-- When `(2 : R) ≠ 0`, `kleinFourHom c₁ c₂ c₃` is injective, witnessed by evaluating on `ε` and
`j = ⟨0, 0, 1, 0⟩`. -/
theorem kleinFourHom_injective (h2 : (2 : R) ≠ 0) :
    Function.Injective (kleinFourHom c₁ c₂ c₃) := by
  intro g h hgh; have h1neg1 : (1 : R) ≠ -1 := fun h1 ↦ h2 (by linear_combination h1)
  have hneq {x y : ZMod 2} (hxy : x ≠ y)
      (heq : (if x = 0 then (1 : R) else -1) = if y = 0 then 1 else -1) : False := by
    fin_cases x <;> fin_cases y
    · exact hxy rfl
    · exact h1neg1 heq
    · exact h1neg1 heq.symm
    · exact hxy rfl
  apply toAdd.injective; ext1
  · by_contra ha
    have hj := congrArg (fun f : ℍ[R[ε],inl c₁,inl c₂,inl c₃] ≃ₗ[R] _ ↦
      fst (f ⟨0, 0, 1, 0⟩).imJ) hgh
    have hv (x : Multiplicative (ZMod 2 × ZMod 2)) :
        fst (kleinFourHom c₁ c₂ c₃ x ⟨0, 0, 1, 0⟩).imJ = if (toAdd x).1 = 0 then 1 else -1 := by
      rw [kleinFourHom_def]
      split_ifs <;> simp [mul_apply_eq_comp]
    rw [hv, hv] at hj; exact hneq ha hj
  · by_contra hb
    have he := congrArg (fun f : ℍ[R[ε],inl c₁,inl c₂,inl c₃] ≃ₗ[R] _ ↦
      snd (f ((ε : R[ε]) : ℍ[R[ε],inl c₁,inl c₂,inl c₃])).re) hgh
    have hv (x : Multiplicative (ZMod 2 × ZMod 2)) :
        snd (kleinFourHom c₁ c₂ c₃ x ((ε : R[ε]) : ℍ[R[ε],inl c₁,inl c₂,inl c₃])).re =
          if (toAdd x).2 = 0 then 1 else -1 := by
      rw [kleinFourHom_def]
      split_ifs <;> simp [mul_apply_eq_comp]
    rw [hv, hv] at he; exact hneq hb he

end Involutions

/-! ### 3. Dual reduced trace and norm, invertibility, and Study's quadric -/

section StudyQuadric

variable {c₁ c₂ c₃ : R}

/-- The primal part of `reducedTrace` on `ℍ[R[ε],inl c₁,inl c₂,inl c₃]` is the reduced trace of
the primal quaternion component. -/
@[grind =] theorem fst_reducedTrace_dualNumber (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (reducedTrace (inl c₁) (inl c₂) (inl c₃) q).fst =
      reducedTrace c₁ c₂ c₃ (dualNumberEquiv c₁ c₂ c₃ q).fst := by
  rw [reducedTrace_eq_re_add_star, reducedTrace_eq_re_add_star]
  calc (q + star q).re.fst
      = (dualNumberEquiv c₁ c₂ c₃ (q + star q)).fst.re := by rw [fst_dualNumberEquiv]
    _ = ((dualNumberEquiv c₁ c₂ c₃ q).fst + star (dualNumberEquiv c₁ c₂ c₃ q).fst).re := by
        rw [map_add, fst_add, fst_dualNumberEquiv_star]

/-- The dual part of `reducedTrace` on `ℍ[R[ε],inl c₁,inl c₂,inl c₃]` is the reduced trace of
the dual quaternion component. -/
@[grind =] theorem snd_reducedTrace_dualNumber (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (reducedTrace (inl c₁) (inl c₂) (inl c₃) q).snd =
      reducedTrace c₁ c₂ c₃ (dualNumberEquiv c₁ c₂ c₃ q).snd := by
  rw [reducedTrace_eq_re_add_star, reducedTrace_eq_re_add_star]
  calc (q + star q).re.snd
      = (dualNumberEquiv c₁ c₂ c₃ (q + star q)).snd.re := by rw [snd_dualNumberEquiv]
    _ = ((dualNumberEquiv c₁ c₂ c₃ q).snd + star (dualNumberEquiv c₁ c₂ c₃ q).snd).re := by
        rw [map_add, snd_add, snd_dualNumberEquiv_star]

/-- Dual-number expansion `trd(p + ε d) = trd(p) + ε trd(d)` of `reducedTrace`. -/
theorem reducedTrace_dualNumber_eq (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    reducedTrace (inl c₁) (inl c₂) (inl c₃) q =
      inl (reducedTrace c₁ c₂ c₃ (dualNumberEquiv c₁ c₂ c₃ q).fst) +
        inr (reducedTrace c₁ c₂ c₃ (dualNumberEquiv c₁ c₂ c₃ q).snd) := by
  apply TrivSqZeroExt.ext
  · rw [fst_reducedTrace_dualNumber]; simp
  · rw [snd_reducedTrace_dualNumber]; simp

/-- The primal part of `normForm` on `ℍ[R[ε],inl c₁,inl c₂,inl c₃]` is `normForm` of the primal
quaternion component. -/
@[simp, grind =] theorem fst_normForm_dualNumber (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (normForm (inl c₁) (inl c₂) (inl c₃) q).fst =
      normForm c₁ c₂ c₃ (dualNumberEquiv c₁ c₂ c₃ q).fst := by
  have h := congrArg (fun x ↦ (dualNumberEquiv c₁ c₂ c₃ x).fst.re)
    (self_mul_star (inl c₁) (inl c₂) (inl c₃) q)
  simp only [map_mul, fst_mul, fst_dualNumberEquiv_star, ← normForm_apply,
    dualNumberEquiv_coe] at h
  exact h.symm

/-- The dual part of `normForm` on `ℍ[R[ε],inl c₁,inl c₂,inl c₃]` is the polar norm form
`polar (normForm c₁ c₂ c₃) p d` of the primal and dual quaternion components. -/
@[simp, grind =] theorem snd_normForm_dualNumber (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    (normForm (inl c₁) (inl c₂) (inl c₃) q).snd =
      polar (normForm c₁ c₂ c₃) (dualNumberEquiv c₁ c₂ c₃ q).fst
        (dualNumberEquiv c₁ c₂ c₃ q).snd := by
  have h := congrArg (fun x ↦ (dualNumberEquiv c₁ c₂ c₃ x).snd.re)
    (self_mul_star (inl c₁) (inl c₂) (inl c₃) q)
  simp only [map_mul, DualNumber.snd_mul, fst_dualNumberEquiv_star, snd_dualNumberEquiv_star,
    ← polar_normForm, dualNumberEquiv_coe] at h
  exact h.symm

/-- First-order Taylor expansion `nrd(p + ε d) = nrd(p) + ε B_nrd(p, d)` of the reduced norm on
dual quaternions. -/
theorem normForm_dualNumber_eq (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    normForm (inl c₁) (inl c₂) (inl c₃) q =
      inl (normForm c₁ c₂ c₃ (dualNumberEquiv c₁ c₂ c₃ q).fst) +
        inr (polar (normForm c₁ c₂ c₃) (dualNumberEquiv c₁ c₂ c₃ q).fst
          (dualNumberEquiv c₁ c₂ c₃ q).snd) := by
  apply TrivSqZeroExt.ext <;> simp

/-- Under `dualNumberEquiv`, `q * star q` expands as `nrd(p) · 1 + ε B_nrd(p, d) · 1`. -/
theorem dualNumberEquiv_mul_star (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    dualNumberEquiv c₁ c₂ c₃ (q * star q) =
      inl ((normForm c₁ c₂ c₃ (dualNumberEquiv c₁ c₂ c₃ q).fst : R) : ℍ[R,c₁,c₂,c₃]) +
        inr ((polar (normForm c₁ c₂ c₃) (dualNumberEquiv c₁ c₂ c₃ q).fst
          (dualNumberEquiv c₁ c₂ c₃ q).snd : R) : ℍ[R,c₁,c₂,c₃]) := by
  rw [self_mul_star, dualNumberEquiv_coe, fst_normForm_dualNumber, snd_normForm_dualNumber]
  ext1 <;> ext <;> simp

/-- Under `dualNumberEquiv`, `star q * q` expands as `nrd(p) · 1 + ε B_nrd(p, d) · 1`. -/
theorem dualNumberEquiv_star_mul (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    dualNumberEquiv c₁ c₂ c₃ (star q * q) =
      inl ((normForm c₁ c₂ c₃ (dualNumberEquiv c₁ c₂ c₃ q).fst : R) : ℍ[R,c₁,c₂,c₃]) +
        inr ((polar (normForm c₁ c₂ c₃) (dualNumberEquiv c₁ c₂ c₃ q).fst
          (dualNumberEquiv c₁ c₂ c₃ q).snd : R) : ℍ[R,c₁,c₂,c₃]) := by
  rw [star_comm_self', dualNumberEquiv_mul_star]

/-- A dual quaternion `q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]` is a two-sided unit if and only if the
reduced norm of its primal quaternion part is a unit in `R`. -/
theorem isUnit_dualQuaternion_iff (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    IsUnit q ↔ IsUnit (normForm c₁ c₂ c₃ (dualNumberEquiv c₁ c₂ c₃ q).fst) := by
  rw [isUnit_iff_normForm_isUnit, isUnit_iff_isUnit_fst, fst_normForm_dualNumber]

/-- A dual quaternion `q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]` is a two-sided unit if and only if its
primal quaternion part is a unit in `ℍ[R,c₁,c₂,c₃]`. -/
theorem isUnit_dualQuaternion_iff_isUnit_fst (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    IsUnit q ↔ IsUnit (dualNumberEquiv c₁ c₂ c₃ q).fst := by
  rw [isUnit_dualQuaternion_iff, isUnit_iff_normForm_isUnit]

variable (c₁ c₂ c₃) in
/-- Group homomorphism extracting the primal unit in `ℍ[R,c₁,c₂,c₃]ˣ` from a dual quaternion unit
in `ℍ[R[ε],inl c₁,inl c₂,inl c₃]ˣ`. -/
def fstUnit : ℍ[R[ε],inl c₁,inl c₂,inl c₃]ˣ →* ℍ[R,c₁,c₂,c₃]ˣ :=
  Units.map ((fstHom R ℍ[R,c₁,c₂,c₃] ℍ[R,c₁,c₂,c₃]).comp
    (dualNumberEquiv c₁ c₂ c₃).toAlgHom).toMonoidHom

/-- Underlying quaternion value of `QuaternionAlgebra.fstUnit c₁ c₂ c₃ u` is the primal part. -/
@[simp, grind =] theorem val_fstUnit (u : ℍ[R[ε],inl c₁,inl c₂,inl c₃]ˣ) :
    ((fstUnit c₁ c₂ c₃ u : ℍ[R,c₁,c₂,c₃]ˣ) : ℍ[R,c₁,c₂,c₃]) =
      (dualNumberEquiv c₁ c₂ c₃ u.val).fst := by rfl

/-- Primal part `p⁻¹` of the inverse of a dual quaternion unit `u = p + ε d`. -/
@[grind =] theorem fst_dualNumberEquiv_val_inv (u : ℍ[R[ε],inl c₁,inl c₂,inl c₃]ˣ) :
    (dualNumberEquiv c₁ c₂ c₃ (↑u⁻¹ : ℍ[R[ε],inl c₁,inl c₂,inl c₃])).fst =
      ↑(fstUnit c₁ c₂ c₃ u)⁻¹ :=
  (val_fstUnit u⁻¹).symm.trans (congrArg Units.val (map_inv (fstUnit c₁ c₂ c₃) u))

/-- Dual part `-p⁻¹ d p⁻¹` of the inverse of a dual quaternion unit `u = p + ε d`. -/
@[grind =] theorem snd_dualNumberEquiv_val_inv (u : ℍ[R[ε],inl c₁,inl c₂,inl c₃]ˣ) :
    (dualNumberEquiv c₁ c₂ c₃ (↑u⁻¹ : ℍ[R[ε],inl c₁,inl c₂,inl c₃])).snd =
      -(↑(fstUnit c₁ c₂ c₃ u)⁻¹ * (dualNumberEquiv c₁ c₂ c₃ u.val).snd *
        ↑(fstUnit c₁ c₂ c₃ u)⁻¹) := by
  have hmul := congrArg (fun x ↦ (dualNumberEquiv c₁ c₂ c₃ x).snd) (Units.mul_inv u)
  simp only [map_mul, DualNumber.snd_mul, fst_dualNumberEquiv_val_inv, map_one, snd_one] at hmul
  have hp : (dualNumberEquiv c₁ c₂ c₃ u.val).fst = (fstUnit c₁ c₂ c₃ u : ℍ[R,c₁,c₂,c₃]) :=
    (val_fstUnit u).symm
  rw [hp] at hmul
  have hleft := congrArg ((↑(fstUnit c₁ c₂ c₃ u)⁻¹ : ℍ[R,c₁,c₂,c₃]) * ·) hmul
  simp only [mul_add, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at hleft
  exact eq_neg_of_add_eq_zero_left hleft

/-- Study's quadric criterion on `ℍ[R[ε],inl c₁,inl c₂,inl c₃]`: a dual quaternion `q = p + ε d`
belongs to `unitary ℍ[R[ε],inl c₁,inl c₂,inl c₃]` if and only if `normForm c₁ c₂ c₃ p = 1` and
`polar (normForm c₁ c₂ c₃) p d = 0`. -/
theorem mem_unitary_dualQuaternion_iff (q : ℍ[R[ε],inl c₁,inl c₂,inl c₃]) :
    q ∈ unitary ℍ[R[ε],inl c₁,inl c₂,inl c₃] ↔
      normForm c₁ c₂ c₃ (dualNumberEquiv c₁ c₂ c₃ q).fst = 1 ∧
        polar (normForm c₁ c₂ c₃) (dualNumberEquiv c₁ c₂ c₃ q).fst
          (dualNumberEquiv c₁ c₂ c₃ q).snd = 0 := by
  rw [mem_unitary_iff_normForm_eq_one, TrivSqZeroExt.ext_iff, fst_normForm_dualNumber,
    snd_normForm_dualNumber, fst_one, snd_one]

/-- Two-parameter Study's quadric criterion on `ℍ[R[ε],inl a,0,inl b]`. -/
theorem mem_unitary_dualQuaternionTwoParams_iff {a b : R} (q : ℍ[R[ε],inl a,0,inl b]) :
    q ∈ unitary ℍ[R[ε],inl a,0,inl b] ↔
      (dualNumberEquivTwoParams a b q).fst ∈ unitary ℍ[R,a,b] ∧
        polar (normForm a 0 b) (dualNumberEquivTwoParams a b q).fst
          (dualNumberEquivTwoParams a b q).snd = 0 := by
  rw [mem_unitary_iff_normForm_eq_one, mem_unitary_iff_normForm_eq_one, TrivSqZeroExt.ext_iff,
    fst_one, snd_one]
  have hmul : dualNumberEquivTwoParams a b (q * star q) =
      dualNumberEquivTwoParams a b (normForm (inl a) 0 (inl b) q : ℍ[R[ε],inl a,0,inl b]) :=
    congrArg (dualNumberEquivTwoParams a b) (self_mul_star (inl a) 0 (inl b) q)
  have hf : (normForm (inl a) 0 (inl b) q).fst =
      normForm a 0 b (dualNumberEquivTwoParams a b q).fst := by
    have h1 := congrArg (fun d ↦ d.fst.re) hmul
    rw [map_mul, fst_mul, fst_dualNumberEquivTwoParams_star, ← normForm_apply,
      dualNumberEquivTwoParams_coe] at h1
    exact h1.symm
  have hs : (normForm (inl a) 0 (inl b) q).snd =
      polar (normForm a 0 b) (dualNumberEquivTwoParams a b q).fst
        (dualNumberEquivTwoParams a b q).snd := by
    have h2 := congrArg (fun d ↦ d.snd.re) hmul
    rw [map_mul, DualNumber.snd_mul, fst_dualNumberEquivTwoParams_star,
      snd_dualNumberEquivTwoParams_star, ← polar_normForm, dualNumberEquivTwoParams_coe] at h2
    exact h2.symm
  rw [hf, hs]

end StudyQuadric

end QuaternionAlgebra

namespace Quaternion

section HamiltonStudyAndWitnesses

variable {R : Type*} [CommRing R]

/-- Study's quadric on Hamilton's dual quaternions `ℍ[R[ε]]`: `q ∈ unitary ℍ[R[ε]]` iff
`normSq p = 1` and `2 * (p * star d).re = 0`. -/
theorem mem_unitary_dualNumber_iff (q : ℍ[R[ε]]) :
    q ∈ unitary ℍ[R[ε]] ↔
      normSq (Quaternion.dualNumberEquiv q).fst = 1 ∧
        2 * ((Quaternion.dualNumberEquiv q).fst *
          star (Quaternion.dualNumberEquiv q).snd).re = 0 := by
  rw [mem_unitary_iff_normSq_eq_one, TrivSqZeroExt.ext_iff, fst_one, snd_one]
  have hnorm := Quaternion.normSq_eq_normForm q
  have hmul : Quaternion.dualNumberEquiv (q * star q) =
      Quaternion.dualNumberEquiv ((normSq q : R[ε]) : ℍ[R[ε]]) := by
    rw [hnorm]
    exact congrArg Quaternion.dualNumberEquiv (QuaternionAlgebra.self_mul_star (-1) 0 (-1) q)
  have hf : (normSq q).fst = normSq (Quaternion.dualNumberEquiv q).fst := by
    have h1 := congrArg (fun d ↦ d.fst.re) hmul
    have hstar : (Quaternion.dualNumberEquiv (star q)).fst =
        star (Quaternion.dualNumberEquiv q).fst := by ext <;> simp
    have hrhs : (Quaternion.dualNumberEquiv ((normSq q : R[ε]) : ℍ[R[ε]])).fst.re =
        (normSq q).fst := rfl
    rw [map_mul, fst_mul, hstar, hrhs] at h1
    rw [← h1, normSq_def]
  have hs : (normSq q).snd =
      2 * ((Quaternion.dualNumberEquiv q).fst *
        star (Quaternion.dualNumberEquiv q).snd).re := by
    have h2 := congrArg (fun d ↦ d.snd.re) hmul
    have hstar1 : (Quaternion.dualNumberEquiv (star q)).fst =
        star (Quaternion.dualNumberEquiv q).fst := by ext <;> simp
    have hstar2 : (Quaternion.dualNumberEquiv (star q)).snd =
        star (Quaternion.dualNumberEquiv q).snd := by ext <;> simp
    have hrhs : (Quaternion.dualNumberEquiv ((normSq q : R[ε]) : ℍ[R[ε]])).snd.re =
        (normSq q).snd := rfl
    rw [map_mul, DualNumber.snd_mul, hstar1, hstar2, hrhs] at h2
    rw [← h2]
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      zero_mul, add_zero]
    ring
  rw [hf, hs]

/-- Classical coordinate form of Study's quadric on `ℍ[R[ε]]` when `2` is regular in `R`:
`p₀² + p₁² + p₂² + p₃² = 1` and `p₀ d₀ + p₁ d₁ + p₂ d₂ + p₃ d₃ = 0`. -/
theorem mem_unitary_dualNumber_iff_of_isRegular_two (h2 : IsRegular (2 : R)) (q : ℍ[R[ε]]) :
    q ∈ unitary ℍ[R[ε]] ↔
      (Quaternion.dualNumberEquiv q).fst.re ^ 2 +
          (Quaternion.dualNumberEquiv q).fst.imI ^ 2 +
          (Quaternion.dualNumberEquiv q).fst.imJ ^ 2 +
          (Quaternion.dualNumberEquiv q).fst.imK ^ 2 = 1 ∧
        (Quaternion.dualNumberEquiv q).fst.re * (Quaternion.dualNumberEquiv q).snd.re +
          (Quaternion.dualNumberEquiv q).fst.imI * (Quaternion.dualNumberEquiv q).snd.imI +
          (Quaternion.dualNumberEquiv q).fst.imJ * (Quaternion.dualNumberEquiv q).snd.imJ +
          (Quaternion.dualNumberEquiv q).fst.imK * (Quaternion.dualNumberEquiv q).snd.imK = 0 := by
  rw [mem_unitary_dualNumber_iff, normSq_def', h2.left.mul_left_eq_zero_iff]
  have hre : ((Quaternion.dualNumberEquiv q).fst *
      star (Quaternion.dualNumberEquiv q).snd).re =
      (Quaternion.dualNumberEquiv q).fst.re * (Quaternion.dualNumberEquiv q).snd.re +
        (Quaternion.dualNumberEquiv q).fst.imI * (Quaternion.dualNumberEquiv q).snd.imI +
        (Quaternion.dualNumberEquiv q).fst.imJ * (Quaternion.dualNumberEquiv q).snd.imJ +
        (Quaternion.dualNumberEquiv q).fst.imK * (Quaternion.dualNumberEquiv q).snd.imK := by
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, zero_mul, add_zero]
    ring
  rw [hre]

/-- Active `[Nontrivial]` witness over `ℚ`: `q = i - ε k ∈ ℍ[ℚ[ε]]` lies on Study's quadric
(`q ∈ unitary ℍ[ℚ[ε]]`), while having both non-scalar primal rotation `i` and nonzero dual
component `-k`. -/
theorem unitary_dualNumber_rat_witness :
    ∃ q : ℍ[ℚ[ε]], q ∈ unitary ℍ[ℚ[ε]] ∧
      (Quaternion.dualNumberEquiv q).fst ≠ 1 ∧
      (Quaternion.dualNumberEquiv q).snd ≠ 0 := by
  refine ⟨Quaternion.dualNumberEquiv.symm (inl ⟨0, 1, 0, 0⟩ + inr ⟨0, 0, 0, -1⟩), ?_, ?_, ?_⟩
  · rw [mem_unitary_dualNumber_iff, AlgEquiv.apply_symm_apply]
    simp [normSq_def']
  · rw [AlgEquiv.apply_symm_apply]
    intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp at hre
  · rw [AlgEquiv.apply_symm_apply]
    intro h
    have hk := congrArg QuaternionAlgebra.imK h
    simp at hk

/-- Active `[Nontrivial]` separation witness over `ℤ`: `q = 1 + ε ∈ ℍ[ℤ[ε]]` has unit primal part
(`normSq p = 1`) and is a two-sided unit (`IsUnit q`), yet violates Study's orthogonality equation
and therefore satisfies `q ∉ unitary ℍ[ℤ[ε]]`. -/
theorem not_unitary_dualNumber_int_witness :
    ∃ q : ℍ[ℤ[ε]], normSq (Quaternion.dualNumberEquiv q).fst = 1 ∧
      IsUnit q ∧ q ∉ unitary ℍ[ℤ[ε]] := by
  refine ⟨Quaternion.dualNumberEquiv.symm (1 + inr 1), ?_, ?_, ?_⟩
  · rw [AlgEquiv.apply_symm_apply]
    simp [normSq_def']
  · have hu : IsUnit (1 + inr 1 : ℍ[ℤ][ε]) :=
      ⟨⟨1 + inr 1, 1 - inr 1, by ext <;> simp, by ext <;> simp⟩, rfl⟩
    exact hu.map Quaternion.dualNumberEquiv.symm.toMonoidHom
  · rw [mem_unitary_dualNumber_iff, AlgEquiv.apply_symm_apply]
    rintro ⟨_, h2⟩
    norm_num at h2

end HamiltonStudyAndWitnesses

end Quaternion
