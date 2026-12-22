module

public import PaperLib.Algebra.Lie.LocalMaps
public import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling

/-!
# The Euclidean Lie Algebra $\mathfrak{e}_\iota(R) = R^\iota \rtimes \mathfrak{so}_\iota(R)$

This module constructs the Euclidean Lie algebra
$\mathfrak{e}_\iota(R) = R^\iota \rtimes_\rho \mathfrak{so}_\iota(R)$ over an arbitrary commutative
ring `R` and finite index type `ι`, built on Mathlib's `LieAlgebra.SemiDirectSum`,
`LieAlgebra.Orthogonal.so`, and the natural matrix-vector multiplication action `A.val *ᵥ v`.

1. **Local derivation submodule**:
   - `PaperLib.LieDerivation.localDerivationSubmodule R L` packages all local Lie derivations on
     `L` as an `R`-submodule of `L →ₗ[R] L`.
2. **Semidirect structure and projections**:
   - `PaperLib.LieAlgebra.Euclidean.actionHom ι R` and `PaperLib.LieAlgebra.Euclidean ι R` define
     the semidirect sum `(ι → R) ⋊⁅actionHom ι R⁆ Orthogonal.so ι R`.
   - `PaperLib.LieAlgebra.Euclidean.inl`, `PaperLib.LieAlgebra.Euclidean.inr`,
     `PaperLib.LieAlgebra.Euclidean.projRot`, `PaperLib.LieAlgebra.Euclidean.projTrans`,
     `PaperLib.LieAlgebra.Euclidean.rotEnd`, `PaperLib.LieAlgebra.Euclidean.transEnd`,
     `PaperLib.LieAlgebra.Euclidean.translationIdeal`,
     `PaperLib.LieAlgebra.Euclidean.rotationSubalgebra`,
     `PaperLib.LieAlgebra.Euclidean.rotationSubalgebraEquiv`,
     `PaperLib.LieAlgebra.Euclidean.quotientTranslationEquiv`, and
     `PaperLib.LieAlgebra.Euclidean.isCompl_rotationSubalgebra_translationIdeal` establish the
     canonical ideal, rotation complement, quotient isomorphism, and idempotent projection algebra.
3. **Standard generators and basis**:
   - `PaperLib.LieAlgebra.Euclidean.eGen i j` and `PaperLib.LieAlgebra.Euclidean.hGen k` satisfy
     the exact Euclidean commutation relations, and `PaperLib.LieAlgebra.Euclidean.basis h2`
     furnishes an explicit `R`-basis of rank `(Fintype.card ι).choose 2 + Fintype.card ι` whenever
     `IsUnit (2 : R)`.
4. **Block-matrix realization**:
   - `PaperLib.LieAlgebra.Euclidean.toBlockMatrixLieHom ι R`,
     `PaperLib.LieAlgebra.Euclidean.blockMatrixSubalgebra ι R`, and
     `PaperLib.LieAlgebra.Euclidean.equivBlockMatrixSubalgebra ι R` embed
     `PaperLib.LieAlgebra.Euclidean ι R` isomorphically onto the upper-triangular affine-orthogonal
     block subalgebra inside `Matrix (ι ⊕ Unit) (ι ⊕ Unit) R`.
5. **Graded derivations, dilation derivation, local restriction, and Levi-Civita vanishing**:
   - `PaperLib.LieAlgebra.Euclidean.dilationDeriv ι R`, `PaperLib.LieAlgebra.Euclidean.evenPart D`,
     `PaperLib.LieAlgebra.Euclidean.oddPart D`, `PaperLib.LieAlgebra.Euclidean.restrictDerivToSo D`,
     `PaperLib.LieAlgebra.Euclidean.isLocalDerivation_projRot_comp_inr`, and the Levi-Civita
     vanishing theorem `PaperLib.LieAlgebra.Euclidean.oddPart_inl_eq_zero` whenever
     `IsUnit (2 : R)`.

## Main definitions

* `PaperLib.LieDerivation.localDerivationSubmodule`,
* `PaperLib.LieAlgebra.Euclidean.actionHom`, `PaperLib.LieAlgebra.Euclidean`,
* `PaperLib.LieAlgebra.Euclidean.inl`, `PaperLib.LieAlgebra.Euclidean.inr`,
  `PaperLib.LieAlgebra.Euclidean.projRot`, `PaperLib.LieAlgebra.Euclidean.projTrans`,
  `PaperLib.LieAlgebra.Euclidean.rotEnd`, `PaperLib.LieAlgebra.Euclidean.transEnd`,
* `PaperLib.LieAlgebra.Euclidean.translationIdeal`,
  `PaperLib.LieAlgebra.Euclidean.rotationSubalgebra`,
  `PaperLib.LieAlgebra.Euclidean.rotationSubalgebraEquiv`,
  `PaperLib.LieAlgebra.Euclidean.quotientTranslationEquiv`,
* `PaperLib.LieAlgebra.Euclidean.eGen`, `PaperLib.LieAlgebra.Euclidean.hGen`,
  `PaperLib.LieAlgebra.Euclidean.basis`,
* `PaperLib.LieAlgebra.Euclidean.toBlockMatrixLieHom`,
  `PaperLib.LieAlgebra.Euclidean.blockMatrixSubalgebra`,
  `PaperLib.LieAlgebra.Euclidean.equivBlockMatrixSubalgebra`,
* `PaperLib.LieAlgebra.Euclidean.dilationDeriv`, `PaperLib.LieAlgebra.Euclidean.evenPart`,
  `PaperLib.LieAlgebra.Euclidean.oddPart`, `PaperLib.LieAlgebra.Euclidean.restrictDerivToSo`.

## Main results

* `PaperLib.LieDerivation.mem_localDerivationSubmodule_iff`,
  `PaperLib.LieDerivation.toLinearMap_mem_localDerivationSubmodule`,
* `PaperLib.LieAlgebra.Euclidean.isCompl_rotationSubalgebra_translationIdeal`,
* `PaperLib.LieAlgebra.Euclidean.module_free_of_isUnit_two`,
  `PaperLib.LieAlgebra.Euclidean.module_finite_of_isUnit_two`,
  `PaperLib.LieAlgebra.Euclidean.finrank_eq`,
* `PaperLib.LieAlgebra.Euclidean.blockMatrixSubalgebra_eq_range`,
* `PaperLib.LieAlgebra.Euclidean.dilationDeriv_notMem_innerIdeal`,
  `PaperLib.LieAlgebra.Euclidean.eq_evenPart_add_oddPart`,
  `PaperLib.LieAlgebra.Euclidean.isLocalDerivation_projRot_comp_inr`,
  `PaperLib.LieAlgebra.Euclidean.oddPart_hGen_eq_zero`,
  `PaperLib.LieAlgebra.Euclidean.oddPart_inl_eq_zero`,
  `PaperLib.LieAlgebra.Euclidean.isCharacteristic_translationIdeal`,
* `PaperLib.LieAlgebra.Euclidean.finrank_euclidean_fin_four_rat`,
  `PaperLib.LieAlgebra.Euclidean.not_isLieAbelian_euclidean_fin_four_rat`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972.
  ISBN 0-387-90053-5, DOI: 10.1007/978-1-4612-6398-2.
* R. V. Kadison, *Local derivations*, Journal of Algebra (1990).
  DOI: 10.1016/0021-8693(90)90095-6.
* P. J. Olver, *Applications of Lie Groups to Differential Equations*, Springer, 1993.
  ISBN 978-0-387-95000-6, DOI: 10.1007/978-1-4612-4350-2.
* J. Patera, P. Winternitz, and H. J. Zassenhaus, *Continuous subgroups of the fundamental groups
  of physics. I. General method and the Poincaré group*, Journal of Mathematical Physics **16**
  (1975), no. 8, 1597–1614. DOI: 10.1063/1.522729.
* V. S. Varadarajan, *Lie Groups, Lie Algebras, and Their Representations*, Springer, 1984.
  ISBN 0-387-90969-9, DOI: 10.1007/978-1-4612-1126-6.
* Lingen Ding, *Derivations and local derivations on Euclidean Lie algebras*, arXiv:2606.06931
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.LieDerivation
open _root_.LieDerivation
section Submodule
variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `R`-submodule $\mathrm{LocDer}_R(L) \le \mathrm{End}_R(L)$ consisting of all local Lie
derivations on `L`. -/
def localDerivationSubmodule : Submodule R (L →ₗ[R] L) where
  carrier := {Δ | IsLocalDerivation Δ}
  zero_mem' := isLocalDerivation_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ h := h.smul r

variable {R L}

@[simp, grind =] theorem mem_localDerivationSubmodule_iff {Δ : L →ₗ[R] L} :
    Δ ∈ localDerivationSubmodule R L ↔ IsLocalDerivation Δ := Iff.rfl

/-- The underlying linear map of every global Lie derivation belongs to
`PaperLib.LieDerivation.localDerivationSubmodule`. -/
theorem toLinearMap_mem_localDerivationSubmodule (D : _root_.LieDerivation R L L) :
    (D : L →ₗ[R] L) ∈ localDerivationSubmodule R L := isLocalDerivation_toLinearMap D
end Submodule
end PaperLib.LieDerivation

namespace PaperLib.LieAlgebra
open Matrix
open _root_.LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Semidirect action, carrier, projections, and canonical subobjects -/

namespace Euclidean
section Action

private theorem pi_lie_eq_zero {ι R : Type*} [CommRing R] (x y : ι → R) : ⁅x, y⁆ = 0 := by
  ext i; change x i * y i - y i * x i = 0; ring

variable (ι R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The natural left action of `Orthogonal.so ι R` on the abelian Lie algebra `ι → R` by
matrix-vector multiplication, packaged as a Lie algebra homomorphism into
`LieDerivation R (ι → R) (ι → R)`. -/
@[expose] def actionHom : Orthogonal.so ι R →ₗ⁅R⁆ _root_.LieDerivation R (ι → R) (ι → R) where
  toFun A :=
    { toLinearMap := Matrix.mulVecLin A.val
      leibniz' := fun x y ↦ by
        rw [pi_lie_eq_zero x y, map_zero, pi_lie_eq_zero, pi_lie_eq_zero, sub_self] }
  map_add' A B := by ext v i; exact congrFun (Matrix.add_mulVec A.val B.val v) i
  map_smul' r A := by ext v i; exact congrFun (Matrix.smul_mulVec r A.val v) i
  map_lie' {A B} := by
    ext v i; rw [_root_.LieDerivation.commutator_apply]
    change ((A.val * B.val - B.val * A.val) *ᵥ v) i =
      (A.val *ᵥ (B.val *ᵥ v) - B.val *ᵥ (A.val *ᵥ v)) i
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

variable {ι R} in
/-- Pointwise evaluation of `PaperLib.LieAlgebra.Euclidean.actionHom`. -/
@[simp, grind =] theorem actionHom_apply_apply (A : Orthogonal.so ι R) (v : ι → R) :
    actionHom ι R A v = A.val *ᵥ v := rfl

end Action
end Euclidean

/-- The Euclidean Lie algebra $\mathfrak{e}_\iota(R) = R^\iota \rtimes_\rho \mathfrak{so}_\iota(R)$,
realized as Mathlib's external semidirect sum of the abelian Lie algebra `ι → R` and
`LieAlgebra.Orthogonal.so ι R` under the matrix-vector multiplication action. -/
abbrev Euclidean (ι R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] :=
  _root_.LieAlgebra.SemiDirectSum (ι → R) (Orthogonal.so ι R) (Euclidean.actionHom ι R)

namespace Euclidean

section Structure

variable (ι R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Canonical Lie inclusion of the abelian translation space `ι → R` into `Euclidean ι R`. -/
@[expose] def inl : (ι → R) →ₗ⁅R⁆ Euclidean ι R := SemiDirectSum.inl (actionHom ι R)

/-- Canonical Lie inclusion of `Orthogonal.so ι R` into `Euclidean ι R`. -/
@[expose] def inr : Orthogonal.so ι R →ₗ⁅R⁆ Euclidean ι R := SemiDirectSum.inr (actionHom ι R)

/-- Canonical Lie algebra projection `Euclidean ι R →ₗ⁅R⁆ Orthogonal.so ι R`. -/
def projRot : Euclidean ι R →ₗ⁅R⁆ Orthogonal.so ι R := SemiDirectSum.projr (actionHom ι R)

/-- Canonical `R`-linear projection `Euclidean ι R →ₗ[R] (ι → R)` onto the translation factor. -/
def projTrans : Euclidean ι R →ₗ[R] (ι → R) := SemiDirectSum.projl (actionHom ι R)

/-- Idempotent `R`-linear endomorphism `p₀ = inr ∘ projRot` projecting `Euclidean ι R` onto its
rotation subalgebra. -/
def rotEnd : Euclidean ι R →ₗ[R] Euclidean ι R :=
  (inr ι R).toLinearMap ∘ₗ (projRot ι R).toLinearMap

/-- Idempotent `R`-linear endomorphism `p₁ = inl ∘ projTrans` projecting `Euclidean ι R` onto its
translation ideal. -/
def transEnd : Euclidean ι R →ₗ[R] Euclidean ι R := (inl ι R).toLinearMap ∘ₗ projTrans ι R

/-- The abelian translation ideal $H(\iota) = \ker(\mathrm{projRot})$ of `Euclidean ι R`. -/
def translationIdeal : LieIdeal R (Euclidean ι R) := (projRot ι R).ker

/-- The rotation Lie subalgebra $\mathrm{im}(\mathrm{inr}) \le \mathfrak{e}_\iota(R)$. -/
def rotationSubalgebra : LieSubalgebra R (Euclidean ι R) := (inr ι R).range

variable {ι R}

@[simp, grind =] theorem inl_left (v : ι → R) : (inl ι R v).left = v := rfl

@[simp, grind =] theorem inl_right (v : ι → R) : (inl ι R v).right = 0 := rfl

@[simp, grind =] theorem inr_left (A : Orthogonal.so ι R) : (inr ι R A).left = 0 := rfl

@[simp, grind =] theorem inr_right (A : Orthogonal.so ι R) : (inr ι R A).right = A := rfl

@[simp, grind =] theorem projRot_apply (x : Euclidean ι R) : projRot ι R x = x.right := by rfl

@[simp, grind =] theorem projTrans_apply (x : Euclidean ι R) : projTrans ι R x = x.left := by rfl

/-- `inl ι R` is injective. -/
@[simp] theorem inl_injective : Function.Injective (inl ι R) :=
  SemiDirectSum.inl_injective (actionHom ι R)

/-- `inr ι R` is injective. -/
@[simp] theorem inr_injective : Function.Injective (inr ι R) :=
  fun _ _ h ↦ congrArg SemiDirectSum.right h

/-- `projRot ι R` is surjective. -/
@[simp] theorem projRot_surjective : Function.Surjective (projRot ι R) :=
  SemiDirectSum.projr_surjective (actionHom ι R)

/-- `projTrans ι R` is surjective. -/
@[simp] theorem projTrans_surjective : Function.Surjective (projTrans ι R) :=
  fun v ↦ ⟨inl ι R v, rfl⟩

@[simp, grind =] theorem mem_translationIdeal_iff {x : Euclidean ι R} :
    x ∈ translationIdeal ι R ↔ x.right = 0 := Iff.rfl

@[simp, grind =] theorem mem_rotationSubalgebra_iff {x : Euclidean ι R} :
    x ∈ rotationSubalgebra ι R ↔ x.left = 0 := by
  refine ⟨by rintro ⟨A, rfl⟩; rfl, fun h ↦ ⟨x.right, ?_⟩⟩
  ext1; · exact h.symm
  · rfl

/-- Every element of `Euclidean ι R` decomposes as `inl ι R x.left + inr ι R x.right`. -/
theorem eq_inl_add_inr (x : Euclidean ι R) : x = inl ι R x.left + inr ι R x.right := by
  ext1 <;> simp

/-- Componentwise formula for the Lie bracket in `Euclidean ι R`. -/
theorem bracket_eq (x y : Euclidean ι R) :
    ⁅x, y⁆ = ⟨x.right.val *ᵥ y.left - y.right.val *ᵥ x.left, ⁅x.right, y.right⁆⟩ := by
  ext1
  · change ⁅x.left, y.left⁆ + actionHom ι R x.right y.left - actionHom ι R y.right x.left = _
    rw [pi_lie_eq_zero x.left y.left, zero_add, actionHom_apply_apply, actionHom_apply_apply]
  · rfl

/-- Bracket of a rotation `A : Orthogonal.so ι R` with a translation `v : ι → R`. -/
@[grind =] theorem lie_inr_inl (A : Orthogonal.so ι R) (v : ι → R) :
    ⁅inr ι R A, inl ι R v⁆ = inl ι R (A.val *ᵥ v) := by ext1 <;> simp

/-- Bracket of a translation `v : ι → R` with a rotation `A : Orthogonal.so ι R`. -/
@[grind =] theorem lie_inl_inr (v : ι → R) (A : Orthogonal.so ι R) :
    ⁅inl ι R v, inr ι R A⁆ = -inl ι R (A.val *ᵥ v) := by ext1 <;> simp

/-- Bracket of two elements in the translation ideal vanishes. -/
@[grind =] theorem lie_inl_inl (u v : ι → R) : ⁅inl ι R u, inl ι R v⁆ = 0 := by
  rw [bracket_eq]; ext1 <;> simp

/-- Bracket of two elements of `Orthogonal.so ι R` inside `Euclidean ι R`. -/
@[grind =] theorem lie_inr_inr (A B : Orthogonal.so ι R) :
    ⁅inr ι R A, inr ι R B⁆ = inr ι R ⁅A, B⁆ := ((inr ι R).map_lie A B).symm

/-- The translation ideal `translationIdeal ι R` is abelian. -/
instance instIsLieAbelianTranslationIdeal : IsLieAbelian (translationIdeal ι R) where
  trivial x y := by
    apply Subtype.ext
    have hx : x.val.right = 0 := mem_translationIdeal_iff.mp x.property
    have hy : y.val.right = 0 := mem_translationIdeal_iff.mp y.property
    change ⁅x.val, y.val⁆ = 0
    rw [bracket_eq, hx, hy]
    ext1 <;> simp

/-- Whenever `ι` is nonempty and `R` is nontrivial, `Euclidean ι R` is nontrivial. -/
instance instNontrivial [Nonempty ι] [Nontrivial R] : Nontrivial (Euclidean ι R) := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  refine ⟨inl ι R 0, inl ι R (Pi.single k 1), fun h ↦ ?_⟩
  have hk := congrFun (congrArg SemiDirectSum.left h) k
  simp at hk

/-- `rotationSubalgebra ι R` and `translationIdeal ι R` are complementary `R`-submodules. -/
theorem isCompl_rotationSubalgebra_translationIdeal :
    IsCompl (rotationSubalgebra ι R).toSubmodule (translationIdeal ι R).toSubmodule :=
  (SemiDirectSum.isCompl_ker_projr_range_inr (actionHom ι R)).symm

/-- Definitional formula for `rotEnd ι R`. -/
theorem rotEnd_def : rotEnd ι R = (inr ι R).toLinearMap ∘ₗ (projRot ι R).toLinearMap := by rfl

/-- Definitional formula for `transEnd ι R`. -/
theorem transEnd_def : transEnd ι R = (inl ι R).toLinearMap ∘ₗ projTrans ι R := by rfl

/-- Pointwise evaluation of `rotEnd ι R`. -/
@[grind =] theorem rotEnd_apply (x : Euclidean ι R) : rotEnd ι R x = inr ι R x.right := by rfl

/-- Pointwise evaluation of `transEnd ι R`. -/
@[grind =] theorem transEnd_apply (x : Euclidean ι R) : transEnd ι R x = inl ι R x.left := by rfl

@[simp, grind =] theorem rotEnd_left (x : Euclidean ι R) : (rotEnd ι R x).left = 0 := by rfl

@[simp, grind =] theorem rotEnd_right (x : Euclidean ι R) : (rotEnd ι R x).right = x.right := by rfl

@[simp, grind =] theorem transEnd_left (x : Euclidean ι R) : (transEnd ι R x).left = x.left := by
  rfl

@[simp, grind =] theorem transEnd_right (x : Euclidean ι R) : (transEnd ι R x).right = 0 := by rfl

@[simp, grind =] theorem rotEnd_add_transEnd : rotEnd ι R + transEnd ι R = LinearMap.id := by
  ext1 x; ext1 <;> simp

@[simp, grind =] theorem rotEnd_comp_rotEnd : rotEnd ι R ∘ₗ rotEnd ι R = rotEnd ι R := by
  ext1 x; ext1 <;> rfl

@[simp, grind =] theorem transEnd_comp_transEnd : transEnd ι R ∘ₗ transEnd ι R = transEnd ι R := by
  ext1 x; ext1 <;> rfl

@[simp, grind =] theorem rotEnd_comp_transEnd : rotEnd ι R ∘ₗ transEnd ι R = 0 := by
  ext1 x; ext1 <;> rfl

@[simp, grind =] theorem transEnd_comp_rotEnd : transEnd ι R ∘ₗ rotEnd ι R = 0 := by
  ext1 x; ext1 <;> rfl

@[simp, grind =] theorem rotEnd_inl (v : ι → R) : rotEnd ι R (inl ι R v) = 0 := by ext1 <;> rfl

@[simp, grind =] theorem rotEnd_inr (A : Orthogonal.so ι R) :
    rotEnd ι R (inr ι R A) = inr ι R A := by ext1 <;> rfl

@[simp, grind =] theorem transEnd_inl (v : ι → R) :
    transEnd ι R (inl ι R v) = inl ι R v := by ext1 <;> rfl

@[simp, grind =] theorem transEnd_inr (A : Orthogonal.so ι R) :
    transEnd ι R (inr ι R A) = 0 := by ext1 <;> rfl

@[simp, grind =] theorem range_rotEnd :
    LinearMap.range (rotEnd ι R) = (rotationSubalgebra ι R).toSubmodule := by
  ext x; simp only [LinearMap.mem_range, LieSubalgebra.mem_toSubmodule, mem_rotationSubalgebra_iff]
  exact ⟨by rintro ⟨y, rfl⟩; rfl, fun hx ↦ ⟨x, SemiDirectSum.ext hx.symm rfl⟩⟩

@[simp, grind =] theorem range_transEnd :
    LinearMap.range (transEnd ι R) = (translationIdeal ι R).toSubmodule := by
  ext x; simp only [LinearMap.mem_range, LieSubmodule.mem_toSubmodule, mem_translationIdeal_iff]
  exact ⟨by rintro ⟨y, rfl⟩; rfl, fun hx ↦ ⟨x, SemiDirectSum.ext rfl hx.symm⟩⟩

variable (ι R)

/-- Canonical Lie algebra isomorphism identifying `Orthogonal.so ι R` with
`rotationSubalgebra ι R`. -/
def rotationSubalgebraEquiv : Orthogonal.so ι R ≃ₗ⁅R⁆ rotationSubalgebra ι R where
  toFun A := ⟨inr ι R A, A, rfl⟩
  invFun x := x.val.right
  map_add' A B := Subtype.ext ((inr ι R).map_add A B)
  map_smul' r A := Subtype.ext ((inr ι R).map_smul r A)
  map_lie' {A B} := Subtype.ext ((inr ι R).map_lie A B)
  left_inv _ := rfl
  right_inv x := Subtype.ext (SemiDirectSum.ext (mem_rotationSubalgebra_iff.mp x.property).symm rfl)

@[simp, grind =] theorem coe_rotationSubalgebraEquiv_apply (A : Orthogonal.so ι R) :
    (rotationSubalgebraEquiv ι R A : Euclidean ι R) = inr ι R A := by rfl

@[simp, grind =] theorem rotationSubalgebraEquiv_symm_apply (x : rotationSubalgebra ι R) :
    (rotationSubalgebraEquiv ι R).symm x = x.val.right := by rfl

/-- Canonical Lie algebra isomorphism
`Euclidean ι R ⧸ translationIdeal ι R ≃ₗ⁅R⁆ Orthogonal.so ι R`. -/
noncomputable def quotientTranslationEquiv :
    (Euclidean ι R ⧸ translationIdeal ι R) ≃ₗ⁅R⁆ Orthogonal.so ι R :=
  LieHom.quotKerEquivOfSurjective (projRot ι R) projRot_surjective

@[simp] theorem quotientTranslationEquiv_mk (x : Euclidean ι R) :
    quotientTranslationEquiv ι R (LieSubmodule.Quotient.mk (N := translationIdeal ι R) x) =
      x.right :=
  LieHom.quotKerEquivOfSurjective_apply_mk (projRot ι R) projRot_surjective x

/-- Evaluation of `quotientTranslationEquiv` on `(translationIdeal ι R).mkQ x`. -/
theorem quotientTranslationEquiv_mkQ (x : Euclidean ι R) :
    quotientTranslationEquiv ι R ((translationIdeal ι R).mkQ x) = x.right :=
  quotientTranslationEquiv_mk ι R x

@[simp] theorem quotientTranslationEquiv_symm_apply (A : Orthogonal.so ι R) :
    (quotientTranslationEquiv ι R).symm A = (translationIdeal ι R).mkQ (inr ι R A) :=
  LieHom.quotKerEquivOfSurjective_symm_apply (projRot ι R) projRot_surjective (inr ι R A)

end Structure

/-! ### 2. Standard generators, exact commutation relations, and free basis -/

section GeneratorsAndBasis

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Standard elementary rotation generator $E_{i,j} = (0, e_{i,j} - e_{j,i}) \in
\mathfrak{e}_\iota(R)$. -/
def eGen (i j : ι) : Euclidean ι R := inr ι R (Orthogonal.skewSingle i j)

/-- Standard translation generator $H_k = (e_k, 0) \in \mathfrak{e}_\iota(R)$. -/
def hGen (k : ι) : Euclidean ι R := inl ι R (Pi.single k 1)

/-- Definitional unfolding of `PaperLib.LieAlgebra.Euclidean.eGen`. -/
theorem eGen_def (i j : ι) :
    (eGen i j : Euclidean ι R) = inr ι R (Orthogonal.skewSingle i j) := by rfl

/-- Definitional unfolding of `PaperLib.LieAlgebra.Euclidean.hGen`. -/
theorem hGen_def (k : ι) : (hGen k : Euclidean ι R) = inl ι R (Pi.single k 1) := by rfl

@[simp, grind =] theorem eGen_left (i j : ι) : (eGen (R := R) i j).left = 0 := by rfl

@[simp, grind =] theorem eGen_right (i j : ι) :
    (eGen (R := R) i j).right = Orthogonal.skewSingle i j := by rfl

@[simp, grind =] theorem hGen_left (k : ι) : (hGen (R := R) k).left = Pi.single k 1 := by rfl

@[simp, grind =] theorem hGen_right (k : ι) : (hGen (R := R) k).right = 0 := by rfl

/-- Every vector `inl ι R v` expands in the `hGen` generators as `∑ k, v k • hGen k`. -/
theorem inl_eq_sum_hGen (v : ι → R) :
    inl ι R v = ∑ k : ι, v k • (hGen k : Euclidean ι R) := by
  have hv : v = ∑ k : ι, v k • Pi.single (M := fun _ : ι ↦ R) k 1 := by
    ext m; simp [Pi.single_apply]
  conv_lhs => rw [hv]; rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hGen_def]

@[simp, grind =] theorem eGen_self (i : ι) : (eGen i i : Euclidean ι R) = 0 := by
  rw [eGen_def, Orthogonal.skewSingle_self, map_zero]

/-- Antisymmetry of the elementary rotation generators: `eGen j i = -eGen i j`. -/
theorem eGen_swap (i j : ι) : (eGen j i : Euclidean ι R) = -eGen i j := by
  rw [eGen_def, eGen_def, Orthogonal.skewSingle_swap, map_neg]

@[simp, grind =] theorem rotEnd_eGen (i j : ι) : rotEnd ι R (eGen i j) = eGen i j :=
  rotEnd_inr (Orthogonal.skewSingle i j)

@[simp, grind =] theorem rotEnd_hGen (k : ι) : rotEnd ι R (hGen k) = 0 :=
  rotEnd_inl (Pi.single k 1)

@[simp, grind =] theorem transEnd_eGen (i j : ι) : transEnd ι R (eGen i j) = 0 :=
  transEnd_inr (Orthogonal.skewSingle i j)

@[simp, grind =] theorem transEnd_hGen (k : ι) : transEnd ι R (hGen k) = hGen k :=
  transEnd_inl (Pi.single k 1)

/-- Every elementary rotation generator `eGen i j` belongs to `rotationSubalgebra ι R`. -/
theorem eGen_mem_rotationSubalgebra (i j : ι) :
    (eGen i j : Euclidean ι R) ∈ rotationSubalgebra ι R := by simp [mem_rotationSubalgebra_iff]

/-- Every translation generator `hGen k` belongs to `translationIdeal ι R`. -/
theorem hGen_mem_translationIdeal (k : ι) :
    (hGen k : Euclidean ι R) ∈ translationIdeal ι R := by rfl

/-- Translation generators pairwise commute: `⁅hGen i, hGen j⁆ = 0`. -/
@[grind =] theorem lie_hGen_hGen (i j : ι) : ⁅hGen (R := R) i, hGen (R := R) j⁆ = 0 :=
  lie_inl_inl _ _

/-- General bracket of an elementary rotation generator with a translation generator:
`⁅eGen i j, hGen k⁆ = (if j = k then hGen i else 0) - (if i = k then hGen j else 0)`. -/
@[grind =]
theorem lie_eGen_hGen (i j k : ι) :
    ⁅eGen (R := R) i j, hGen (R := R) k⁆ =
      (if j = k then hGen (R := R) i else 0) - (if i = k then hGen (R := R) j else 0) := by
  rw [eGen_def, hGen_def, lie_inr_inl]
  have hmul : (Orthogonal.skewSingle (R := R) i j).val *ᵥ Pi.single k 1 =
      (if j = k then Pi.single i 1 else 0) - (if i = k then Pi.single j 1 else 0) := by
    ext a
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Orthogonal.skewSingle_apply]
    simp only [Pi.sub_apply]
    by_cases hjk : j = k <;> by_cases hik : i = k <;>
      simp [hjk, hik, eq_comm, Pi.single_apply]
  rw [hmul, map_sub]
  congr 1 <;> split_ifs <;> rfl

/-- For `i ≠ j`, `⁅eGen i j, hGen j⁆ = hGen i`. -/
theorem lie_eGen_hGen_right {i j : ι} (hij : i ≠ j) :
    ⁅eGen (R := R) i j, hGen (R := R) j⁆ = hGen (R := R) i := by
  rw [lie_eGen_hGen, ite_eq_left rfl, ite_eq_right hij, sub_zero]

/-- For `i ≠ j`, `⁅eGen i j, hGen i⁆ = -hGen j`. -/
theorem lie_eGen_hGen_left {i j : ι} (hij : i ≠ j) :
    ⁅eGen (R := R) i j, hGen (R := R) i⁆ = -hGen (R := R) j := by
  rw [lie_eGen_hGen, ite_eq_right hij.symm, ite_eq_left rfl, zero_sub]

/-- When `k ≠ i` and `k ≠ j`, `⁅eGen i j, hGen k⁆ = 0`. -/
theorem lie_eGen_hGen_of_ne {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j) :
    ⁅eGen (R := R) i j, hGen (R := R) k⁆ = 0 := by
  rw [lie_eGen_hGen, ite_eq_right hkj.symm, ite_eq_right hki.symm, sub_self]

/-- General four-term commutator formula for elementary rotation generators in `Euclidean ι R`. -/
@[grind =]
theorem lie_eGen_eGen (i j s t : ι) :
    ⁅eGen (R := R) i j, eGen (R := R) s t⁆ =
      (if j = s then eGen (R := R) i t else 0) - (if i = s then eGen (R := R) j t else 0) -
        (if j = t then eGen (R := R) i s else 0) + (if i = t then eGen (R := R) j s else 0) := by
  have hso : ⁅Orthogonal.skewSingle (R := R) i j, Orthogonal.skewSingle (R := R) s t⁆ =
      (if j = s then Orthogonal.skewSingle (R := R) i t else 0) -
        (if i = s then Orthogonal.skewSingle (R := R) j t else 0) -
        (if j = t then Orthogonal.skewSingle (R := R) i s else 0) +
        (if i = t then Orthogonal.skewSingle (R := R) j s else 0) := by
    apply Subtype.ext
    simp only [LieSubalgebra.coe_bracket, Orthogonal.val_skewSingle, sub_lie, lie_sub,
      Matrix.lie_single_single, one_mul, AddSubgroupClass.coe_sub, AddMemClass.coe_add]
    rw [if_congr (@eq_comm _ t i) rfl rfl, if_congr (@eq_comm _ t j) rfl rfl,
      if_congr (@eq_comm _ s i) rfl rfl, if_congr (@eq_comm _ s j) rfl rfl]
    split_ifs <;> simp only [Orthogonal.val_skewSingle, ZeroMemClass.coe_zero] <;> abel
  rw [eGen_def, eGen_def, lie_inr_inr, hso, map_add, map_sub, map_sub]
  have hinr : ∀ (P : Prop) [Decidable P] (a b : ι),
      inr ι R (if P then Orthogonal.skewSingle a b else 0) =
        if P then (eGen a b : Euclidean ι R) else 0 :=
    fun P _ a b ↦ by split_ifs <;> simp [eGen_def]
  simp only [hinr]

/-- Adjacent commutator of elementary rotation generators: for `i ≠ j` and `j ≠ k`,
`⁅eGen i j, eGen j k⁆ = eGen i k`. -/
theorem lie_eGen_eGen_trans {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) :
    ⁅eGen (R := R) i j, eGen (R := R) j k⁆ = eGen (R := R) i k := by
  rw [eGen_def, eGen_def, eGen_def, lie_inr_inr,
    Orthogonal.lie_skewSingle_skewSingle_of_eq hij hjk]

/-- Disjoint elementary rotation generators commute: when `{i, j} ∩ {s, t} = ∅`,
`⁅eGen i j, eGen s t⁆ = 0`. -/
theorem lie_eGen_eGen_of_disjoint {i j s t : ι}
    (his : i ≠ s) (hit : i ≠ t) (hjs : j ≠ s) (hjt : j ≠ t) :
    ⁅eGen (R := R) i j, eGen (R := R) s t⁆ = 0 := by
  rw [eGen_def, eGen_def, lie_inr_inr,
    Orthogonal.lie_skewSingle_skewSingle_of_disjoint his hit hjs hjt, map_zero]

/-- Explicit `R`-basis of `Euclidean ι R` indexed by `{p : ι × ι // p.1 < p.2} ⊕ ι` when `ι` is
linearly ordered and `2` is a unit in `R`, sending `Sum.inl p` to `eGen p.1.1 p.1.2` and
`Sum.inr k` to `hGen k`. -/
noncomputable def basis [LinearOrder ι] (h2 : IsUnit (2 : R)) :
    Module.Basis ({p : ι × ι // p.1 < p.2} ⊕ ι) R (Euclidean ι R) :=
  ((Orthogonal.soBasis (n := ι) h2).prod (Pi.basisFun R ι)).map
    ((SemiDirectSum.toProdl (actionHom ι R)).trans
      (LinearEquiv.prodComm R (ι → R) (Orthogonal.so ι R))).symm

@[simp, grind =] theorem basis_inl [LinearOrder ι] (h2 : IsUnit (2 : R))
    (p : {p : ι × ι // p.1 < p.2}) : basis (R := R) h2 (Sum.inl p) = eGen p.val.1 p.val.2 := by
  rw [basis, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
    LinearMap.inl_apply, Orthogonal.soBasis_apply]; rfl

@[simp, grind =] theorem basis_inr [LinearOrder ι] (h2 : IsUnit (2 : R)) (k : ι) :
    basis (R := R) h2 (Sum.inr k) = hGen k := by
  rw [basis, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
    LinearMap.inr_apply, Pi.basisFun_apply]; rfl

@[simp, grind =] theorem basis_repr_inl [LinearOrder ι] (h2 : IsUnit (2 : R)) (x : Euclidean ι R)
    (p : {p : ι × ι // p.1 < p.2}) : (basis h2).repr x (Sum.inl p) =
        x.right.val p.val.1 p.val.2 := by
  rw [basis, Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    Module.Basis.prod_repr_inl]; exact Orthogonal.soBasis_repr h2 x.right p

@[simp, grind =] theorem basis_repr_inr [LinearOrder ι] (h2 : IsUnit (2 : R)) (x : Euclidean ι R)
    (k : ι) : (basis h2).repr x (Sum.inr k) = x.left k := by
  rw [basis, Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    Module.Basis.prod_repr_inr]; rfl

/-- When `2` is a unit in `R`, `Euclidean ι R` is a free `R`-module for any finite index type
`ι`. -/
theorem module_free_of_isUnit_two (h2 : IsUnit (2 : R)) : Module.Free R (Euclidean ι R) := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  exact Module.Free.of_basis (basis h2)

/-- When `2` is a unit in `R`, `Euclidean ι R` is a finite `R`-module for any finite index type
`ι`. -/
theorem module_finite_of_isUnit_two (h2 : IsUnit (2 : R)) : Module.Finite R (Euclidean ι R) := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  exact Module.Finite.of_basis (basis h2)

/-- Over any nontrivial commutative ring `R` in which `2` is a unit, the rank of `Euclidean ι R`
is `(Fintype.card ι).choose 2 + Fintype.card ι`. -/
theorem finrank_eq [Nontrivial R] (h2 : IsUnit (2 : R)) :
    Module.finrank R (Euclidean ι R) = (Fintype.card ι).choose 2 + Fintype.card ι := by
  have _ : Module.Free R (Orthogonal.so ι R) := Orthogonal.free_so_of_isUnit_two h2
  have _ : Module.Finite R (Orthogonal.so ι R) := Orthogonal.finite_so_of_isUnit_two h2
  rw [(SemiDirectSum.toProdl (actionHom ι R)).finrank_eq, Module.finrank_prod,
    Module.finrank_pi, Orthogonal.finrank_so_of_isUnit_two h2, add_comm]

end GeneratorsAndBasis

/-! ### 3. Block-matrix realization in `Matrix (ι ⊕ Unit) (ι ⊕ Unit) R` -/

section BlockMatrix

variable (ι R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Block-matrix Lie algebra homomorphism sending `x : Euclidean ι R` to the `(ι ⊕ Unit)` square
matrix `Matrix.fromBlocks x.right.val (Matrix.replicateCol Unit x.left) 0 0`. -/
def toBlockMatrixLieHom : Euclidean ι R →ₗ⁅R⁆ Matrix (ι ⊕ Unit) (ι ⊕ Unit) R where
  toFun x := Matrix.fromBlocks x.right.val (Matrix.replicateCol Unit x.left) 0 0
  map_add' x y := by simp [Matrix.fromBlocks_add]
  map_smul' r x := by simp [Matrix.fromBlocks_smul]
  map_lie' {x y} := by
    rw [bracket_eq]
    change Matrix.fromBlocks (x.right.val * y.right.val - y.right.val * x.right.val)
        (Matrix.replicateCol Unit (x.right.val *ᵥ y.left - y.right.val *ᵥ x.left)) 0 0 =
      Matrix.fromBlocks x.right.val (Matrix.replicateCol Unit x.left) 0 0 *
        Matrix.fromBlocks y.right.val (Matrix.replicateCol Unit y.left) 0 0 -
      Matrix.fromBlocks y.right.val (Matrix.replicateCol Unit y.left) 0 0 *
        Matrix.fromBlocks x.right.val (Matrix.replicateCol Unit x.left) 0 0
    have hneg : ∀ w : ι → R, Matrix.replicateCol Unit (-w) = -Matrix.replicateCol Unit w :=
      fun _ ↦ rfl
    simp [Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add, hneg, ← Matrix.replicateCol_mulVec]

/-- The Lie subalgebra of `Matrix (ι ⊕ Unit) (ι ⊕ Unit) R` cut out explicitly by matrices whose
upper-left `ι × ι` block lies in `Orthogonal.so ι R` and whose lower-left and lower-right blocks
vanish. -/
def blockMatrixSubalgebra : LieSubalgebra R (Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) where
  carrier := {M | M.toBlocks₁₁ ∈ Orthogonal.so ι R ∧ M.toBlocks₂₁ = 0 ∧ M.toBlocks₂₂ = 0}
  zero_mem' := ⟨(Orthogonal.so ι R).zero_mem, rfl, rfl⟩
  add_mem' {M N} hM hN :=
    ⟨(Orthogonal.so ι R).add_mem hM.1 hN.1,
      show M.toBlocks₂₁ + N.toBlocks₂₁ = 0 by rw [hM.2.1, hN.2.1, add_zero],
      show M.toBlocks₂₂ + N.toBlocks₂₂ = 0 by rw [hM.2.2, hN.2.2, add_zero]⟩
  smul_mem' r {M} hM :=
    ⟨(Orthogonal.so ι R).smul_mem r hM.1,
      show r • M.toBlocks₂₁ = 0 by rw [hM.2.1, smul_zero],
      show r • M.toBlocks₂₂ = 0 by rw [hM.2.2, smul_zero]⟩
  lie_mem' {M N} hM hN := by
    have hM' : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 0 := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, hM.2.1, hM.2.2]
    have hN' : N = Matrix.fromBlocks N.toBlocks₁₁ N.toBlocks₁₂ 0 0 := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks N, hN.2.1, hN.2.2]
    have hcomm : ⁅M, N⁆ = Matrix.fromBlocks ⁅M.toBlocks₁₁, N.toBlocks₁₁⁆
        (M.toBlocks₁₁ * N.toBlocks₁₂ - N.toBlocks₁₁ * M.toBlocks₁₂) 0 0 := by
      change M * N - N * M = _; conv_lhs => rw [hM', hN']
      simp [Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg,
        Matrix.fromBlocks_add, LieRing.of_associative_ring_bracket]
    rw [hcomm]; exact ⟨(Orthogonal.so ι R).lie_mem hM.1 hN.1, rfl, rfl⟩

variable {ι R}

@[simp, grind =] theorem toBlockMatrixLieHom_apply (x : Euclidean ι R) :
    toBlockMatrixLieHom ι R x =
      Matrix.fromBlocks x.right.val (Matrix.replicateCol Unit x.left) 0 0 := by rfl

/-- `toBlockMatrixLieHom ι R` is injective. -/
theorem toBlockMatrixLieHom_injective : Function.Injective (toBlockMatrixLieHom ι R) := by
  intro x y h
  simp only [toBlockMatrixLieHom_apply, Matrix.fromBlocks_inj, Matrix.replicateCol_inj,
    and_true] at h
  ext1; · exact h.2
  · exact Subtype.ext h.1

/-- Image of the rotation generator `eGen i j` under `toBlockMatrixLieHom`. -/
theorem toBlockMatrixLieHom_eGen (i j : ι) :
    toBlockMatrixLieHom ι R (eGen i j) =
      Matrix.single (Sum.inl i) (Sum.inl j) 1 - Matrix.single (Sum.inl j) (Sum.inl i) 1 := by
  ext (a | ⟨⟩) (b | ⟨⟩) <;> simp [Matrix.single_apply]

/-- Image of the translation generator `hGen k` under `toBlockMatrixLieHom`. -/
theorem toBlockMatrixLieHom_hGen (k : ι) :
    toBlockMatrixLieHom ι R (hGen k) = Matrix.single (Sum.inl k) (Sum.inr ()) 1 := by
  ext (a | ⟨⟩) (b | ⟨⟩) <;> simp [Pi.single_apply, Matrix.single_apply, eq_comm]

@[grind =] theorem mem_blockMatrixSubalgebra_iff {M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R} :
    M ∈ blockMatrixSubalgebra ι R ↔
      M.toBlocks₁₁ ∈ Orthogonal.so ι R ∧ M.toBlocks₂₁ = 0 ∧ M.toBlocks₂₂ = 0 := Iff.rfl

/-- The explicitly cut out Lie subalgebra `blockMatrixSubalgebra ι R` coincides with the range of
`toBlockMatrixLieHom ι R`. -/
theorem blockMatrixSubalgebra_eq_range :
    blockMatrixSubalgebra ι R = (toBlockMatrixLieHom ι R).range := by
  ext M; rw [mem_blockMatrixSubalgebra_iff, LieHom.mem_range]
  refine ⟨?_, by rintro ⟨x, rfl⟩; exact ⟨x.right.property, rfl, rfl⟩⟩
  rintro ⟨h11, h21, h22⟩
  refine ⟨⟨fun i ↦ M.toBlocks₁₂ i (), ⟨M.toBlocks₁₁, h11⟩⟩, ?_⟩
  have hcol : Matrix.replicateCol Unit (fun i ↦ M.toBlocks₁₂ i ()) = M.toBlocks₁₂ := by
    ext i ⟨⟩; rfl
  rw [toBlockMatrixLieHom_apply, hcol, ← h21, ← h22, Matrix.fromBlocks_toBlocks]

variable (ι R)

/-- Canonical Lie algebra isomorphism between `Euclidean ι R` and its block-matrix realization
`blockMatrixSubalgebra ι R`. -/
def equivBlockMatrixSubalgebra : Euclidean ι R ≃ₗ⁅R⁆ blockMatrixSubalgebra ι R where
  toFun x := ⟨toBlockMatrixLieHom ι R x, x.right.property, rfl, rfl⟩
  invFun M := ⟨fun i ↦ M.val.toBlocks₁₂ i (), ⟨M.val.toBlocks₁₁, M.property.1⟩⟩
  map_add' x y := Subtype.ext ((toBlockMatrixLieHom ι R).map_add x y)
  map_smul' r x := Subtype.ext ((toBlockMatrixLieHom ι R).map_smul r x)
  map_lie' {x y} := Subtype.ext ((toBlockMatrixLieHom ι R).map_lie x y)
  left_inv x := by ext1 <;> rfl
  right_inv M := by
    apply Subtype.ext
    change Matrix.fromBlocks M.val.toBlocks₁₁
      (Matrix.replicateCol Unit (fun i ↦ M.val.toBlocks₁₂ i ())) 0 0 = M.val
    have hcol : Matrix.replicateCol Unit (fun i ↦ M.val.toBlocks₁₂ i ()) = M.val.toBlocks₁₂ := by
      ext i ⟨⟩; rfl
    obtain ⟨-, h21, h22⟩ := mem_blockMatrixSubalgebra_iff.mp M.property
    rw [hcol, ← h21, ← h22, Matrix.fromBlocks_toBlocks]

variable {ι R}

@[simp, grind =] theorem coe_equivBlockMatrixSubalgebra_apply (x : Euclidean ι R) :
    (equivBlockMatrixSubalgebra ι R x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) =
      toBlockMatrixLieHom ι R x := by rfl

@[simp, grind =] theorem equivBlockMatrixSubalgebra_symm_left (M : blockMatrixSubalgebra ι R) :
    ((equivBlockMatrixSubalgebra ι R).symm M).left = fun i ↦ M.val.toBlocks₁₂ i () := by rfl

@[simp, grind =] theorem equivBlockMatrixSubalgebra_symm_right (M : blockMatrixSubalgebra ι R) :
    ((equivBlockMatrixSubalgebra ι R).symm M).right =
      ⟨M.val.toBlocks₁₁, (mem_blockMatrixSubalgebra_iff.mp M.property).1⟩ := by rfl

end BlockMatrix

/-! ### 4. Graded derivations, dilation derivation, local restriction, and Levi-Civita vanishing -/

section Derivations

variable (ι R : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The translation dilation derivation $\delta \in \mathrm{Der}_R(\mathfrak{e}_\iota(R))$ with
underlying linear map `transEnd ι R`, acting as `0` on `rotationSubalgebra ι R` and as the
identity on `translationIdeal ι R`. -/
def dilationDeriv : LieDerivation R (Euclidean ι R) (Euclidean ι R) where
  toLinearMap := transEnd ι R
  leibniz' x y := by
    rw [bracket_eq]
    ext1 <;> simp [pi_lie_eq_zero]

variable {ι R}

@[simp]
private theorem map_mk_zero_zero {F M : Type*} [AddCommMonoid M] [FunLike F (Euclidean ι R) M]
    [ZeroHomClass F (Euclidean ι R) M] (f : F) :
    f { left := 0, right := 0 } = 0 :=
  map_zero f

@[simp, grind =] theorem coe_dilationDeriv :
    (dilationDeriv ι R : Euclidean ι R →ₗ[R] Euclidean ι R) = transEnd ι R := by rfl

/-- Pointwise evaluation of `dilationDeriv ι R`. -/
theorem dilationDeriv_apply (x : Euclidean ι R) : dilationDeriv ι R x = transEnd ι R x := by rfl

@[simp, grind =] theorem dilationDeriv_inl (v : ι → R) :
    dilationDeriv ι R (inl ι R v) = inl ι R v := transEnd_inl v

@[simp, grind =] theorem dilationDeriv_inr (A : Orthogonal.so ι R) :
    dilationDeriv ι R (inr ι R A) = 0 := transEnd_inr A

@[simp, grind =] theorem dilationDeriv_eGen (i j : ι) :
    dilationDeriv ι R (eGen i j) = 0 := transEnd_eGen i j

@[simp, grind =] theorem dilationDeriv_hGen (k : ι) :
    dilationDeriv ι R (hGen k) = hGen k := transEnd_hGen k

/-- Whenever `ι` is nonempty, `R` is nontrivial, and `2` is a unit in `R`, the translation
dilation derivation `dilationDeriv ι R` is not an inner derivation of `Euclidean ι R`. -/
theorem dilationDeriv_notMem_innerIdeal [Nonempty ι] [Nontrivial R] (h2 : IsUnit (2 : R)) :
    dilationDeriv ι R ∉ LieDerivation.innerIdeal R (Euclidean ι R) := by
  intro hmem
  obtain ⟨z, hz⟩ := LieDerivation.mem_innerIdeal_iff.mp hmem
  obtain ⟨k⟩ := ‹Nonempty ι›
  have hk := congrFun (congrArg SemiDirectSum.left
    (LieDerivation.congr_fun hz (hGen (R := R) k))) k
  rw [LieDerivation.ad_apply_apply, dilationDeriv_hGen, bracket_eq] at hk
  simp only [hGen_left, hGen_right, ZeroMemClass.coe_zero, Matrix.zero_mulVec, sub_zero,
    Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_eq_same,
    Orthogonal.diag_eq_zero_of_mem_so h2 z.right.property k] at hk
  exact zero_ne_one hk

private theorem evenLinear_apply (D : LieDerivation R (Euclidean ι R) (Euclidean ι R))
    (x : Euclidean ι R) :
    (rotEnd ι R ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ rotEnd ι R +
      transEnd ι R ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ transEnd ι R) x =
    ⟨(D (inl ι R x.left)).left, (D (inr ι R x.right)).right⟩ :=
  SemiDirectSum.ext (zero_add _) (add_zero _)

private theorem oddLinear_apply (D : LieDerivation R (Euclidean ι R) (Euclidean ι R))
    (x : Euclidean ι R) :
    (rotEnd ι R ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ transEnd ι R +
      transEnd ι R ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ rotEnd ι R) x =
    ⟨(D (inr ι R x.right)).left, (D (inl ι R x.left)).right⟩ :=
  SemiDirectSum.ext (zero_add _) (add_zero _)

/-- The even $\mathbb{Z}/2\mathbb{Z}$-graded component `D₀ = p₀ ∘ D ∘ p₀ + p₁ ∘ D ∘ p₁` of any
derivation `D` on `Euclidean ι R`, which is again a Lie derivation preserving both
`rotationSubalgebra ι R` and `translationIdeal ι R`. -/
def evenPart (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) :
    LieDerivation R (Euclidean ι R) (Euclidean ι R) where
  toLinearMap :=
    rotEnd ι R ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ rotEnd ι R +
      transEnd ι R ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ transEnd ι R
  leibniz' x y := by
    rw [evenLinear_apply, evenLinear_apply, evenLinear_apply, bracket_eq, bracket_eq, bracket_eq,
      SemiDirectSum.sub_eq_mk]
    have hrr := congrArg SemiDirectSum.right
      (D.apply_lie_eq_sub (inr ι R x.right) (inr ι R y.right))
    rw [lie_inr_inr, SemiDirectSum.sub_eq_mk, bracket_eq, bracket_eq] at hrr
    have hrl1 := congrArg SemiDirectSum.left
      (D.apply_lie_eq_sub (inr ι R x.right) (inl ι R y.left))
    have hrl2 := congrArg SemiDirectSum.left
      (D.apply_lie_eq_sub (inr ι R y.right) (inl ι R x.left))
    rw [lie_inr_inl, SemiDirectSum.sub_eq_mk, bracket_eq, bracket_eq] at hrl1 hrl2
    ext1
    · dsimp only; rw [map_sub (inl ι R), map_sub D, SemiDirectSum.sub_eq_mk, hrl1, hrl2]
      simp only [inr_left, inr_right, inl_left, inl_right, ZeroMemClass.coe_zero,
        Matrix.zero_mulVec, Matrix.mulVec_zero, sub_zero, zero_sub]; abel
    · dsimp only; rw [hrr]; simp only [inr_right]

/-- The odd $\mathbb{Z}/2\mathbb{Z}$-graded component `D₁ = p₀ ∘ D ∘ p₁ + p₁ ∘ D ∘ p₀` of any
derivation `D` on `Euclidean ι R`, which is again a Lie derivation exchanging
`rotationSubalgebra ι R` and `translationIdeal ι R`. -/
def oddPart (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) :
    LieDerivation R (Euclidean ι R) (Euclidean ι R) where
  toLinearMap :=
    rotEnd ι R ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ transEnd ι R +
      transEnd ι R ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ rotEnd ι R
  leibniz' x y := by
    rw [oddLinear_apply, oddLinear_apply, oddLinear_apply, bracket_eq, bracket_eq, bracket_eq,
      SemiDirectSum.sub_eq_mk]
    have hrr_left := congrArg SemiDirectSum.left
      (D.apply_lie_eq_sub (inr ι R x.right) (inr ι R y.right))
    rw [lie_inr_inr, SemiDirectSum.sub_eq_mk, bracket_eq, bracket_eq] at hrr_left
    have hrl1 := congrArg SemiDirectSum.right
      (D.apply_lie_eq_sub (inr ι R x.right) (inl ι R y.left))
    have hrl2 := congrArg SemiDirectSum.right
      (D.apply_lie_eq_sub (inr ι R y.right) (inl ι R x.left))
    rw [lie_inr_inl, SemiDirectSum.sub_eq_mk, bracket_eq, bracket_eq] at hrl1 hrl2
    have hll := congrArg SemiDirectSum.left
      (D.apply_lie_eq_sub (inl ι R x.left) (inl ι R y.left))
    rw [lie_inl_inl, map_zero, SemiDirectSum.zero_eq_mk, SemiDirectSum.sub_eq_mk,
      bracket_eq, bracket_eq] at hll
    simp only [inl_left, inl_right, ZeroMemClass.coe_zero, Matrix.zero_mulVec, zero_sub] at hll
    ext1
    · dsimp only; rw [hrr_left]; simp only [inr_left, inr_right, Matrix.mulVec_zero, sub_zero]
      calc
        x.right.val *ᵥ (D (inr ι R y.right)).left - y.right.val *ᵥ (D (inr ι R x.right)).left
          = x.right.val *ᵥ (D (inr ι R y.right)).left -
              y.right.val *ᵥ (D (inr ι R x.right)).left + 0 := (add_zero _).symm
        _ = x.right.val *ᵥ (D (inr ι R y.right)).left -
              y.right.val *ᵥ (D (inr ι R x.right)).left +
              (-((D (inl ι R y.left)).right.val *ᵥ x.left) -
                -((D (inl ι R x.left)).right.val *ᵥ y.left)) := by rw [hll]
        _ = _ := by abel
    · dsimp only; rw [map_sub (inl ι R), map_sub D, SemiDirectSum.sub_eq_mk, hrl1, hrl2]
      simp only [inr_right, inl_right, zero_lie, sub_zero]

/-- Underlying linear map of `PaperLib.LieAlgebra.Euclidean.evenPart`. -/
theorem coe_evenPart (D : _root_.LieDerivation R (Euclidean ι R) (Euclidean ι R)) :
    (evenPart D : Euclidean ι R →ₗ[R] Euclidean ι R) =
      rotEnd ι R ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ rotEnd ι R +
        transEnd ι R ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ transEnd ι R := by rfl

/-- Underlying linear map of `PaperLib.LieAlgebra.Euclidean.oddPart`. -/
theorem coe_oddPart (D : _root_.LieDerivation R (Euclidean ι R) (Euclidean ι R)) :
    (oddPart D : Euclidean ι R →ₗ[R] Euclidean ι R) =
      rotEnd ι R ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ transEnd ι R +
        transEnd ι R ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ rotEnd ι R := by rfl

@[simp, grind =] theorem evenPart_left
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (x : Euclidean ι R) :
    (evenPart D x).left = (D (inl ι R x.left)).left := zero_add _

@[simp, grind =] theorem evenPart_right
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (x : Euclidean ι R) :
    (evenPart D x).right = (D (inr ι R x.right)).right := add_zero _

@[simp, grind =] theorem oddPart_left
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (x : Euclidean ι R) :
    (oddPart D x).left = (D (inr ι R x.right)).left := zero_add _

@[simp, grind =] theorem oddPart_right
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (x : Euclidean ι R) :
    (oddPart D x).right = (D (inl ι R x.left)).right := add_zero _

/-- Action of `evenPart D` on `inl ι R v`. -/
theorem evenPart_inl (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (v : ι → R) :
    evenPart D (inl ι R v) = transEnd ι R (D (inl ι R v)) := by ext1 <;> simp

/-- Action of `evenPart D` on `inr ι R A`. -/
theorem evenPart_inr
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (A : Orthogonal.so ι R) :
    evenPart D (inr ι R A) = rotEnd ι R (D (inr ι R A)) := by ext1 <;> simp

/-- Action of `oddPart D` on `inl ι R v`. -/
theorem oddPart_inl (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (v : ι → R) :
    oddPart D (inl ι R v) = rotEnd ι R (D (inl ι R v)) := by ext1 <;> simp

/-- Action of `oddPart D` on `inr ι R A`. -/
theorem oddPart_inr
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (A : Orthogonal.so ι R) :
    oddPart D (inr ι R A) = transEnd ι R (D (inr ι R A)) := by ext1 <;> simp

/-- Every derivation `D` of `Euclidean ι R` decomposes into its even and odd graded derivations:
`D = evenPart D + oddPart D`. -/
theorem eq_evenPart_add_oddPart (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) :
    D = evenPart D + oddPart D := by
  ext x : 1
  calc
    D x = D (inl ι R x.left + inr ι R x.right) := by rw [← eq_inl_add_inr x]
    _ = D (inl ι R x.left) + D (inr ι R x.right) := map_add D _ _
    _ = evenPart D x + oddPart D x := by ext1 <;> simp [add_comm]

/-- `evenPart D` maps `inl ι R v` into `translationIdeal ι R`. -/
theorem evenPart_inl_mem_translationIdeal
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (v : ι → R) :
    evenPart D (inl ι R v) ∈ translationIdeal ι R := by simp [mem_translationIdeal_iff]

/-- `evenPart D` maps `inr ι R A` into `rotationSubalgebra ι R`. -/
theorem evenPart_inr_mem_rotationSubalgebra
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (A : Orthogonal.so ι R) :
    evenPart D (inr ι R A) ∈ rotationSubalgebra ι R := by simp [mem_rotationSubalgebra_iff]

/-- `oddPart D` maps `inl ι R v` into `rotationSubalgebra ι R`. -/
theorem oddPart_inl_mem_rotationSubalgebra
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (v : ι → R) :
    oddPart D (inl ι R v) ∈ rotationSubalgebra ι R := by simp [mem_rotationSubalgebra_iff]

/-- `oddPart D` maps `inr ι R A` into `translationIdeal ι R`. -/
theorem oddPart_inr_mem_translationIdeal
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (A : Orthogonal.so ι R) :
    oddPart D (inr ι R A) ∈ translationIdeal ι R := by simp [mem_translationIdeal_iff]

@[simp, grind =] theorem evenPart_dilationDeriv :
    evenPart (dilationDeriv ι R) = dilationDeriv ι R := by
  ext x : 1; ext1 <;> simp [dilationDeriv_apply]

@[simp, grind =] theorem oddPart_dilationDeriv : oddPart (dilationDeriv ι R) = 0 := by
  ext x : 1; ext1 <;> simp

@[simp, grind =] theorem evenPart_evenPart
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) :
    evenPart (evenPart D) = evenPart D := by ext x : 1; ext1 <;> simp

@[simp, grind =] theorem oddPart_oddPart
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) :
    oddPart (oddPart D) = oddPart D := by ext x : 1; ext1 <;> simp

@[simp, grind =] theorem evenPart_oddPart
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) :
    evenPart (oddPart D) = 0 := by ext x : 1; ext1 <;> simp

@[simp, grind =] theorem oddPart_evenPart
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) :
    oddPart (evenPart D) = 0 := by ext x : 1; ext1 <;> simp

/-- Compression `projRot ∘ D ∘ inr` of a Lie derivation `D` on `Euclidean ι R` to a Lie derivation
on `Orthogonal.so ι R`. -/
def restrictDerivToSo (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) :
    LieDerivation R (Orthogonal.so ι R) (Orthogonal.so ι R) where
  toLinearMap :=
    (projRot ι R).toLinearMap ∘ₗ (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ (inr ι R).toLinearMap
  leibniz' A B := by
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieDerivation.coeFn_coe]
    rw [(inr ι R).map_lie, D.apply_lie_eq_sub, map_sub, (projRot ι R).map_lie,
      (projRot ι R).map_lie]
    simp only [projRot_apply, inr_right]

/-- Underlying linear map of `PaperLib.LieAlgebra.Euclidean.restrictDerivToSo`. -/
theorem coe_restrictDerivToSo (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) :
    (restrictDerivToSo D : Orthogonal.so ι R →ₗ[R] Orthogonal.so ι R) =
      (projRot ι R).toLinearMap ∘ₗ
        (D : Euclidean ι R →ₗ[R] Euclidean ι R) ∘ₗ (inr ι R).toLinearMap := by rfl

@[simp, grind =] theorem restrictDerivToSo_apply
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (A : Orthogonal.so ι R) :
    restrictDerivToSo D A = (D (inr ι R A)).right := by rfl

/-- Embedding `restrictDerivToSo D A` via `inr` recovers `evenPart D (inr ι R A)`. -/
theorem inr_restrictDerivToSo_apply
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (A : Orthogonal.so ι R) :
    inr ι R (restrictDerivToSo D A) = evenPart D (inr ι R A) := by ext1 <;> simp

/-- **Restriction of local derivations to `Orthogonal.so ι R`**: for any local Lie derivation `Δ`
on `Euclidean ι R`, the compressed linear map `projRot ∘ Δ ∘ inr` is a local Lie derivation on
`Orthogonal.so ι R`. -/
theorem isLocalDerivation_projRot_comp_inr
    {Δ : Euclidean ι R →ₗ[R] Euclidean ι R} (hΔ : _root_.LieDerivation.IsLocalDerivation Δ) :
    _root_.LieDerivation.IsLocalDerivation
      ((projRot ι R).toLinearMap ∘ₗ Δ ∘ₗ (inr ι R).toLinearMap) := by
  rw [_root_.LieDerivation.isLocalDerivation_iff] at hΔ ⊢
  intro A
  obtain ⟨D, hD⟩ := hΔ (inr ι R A)
  exact ⟨restrictDerivToSo D, by
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, restrictDerivToSo_apply, hD,
      projRot_apply]⟩

/-- **Levi-Civita vanishing on translation generators**: whenever `2` is a unit in `R`, the odd
component `oddPart D` of every derivation `D` on `Euclidean ι R` vanishes on every generator
`hGen k`. -/
@[simp, grind =] theorem oddPart_hGen_eq_zero (h2 : IsUnit (2 : R))
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (k : ι) :
    oddPart D (hGen k) = 0 := by
  let A : ι → Orthogonal.so ι R := fun m ↦ (oddPart D (hGen m)).right
  have hskew : ∀ m p q : ι, (A m).val p q = -(A m).val q p := fun m p q ↦ by
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun ((Orthogonal.mem_so ι R (A m).val).mp (A m).property) q) p
  have hsymm : ∀ m n p : ι, (A m).val p n = (A n).val p m := by
    intro m n p
    have h0 : oddPart D ⁅hGen (R := R) n, hGen (R := R) m⁆ = 0 := by rw [lie_hGen_hGen, map_zero]
    rw [(oddPart D).apply_lie_eq_sub] at h0
    have hp := congrFun (congrArg SemiDirectSum.left h0) p
    rw [SemiDirectSum.sub_eq_mk, bracket_eq, bracket_eq] at hp
    simp only [hGen_left, hGen_right, oddPart_left, ZeroMemClass.coe_zero, Matrix.zero_mulVec,
      zero_sub, Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, Matrix.mulVec_single_one,
      Matrix.col_apply, SemiDirectSum.zero_eq_mk, Pi.zero_apply] at hp
    exact neg_add_eq_zero.mp hp
  have hentry : ∀ p m : ι, (A k).val p m = 0 := by
    intro p m
    have hneg : (A k).val p m = -(A k).val p m := calc
      (A k).val p m = -(A k).val m p := hskew k p m
      _ = -(A p).val m k := by rw [hsymm k p m]
      _ = (A p).val k m := by rw [hskew p m k, neg_neg]
      _ = (A m).val k p := hsymm p m k
      _ = -(A m).val p k := hskew m k p
      _ = -(A k).val p m := by rw [hsymm m k p]
    have htwo : (2 : R) * (A k).val p m = 0 := by
      rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hneg
    exact h2.mul_left_cancel (by simpa using htwo)
  ext1
  · simp
  · exact Subtype.ext (Matrix.ext hentry)

/-- **Levi-Civita vanishing on the translation ideal**: whenever `2` is a unit in `R`, the odd
component `oddPart D` of every derivation `D` on `Euclidean ι R` vanishes identically on
`inl ι R v` for all `v : ι → R`. -/
@[simp, grind =] theorem oddPart_inl_eq_zero (h2 : IsUnit (2 : R))
    (D : LieDerivation R (Euclidean ι R) (Euclidean ι R)) (v : ι → R) :
    oddPart D (inl ι R v) = 0 := by
  rw [inl_eq_sum_hGen, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [map_smul, oddPart_hGen_eq_zero h2 D k, smul_zero]

/-- Whenever `2` is a unit in `R`, `translationIdeal ι R` is a characteristic Lie ideal of
`Euclidean ι R`. -/
theorem isCharacteristic_translationIdeal (h2 : IsUnit (2 : R)) :
    (translationIdeal ι R).IsCharacteristic where
  apply_mem D {x} hx := by
    have hx' : x = inl ι R x.left := SemiDirectSum.ext rfl (mem_translationIdeal_iff.mp hx)
    rw [hx', _root_.LieDerivation.congr_fun (eq_evenPart_add_oddPart D) (inl ι R x.left),
      _root_.LieDerivation.add_apply, oddPart_inl_eq_zero h2 D x.left, add_zero]
    exact evenPart_inl_mem_translationIdeal D x.left

end Derivations

/-! ### 5. Concrete `[Nontrivial]` witnesses on `Euclidean (Fin 4) ℚ` -/

section Witnesses
/-- The 4-dimensional rational Euclidean Lie algebra `Euclidean (Fin 4) ℚ` has dimension
`4.choose 2 + 4 = 10`. -/
theorem finrank_euclidean_fin_four_rat : Module.finrank ℚ (Euclidean (Fin 4) ℚ) = 10 := by
  have h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  rw [finrank_eq h2, Fintype.card_fin]; decide

/-- The 4-dimensional rational Euclidean Lie algebra `Euclidean (Fin 4) ℚ` is non-abelian. -/
theorem not_isLieAbelian_euclidean_fin_four_rat : ¬ IsLieAbelian (Euclidean (Fin 4) ℚ) := by
  intro h
  have hcomm : ⁅eGen (R := ℚ) (0 : Fin 4) 1, hGen (R := ℚ) (1 : Fin 4)⁆ = 0 :=
    trivial_lie_zero (Euclidean (Fin 4) ℚ) (Euclidean (Fin 4) ℚ) _ _
  rw [lie_eGen_hGen_right (by decide : (0 : Fin 4) ≠ 1)] at hcomm
  have h01 := congrFun (congrArg SemiDirectSum.left hcomm) 0; simp at h01
end Witnesses
end Euclidean
end PaperLib.LieAlgebra
