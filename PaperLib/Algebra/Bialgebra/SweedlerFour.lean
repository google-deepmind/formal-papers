module

public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.Coalgebra.Primitive
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The Quantum Plane, Sign-Twisted Bialgebras, and Sweedler's Four-Dimensional Hopf Algebra

This module extends `TauCeti.QuantumPlane` with its free-algebra quotient presentation and
non-commutativity criterion, equips the sign-twisted specialization `TauCeti.QuantumPlane (-1 : R)`
over a commutative ring `R` with its canonical non-commutative, non-cocommutative `R`-bialgebra
structure, and constructs Sweedler's four-dimensional `R`-Hopf algebra `HopfAlgebra.SweedlerFour R`
with its free rank-`4` basis, order-`4` antipode, universal algebra lift, and `RingQuot`
presentation:

1. **Presentation and non-commutativity of `TauCeti.QuantumPlane`**: over any commutative semiring
   `R`, uniqueness `TauCeti.QuantumPlane.lift_unique`, non-commutativity
   `TauCeti.QuantumPlane.x_mul_y_ne_y_mul_x` when `q ≠ 1`, and `R`-algebra equivalence
   `TauCeti.QuantumPlane.presentedAlgEquiv` with `RingQuot (TauCeti.QuantumPlane.Rel R q)`.
2. **Sign-twisted quantum plane bialgebra (`TauCeti.QuantumPlane (-1 : R)`)**: `R`-bialgebra
   structure with `Δ(x) = x ⊗ x`, `ε(x) = 1`, `Δ(y) = x ⊗ y + y ⊗ 1`, `ε(y) = 0`, uniqueness of
   `comulAlgHom` and `counitAlgHom`, and non-cocommutativity `comm_comul_y_ne_comul_y`.
3. **Sweedler's four-dimensional Hopf algebra (`HopfAlgebra.SweedlerFour R`)**: coordinate carrier
   `c₁ · 1 + c_g · g + c_x · x + c_{gx} · gx`, ordered `Fin 4` basis `basis`, `Bialgebra` and
   `HopfAlgebra` instances with antipode `S(1) = 1`, `S(g) = g`, `S(x) = -gx`, `S(gx) = x`
   (`S(S(x)) = -x`), rank-`4` formulas, `liftAlgHom`, and `presentedAlgEquiv`.

## Main declarations

- `TauCeti.QuantumPlane.x_mul_y_ne_y_mul_x`, `TauCeti.QuantumPlane.lift_unique`,
  `TauCeti.QuantumPlane.Rel`, `TauCeti.QuantumPlane.presentedAlgEquiv`: non-commutativity,
  uniqueness of universal lifts, and `RingQuot` presentation of `TauCeti.QuantumPlane q`.
- `TauCeti.QuantumPlane.comulAlgHom`, `TauCeti.QuantumPlane.counitAlgHom`,
  `TauCeti.QuantumPlane.instBialgebraNegOne`, `TauCeti.QuantumPlane.isGroupLikeElem_x_neg_one`,
  `TauCeti.QuantumPlane.isSkewPrimitiveElem_y_neg_one`,
  `TauCeti.QuantumPlane.comm_comul_y_ne_comul_y`: `R`-bialgebra structure and non-cocommutativity
  on `TauCeti.QuantumPlane (-1 : R)`.
- `HopfAlgebra.SweedlerFour`, `HopfAlgebra.SweedlerFour.g`, `HopfAlgebra.SweedlerFour.x`,
  `HopfAlgebra.SweedlerFour.gx`, `HopfAlgebra.SweedlerFour.basis`,
  `HopfAlgebra.SweedlerFour.instBialgebra`, `HopfAlgebra.SweedlerFour.instHopfAlgebra`,
  `HopfAlgebra.SweedlerFour.antipode_sq_x`,
  `HopfAlgebra.SweedlerFour.antipode_comp_antipode_ne_id`,
  `HopfAlgebra.SweedlerFour.comm_comul_x_ne_comul_x`: Sweedler's four-dimensional Hopf algebra.
- `HopfAlgebra.SweedlerFour.rank_eq_four`, `HopfAlgebra.SweedlerFour.finrank_eq_four`,
  `HopfAlgebra.SweedlerFour.liftAlgHom`, `HopfAlgebra.SweedlerFour.algHom_ext`,
  `HopfAlgebra.SweedlerFour.liftAlgHom_unique`, `HopfAlgebra.SweedlerFour.Rel`,
  `HopfAlgebra.SweedlerFour.presentedAlgEquiv`: rank-`4` theorems, universal algebra lift, and
  generators-and-relations presentation of `HopfAlgebra.SweedlerFour R`.

## References

* Tudor Pădurariu, *K-theoretic Hall algebras of quivers with potential as Hopf algebras*,
  arXiv:2106.05169 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Coalgebra Bialgebra TensorProduct

/-! ### 1. Universal presentation and non-commutativity of the quantum plane -/

namespace TauCeti.QuantumPlane

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over any nontrivial commutative semiring `R`, the quantum plane `TauCeti.QuantumPlane q` is
nontrivial (`1 ≠ 0`). -/
theorem nontrivial [Nontrivial R] (q : R) : Nontrivial (QuantumPlane q) := inferInstance

/-- Whenever `q ≠ 1` in `R`, the generators `x q` and `y q` of `TauCeti.QuantumPlane q` do not
commute: `x q * y q ≠ y q * x q`. -/
theorem x_mul_y_ne_y_mul_x {q : R} (hq : q ≠ 1) : x q * y q ≠ y q * x q := by
  intro h
  have hxy : (basis q).repr (x q * y q) (1, 1) = q := by
    rw [x_eq_basis, y_eq_basis, basis_mul_basis]; simp [Module.Basis.repr_self]
  have hyx : (basis q).repr (y q * x q) (1, 1) = 1 := by
    rw [y_eq_basis, x_eq_basis, basis_mul_basis]; simp [Module.Basis.repr_self]
  rw [h, hyx] at hxy
  exact hq hxy.symm

/-- Uniqueness of the universal `R`-algebra lift out of `TauCeti.QuantumPlane q`: any `R`-algebra
homomorphism `f : QuantumPlane q →ₐ[R] A` sending `x q ↦ a` and `y q ↦ b` equals
`TauCeti.QuantumPlane.lift a b h`. -/
theorem lift_unique {q : R} {A : Type*} [Semiring A] [Algebra R A] (a b : A)
    (h : a * b = q • (b * a)) {f : QuantumPlane q →ₐ[R] A}
    (hx : f (x q) = a) (hy : f (y q) = b) : f = lift a b h :=
  algHom_ext (hx.trans (lift_x h).symm) (hy.trans (lift_y h).symm)

variable (R) in
/-- Defining `q`-commutation relation `X Y = q (Y X)` on `FreeAlgebra R Bool` (`true` represents
`x` and `false` represents `y`) for the two-variable quantum plane `R⟨X, Y⟩ / ⟨X Y - q Y X⟩`. -/
inductive Rel (q : R) : FreeAlgebra R Bool → FreeAlgebra R Bool → Prop
  /-- The `q`-commutation relation `X Y = q (Y X)`. -/
  | xy : Rel q (FreeAlgebra.ι R true * FreeAlgebra.ι R false)
      (q • (FreeAlgebra.ι R false * FreeAlgebra.ι R true))

variable (R) in
/-- Canonical `R`-algebra isomorphism between the free-algebra quotient presentation
`RingQuot (TauCeti.QuantumPlane.Rel R q)` and `TauCeti.QuantumPlane q`. -/
noncomputable def presentedAlgEquiv (q : R) :
    RingQuot (Rel R q) ≃ₐ[R] QuantumPlane q :=
  let mkQ := RingQuot.mkAlgHom R (Rel R q)
  let fwd : RingQuot (Rel R q) →ₐ[R] QuantumPlane q :=
    RingQuot.liftAlgHom R
      ⟨FreeAlgebra.lift R (fun b : Bool ↦ if b then x q else y q), by
        rintro _ _ ⟨⟩; simpa using x_mul_y q⟩
  let bwd : QuantumPlane q →ₐ[R] RingQuot (Rel R q) :=
    lift (mkQ (FreeAlgebra.ι R true)) (mkQ (FreeAlgebra.ι R false)) <| by
      rw [← map_mul, ← map_mul, ← map_smul]; exact RingQuot.mkAlgHom_rel R Rel.xy
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext (by simp [fwd, bwd, mkQ]) (by simp [fwd, bwd, mkQ]))
    (by
      apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext
      ext b; cases b <;> simp [fwd, bwd, mkQ])

variable (R) in
/-- Definitional underlying `R`-algebra homomorphism of
`TauCeti.QuantumPlane.presentedAlgEquiv`. -/
theorem presentedAlgEquiv_def (q : R) :
    (presentedAlgEquiv R q : RingQuot (Rel R q) →ₐ[R] QuantumPlane q) =
      RingQuot.liftAlgHom R
        ⟨FreeAlgebra.lift R (fun b : Bool ↦ if b then x q else y q), by
          rintro _ _ ⟨⟩; simpa using x_mul_y q⟩ := rfl

/-- `TauCeti.QuantumPlane.presentedAlgEquiv R q` sends the coset of `X` (`true`) to `x q`. -/
@[simp, grind =]
theorem presentedAlgEquiv_mk_true (q : R) :
    presentedAlgEquiv R q (RingQuot.mkAlgHom R (Rel R q) (FreeAlgebra.ι R true)) = x q := by
  rw [← AlgEquiv.coe_toAlgHom, presentedAlgEquiv_def]; simp

/-- `TauCeti.QuantumPlane.presentedAlgEquiv R q` sends the coset of `Y` (`false`) to `y q`. -/
@[simp, grind =]
theorem presentedAlgEquiv_mk_false (q : R) :
    presentedAlgEquiv R q (RingQuot.mkAlgHom R (Rel R q) (FreeAlgebra.ι R false)) = y q := by
  rw [← AlgEquiv.coe_toAlgHom, presentedAlgEquiv_def]; simp

/-- The inverse of `TauCeti.QuantumPlane.presentedAlgEquiv R q` sends `x q` to the coset of `X`
(`true`). -/
@[simp, grind =]
theorem presentedAlgEquiv_symm_x (q : R) :
    (presentedAlgEquiv R q).symm (x q) =
      RingQuot.mkAlgHom R (Rel R q) (FreeAlgebra.ι R true) := by
  apply (presentedAlgEquiv R q).injective; simp

/-- The inverse of `TauCeti.QuantumPlane.presentedAlgEquiv R q` sends `y q` to the coset of `Y`
(`false`). -/
@[simp, grind =]
theorem presentedAlgEquiv_symm_y (q : R) :
    (presentedAlgEquiv R q).symm (y q) =
      RingQuot.mkAlgHom R (Rel R q) (FreeAlgebra.ι R false) := by
  apply (presentedAlgEquiv R q).injective; simp

end CommSemiring

/-! ### 2. The sign-twisted quantum plane bialgebra `TauCeti.QuantumPlane (-1 : R)` -/

section SignTwistedBialgebra

variable {R : Type*} [CommRing R]

/-- Skew-commutation relation `x (-1) * y (-1) = -(y (-1) * x (-1))` in the sign-twisted quantum
plane `TauCeti.QuantumPlane (-1 : R)`. -/
@[simp, grind =]
theorem x_mul_y_neg_one : x (-1 : R) * y (-1 : R) = -(y (-1 : R) * x (-1 : R)) := by
  simpa using x_mul_y (-1 : R)

/-- Equivalent skew-commutation relation `y (-1) * x (-1) = -(x (-1) * y (-1))` in the
sign-twisted quantum plane `TauCeti.QuantumPlane (-1 : R)`. -/
theorem y_mul_x_neg_one : y (-1 : R) * x (-1 : R) = -(x (-1 : R) * y (-1 : R)) := by
  rw [x_mul_y_neg_one, neg_neg]

/-- Comultiplication `R`-algebra homomorphism on the sign-twisted quantum plane
`TauCeti.QuantumPlane (-1 : R)` sending `x (-1) ↦ x (-1) ⊗ x (-1)` and
`y (-1) ↦ x (-1) ⊗ y (-1) + y (-1) ⊗ 1`. -/
noncomputable def comulAlgHom :
    QuantumPlane (-1 : R) →ₐ[R] QuantumPlane (-1 : R) ⊗[R] QuantumPlane (-1 : R) :=
  lift (x (-1 : R) ⊗ₜ[R] x (-1 : R))
    (x (-1 : R) ⊗ₜ[R] y (-1 : R) + y (-1 : R) ⊗ₜ[R] 1) <| by
    rw [mul_add, add_mul, smul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, smul_tmul', smul_tmul', x_mul_y_neg_one, mul_one,
      one_mul, tmul_neg]
    have h1 : (-1 : R) • (x (-1 : R) * x (-1 : R)) = -(x (-1 : R) * x (-1 : R)) :=
      neg_one_smul R _
    have h2 : (-1 : R) • (y (-1 : R) * x (-1 : R)) = -(y (-1 : R) * x (-1 : R)) :=
      neg_one_smul R _
    rw [h1, h2, neg_tmul, neg_tmul]

/-- Definitional unfolding of `TauCeti.QuantumPlane.comulAlgHom` via `lift`. -/
theorem comulAlgHom_def :
    (comulAlgHom :
      QuantumPlane (-1 : R) →ₐ[R] QuantumPlane (-1 : R) ⊗[R] QuantumPlane (-1 : R)) =
      lift (x (-1 : R) ⊗ₜ[R] x (-1 : R))
        (x (-1 : R) ⊗ₜ[R] y (-1 : R) + y (-1 : R) ⊗ₜ[R] 1) (by
          rw [mul_add, add_mul, smul_add, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, smul_tmul', smul_tmul', x_mul_y_neg_one, mul_one,
            one_mul, tmul_neg]
          have h1 : (-1 : R) • (x (-1 : R) * x (-1 : R)) = -(x (-1 : R) * x (-1 : R)) :=
            neg_one_smul R _
          have h2 : (-1 : R) • (y (-1 : R) * x (-1 : R)) = -(y (-1 : R) * x (-1 : R)) :=
            neg_one_smul R _
          rw [h1, h2, neg_tmul, neg_tmul]) := rfl

/-- `TauCeti.QuantumPlane.comulAlgHom` sends `x (-1)` to `x (-1) ⊗ₜ[R] x (-1)`. -/
@[simp, grind =]
theorem comulAlgHom_x : comulAlgHom (x (-1 : R)) = x (-1 : R) ⊗ₜ[R] x (-1 : R) := lift_x _

/-- `TauCeti.QuantumPlane.comulAlgHom` sends `y (-1)` to
`x (-1) ⊗ₜ[R] y (-1) + y (-1) ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem comulAlgHom_y :
    comulAlgHom (y (-1 : R)) = x (-1 : R) ⊗ₜ[R] y (-1 : R) + y (-1 : R) ⊗ₜ[R] 1 := lift_y _

/-- `TauCeti.QuantumPlane.comulAlgHom` is the unique `R`-algebra homomorphism out of
`TauCeti.QuantumPlane (-1 : R)` sending `x (-1) ↦ x (-1) ⊗ x (-1)` and
`y (-1) ↦ x (-1) ⊗ y (-1) + y (-1) ⊗ 1`. -/
theorem comulAlgHom_unique
    {f : QuantumPlane (-1 : R) →ₐ[R] QuantumPlane (-1 : R) ⊗[R] QuantumPlane (-1 : R)}
    (hx : f (x (-1 : R)) = x (-1 : R) ⊗ₜ[R] x (-1 : R))
    (hy : f (y (-1 : R)) = x (-1 : R) ⊗ₜ[R] y (-1 : R) + y (-1 : R) ⊗ₜ[R] 1) :
    f = comulAlgHom :=
  lift_unique _ _ _ hx hy

/-- Counit `R`-algebra homomorphism on the sign-twisted quantum plane
`TauCeti.QuantumPlane (-1 : R)` sending `x (-1) ↦ 1` and `y (-1) ↦ 0`. -/
noncomputable def counitAlgHom : QuantumPlane (-1 : R) →ₐ[R] R := lift 1 0 (by simp)

/-- Definitional unfolding of `TauCeti.QuantumPlane.counitAlgHom` via `lift`. -/
theorem counitAlgHom_def : (counitAlgHom : QuantumPlane (-1 : R) →ₐ[R] R) = lift 1 0 (by simp) :=
  rfl

/-- `TauCeti.QuantumPlane.counitAlgHom` evaluates to `1` on `x (-1)`. -/
@[simp, grind =] theorem counitAlgHom_x : counitAlgHom (x (-1 : R)) = 1 := lift_x _

/-- `TauCeti.QuantumPlane.counitAlgHom` evaluates to `0` on `y (-1)`. -/
@[simp, grind =] theorem counitAlgHom_y : counitAlgHom (y (-1 : R)) = 0 := lift_y _

/-- `TauCeti.QuantumPlane.counitAlgHom` is the unique `R`-algebra homomorphism
`QuantumPlane (-1 : R) →ₐ[R] R` sending `x (-1) ↦ 1` and `y (-1) ↦ 0`. -/
theorem counitAlgHom_unique {f : QuantumPlane (-1 : R) →ₐ[R] R}
    (hx : f (x (-1 : R)) = 1) (hy : f (y (-1 : R)) = 0) : f = counitAlgHom :=
  lift_unique 1 0 _ hx hy

/-- Canonical `R`-bialgebra structure on the sign-twisted quantum plane
`TauCeti.QuantumPlane (-1 : R)` with `Δ(x) = x ⊗ x`, `Δ(y) = x ⊗ y + y ⊗ 1`, `ε(x) = 1`, and
`ε(y) = 0`. -/
noncomputable instance instBialgebraNegOne : Bialgebra R (QuantumPlane (-1 : R)) :=
  Bialgebra.ofAlgHom comulAlgHom counitAlgHom
    (algHom_ext (by simp) (by
      simp only [AlgHom.comp_apply, comulAlgHom_y, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, comulAlgHom_x, map_one, Algebra.TensorProduct.one_def, add_tmul,
        tmul_add]
      abel))
    (algHom_ext (by simp) (by simp))
    (algHom_ext (by simp) (by simp))

/-- Comultiplication of the group-like generator `x (-1)` in `TauCeti.QuantumPlane (-1 : R)`. -/
@[simp, grind =]
theorem comul_x_neg_one : comul (R := R) (x (-1 : R)) = x (-1 : R) ⊗ₜ[R] x (-1 : R) :=
  comulAlgHom_x

/-- Comultiplication of the `(x (-1), 1)`-skew-primitive generator `y (-1)` in
`TauCeti.QuantumPlane (-1 : R)`. -/
@[simp, grind =]
theorem comul_y_neg_one :
    comul (R := R) (y (-1 : R)) = x (-1 : R) ⊗ₜ[R] y (-1 : R) + y (-1 : R) ⊗ₜ[R] 1 :=
  comulAlgHom_y

/-- Counit of the group-like generator `x (-1)` in `TauCeti.QuantumPlane (-1 : R)`. -/
@[simp, grind =] theorem counit_x_neg_one : counit (R := R) (x (-1 : R)) = 1 := counitAlgHom_x

/-- Counit of the `(x (-1), 1)`-skew-primitive generator `y (-1)` in
`TauCeti.QuantumPlane (-1 : R)`. -/
@[simp, grind =] theorem counit_y_neg_one : counit (R := R) (y (-1 : R)) = 0 := counitAlgHom_y

/-- The generator `x (-1)` of `TauCeti.QuantumPlane (-1 : R)` is group-like. -/
theorem isGroupLikeElem_x_neg_one : IsGroupLikeElem R (x (-1 : R)) :=
  ⟨counit_x_neg_one, comul_x_neg_one⟩

/-- The generator `y (-1)` of `TauCeti.QuantumPlane (-1 : R)` is `(x (-1), 1)`-skew-primitive. -/
theorem isSkewPrimitiveElem_y_neg_one : IsSkewPrimitiveElem R (x (-1 : R)) 1 (y (-1 : R)) :=
  ⟨counit_y_neg_one, comul_y_neg_one⟩

/-- Over any nontrivial commutative ring `R`, the sign-twisted quantum plane bialgebra
`TauCeti.QuantumPlane (-1 : R)` is non-cocommutative, witnessed by
`τ(Δ(y (-1))) ≠ Δ(y (-1))`. -/
theorem comm_comul_y_ne_comul_y [Nontrivial R] :
    TensorProduct.comm R (QuantumPlane (-1 : R)) (QuantumPlane (-1 : R))
        (comul (R := R) (y (-1 : R))) ≠ comul (R := R) (y (-1 : R)) := by
  intro hcomm
  let fx : QuantumPlane (-1 : R) →ₗ[R] R := (basis (-1 : R)).coord (0, 1)
  let fy : QuantumPlane (-1 : R) →ₗ[R] R := (basis (-1 : R)).coord (1, 0)
  let φ : QuantumPlane (-1 : R) ⊗[R] QuantumPlane (-1 : R) →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map fx fy
  have hφ := congrArg φ hcomm
  have hfx_x : fx (x (-1 : R)) = 1 := by simp [fx, x_eq_basis]
  have hfx_y : fx (y (-1 : R)) = 0 := by
    simp [fx, y_eq_basis, Module.Basis.coord_apply, Module.Basis.repr_self]
  have hfx_1 : fx 1 = 0 := by
    simp [fx, ← basis_zero_zero (-1 : R), Module.Basis.coord_apply, Module.Basis.repr_self]
  have hfy_y : fy (y (-1 : R)) = 1 := by simp [fy, y_eq_basis]
  have hfy_1 : fy 1 = 0 := by
    simp [fy, ← basis_zero_zero (-1 : R), Module.Basis.coord_apply, Module.Basis.repr_self]
  simp only [φ, comul_y_neg_one, map_add, LinearMap.comp_apply, TensorProduct.comm_tmul,
    TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, hfx_x, hfx_y,
      hfx_1,
    hfy_y, hfy_1, zero_smul, one_smul, add_zero] at hφ
  exact one_ne_zero hφ.symm

end SignTwistedBialgebra

end TauCeti.QuantumPlane

/-! ### 3. Sweedler's four-dimensional Hopf algebra `HopfAlgebra.SweedlerFour` -/

universe u

namespace HopfAlgebra

/-- Sweedler's four-dimensional Hopf algebra `H₄(R)` over a commutative ring `R`, represented in
the ordered `R`-basis `(1, g, x, gx)` by coordinates `c1 · 1 + cg · g + cx · x + cgx · gx`. -/
@[ext]
structure SweedlerFour (R : Type u) where
  /-- Coordinate of the multiplicative identity `1`. -/
  c1 : R
  /-- Coordinate of the group-like involution `g` (`g² = 1`). -/
  cg : R
  /-- Coordinate of the `(g, 1)`-skew-primitive square-zero generator `x` (`x² = 0`). -/
  cx : R
  /-- Coordinate of the product basis element `gx = g * x`. -/
  cgx : R

namespace SweedlerFour

section SMul

variable {R : Type u} {S : Type*} [SMul S R]

/-- Coordinatewise scalar multiplication on `HopfAlgebra.SweedlerFour R`. -/
instance instSMul : SMul S (SweedlerFour R) :=
  ⟨fun s u ↦ ⟨s • u.c1, s • u.cg, s • u.cx, s • u.cgx⟩⟩

/-- `c1`-coordinate of `s • u` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem smul_c1 (s : S) (u : SweedlerFour R) : (s • u).c1 = s • u.c1 := rfl

/-- `cg`-coordinate of `s • u` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem smul_cg (s : S) (u : SweedlerFour R) : (s • u).cg = s • u.cg := rfl

/-- `cx`-coordinate of `s • u` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem smul_cx (s : S) (u : SweedlerFour R) : (s • u).cx = s • u.cx := rfl

/-- `cgx`-coordinate of `s • u` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem smul_cgx (s : S) (u : SweedlerFour R) : (s • u).cgx = s • u.cgx := rfl

end SMul

section RingAndHopf

variable {R : Type u} [CommRing R]

/-- Zero element `(0, 0, 0, 0)` of `HopfAlgebra.SweedlerFour R`. -/
instance instZero : Zero (SweedlerFour R) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Multiplicative identity `1 = (1, 0, 0, 0)` of `HopfAlgebra.SweedlerFour R`. -/
instance instOne : One (SweedlerFour R) := ⟨⟨1, 0, 0, 0⟩⟩

/-- Coordinatewise addition on `HopfAlgebra.SweedlerFour R`. -/
instance instAdd : Add (SweedlerFour R) :=
  ⟨fun u v ↦ ⟨u.c1 + v.c1, u.cg + v.cg, u.cx + v.cx, u.cgx + v.cgx⟩⟩

/-- Coordinatewise negation on `HopfAlgebra.SweedlerFour R`. -/
instance instNeg : Neg (SweedlerFour R) :=
  ⟨fun u ↦ ⟨-u.c1, -u.cg, -u.cx, -u.cgx⟩⟩

/-- Coordinatewise subtraction on `HopfAlgebra.SweedlerFour R`. -/
instance instSub : Sub (SweedlerFour R) :=
  ⟨fun u v ↦ ⟨u.c1 - v.c1, u.cg - v.cg, u.cx - v.cx, u.cgx - v.cgx⟩⟩

/-- Associative multiplication on `HopfAlgebra.SweedlerFour R` determined by `g² = 1`, `x² = 0`,
and `x g = -g x`. -/
instance instMul : Mul (SweedlerFour R) where
  mul u v :=
    ⟨u.c1 * v.c1 + u.cg * v.cg,
     u.c1 * v.cg + u.cg * v.c1,
     u.c1 * v.cx + u.cx * v.c1 + u.cg * v.cgx - u.cgx * v.cg,
     u.c1 * v.cgx + u.cgx * v.c1 + u.cg * v.cx - u.cx * v.cg⟩

/-- Canonical natural-number cast into the unit coordinate of `HopfAlgebra.SweedlerFour R`. -/
instance instNatCast : NatCast (SweedlerFour R) := ⟨fun n ↦ ⟨n, 0, 0, 0⟩⟩

/-- Canonical integer cast into the unit coordinate of `HopfAlgebra.SweedlerFour R`. -/
instance instIntCast : IntCast (SweedlerFour R) := ⟨fun z ↦ ⟨z, 0, 0, 0⟩⟩

/-- `c1`-coordinate of `0 : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem zero_c1 : (0 : SweedlerFour R).c1 = 0 := rfl

/-- `cg`-coordinate of `0 : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem zero_cg : (0 : SweedlerFour R).cg = 0 := rfl

/-- `cx`-coordinate of `0 : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem zero_cx : (0 : SweedlerFour R).cx = 0 := rfl

/-- `cgx`-coordinate of `0 : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem zero_cgx : (0 : SweedlerFour R).cgx = 0 := rfl

/-- `c1`-coordinate of `1 : SweedlerFour R` is `1`. -/
@[simp, grind =] theorem one_c1 : (1 : SweedlerFour R).c1 = 1 := rfl

/-- `cg`-coordinate of `1 : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem one_cg : (1 : SweedlerFour R).cg = 0 := rfl

/-- `cx`-coordinate of `1 : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem one_cx : (1 : SweedlerFour R).cx = 0 := rfl

/-- `cgx`-coordinate of `1 : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem one_cgx : (1 : SweedlerFour R).cgx = 0 := rfl

/-- `c1`-coordinate of `u + v` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem add_c1 (u v : SweedlerFour R) : (u + v).c1 = u.c1 + v.c1 := rfl

/-- `cg`-coordinate of `u + v` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem add_cg (u v : SweedlerFour R) : (u + v).cg = u.cg + v.cg := rfl

/-- `cx`-coordinate of `u + v` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem add_cx (u v : SweedlerFour R) : (u + v).cx = u.cx + v.cx := rfl

/-- `cgx`-coordinate of `u + v` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem add_cgx (u v : SweedlerFour R) : (u + v).cgx = u.cgx + v.cgx := rfl

/-- `c1`-coordinate of `-u` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem neg_c1 (u : SweedlerFour R) : (-u).c1 = -u.c1 := rfl

/-- `cg`-coordinate of `-u` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem neg_cg (u : SweedlerFour R) : (-u).cg = -u.cg := rfl

/-- `cx`-coordinate of `-u` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem neg_cx (u : SweedlerFour R) : (-u).cx = -u.cx := rfl

/-- `cgx`-coordinate of `-u` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem neg_cgx (u : SweedlerFour R) : (-u).cgx = -u.cgx := rfl

/-- `c1`-coordinate of `u - v` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem sub_c1 (u v : SweedlerFour R) : (u - v).c1 = u.c1 - v.c1 := rfl

/-- `cg`-coordinate of `u - v` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem sub_cg (u v : SweedlerFour R) : (u - v).cg = u.cg - v.cg := rfl

/-- `cx`-coordinate of `u - v` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem sub_cx (u v : SweedlerFour R) : (u - v).cx = u.cx - v.cx := rfl

/-- `cgx`-coordinate of `u - v` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem sub_cgx (u v : SweedlerFour R) : (u - v).cgx = u.cgx - v.cgx := rfl

/-- `c1`-coordinate of the product `u * v` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =]
theorem mul_c1 (u v : SweedlerFour R) : (u * v).c1 = u.c1 * v.c1 + u.cg * v.cg := rfl

/-- `cg`-coordinate of the product `u * v` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =]
theorem mul_cg (u v : SweedlerFour R) : (u * v).cg = u.c1 * v.cg + u.cg * v.c1 := rfl

/-- `cx`-coordinate of the product `u * v` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =]
theorem mul_cx (u v : SweedlerFour R) :
    (u * v).cx = u.c1 * v.cx + u.cx * v.c1 + u.cg * v.cgx - u.cgx * v.cg := rfl

/-- `cgx`-coordinate of the product `u * v` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =]
theorem mul_cgx (u v : SweedlerFour R) :
    (u * v).cgx = u.c1 * v.cgx + u.cgx * v.c1 + u.cg * v.cx - u.cx * v.cg := rfl

/-- `c1`-coordinate of `(n : SweedlerFour R)` for `n : ℕ`. -/
@[simp, grind =] theorem natCast_c1 (n : ℕ) : (n : SweedlerFour R).c1 = n := rfl

/-- `cg`-coordinate of `(n : SweedlerFour R)` is `0`. -/
@[simp, grind =] theorem natCast_cg (n : ℕ) : (n : SweedlerFour R).cg = 0 := rfl

/-- `cx`-coordinate of `(n : SweedlerFour R)` is `0`. -/
@[simp, grind =] theorem natCast_cx (n : ℕ) : (n : SweedlerFour R).cx = 0 := rfl

/-- `cgx`-coordinate of `(n : SweedlerFour R)` is `0`. -/
@[simp, grind =] theorem natCast_cgx (n : ℕ) : (n : SweedlerFour R).cgx = 0 := rfl

/-- `c1`-coordinate of `(z : SweedlerFour R)` for `z : ℤ`. -/
@[simp, grind =] theorem intCast_c1 (z : ℤ) : (z : SweedlerFour R).c1 = z := rfl

/-- `cg`-coordinate of `(z : SweedlerFour R)` is `0`. -/
@[simp, grind =] theorem intCast_cg (z : ℤ) : (z : SweedlerFour R).cg = 0 := rfl

/-- `cx`-coordinate of `(z : SweedlerFour R)` is `0`. -/
@[simp, grind =] theorem intCast_cx (z : ℤ) : (z : SweedlerFour R).cx = 0 := rfl

/-- `cgx`-coordinate of `(z : SweedlerFour R)` is `0`. -/
@[simp, grind =] theorem intCast_cgx (z : ℤ) : (z : SweedlerFour R).cgx = 0 := rfl

/-- Additive commutative group structure on `HopfAlgebra.SweedlerFour R`. -/
instance instAddCommGroup : AddCommGroup (SweedlerFour R) where
  add_assoc u v w := by ext <;> exact add_assoc _ _ _
  zero_add u := by ext <;> exact zero_add _
  add_zero u := by ext <;> exact add_zero _
  add_comm u v := by ext <;> exact add_comm _ _
  neg_add_cancel u := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg u v := by ext <;> exact sub_eq_add_neg _ _
  nsmul n u := n • u
  nsmul_zero u := by ext <;> exact zero_smul ℕ _
  nsmul_succ n u := by ext <;> exact succ_nsmul _ n
  zsmul z u := z • u
  zsmul_zero' u := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n u := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n u := by ext <;> exact SubNegMonoid.zsmul_neg' n _

/-- Associative unital ring structure on `HopfAlgebra.SweedlerFour R`. -/
instance instRing : Ring (SweedlerFour R) where
  left_distrib u v w := by ext <;> simp <;> ring
  right_distrib u v w := by ext <;> simp <;> ring
  zero_mul u := by ext <;> simp
  mul_zero u := by ext <;> simp
  mul_assoc u v w := by ext <;> simp <;> ring
  one_mul u := by ext <;> simp
  mul_one u := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

/-- `R`-module structure on `HopfAlgebra.SweedlerFour R`. -/
instance instModule : Module R (SweedlerFour R) where
  one_smul u := by ext <;> exact one_smul R _
  mul_smul r s u := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r u v := by ext <;> exact smul_add r _ _
  add_smul r s u := by ext <;> exact add_smul r s _
  zero_smul u := by ext <;> exact zero_smul R _

/-- Associative `R`-algebra structure on `HopfAlgebra.SweedlerFour R`. -/
instance instAlgebra : Algebra R (SweedlerFour R) :=
  Algebra.ofModule
    (fun r u v ↦ by ext <;> simp <;> ring)
    (fun r u v ↦ by ext <;> simp <;> ring)

/-- Canonical algebra map `algebraMap R (SweedlerFour R) r` equals `⟨r, 0, 0, 0⟩`. -/
@[simp, grind =]
theorem algebraMap_apply (r : R) : algebraMap R (SweedlerFour R) r = ⟨r, 0, 0, 0⟩ := by
  rw [Algebra.algebraMap_eq_smul_one]; ext <;> simp

/-- Distinguished group-like involution generator `g = (0, 1, 0, 0)` of `SweedlerFour R`. -/
def g : SweedlerFour R := ⟨0, 1, 0, 0⟩

/-- Distinguished `(g, 1)`-skew-primitive square-zero generator `x = (0, 0, 1, 0)` of
`SweedlerFour R`. -/
def x : SweedlerFour R := ⟨0, 0, 1, 0⟩

/-- Distinguished product basis element `gx = (0, 0, 0, 1) = g * x` of `SweedlerFour R`. -/
def gx : SweedlerFour R := ⟨0, 0, 0, 1⟩

/-- Definitional coordinate representation of the generator `g` in `SweedlerFour R`. -/
theorem g_def : (g : SweedlerFour R) = ⟨0, 1, 0, 0⟩ := rfl

/-- Definitional coordinate representation of the generator `x` in `SweedlerFour R`. -/
theorem x_def : (x : SweedlerFour R) = ⟨0, 0, 1, 0⟩ := rfl

/-- Definitional coordinate representation of the basis product `gx` in `SweedlerFour R`. -/
theorem gx_def : (gx : SweedlerFour R) = ⟨0, 0, 0, 1⟩ := rfl

/-- `c1`-coordinate of `g : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem g_c1 : (g : SweedlerFour R).c1 = 0 := rfl

/-- `cg`-coordinate of `g : SweedlerFour R` is `1`. -/
@[simp, grind =] theorem g_cg : (g : SweedlerFour R).cg = 1 := rfl

/-- `cx`-coordinate of `g : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem g_cx : (g : SweedlerFour R).cx = 0 := rfl

/-- `cgx`-coordinate of `g : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem g_cgx : (g : SweedlerFour R).cgx = 0 := rfl

/-- `c1`-coordinate of `x : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem x_c1 : (x : SweedlerFour R).c1 = 0 := rfl

/-- `cg`-coordinate of `x : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem x_cg : (x : SweedlerFour R).cg = 0 := rfl

/-- `cx`-coordinate of `x : SweedlerFour R` is `1`. -/
@[simp, grind =] theorem x_cx : (x : SweedlerFour R).cx = 1 := rfl

/-- `cgx`-coordinate of `x : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem x_cgx : (x : SweedlerFour R).cgx = 0 := rfl

/-- `c1`-coordinate of `gx : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem gx_c1 : (gx : SweedlerFour R).c1 = 0 := rfl

/-- `cg`-coordinate of `gx : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem gx_cg : (gx : SweedlerFour R).cg = 0 := rfl

/-- `cx`-coordinate of `gx : SweedlerFour R` is `0`. -/
@[simp, grind =] theorem gx_cx : (gx : SweedlerFour R).cx = 0 := rfl

/-- `cgx`-coordinate of `gx : SweedlerFour R` is `1`. -/
@[simp, grind =] theorem gx_cgx : (gx : SweedlerFour R).cgx = 1 := rfl

/-- Basis multiplication relation `g * g = 1` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem g_mul_g : (g : SweedlerFour R) * g = 1 := by ext <;> simp

/-- Basis multiplication relation `x * x = 0` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem x_mul_x : (x : SweedlerFour R) * x = 0 := by ext <;> simp

/-- Basis multiplication relation `g * x = gx` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem g_mul_x : (g : SweedlerFour R) * x = gx := by ext <;> simp

/-- Basis multiplication relation `x * g = -gx` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem x_mul_g : (x : SweedlerFour R) * g = -gx := by ext <;> simp

/-- Basis multiplication relation `g * gx = x` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem g_mul_gx : (g : SweedlerFour R) * gx = x := by ext <;> simp

/-- Basis multiplication relation `gx * g = -x` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem gx_mul_g : (gx : SweedlerFour R) * g = -x := by ext <;> simp

/-- Basis multiplication relation `x * gx = 0` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem x_mul_gx : (x : SweedlerFour R) * gx = 0 := by ext <;> simp

/-- Basis multiplication relation `gx * x = 0` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem gx_mul_x : (gx : SweedlerFour R) * x = 0 := by ext <;> simp

/-- Basis multiplication relation `gx * gx = 0` in `HopfAlgebra.SweedlerFour R`. -/
@[simp, grind =] theorem gx_mul_gx : (gx : SweedlerFour R) * gx = 0 := by ext <;> simp

/-- Every element of `HopfAlgebra.SweedlerFour R` decomposes uniquely along `(1, g, x, gx)`. -/
theorem basis_decomp (u : SweedlerFour R) :
    u.c1 • (1 : SweedlerFour R) + u.cg • g + u.cx • x + u.cgx • gx = u := by ext <;> simp

/-- Over any nontrivial commutative ring `R`, `HopfAlgebra.SweedlerFour R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (SweedlerFour R) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg c1 h)⟩⟩

/-- Coordinate linear functional extracting `c1` on `HopfAlgebra.SweedlerFour R`. -/
def c1Hom : SweedlerFour R →ₗ[R] R := ⟨⟨c1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Coordinate linear functional extracting `cg` on `HopfAlgebra.SweedlerFour R`. -/
def cgHom : SweedlerFour R →ₗ[R] R := ⟨⟨cg, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Coordinate linear functional extracting `cx` on `HopfAlgebra.SweedlerFour R`. -/
def cxHom : SweedlerFour R →ₗ[R] R := ⟨⟨cx, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Coordinate linear functional extracting `cgx` on `HopfAlgebra.SweedlerFour R`. -/
def cgxHom : SweedlerFour R →ₗ[R] R := ⟨⟨cgx, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Pointwise evaluation of `c1Hom` at `u` returns `u.c1`. -/
@[simp, grind =] theorem c1Hom_apply (u : SweedlerFour R) : c1Hom u = u.c1 := rfl

/-- Pointwise evaluation of `cgHom` at `u` returns `u.cg`. -/
@[simp, grind =] theorem cgHom_apply (u : SweedlerFour R) : cgHom u = u.cg := rfl

/-- Pointwise evaluation of `cxHom` at `u` returns `u.cx`. -/
@[simp, grind =] theorem cxHom_apply (u : SweedlerFour R) : cxHom u = u.cx := rfl

/-- Pointwise evaluation of `cgxHom` at `u` returns `u.cgx`. -/
@[simp, grind =] theorem cgxHom_apply (u : SweedlerFour R) : cgxHom u = u.cgx := rfl

/-- Coordinate `R`-linear equivalence `SweedlerFour R ≃ₗ[R] (Fin 4 → R)` in the order
`(1, g, x, gx)`. -/
def finEquiv : SweedlerFour R ≃ₗ[R] (Fin 4 → R) where
  toFun u i := match i with | 0 => u.c1 | 1 => u.cg | 2 => u.cx | 3 => u.cgx
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

/-- Definitional coordinate evaluation of `finEquiv` on `u : SweedlerFour R`. -/
theorem finEquiv_def (u : SweedlerFour R) (i : Fin 4) :
    finEquiv u i = match i with | 0 => u.c1 | 1 => u.cg | 2 => u.cx | 3 => u.cgx := rfl

/-- Inverse evaluation of `finEquiv.symm` on `f : Fin 4 → R`. -/
@[simp, grind =]
theorem finEquiv_symm_apply (f : Fin 4 → R) : finEquiv.symm f = ⟨f 0, f 1, f 2, f 3⟩ := rfl

/-- Ordered free `R`-basis `(1, g, x, gx)` of `HopfAlgebra.SweedlerFour R` indexed by `Fin 4`. -/
noncomputable def basis : Module.Basis (Fin 4) R (SweedlerFour R) :=
  Module.Basis.ofRepr (finEquiv.trans (Finsupp.linearEquivFunOnFinite R R (Fin 4)).symm)

/-- Definitional representation of `HopfAlgebra.SweedlerFour.basis` via `finEquiv`. -/
theorem basis_def :
    (basis : Module.Basis (Fin 4) R (SweedlerFour R)) =
      Module.Basis.ofRepr (finEquiv.trans (Finsupp.linearEquivFunOnFinite R R (Fin 4)).symm) :=
  rfl

/-- Zeroth basis vector `basis 0` in `HopfAlgebra.SweedlerFour R` is `1`. -/
@[simp, grind =] theorem basis_zero : (basis : Module.Basis (Fin 4) R (SweedlerFour R)) 0 = 1 := by
  ext <;> simp [basis_def]

/-- First basis vector `basis 1` in `HopfAlgebra.SweedlerFour R` is `g`. -/
@[simp, grind =] theorem basis_one : (basis : Module.Basis (Fin 4) R (SweedlerFour R)) 1 = g := by
  ext <;> simp [basis_def]

/-- Second basis vector `basis 2` in `HopfAlgebra.SweedlerFour R` is `x`. -/
@[simp, grind =] theorem basis_two : (basis : Module.Basis (Fin 4) R (SweedlerFour R)) 2 = x := by
  ext <;> simp [basis_def]

/-- Third basis vector `basis 3` in `HopfAlgebra.SweedlerFour R` is `gx`. -/
@[simp, grind =] theorem basis_three :
    (basis : Module.Basis (Fin 4) R (SweedlerFour R)) 3 = gx := by ext <;> simp [basis_def]

/-- `HopfAlgebra.SweedlerFour R` is a free `R`-module. -/
instance instModuleFree : Module.Free R (SweedlerFour R) := Module.Free.of_basis (basis (R := R))

/-- `HopfAlgebra.SweedlerFour R` is a finitely generated `R`-module. -/
instance instModuleFinite : Module.Finite R (SweedlerFour R) :=
  Module.Finite.of_basis (basis (R := R))

/-- Two `R`-linear maps out of `HopfAlgebra.SweedlerFour R` coincide whenever they agree on the
four basis elements `1`, `g`, `x`, and `gx`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f₁ f₂ : SweedlerFour R →ₗ[R] M}
    (h1 : f₁ 1 = f₂ 1) (hg : f₁ g = f₂ g) (hx : f₁ x = f₂ x) (hgx : f₁ gx = f₂ gx) :
    f₁ = f₂ := by
  ext u; rw [← basis_decomp u]; simp only [map_add, map_smul, h1, hg, hx, hgx]

/-- Over any commutative ring `R` satisfying `StrongRankCondition`, Sweedler's four-dimensional
Hopf algebra `H₄(R)` has cardinal `R`-module rank `4`. -/
theorem rank_eq_four [StrongRankCondition R] : Module.rank R (SweedlerFour R) = 4 := by
  simpa using rank_eq_card_basis (basis (R := R))

/-- Over any commutative ring `R` satisfying `StrongRankCondition`, Sweedler's four-dimensional
Hopf algebra `H₄(R)` has finite `R`-module rank `4`. -/
theorem finrank_eq_four [StrongRankCondition R] : Module.finrank R (SweedlerFour R) = 4 := by
  rw [Module.finrank_eq_card_basis (basis (R := R)), Fintype.card_fin]

/-! ### 4. Universal algebra lift, Hopf structure, and free-algebra presentation of `H₄(R)` -/

/-- Underlying `R`-linear map of `HopfAlgebra.SweedlerFour.liftAlgHom` sending
`(1, g, x, gx) ↦ (1, u, v, u * v)`. -/
def liftLinearMap {A : Type*} [Ring A] [Algebra R A] (u v : A) : SweedlerFour R →ₗ[R] A :=
  LinearMap.smulRight c1Hom 1 + LinearMap.smulRight cgHom u +
    LinearMap.smulRight cxHom v + LinearMap.smulRight cgxHom (u * v)

/-- Definitional formula for `liftLinearMap u v` in terms of coordinate functionals. -/
theorem liftLinearMap_def {A : Type*} [Ring A] [Algebra R A] (u v : A) :
    (liftLinearMap u v : SweedlerFour R →ₗ[R] A) =
      LinearMap.smulRight c1Hom 1 + LinearMap.smulRight cgHom u +
        LinearMap.smulRight cxHom v + LinearMap.smulRight cgxHom (u * v) := rfl

/-- `liftLinearMap u v` maps `1` to `1`. -/
@[simp, grind =] theorem liftLinearMap_one {A : Type*} [Ring A] [Algebra R A] (u v : A) :
    liftLinearMap (R := R) u v 1 = 1 := by simp [liftLinearMap_def]

/-- `liftLinearMap u v` maps `g` to `u`. -/
@[simp, grind =] theorem liftLinearMap_g {A : Type*} [Ring A] [Algebra R A] (u v : A) :
    liftLinearMap (R := R) u v g = u := by simp [liftLinearMap_def]

/-- `liftLinearMap u v` maps `x` to `v`. -/
@[simp, grind =] theorem liftLinearMap_x {A : Type*} [Ring A] [Algebra R A] (u v : A) :
    liftLinearMap (R := R) u v x = v := by simp [liftLinearMap_def]

/-- `liftLinearMap u v` maps `gx` to `u * v`. -/
@[simp, grind =] theorem liftLinearMap_gx {A : Type*} [Ring A] [Algebra R A] (u v : A) :
    liftLinearMap (R := R) u v gx = u * v := by simp [liftLinearMap_def]

private lemma liftLinearMap_mul_basis {A : Type*} [Ring A] [Algebra R A] {a b : A}
    (w : SweedlerFour R)
    (hg : liftLinearMap (R := R) a b (w * g) = liftLinearMap (R := R) a b w * a)
    (hx : liftLinearMap (R := R) a b (w * x) = liftLinearMap (R := R) a b w * b)
    (hgx : liftLinearMap (R := R) a b (w * gx) = liftLinearMap (R := R) a b w * (a * b)) :
    (LinearMap.mul R (SweedlerFour R)).compr₂ (liftLinearMap (R := R) a b) w =
      (LinearMap.mul R A).compl₁₂ (liftLinearMap (R := R) a b) (liftLinearMap (R := R) a b) w :=
  linearMap_ext (by simp) (by simpa using hg) (by simpa using hx) (by simpa using hgx)

/-- Universal `R`-algebra lift out of `HopfAlgebra.SweedlerFour R` sending `(g, x) ↦ (u, v)` for
any pair `u, v` in an `R`-algebra `A` satisfying `v * u = -(u * v)`, `u ^ 2 = 1`, and `v ^ 2 = 0`.
-/
def liftAlgHom {A : Type*} [Ring A] [Algebra R A] (u v : A)
    (hvu : v * u = -(u * v)) (hu2 : u ^ 2 = 1) (hv2 : v ^ 2 = 0) : SweedlerFour R →ₐ[R] A :=
  AlgHom.ofLinearMap (liftLinearMap u v) (liftLinearMap_one u v) <| by
    have huu : u * u = 1 := by simpa [sq] using hu2
    have hvv : v * v = 0 := by simpa [sq] using hv2
    have hvuv : v * (u * v) = 0 := by
      rw [← mul_assoc, hvu, neg_mul, mul_assoc, hvv, mul_zero, neg_zero]
    have huuv : u * (u * v) = v := by rw [← mul_assoc, huu, one_mul]
    have hm : (LinearMap.mul R (SweedlerFour R)).compr₂ (liftLinearMap (R := R) u v) =
        (LinearMap.mul R A).compl₁₂ (liftLinearMap (R := R) u v) (liftLinearMap (R := R) u v) := by
      refine linearMap_ext ?_ ?_ ?_ ?_ <;> refine liftLinearMap_mul_basis _ ?_ ?_ ?_
      all_goals
        simp only [g_mul_g, g_mul_x, x_mul_g, x_mul_x, g_mul_gx, gx_mul_g, x_mul_gx, gx_mul_x,
          gx_mul_gx, one_mul, map_zero, map_neg, liftLinearMap_one, liftLinearMap_g,
          liftLinearMap_x, liftLinearMap_gx, mul_assoc, hvu, huu, hvv, hvuv, huuv, mul_neg,
          mul_zero]
    exact fun w₁ w₂ ↦ LinearMap.congr_fun (LinearMap.congr_fun hm w₁) w₂

/-- Definitional coordinate formula for `liftAlgHom u v hvu hu2 hv2 w`. -/
theorem liftAlgHom_def {A : Type*} [Ring A] [Algebra R A] (u v : A)
    (hvu : v * u = -(u * v)) (hu2 : u ^ 2 = 1) (hv2 : v ^ 2 = 0) (w : SweedlerFour R) :
    liftAlgHom u v hvu hu2 hv2 w =
      w.c1 • (1 : A) + w.cg • u + w.cx • v + w.cgx • (u * v) := rfl

/-- `liftAlgHom u v hvu hu2 hv2` maps `g` to `u`. -/
@[simp, grind =] theorem liftAlgHom_g {A : Type*} [Ring A] [Algebra R A] (u v : A)
    (hvu : v * u = -(u * v)) (hu2 : u ^ 2 = 1) (hv2 : v ^ 2 = 0) :
    liftAlgHom (R := R) u v hvu hu2 hv2 g = u := by simp [liftAlgHom_def]

/-- `liftAlgHom u v hvu hu2 hv2` maps `x` to `v`. -/
@[simp, grind =] theorem liftAlgHom_x {A : Type*} [Ring A] [Algebra R A] (u v : A)
    (hvu : v * u = -(u * v)) (hu2 : u ^ 2 = 1) (hv2 : v ^ 2 = 0) :
    liftAlgHom (R := R) u v hvu hu2 hv2 x = v := by simp [liftAlgHom_def]

/-- `liftAlgHom u v hvu hu2 hv2` maps `gx` to `u * v`. -/
@[simp, grind =] theorem liftAlgHom_gx {A : Type*} [Ring A] [Algebra R A] (u v : A)
    (hvu : v * u = -(u * v)) (hu2 : u ^ 2 = 1) (hv2 : v ^ 2 = 0) :
    liftAlgHom (R := R) u v hvu hu2 hv2 gx = u * v := by simp [liftAlgHom_def]

/-- Two `R`-algebra homomorphisms out of `HopfAlgebra.SweedlerFour R` coincide whenever they agree
on the generators `g` and `x`. -/
@[ext]
theorem algHom_ext {A : Type*} [Ring A] [Algebra R A]
    {f₁ f₂ : SweedlerFour R →ₐ[R] A} (hg : f₁ g = f₂ g) (hx : f₁ x = f₂ x) : f₁ = f₂ := by
  apply AlgHom.toLinearMap_injective
  refine linearMap_ext (by simp) hg hx ?_
  calc f₁ gx = f₁ (g * x) := by rw [g_mul_x]
    _ = f₁ g * f₁ x := map_mul f₁ g x
    _ = f₂ g * f₂ x := by rw [hg, hx]
    _ = f₂ gx := by rw [← map_mul, g_mul_x]

/-- Uniqueness of the universal `R`-algebra lift out of `HopfAlgebra.SweedlerFour R`: any
`R`-algebra homomorphism `f : SweedlerFour R →ₐ[R] A` sending `g ↦ u` and `x ↦ v` equals
`HopfAlgebra.SweedlerFour.liftAlgHom`. -/
theorem liftAlgHom_unique {A : Type*} [Ring A] [Algebra R A] (u v : A)
    (hvu : v * u = -(u * v)) (hu2 : u ^ 2 = 1) (hv2 : v ^ 2 = 0)
    {f : SweedlerFour R →ₐ[R] A} (hg : f g = u) (hx : f x = v) :
    f = liftAlgHom u v hvu hu2 hv2 :=
  algHom_ext (hg.trans (liftAlgHom_g u v hvu hu2 hv2).symm)
    (hx.trans (liftAlgHom_x u v hvu hu2 hv2).symm)

/-- Comultiplication `R`-algebra homomorphism on `HopfAlgebra.SweedlerFour R` determined by
`Δ(g) = g ⊗ g` and `Δ(x) = g ⊗ x + x ⊗ 1` (hence `Δ(gx) = 1 ⊗ gx + gx ⊗ g`). -/
noncomputable def comulAlgHom : SweedlerFour R →ₐ[R] SweedlerFour R ⊗[R] SweedlerFour R :=
  liftAlgHom (g ⊗ₜ[R] g) (g ⊗ₜ[R] x + x ⊗ₜ[R] 1)
    (by
      rw [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, g_mul_g, g_mul_x, x_mul_g, mul_one, one_mul,
        tmul_neg, neg_tmul]
      abel)
    (by rw [sq, Algebra.TensorProduct.tmul_mul_tmul, g_mul_g]; rfl)
    (by
      rw [sq, add_mul, mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, g_mul_g, x_mul_x, g_mul_x, x_mul_g, mul_one, one_mul,
        tmul_zero, zero_tmul, neg_tmul]
      abel)

/-- Counit `R`-algebra homomorphism on `HopfAlgebra.SweedlerFour R` sending `g ↦ 1` and `x ↦ 0`. -/
def counitAlgHom : SweedlerFour R →ₐ[R] R := liftAlgHom 1 0 (by simp) (by simp) (by simp)

/-- `comulAlgHom` maps `g` to `g ⊗ₜ[R] g`. -/
@[simp, grind =]
theorem comulAlgHom_g : comulAlgHom (g : SweedlerFour R) = g ⊗ₜ[R] g := liftAlgHom_g _ _ _ _ _

/-- `comulAlgHom` maps `x` to `g ⊗ₜ[R] x + x ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem comulAlgHom_x : comulAlgHom (x : SweedlerFour R) = g ⊗ₜ[R] x + x ⊗ₜ[R] 1 :=
  liftAlgHom_x _ _ _ _ _

/-- `comulAlgHom` maps `gx` to `1 ⊗ₜ[R] gx + gx ⊗ₜ[R] g`. -/
@[simp, grind =]
theorem comulAlgHom_gx : comulAlgHom (gx : SweedlerFour R) = 1 ⊗ₜ[R] gx + gx ⊗ₜ[R] g := by
  rw [← g_mul_x, map_mul, comulAlgHom_g, comulAlgHom_x, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, g_mul_g, g_mul_x,
    mul_one]

/-- `counitAlgHom` evaluates to `1` on `g`. -/
@[simp, grind =] theorem counitAlgHom_g : counitAlgHom (g : SweedlerFour R) = 1 :=
  liftAlgHom_g _ _ _ _ _

/-- `counitAlgHom` evaluates to `0` on `x`. -/
@[simp, grind =] theorem counitAlgHom_x : counitAlgHom (x : SweedlerFour R) = 0 :=
  liftAlgHom_x _ _ _ _ _

/-- `counitAlgHom` evaluates to `0` on `gx`. -/
@[simp, grind =] theorem counitAlgHom_gx : counitAlgHom (gx : SweedlerFour R) = 0 := by
  rw [← g_mul_x, map_mul, counitAlgHom_g, counitAlgHom_x, mul_zero]

/-- Canonical `R`-bialgebra structure on `HopfAlgebra.SweedlerFour R`. -/
noncomputable instance instBialgebra : Bialgebra R (SweedlerFour R) :=
  Bialgebra.ofAlgHom comulAlgHom counitAlgHom
    (algHom_ext (by simp) (by
      simp only [AlgHom.comp_apply, comulAlgHom_x, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, comulAlgHom_g, map_one, Algebra.TensorProduct.one_def, add_tmul,
        tmul_add]
      abel))
    (algHom_ext (by simp) (by simp))
    (algHom_ext (by simp) (by simp))

/-- Comultiplication of `g` in `HopfAlgebra.SweedlerFour R` is `g ⊗ₜ[R] g`. -/
@[simp, grind =] theorem comul_g : comul (R := R) (g : SweedlerFour R) = g ⊗ₜ[R] g :=
  comulAlgHom_g

/-- Comultiplication of `x` in `HopfAlgebra.SweedlerFour R` is `g ⊗ₜ[R] x + x ⊗ₜ[R] 1`. -/
@[simp, grind =] theorem comul_x : comul (R := R) (x : SweedlerFour R) = g ⊗ₜ[R] x + x ⊗ₜ[R] 1 :=
  comulAlgHom_x

/-- Comultiplication of `gx` in `HopfAlgebra.SweedlerFour R` is `1 ⊗ₜ[R] gx + gx ⊗ₜ[R] g`. -/
@[simp, grind =] theorem comul_gx :
    comul (R := R) (gx : SweedlerFour R) = 1 ⊗ₜ[R] gx + gx ⊗ₜ[R] g := comulAlgHom_gx

/-- Counit of `g` in `HopfAlgebra.SweedlerFour R` is `1`. -/
@[simp, grind =] theorem counit_g : counit (R := R) (g : SweedlerFour R) = 1 := counitAlgHom_g

/-- Counit of `x` in `HopfAlgebra.SweedlerFour R` is `0`. -/
@[simp, grind =] theorem counit_x : counit (R := R) (x : SweedlerFour R) = 0 := counitAlgHom_x

/-- Counit of `gx` in `HopfAlgebra.SweedlerFour R` is `0`. -/
@[simp, grind =] theorem counit_gx : counit (R := R) (gx : SweedlerFour R) = 0 := counitAlgHom_gx

/-- The generator `g` of `HopfAlgebra.SweedlerFour R` is group-like. -/
theorem isGroupLikeElem_g : IsGroupLikeElem R (g : SweedlerFour R) := ⟨counit_g, comul_g⟩

/-- The generator `x` of `HopfAlgebra.SweedlerFour R` is `(g, 1)`-skew-primitive. -/
theorem isSkewPrimitiveElem_x : IsSkewPrimitiveElem R (g : SweedlerFour R) 1 x :=
  ⟨counit_x, comul_x⟩

/-- Underlying `R`-linear antipode map on `HopfAlgebra.SweedlerFour R` sending `1 ↦ 1`, `g ↦ g`,
`x ↦ -gx`, and `gx ↦ x`. -/
def antipodeLinearMap : SweedlerFour R →ₗ[R] SweedlerFour R where
  toFun u := ⟨u.c1, u.cg, u.cgx, -u.cx⟩
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp

/-- Definitional coordinate action of `antipodeLinearMap` on `u : SweedlerFour R`. -/
theorem antipodeLinearMap_def (u : SweedlerFour R) :
    antipodeLinearMap u = ⟨u.c1, u.cg, u.cgx, -u.cx⟩ := rfl

/-- `antipodeLinearMap` fixes `1 : SweedlerFour R`. -/
@[simp, grind =] theorem antipodeLinearMap_one : antipodeLinearMap (1 : SweedlerFour R) = 1 := by
  ext <;> simp [antipodeLinearMap_def]

/-- `antipodeLinearMap` fixes `g : SweedlerFour R`. -/
@[simp, grind =] theorem antipodeLinearMap_g : antipodeLinearMap (g : SweedlerFour R) = g := by
  ext <;> simp [antipodeLinearMap_def]

/-- `antipodeLinearMap` maps `x : SweedlerFour R` to `-gx`. -/
@[simp, grind =] theorem antipodeLinearMap_x : antipodeLinearMap (x : SweedlerFour R) = -gx := by
  ext <;> simp [antipodeLinearMap_def]

/-- `antipodeLinearMap` maps `gx : SweedlerFour R` to `x`. -/
@[simp, grind =] theorem antipodeLinearMap_gx : antipodeLinearMap (gx : SweedlerFour R) = x := by
  ext <;> simp [antipodeLinearMap_def]

/-- Canonical `R`-Hopf algebra structure on `HopfAlgebra.SweedlerFour R` with antipode `S(1) = 1`,
`S(g) = g`, `S(x) = -gx`, and `S(gx) = x`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (SweedlerFour R) where
  antipode := antipodeLinearMap
  mul_antipode_rTensor_comul := by
    refine linearMap_ext ?_ ?_ ?_ ?_
    · ext <;> simp [Algebra.TensorProduct.one_def]
    · change LinearMap.mul' R _ (antipodeLinearMap.rTensor _ (comulAlgHom g)) =
        algebraMap R _ (counitAlgHom g); ext <;> simp
    · change LinearMap.mul' R _ (antipodeLinearMap.rTensor _ (comulAlgHom x)) =
        algebraMap R _ (counitAlgHom x); ext <;> simp [map_add, neg_tmul]
    · change LinearMap.mul' R _ (antipodeLinearMap.rTensor _ (comulAlgHom gx)) =
        algebraMap R _ (counitAlgHom gx); ext <;> simp [map_add]
  mul_antipode_lTensor_comul := by
    refine linearMap_ext ?_ ?_ ?_ ?_
    · ext <;> simp [Algebra.TensorProduct.one_def]
    · change LinearMap.mul' R _ (antipodeLinearMap.lTensor _ (comulAlgHom g)) =
        algebraMap R _ (counitAlgHom g); ext <;> simp
    · change LinearMap.mul' R _ (antipodeLinearMap.lTensor _ (comulAlgHom x)) =
        algebraMap R _ (counitAlgHom x); ext <;> simp [map_add, tmul_neg]
    · change LinearMap.mul' R _ (antipodeLinearMap.lTensor _ (comulAlgHom gx)) =
        algebraMap R _ (counitAlgHom gx); ext <;> simp [map_add]

/-- Antipode of `g` in `HopfAlgebra.SweedlerFour R` is `g`. -/
@[simp, grind =] theorem antipode_g : HopfAlgebra.antipode R (g : SweedlerFour R) = g :=
  antipodeLinearMap_g

/-- Antipode of `x` in `HopfAlgebra.SweedlerFour R` is `-gx`. -/
@[simp, grind =] theorem antipode_x : HopfAlgebra.antipode R (x : SweedlerFour R) = -gx :=
  antipodeLinearMap_x

/-- Antipode of `gx` in `HopfAlgebra.SweedlerFour R` is `x`. -/
@[simp, grind =] theorem antipode_gx : HopfAlgebra.antipode R (gx : SweedlerFour R) = x :=
  antipodeLinearMap_gx

/-- Applying the antipode twice to `x` negates `x`: `S(S(x)) = -x` (so `S` has order `4` when
`(2 : R) ≠ 0`). -/
theorem antipode_sq_x :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (x : SweedlerFour R)) = -x := by simp

/-- Whenever `(2 : R) ≠ 0`, the square of the antipode on `HopfAlgebra.SweedlerFour R` is distinct
from the identity map (`S ∘ S ≠ id`). -/
theorem antipode_comp_antipode_ne_id (h2 : (2 : R) ≠ 0) :
    (HopfAlgebra.antipode R).comp (HopfAlgebra.antipode R) ≠
      LinearMap.id (R := R) (M := SweedlerFour R) := by
  intro h
  have hcx := congrArg cx (LinearMap.congr_fun h (x : SweedlerFour R))
  simp only [LinearMap.comp_apply, antipode_sq_x, neg_cx, x_cx, LinearMap.id_apply] at hcx
  exact h2 <| (one_add_one_eq_two.symm.trans (congrArg (· + (1 : R)) hcx.symm)).trans
    (neg_add_cancel 1)

/-- Over any nontrivial commutative ring `R`, Sweedler's four-dimensional Hopf algebra `H₄(R)` is
non-cocommutative, witnessed by `τ(Δ(x)) ≠ Δ(x)`. -/
theorem comm_comul_x_ne_comul_x [Nontrivial R] :
    TensorProduct.comm R (SweedlerFour R) (SweedlerFour R)
        (comul (R := R) (x : SweedlerFour R)) ≠ comul (R := R) (x : SweedlerFour R) := by
  intro hcomm
  let φ : SweedlerFour R ⊗[R] SweedlerFour R →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map cgHom cxHom
  have hφ := congrArg φ hcomm
  simp only [φ, comul_x, map_add, LinearMap.comp_apply, TensorProduct.comm_tmul,
    TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, cgHom_apply,
      cxHom_apply,
    x_cg, g_cx, one_cg, x_cx, g_cg, one_cx, zero_smul, one_smul, add_zero] at hφ
  exact one_ne_zero hφ.symm

variable (R) in
/-- Defining relations `Y X = -(X Y)`, `X² = 1`, and `Y² = 0` on `FreeAlgebra R Bool` (`true`
corresponds to `g` and `false` corresponds to `x`) for Sweedler's four-dimensional algebra
`H₄(R)`. -/
inductive Rel : FreeAlgebra R Bool → FreeAlgebra R Bool → Prop
  /-- Skew-commutation relation `Y X = -(X Y)`. -/
  | yx : Rel (FreeAlgebra.ι R false * FreeAlgebra.ι R true)
      (-(FreeAlgebra.ι R true * FreeAlgebra.ι R false))
  /-- Involution relation `X² = 1`. -/
  | xSq : Rel (FreeAlgebra.ι R true ^ 2) 1
  /-- Square-zero relation `Y² = 0`. -/
  | ySq : Rel (FreeAlgebra.ι R false ^ 2) 0

variable (R) in
/-- Canonical `R`-algebra isomorphism between the generators-and-relations presentation
`RingQuot (HopfAlgebra.SweedlerFour.Rel R)` and `HopfAlgebra.SweedlerFour R`. -/
def presentedAlgEquiv : RingQuot (Rel R) ≃ₐ[R] SweedlerFour R :=
  let mkQ := RingQuot.mkAlgHom R (Rel R)
  let ug : RingQuot (Rel R) := mkQ (FreeAlgebra.ι R true)
  let ux : RingQuot (Rel R) := mkQ (FreeAlgebra.ι R false)
  let fwd : RingQuot (Rel R) →ₐ[R] SweedlerFour R :=
    RingQuot.liftAlgHom R
      ⟨FreeAlgebra.lift R (fun b : Bool ↦ if b then g else x), by
        rintro _ _ (⟨⟩ | ⟨⟩ | ⟨⟩) <;> simp [sq]⟩
  let bwd : SweedlerFour R →ₐ[R] RingQuot (Rel R) :=
    liftAlgHom ug ux
      (by rw [← map_mul, ← map_mul, ← map_neg]; exact RingQuot.mkAlgHom_rel R Rel.yx)
      (by rw [← map_pow, ← map_one mkQ]; exact RingQuot.mkAlgHom_rel R Rel.xSq)
      (by rw [← map_pow, ← map_zero mkQ]; exact RingQuot.mkAlgHom_rel R Rel.ySq)
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext (by simp [fwd, bwd, ug, mkQ]) (by simp [fwd, bwd, ux, mkQ]))
    (by
      apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext
      ext b; cases b <;> simp [fwd, bwd, ug, ux, mkQ])

variable (R) in
/-- Definitional underlying `R`-algebra homomorphism of
`HopfAlgebra.SweedlerFour.presentedAlgEquiv`. -/
theorem presentedAlgEquiv_def :
    (presentedAlgEquiv R : RingQuot (Rel R) →ₐ[R] SweedlerFour R) =
      RingQuot.liftAlgHom R
        ⟨FreeAlgebra.lift R (fun b : Bool ↦ if b then g else x), by
          rintro _ _ (⟨⟩ | ⟨⟩ | ⟨⟩) <;> simp [sq]⟩ := rfl

/-- `HopfAlgebra.SweedlerFour.presentedAlgEquiv R` sends the coset of `X` (`true`) to `g`. -/
@[simp, grind =] theorem presentedAlgEquiv_mk_true :
    presentedAlgEquiv R (RingQuot.mkAlgHom R (Rel R) (FreeAlgebra.ι R true)) = g := by
  rw [← AlgEquiv.coe_toAlgHom, presentedAlgEquiv_def]; simp

/-- `HopfAlgebra.SweedlerFour.presentedAlgEquiv R` sends the coset of `Y` (`false`) to `x`. -/
@[simp, grind =] theorem presentedAlgEquiv_mk_false :
    presentedAlgEquiv R (RingQuot.mkAlgHom R (Rel R) (FreeAlgebra.ι R false)) = x := by
  rw [← AlgEquiv.coe_toAlgHom, presentedAlgEquiv_def]; simp

/-- The inverse of `HopfAlgebra.SweedlerFour.presentedAlgEquiv R` sends `g` to the coset of `X`
(`true`). -/
@[simp, grind =] theorem presentedAlgEquiv_symm_g :
    (presentedAlgEquiv R).symm g = RingQuot.mkAlgHom R (Rel R) (FreeAlgebra.ι R true) := by
  apply (presentedAlgEquiv R).injective; simp

/-- The inverse of `HopfAlgebra.SweedlerFour.presentedAlgEquiv R` sends `x` to the coset of `Y`
(`false`). -/
@[simp, grind =] theorem presentedAlgEquiv_symm_x :
    (presentedAlgEquiv R).symm x = RingQuot.mkAlgHom R (Rel R) (FreeAlgebra.ι R false) := by
  apply (presentedAlgEquiv R).injective; simp

/-- The inverse of `HopfAlgebra.SweedlerFour.presentedAlgEquiv R` sends `gx` to the coset of
`X * Y`. -/
@[simp, grind =] theorem presentedAlgEquiv_symm_gx :
    (presentedAlgEquiv R).symm gx =
      RingQuot.mkAlgHom R (Rel R) (FreeAlgebra.ι R true * FreeAlgebra.ι R false) := by
  rw [← g_mul_x, map_mul, presentedAlgEquiv_symm_g, presentedAlgEquiv_symm_x, ← map_mul]

end RingAndHopf

end SweedlerFour

end HopfAlgebra
