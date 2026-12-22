module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import TauCeti.Algebra.CrossedProduct.BrauerClass
public import TauCeti.Algebra.CrossedProduct.Noncommutative.Opposite
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import TauCeti.Data.ZMod.Two

/-!
# Specializations, Basis Units, and Opposite Algebras of Crossed Products

This module develops specializations, comparison equivalences, basis units over groups, and
opposite-algebra equivalences for noncommutative crossed products (`TauCeti.CrossedSystem`,
`TauCeti.CrossedSystem.Algebra`) and Galois crossed products (`TauCeti.TwoCocycle`,
`TauCeti.CrossedProduct`, `TauCeti.BrauerGroup.crossedProductClass`).

## Main declarations

- `PaperLib.CrossedSystem.ofAlgAutHom`, `PaperLib.CrossedSystem.ofAction`,
  `PaperLib.CrossedSystem.ofFactorSet`, `PaperLib.CrossedSystem.trivial`,
  `PaperLib.TwoCocycle.toCrossedSystem`: specializations of normalized crossed systems.
- `PaperLib.CrossedSystem.Algebra.skewMonoidAlgebraEquiv`,
  `PaperLib.CrossedSystem.Algebra.twistedMonoidAlgebraEquiv`,
  `PaperLib.CrossedSystem.Algebra.monoidAlgebraEquiv`,
  `PaperLib.CrossedProduct.ofNormalizedEquiv`: comparison `AlgEquiv`s with skew, twisted, ordinary,
  and Galois crossed-product algebras.
- `PaperLib.CrossedSystem.action_factor_inv_left`, `PaperLib.CrossedSystem.action_symm_apply`,
  `PaperLib.CrossedSystem.Algebra.basisUnit`, `PaperLib.CrossedSystem.Algebra.isUnit_basis`,
  `PaperLib.CrossedSystem.Algebra.monomialUnit`,
  `PaperLib.CrossedSystem.Algebra.isUnit_smul_basis_iff`,
  `PaperLib.TwoCocycle.map_toFun_inv_mul_one`, `PaperLib.CrossedProduct.basisUnit`,
  `PaperLib.CrossedProduct.isUnit_basis`, `PaperLib.CrossedProduct.isUnit_smul_basis_iff`:
  inverse cocycle identities and invertibility of basis elements and monomials over groups.
- `PaperLib.CrossedSystem.Algebra.opAlgEquiv`, `PaperLib.CrossedProduct.opAlgEquiv`,
  `PaperLib.BrauerGroup.crossedProductClass_inv`,
  `PaperLib.CrossedSystem.Algebra.ratProdSwapSystem`: opposite-algebra equivalences,
  inverse Brauer classes, and a concrete skew-action crossed system.
-/

public section

open MulOpposite

universe u v w

namespace PaperLib

open _root_.TauCeti (CrossedSystem TwoCocycle CrossedProduct IsFactorSet twistedMonoidAlgebra)

/-! ### 1. Specializations of `TauCeti.CrossedSystem` -/

namespace CrossedSystem

section OfAlgAutHom

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Monoid G]

/-- The skew-action crossed system `(D, G, σ, 1)` induced by `σ : G →* (D ≃ₐ[k] D)`. -/
def ofAlgAutHom (σ : G →* (D ≃ₐ[k] D)) : CrossedSystem k D G :=
  ⟨σ, fun _ _ ↦ 1, fun _ ↦ rfl, fun g h d ↦ by simp [map_mul, AlgEquiv.mul_apply],
    fun _ _ _ ↦ by simp⟩

/-- Definitional unfolding of `CrossedSystem.ofAlgAutHom`. -/
theorem ofAlgAutHom_def (σ : G →* (D ≃ₐ[k] D)) :
    ofAlgAutHom σ = ⟨σ, fun _ _ ↦ 1, fun _ ↦ rfl,
      fun g h d ↦ by simp [map_mul, AlgEquiv.mul_apply], fun _ _ _ ↦ by simp⟩ := (rfl)

/-- The action component of `ofAlgAutHom σ` at `g` is `σ g`. -/
@[simp, grind =] theorem ofAlgAutHom_action (σ : G →* (D ≃ₐ[k] D)) (g : G) :
    (ofAlgAutHom σ).action g = σ g := (rfl)

/-- The factor set of `ofAlgAutHom σ` is identically `1`. -/
@[simp, grind =] theorem ofAlgAutHom_factor (σ : G →* (D ≃ₐ[k] D)) (g h : G) :
    (ofAlgAutHom σ).factor g h = 1 := (rfl)

end OfAlgAutHom

section OfAction

variable (k : Type u) (D : Type v) (G : Type w) [CommSemiring k] [Semiring D]
  [_root_.Algebra k D] [Group G] [MulSemiringAction G D] [SMulCommClass G k D]

/-- The skew-action crossed system `(D, G, σ, 1)` associated to an action of a group `G` on a
`k`-algebra `D` by `k`-algebra automorphisms (`MulSemiringAction.toAlgAut G k D`). -/
def ofAction : CrossedSystem k D G := ofAlgAutHom (MulSemiringAction.toAlgAut G k D)

/-- Definitional unfolding of `CrossedSystem.ofAction`. -/
theorem ofAction_def : ofAction k D G = ofAlgAutHom (MulSemiringAction.toAlgAut G k D) := (rfl)

/-- The action component of `ofAction k D G` at `g` is `MulSemiringAction.toAlgAut G k D g`. -/
@[simp, grind =] theorem ofAction_action (g : G) :
    (ofAction k D G).action g = MulSemiringAction.toAlgAut G k D g := (rfl)

/-- Evaluating `(ofAction k D G).action g` at `d` computes `g • d`. -/
@[grind =] theorem ofAction_action_apply (g : G) (d : D) :
    (ofAction k D G).action g d = g • d := (rfl)

/-- The factor set of `ofAction k D G` is identically `1`. -/
@[simp, grind =] theorem ofAction_factor (g h : G) : (ofAction k D G).factor g h = 1 := (rfl)

end OfAction

section OfFactorSet

variable {k : Type u} {G : Type w} [CommSemiring k] [Monoid G]

/-- The central factor-set crossed system `(k, G, id, α)` attached to a normalized factor set
`α`. -/
def ofFactorSet (α : G → G → kˣ) [IsFactorSet α] : CrossedSystem k k G :=
  ⟨fun _ ↦ AlgEquiv.refl, α, IsFactorSet.one_left, fun _ _ d ↦ by simp [mul_comm d],
    fun g h j ↦ by
      have hcoc := congrArg (Units.val : kˣ → k) (IsFactorSet.cocycle (α := α) g h j)
      simpa only [Units.val_mul, AlgEquiv.coe_refl, id_eq,
        mul_comm (α (g * h) j : k)] using hcoc⟩

/-- Definitional unfolding of `CrossedSystem.ofFactorSet`. -/
theorem ofFactorSet_def (α : G → G → kˣ) [IsFactorSet α] :
    ofFactorSet α = ⟨fun _ ↦ AlgEquiv.refl, α, IsFactorSet.one_left,
      fun _ _ d ↦ by simp [mul_comm d], fun g h j ↦ by
        have hcoc := congrArg (Units.val : kˣ → k) (IsFactorSet.cocycle (α := α) g h j)
        simpa only [Units.val_mul, AlgEquiv.coe_refl, id_eq,
          mul_comm (α (g * h) j : k)] using hcoc⟩ := (rfl)

/-- The action component of `ofFactorSet α` is the identity automorphism. -/
@[simp, grind =] theorem ofFactorSet_action (α : G → G → kˣ) [IsFactorSet α] (g : G) :
    (ofFactorSet α).action g = AlgEquiv.refl := (rfl)

/-- The factor set of `ofFactorSet α` is `α`. -/
@[simp, grind =] theorem ofFactorSet_factor (α : G → G → kˣ) [IsFactorSet α] (g h : G) :
    (ofFactorSet α).factor g h = α g h := (rfl)

end OfFactorSet

section Trivial

variable (k : Type u) (D : Type v) (G : Type w)
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Monoid G]

/-- The untwisted crossed system `(D, G, id, 1)` with identity automorphisms and unit factors
`1`. -/
def trivial : CrossedSystem k D G :=
  ⟨fun _ ↦ AlgEquiv.refl, fun _ _ ↦ 1, fun _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Definitional unfolding of `CrossedSystem.trivial`. -/
theorem trivial_def :
    trivial k D G = ⟨fun _ ↦ AlgEquiv.refl, fun _ _ ↦ 1, fun _ ↦ rfl,
      fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩ := (rfl)

/-- The action component of `trivial k D G` is the identity automorphism. -/
@[simp, grind =] theorem trivial_action (g : G) : (trivial k D G).action g = AlgEquiv.refl := (rfl)

/-- The factor set of `trivial k D G` is identically `1`. -/
@[simp, grind =] theorem trivial_factor (g h : G) : (trivial k D G).factor g h = 1 := (rfl)

end Trivial

end CrossedSystem

section ToCrossedSystem

variable {K : Type u} {L : Type v} [CommSemiring K] [CommRing L] [_root_.Algebra K L]

/-- A Galois `2`-cocycle `z : TwoCocycle K L` normalized by `z(1, 1) = 1` defines a normalized
crossed system `CrossedSystem K L (L ≃ₐ[K] L)` with tautological Galois action and factor
`z.toFun`. -/
def TwoCocycle.toCrossedSystem (z : TwoCocycle K L) (hz : z.toFun 1 1 = 1) :
    CrossedSystem K L (L ≃ₐ[K] L) :=
  ⟨fun σ ↦ σ, z.toFun, fun σ ↦ by rw [z.toFun_one_left, hz],
    fun σ τ x ↦ by simp [AlgEquiv.mul_apply, mul_comm],
    fun σ τ ρ ↦ (z.map_toFun_mul_toFun σ τ ρ).symm⟩

/-- Definitional unfolding of `TwoCocycle.toCrossedSystem`. -/
theorem TwoCocycle.toCrossedSystem_def (z : TwoCocycle K L) (hz : z.toFun 1 1 = 1) :
    TwoCocycle.toCrossedSystem z hz = ⟨fun σ ↦ σ, z.toFun, fun σ ↦ by rw [z.toFun_one_left, hz],
      fun σ τ x ↦ by simp [AlgEquiv.mul_apply, mul_comm],
      fun σ τ ρ ↦ (z.map_toFun_mul_toFun σ τ ρ).symm⟩ := (rfl)

/-- The action component of `TwoCocycle.toCrossedSystem z hz` at `σ` is `σ`. -/
@[simp, grind =] theorem TwoCocycle.toCrossedSystem_action (z : TwoCocycle K L)
    (hz : z.toFun 1 1 = 1) (σ : L ≃ₐ[K] L) :
    (TwoCocycle.toCrossedSystem z hz).action σ = σ := (rfl)

/-- The factor set of `TwoCocycle.toCrossedSystem z hz` is `z.toFun`. -/
@[simp, grind =] theorem TwoCocycle.toCrossedSystem_factor (z : TwoCocycle K L)
    (hz : z.toFun 1 1 = 1) (σ τ : L ≃ₐ[K] L) :
    (TwoCocycle.toCrossedSystem z hz).factor σ τ = z.toFun σ τ := (rfl)

end ToCrossedSystem

/-! ### 2. Canonical comparison `AlgEquiv`s -/

namespace CrossedSystem.Algebra

open _root_.TauCeti.CrossedSystem (Algebra)
open _root_.TauCeti.CrossedSystem.Algebra

section SkewMonoidAlgebra

variable (k : Type u) (D : Type v) (G : Type w) [CommSemiring k] [Semiring D]
  [_root_.Algebra k D] [Group G] [MulSemiringAction G D] [SMulCommClass G k D]

private noncomputable def skewSingleOneAlgHom : D →ₐ[k] SkewMonoidAlgebra D G :=
  { SkewMonoidAlgebra.singleOneRingHom with commutes' := fun _ ↦ rfl }

private noncomputable def toSkewMonoidAlgebra :
    Algebra (CrossedSystem.ofAction k D G) →ₐ[k] SkewMonoidAlgebra D G :=
  lift ⟨(skewSingleOneAlgHom k D G, SkewMonoidAlgebra.of D G),
    (fun g d ↦ by simp [skewSingleOneAlgHom, SkewMonoidAlgebra.singleOneRingHom]),
    (fun g h ↦ by simp [skewSingleOneAlgHom, SkewMonoidAlgebra.singleOneRingHom]),
    (map_one (SkewMonoidAlgebra.of D G))⟩

@[simp] private lemma toSkewMonoidAlgebra_smul_basis (g : G) (d : D) :
    toSkewMonoidAlgebra k D G (d • basis (CrossedSystem.ofAction k D G) g) =
      SkewMonoidAlgebra.single g d := by
  rw [toSkewMonoidAlgebra, lift_smul_basis]
  change SkewMonoidAlgebra.single 1 d * SkewMonoidAlgebra.of D G g = _
  rw [SkewMonoidAlgebra.of_apply, SkewMonoidAlgebra.single_mul_single, one_mul, one_smul, mul_one]

private noncomputable def basisMonoidHomOfAction : G →* Algebra (CrossedSystem.ofAction k D G) :=
  ⟨⟨basis (CrossedSystem.ofAction k D G), basis_one⟩, fun g h ↦ by simp⟩

private noncomputable def fromSkewMonoidAlgebra :
    SkewMonoidAlgebra D G →ₐ[k] Algebra (CrossedSystem.ofAction k D G) :=
  SkewMonoidAlgebra.liftNCAlgHom (inc (CrossedSystem.ofAction k D G))
    (basisMonoidHomOfAction k D G) fun {x y} ↦ (basis_mul_inc y x).symm

@[simp] private lemma fromSkewMonoidAlgebra_single (g : G) (d : D) :
    fromSkewMonoidAlgebra k D G (SkewMonoidAlgebra.single g d) =
      d • basis (CrossedSystem.ofAction k D G) g := by
  change SkewMonoidAlgebra.liftNC (inc (CrossedSystem.ofAction k D G) : D →+ _)
    (basisMonoidHomOfAction k D G) (SkewMonoidAlgebra.single g d) = _
  rw [SkewMonoidAlgebra.liftNC_single, smul_def]; rfl

/-- Canonical `k`-algebra isomorphism between the crossed product of `CrossedSystem.ofAction k D G`
and Mathlib's `SkewMonoidAlgebra D G`, sending `d • basis _ g` to
`SkewMonoidAlgebra.single g d`. -/
noncomputable def skewMonoidAlgebraEquiv :
    Algebra (CrossedSystem.ofAction k D G) ≃ₐ[k] SkewMonoidAlgebra D G :=
  AlgEquiv.ofAlgHom (toSkewMonoidAlgebra k D G) (fromSkewMonoidAlgebra k D G)
    (AlgHom.ext fun f ↦ by
      induction f with
      | single g d => simp
      | add p q hp hq =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at hp hq ⊢; rw [map_add, map_add, hp, hq])
    (algHom_ext
      (fun d ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, inc_apply, toSkewMonoidAlgebra_smul_basis,
          fromSkewMonoidAlgebra_single])
      (fun g ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, ← one_smul D (basis _ g),
          toSkewMonoidAlgebra_smul_basis, fromSkewMonoidAlgebra_single]))

variable {k D G}

/-- `skewMonoidAlgebraEquiv k D G` maps `d • basis _ g` to `SkewMonoidAlgebra.single g d`. -/
@[simp] theorem skewMonoidAlgebraEquiv_smul_basis (g : G) (d : D) :
    skewMonoidAlgebraEquiv k D G (d • basis (CrossedSystem.ofAction k D G) g) =
      SkewMonoidAlgebra.single g d := toSkewMonoidAlgebra_smul_basis k D G g d

/-- `skewMonoidAlgebraEquiv k D G` maps `basis _ g` to `SkewMonoidAlgebra.single g 1`. -/
@[simp] theorem skewMonoidAlgebraEquiv_basis (g : G) :
    skewMonoidAlgebraEquiv k D G (basis (CrossedSystem.ofAction k D G) g) =
      SkewMonoidAlgebra.single g 1 := by
  rw [← one_smul D (basis _ g), skewMonoidAlgebraEquiv_smul_basis]

/-- `skewMonoidAlgebraEquiv k D G` maps `inc _ d` to `SkewMonoidAlgebra.single 1 d`. -/
@[simp] theorem skewMonoidAlgebraEquiv_inc (d : D) :
    skewMonoidAlgebraEquiv k D G (inc (CrossedSystem.ofAction k D G) d) =
      SkewMonoidAlgebra.single 1 d := by rw [inc_apply, skewMonoidAlgebraEquiv_smul_basis]

/-- `(skewMonoidAlgebraEquiv k D G).symm` maps `SkewMonoidAlgebra.single g d` to
`d • basis _ g`. -/
@[simp] theorem skewMonoidAlgebraEquiv_symm_single (g : G) (d : D) :
    (skewMonoidAlgebraEquiv k D G).symm (SkewMonoidAlgebra.single g d) =
      d • basis (CrossedSystem.ofAction k D G) g := fromSkewMonoidAlgebra_single k D G g d

/-- `(skewMonoidAlgebraEquiv k D G).symm` sends `SkewMonoidAlgebra.of D G g` to `basis _ g`. -/
theorem skewMonoidAlgebraEquiv_symm_of (g : G) :
    (skewMonoidAlgebraEquiv k D G).symm (SkewMonoidAlgebra.of D G g) =
      basis (CrossedSystem.ofAction k D G) g := by
  rw [SkewMonoidAlgebra.of_apply, skewMonoidAlgebraEquiv_symm_single, one_smul]

end SkewMonoidAlgebra

section TwistedMonoidAlgebra

variable {k : Type u} {G : Type w} [CommSemiring k] [Monoid G]
  (α : G → G → kˣ) [IsFactorSet α]

private noncomputable def toTwistedMonoidAlgebra :
    Algebra (CrossedSystem.ofFactorSet α) →ₐ[k] twistedMonoidAlgebra k G α :=
  lift ⟨(_root_.Algebra.ofId k (twistedMonoidAlgebra k G α),
    fun g ↦ TauCeti.TwistedMonoidAlgebra.of g),
    (fun g r ↦ by
      rw [CrossedSystem.ofFactorSet_action, AlgEquiv.coe_refl, id_eq, _root_.Algebra.ofId_apply]
      exact (_root_.Algebra.commutes r (TauCeti.TwistedMonoidAlgebra.of g)).symm),
    (fun g h ↦ by
      rw [CrossedSystem.ofFactorSet_factor, TauCeti.TwistedMonoidAlgebra.of_mul_of,
        _root_.Algebra.ofId_apply, ← _root_.Algebra.smul_def]),
    TauCeti.TwistedMonoidAlgebra.of_one⟩

private noncomputable def fromTwistedMonoidAlgebra :
    twistedMonoidAlgebra k G α →ₐ[k] Algebra (CrossedSystem.ofFactorSet α) :=
  TauCeti.TwistedMonoidAlgebra.lift (basis (CrossedSystem.ofFactorSet α)) basis_one
    (fun g h ↦ by rw [basis_mul_basis, ← smul_def, CrossedSystem.ofFactorSet_factor])

/-- Canonical `k`-algebra isomorphism between the crossed product of `CrossedSystem.ofFactorSet α`
and `TauCeti.twistedMonoidAlgebra k G α`, sending `r • basis _ g` to
`r • TauCeti.TwistedMonoidAlgebra.of g`. -/
noncomputable def twistedMonoidAlgebraEquiv :
    Algebra (CrossedSystem.ofFactorSet α) ≃ₐ[k] twistedMonoidAlgebra k G α :=
  AlgEquiv.ofAlgHom (toTwistedMonoidAlgebra α) (fromTwistedMonoidAlgebra α)
    (TauCeti.TwistedMonoidAlgebra.algHom_ext fun g ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, fromTwistedMonoidAlgebra,
        TauCeti.TwistedMonoidAlgebra.lift_of, toTwistedMonoidAlgebra, lift_basis])
    (algHom_ext
      (fun r ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, toTwistedMonoidAlgebra, lift_inc,
          _root_.Algebra.ofId_apply, AlgHom.commutes, _root_.Algebra.algebraMap_eq_smul_one,
          one_def, inc_apply])
      (fun g ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, toTwistedMonoidAlgebra, lift_basis,
          fromTwistedMonoidAlgebra, TauCeti.TwistedMonoidAlgebra.lift_of]))

/-- `twistedMonoidAlgebraEquiv α` maps `basis _ g` to `TauCeti.TwistedMonoidAlgebra.of g`. -/
@[simp] theorem twistedMonoidAlgebraEquiv_basis (g : G) :
    twistedMonoidAlgebraEquiv α (basis (CrossedSystem.ofFactorSet α) g) =
      TauCeti.TwistedMonoidAlgebra.of g := by
  change toTwistedMonoidAlgebra α _ = _; rw [toTwistedMonoidAlgebra, lift_basis]

/-- `twistedMonoidAlgebraEquiv α` maps `inc _ r` to `algebraMap k (twistedMonoidAlgebra k G α) r`.
-/
@[simp] theorem twistedMonoidAlgebraEquiv_inc (r : k) :
    twistedMonoidAlgebraEquiv α (inc (CrossedSystem.ofFactorSet α) r) =
      algebraMap k (twistedMonoidAlgebra k G α) r := by
  change toTwistedMonoidAlgebra α _ = _
  rw [toTwistedMonoidAlgebra, lift_inc, _root_.Algebra.ofId_apply]

/-- `twistedMonoidAlgebraEquiv α` sends `r • basis _ g` to
`r • TauCeti.TwistedMonoidAlgebra.of g`. -/
theorem twistedMonoidAlgebraEquiv_smul_basis (g : G) (r : k) :
    twistedMonoidAlgebraEquiv α (r • basis (CrossedSystem.ofFactorSet α) g) =
      r • TauCeti.TwistedMonoidAlgebra.of g := by rw [map_smul, twistedMonoidAlgebraEquiv_basis]

/-- `(twistedMonoidAlgebraEquiv α).symm` maps `TauCeti.TwistedMonoidAlgebra.of g` to
`basis _ g`. -/
@[simp] theorem twistedMonoidAlgebraEquiv_symm_of (g : G) :
    (twistedMonoidAlgebraEquiv α).symm (TauCeti.TwistedMonoidAlgebra.of g) =
      basis (CrossedSystem.ofFactorSet α) g := by
  change fromTwistedMonoidAlgebra α _ = _
  rw [fromTwistedMonoidAlgebra, TauCeti.TwistedMonoidAlgebra.lift_of]

end TwistedMonoidAlgebra

section MonoidAlgebra

variable (k : Type u) (D : Type v) (G : Type w)
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Monoid G]

private noncomputable def toMonoidAlgebra :
    Algebra (CrossedSystem.trivial k D G) →ₐ[k] MonoidAlgebra D G :=
  lift ⟨(MonoidAlgebra.singleOneAlgHom (R := k) (A := D) (M := G), MonoidAlgebra.of D G),
    (fun g d ↦ by simp), (fun g h ↦ by simp), (map_one (MonoidAlgebra.of D G))⟩

@[simp] private lemma toMonoidAlgebra_smul_basis (g : G) (d : D) :
    toMonoidAlgebra k D G (d • basis (CrossedSystem.trivial k D G) g) =
      MonoidAlgebra.single g d := by simp [toMonoidAlgebra]

private noncomputable def basisMonoidHomTrivial : G →* Algebra (CrossedSystem.trivial k D G) :=
  ⟨⟨basis (CrossedSystem.trivial k D G), basis_one⟩, fun g h ↦ by simp⟩

private noncomputable def fromMonoidAlgebra :
    MonoidAlgebra D G →ₐ[k] Algebra (CrossedSystem.trivial k D G) :=
  MonoidAlgebra.liftNCAlgHom (inc (CrossedSystem.trivial k D G)) (basisMonoidHomTrivial k D G)
    (fun d g ↦ by
      change inc (CrossedSystem.trivial k D G) d * basis (CrossedSystem.trivial k D G) g =
        basis (CrossedSystem.trivial k D G) g * inc (CrossedSystem.trivial k D G) d
      simp)

@[simp] private lemma fromMonoidAlgebra_single (g : G) (d : D) :
    fromMonoidAlgebra k D G (MonoidAlgebra.single g d) =
      d • basis (CrossedSystem.trivial k D G) g := by
  rw [fromMonoidAlgebra, MonoidAlgebra.coe_liftNCAlgHom, MonoidAlgebra.liftNC_single, smul_def]
  rfl

/-- Canonical `k`-algebra isomorphism between the crossed product of the untwisted crossed system
`CrossedSystem.trivial k D G` and `MonoidAlgebra D G`, sending `d • basis _ g` to
`MonoidAlgebra.single g d`. -/
noncomputable def monoidAlgebraEquiv :
    Algebra (CrossedSystem.trivial k D G) ≃ₐ[k] MonoidAlgebra D G :=
  AlgEquiv.ofAlgHom (toMonoidAlgebra k D G) (fromMonoidAlgebra k D G)
    (MonoidAlgebra.algHom_ext
      (fun g ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, fromMonoidAlgebra_single,
          toMonoidAlgebra_smul_basis])
      (AlgHom.ext fun d ↦ by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
          MonoidAlgebra.singleOneAlgHom_apply, fromMonoidAlgebra_single,
          toMonoidAlgebra_smul_basis]))
    (algHom_ext
      (fun d ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, inc_apply, toMonoidAlgebra_smul_basis,
          fromMonoidAlgebra_single])
      (fun g ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, ← one_smul D (basis _ g),
          toMonoidAlgebra_smul_basis, fromMonoidAlgebra_single]))

variable {k D G}

/-- `monoidAlgebraEquiv k D G` maps `d • basis _ g` to `MonoidAlgebra.single g d`. -/
@[simp] theorem monoidAlgebraEquiv_smul_basis (g : G) (d : D) :
    monoidAlgebraEquiv k D G (d • basis (CrossedSystem.trivial k D G) g) =
      MonoidAlgebra.single g d := toMonoidAlgebra_smul_basis k D G g d

/-- `monoidAlgebraEquiv k D G` maps `basis _ g` to `MonoidAlgebra.single g 1`. -/
@[simp] theorem monoidAlgebraEquiv_basis (g : G) :
    monoidAlgebraEquiv k D G (basis (CrossedSystem.trivial k D G) g) =
      MonoidAlgebra.single g 1 := by
  rw [← one_smul D (basis _ g), monoidAlgebraEquiv_smul_basis]

/-- `monoidAlgebraEquiv k D G` maps `inc _ d` to `MonoidAlgebra.single 1 d`. -/
@[simp] theorem monoidAlgebraEquiv_inc (d : D) :
    monoidAlgebraEquiv k D G (inc (CrossedSystem.trivial k D G) d) =
      MonoidAlgebra.single 1 d := by rw [inc_apply, monoidAlgebraEquiv_smul_basis]

/-- `(monoidAlgebraEquiv k D G).symm` maps `MonoidAlgebra.single g d` to `d • basis _ g`. -/
@[simp] theorem monoidAlgebraEquiv_symm_single (g : G) (d : D) :
    (monoidAlgebraEquiv k D G).symm (MonoidAlgebra.single g d) =
      d • basis (CrossedSystem.trivial k D G) g := fromMonoidAlgebra_single k D G g d

/-- `(monoidAlgebraEquiv k D G).symm` sends `MonoidAlgebra.of D G g` to `basis _ g`. -/
theorem monoidAlgebraEquiv_symm_of (g : G) :
    (monoidAlgebraEquiv k D G).symm (MonoidAlgebra.of D G g) =
      basis (CrossedSystem.trivial k D G) g := by
  rw [MonoidAlgebra.of_apply, monoidAlgebraEquiv_symm_single, one_smul]

end MonoidAlgebra

/-- The crossed product of `CrossedSystem.trivial k R G` over a commutative semiring `R` and a
commutative monoid `G` is a commutative semiring. -/
noncomputable instance instCommSemiringTrivial {k : Type u} {R : Type v} {G : Type w}
    [CommSemiring k] [CommSemiring R] [_root_.Algebra k R] [CommMonoid G] :
    CommSemiring (Algebra (CrossedSystem.trivial k R G)) where
  mul_comm a b := (monoidAlgebraEquiv k R G).injective (by rw [map_mul, map_mul, mul_comm])

/-- The crossed product of `CrossedSystem.trivial k R G` over a commutative ring `R` and a
commutative monoid `G` is a commutative ring. -/
noncomputable instance instCommRingTrivial {k : Type u} {R : Type v} {G : Type w}
    [CommSemiring k] [CommRing R] [_root_.Algebra k R] [CommMonoid G] :
    CommRing (Algebra (CrossedSystem.trivial k R G)) where
  __ := (inferInstance : Ring (Algebra (CrossedSystem.trivial k R G)))
  mul_comm := CommSemiring.mul_comm

end CrossedSystem.Algebra

namespace CrossedProduct

open _root_.TauCeti.CrossedProduct

section OfNormalized

variable {K : Type u} {L : Type v} [CommSemiring K] [CommRing L] [_root_.Algebra K L]

private noncomputable def fromNormalizedCrossedSystem
    (z : TwoCocycle K L) (hz : z.toFun 1 1 = 1) :
    TauCeti.CrossedSystem.Algebra (TwoCocycle.toCrossedSystem z hz) →ₐ[K] CrossedProduct z :=
  TauCeti.CrossedSystem.Algebra.lift ⟨(inc z, basis z),
    (fun σ x ↦ by rw [TwoCocycle.toCrossedSystem_action]; exact basis_mul_inc σ x),
    (fun σ τ ↦ by rw [TwoCocycle.toCrossedSystem_factor]; exact basis_mul_basis σ τ),
    (by simp only [basis_one, hz, Units.val_one, map_one])⟩

private noncomputable def toNormalizedCrossedSystem
    (z : TwoCocycle K L) (hz : z.toFun 1 1 = 1) :
    CrossedProduct z →ₐ[K] TauCeti.CrossedSystem.Algebra (TwoCocycle.toCrossedSystem z hz) :=
  lift ⟨(TauCeti.CrossedSystem.Algebra.inc (TwoCocycle.toCrossedSystem z hz),
    TauCeti.CrossedSystem.Algebra.basis (TwoCocycle.toCrossedSystem z hz)),
    (fun σ x ↦ by
      simpa only [TwoCocycle.toCrossedSystem_action] using
        TauCeti.CrossedSystem.Algebra.basis_mul_inc (c := TwoCocycle.toCrossedSystem z hz) σ x),
    (fun σ τ ↦ by
      simpa only [TwoCocycle.toCrossedSystem_factor] using
        TauCeti.CrossedSystem.Algebra.basis_mul_basis (c := TwoCocycle.toCrossedSystem z hz) σ τ),
    (by simp [hz])⟩

/-- Canonical `K`-algebra isomorphism between the noncommutative crossed-product model
`TauCeti.CrossedSystem.Algebra (TwoCocycle.toCrossedSystem z hz)` of a normalized Galois
`2`-cocycle (`z(1, 1) = 1`) and `CrossedProduct z`. -/
noncomputable def ofNormalizedEquiv (z : TwoCocycle K L) (hz : z.toFun 1 1 = 1) :
    TauCeti.CrossedSystem.Algebra (TwoCocycle.toCrossedSystem z hz) ≃ₐ[K] CrossedProduct z :=
  AlgEquiv.ofAlgHom (fromNormalizedCrossedSystem z hz) (toNormalizedCrossedSystem z hz)
    (algHom_ext
      (fun x ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, toNormalizedCrossedSystem, lift_inc,
          fromNormalizedCrossedSystem, TauCeti.CrossedSystem.Algebra.lift_inc])
      (fun σ ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, toNormalizedCrossedSystem, lift_basis,
          fromNormalizedCrossedSystem, TauCeti.CrossedSystem.Algebra.lift_basis]))
    (TauCeti.CrossedSystem.Algebra.algHom_ext
      (fun x ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, fromNormalizedCrossedSystem,
          TauCeti.CrossedSystem.Algebra.lift_inc, toNormalizedCrossedSystem, lift_inc])
      (fun σ ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, fromNormalizedCrossedSystem,
          TauCeti.CrossedSystem.Algebra.lift_basis, toNormalizedCrossedSystem, lift_basis]))

/-- `ofNormalizedEquiv z hz` maps `TauCeti.CrossedSystem.Algebra.basis _ σ` to
`TauCeti.CrossedProduct.basis z σ`. -/
@[simp] theorem ofNormalizedEquiv_basis (z : TwoCocycle K L) (hz : z.toFun 1 1 = 1)
    (σ : L ≃ₐ[K] L) :
    ofNormalizedEquiv z hz
      (TauCeti.CrossedSystem.Algebra.basis (TwoCocycle.toCrossedSystem z hz) σ) = basis z σ := by
  change fromNormalizedCrossedSystem z hz _ = _
  rw [fromNormalizedCrossedSystem, TauCeti.CrossedSystem.Algebra.lift_basis]

/-- `ofNormalizedEquiv z hz` maps `TauCeti.CrossedSystem.Algebra.inc _ x` to
`TauCeti.CrossedProduct.inc z x`. -/
@[simp] theorem ofNormalizedEquiv_inc (z : TwoCocycle K L) (hz : z.toFun 1 1 = 1) (x : L) :
    ofNormalizedEquiv z hz
      (TauCeti.CrossedSystem.Algebra.inc (TwoCocycle.toCrossedSystem z hz) x) = inc z x := by
  change fromNormalizedCrossedSystem z hz _ = _
  rw [fromNormalizedCrossedSystem, TauCeti.CrossedSystem.Algebra.lift_inc]

/-- `ofNormalizedEquiv z hz` is left `L`-linear. -/
@[simp] theorem ofNormalizedEquiv_smul (z : TwoCocycle K L) (hz : z.toFun 1 1 = 1) (x : L)
    (a : TauCeti.CrossedSystem.Algebra (TwoCocycle.toCrossedSystem z hz)) :
    ofNormalizedEquiv z hz (x • a) = x • ofNormalizedEquiv z hz a := by
  rw [TauCeti.CrossedSystem.Algebra.smul_def, map_mul, ofNormalizedEquiv_inc, smul_def]

/-- `(ofNormalizedEquiv z hz).symm` maps `TauCeti.CrossedProduct.basis z σ` to
`TauCeti.CrossedSystem.Algebra.basis _ σ`. -/
@[simp] theorem ofNormalizedEquiv_symm_basis (z : TwoCocycle K L) (hz : z.toFun 1 1 = 1)
    (σ : L ≃ₐ[K] L) :
    (ofNormalizedEquiv z hz).symm (basis z σ) =
      TauCeti.CrossedSystem.Algebra.basis (TwoCocycle.toCrossedSystem z hz) σ := by
  change toNormalizedCrossedSystem z hz _ = _; rw [toNormalizedCrossedSystem, lift_basis]

/-- `(ofNormalizedEquiv z hz).symm` maps `TauCeti.CrossedProduct.inc z x` to
`TauCeti.CrossedSystem.Algebra.inc _ x`. -/
@[simp] theorem ofNormalizedEquiv_symm_inc (z : TwoCocycle K L) (hz : z.toFun 1 1 = 1) (x : L) :
    (ofNormalizedEquiv z hz).symm (inc z x) =
      TauCeti.CrossedSystem.Algebra.inc (TwoCocycle.toCrossedSystem z hz) x := by
  change toNormalizedCrossedSystem z hz _ = _; rw [toNormalizedCrossedSystem, lift_inc]

/-- `(ofNormalizedEquiv z hz).symm` is left `L`-linear. -/
@[simp] theorem ofNormalizedEquiv_symm_smul (z : TwoCocycle K L) (hz : z.toFun 1 1 = 1) (x : L)
    (a : CrossedProduct z) :
    (ofNormalizedEquiv z hz).symm (x • a) = x • (ofNormalizedEquiv z hz).symm a := by
  rw [smul_def, map_mul, ofNormalizedEquiv_symm_inc, TauCeti.CrossedSystem.Algebra.smul_def]

end OfNormalized

end CrossedProduct

/-! ### 3. Inverse cocycle identities and basis units over groups -/

namespace CrossedSystem

section Group

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Group G] (c : CrossedSystem k D G)

/-- Cocycle symmetry at an inverse pair: `σ_g(α(g⁻¹, g)) = α(g, g⁻¹)`, obtained by
evaluating `factor_assoc` at `(g, g⁻¹, g)`. -/
theorem action_factor_inv_left (g : G) :
    c.action g (c.factor g⁻¹ g) = c.factor g g⁻¹ := by simpa using (c.factor_assoc g g⁻¹ g).symm

/-- Bundled unit form of `CrossedSystem.action_factor_inv_left`. -/
theorem units_map_action_factor_inv_left (g : G) :
    Units.map (c.action g).toMonoidHom (c.factor g⁻¹ g) = c.factor g g⁻¹ :=
  Units.ext (action_factor_inv_left c g)

/-- Over a group `G`, `(c.action g).symm d = α(g⁻¹, g)⁻¹ * σ_{g⁻¹}(d) * α(g⁻¹, g)`. -/
theorem action_symm_apply (g : G) (d : D) :
    (c.action g).symm d = (↑(c.factor g⁻¹ g)⁻¹ : D) * c.action g⁻¹ d * c.factor g⁻¹ g := by
  have h := c.action_mul g⁻¹ g ((c.action g).symm d)
  rw [AlgEquiv.apply_symm_apply, inv_mul_cancel, c.action_one, AlgEquiv.one_apply] at h
  rw [← one_mul ((c.action g).symm d), ← Units.inv_mul (c.factor g⁻¹ g), mul_assoc, ← h, mul_assoc]

namespace Algebra

open _root_.TauCeti.CrossedSystem (Algebra)
open _root_.TauCeti.CrossedSystem.Algebra

private lemma basis_mul_inv_smul_basis (g : G) :
    basis c g * ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹) = 1 := by
  rw [← one_smul D (basis c g), smul_basis_mul_smul_basis, one_mul, mul_inv_cancel, one_def]
  have hinv : c.action g (↑(c.factor g⁻¹ g)⁻¹ : D) = (↑(c.factor g g⁻¹)⁻¹ : D) := by
    simpa using congrArg (fun u : Dˣ ↦ (↑u⁻¹ : D)) (units_map_action_factor_inv_left c g)
  rw [hinv, Units.inv_mul, one_smul]

private lemma inv_smul_basis_mul_basis (g : G) :
    ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹) * basis c g = 1 := by
  rw [← one_smul D (basis c g), smul_basis_mul_smul_basis, map_one, mul_one, inv_mul_cancel,
    Units.inv_mul, one_smul, one_def]

/-- When `G` is a group, each basis element `basis c g` of `CrossedSystem.Algebra c` is a two-sided
unit with explicit inverse `α(g⁻¹, g)⁻¹ • basis c g⁻¹`. -/
noncomputable def basisUnit (g : G) : (Algebra c)ˣ :=
  ⟨basis c g, (↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹,
    basis_mul_inv_smul_basis c g, inv_smul_basis_mul_basis c g⟩

/-- The underlying element of `basisUnit c g` is `basis c g`. -/
@[simp, grind =] theorem val_basisUnit (g : G) : (basisUnit c g : Algebra c) = basis c g := (rfl)

/-- The inverse of `basisUnit c g` in `Algebra c` is `α(g⁻¹, g)⁻¹ • basis c g⁻¹`. -/
@[simp, grind =] theorem val_inv_basisUnit (g : G) :
    (↑(basisUnit c g)⁻¹ : Algebra c) = (↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹ := (rfl)

/-- Definitional unfolding of `CrossedSystem.Algebra.basisUnit`. -/
theorem basisUnit_def (g : G) :
    basisUnit c g =
      ⟨basis c g, (↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹,
        by rw [← val_basisUnit c g, ← val_inv_basisUnit c g, Units.mul_inv],
        by rw [← val_basisUnit c g, ← val_inv_basisUnit c g, Units.inv_mul]⟩ :=
  Units.ext (val_basisUnit c g)

/-- Every basis element `basis c g` of a crossed product over a group `G` is a unit. -/
theorem isUnit_basis (g : G) : IsUnit (basis c g) := (basisUnit c g).isUnit

/-- The monomial `u • basis c g` attached to `u : Dˣ` and `g : G` as a unit of `Algebra c`. -/
noncomputable def monomialUnit (u : Dˣ) (g : G) : (Algebra c)ˣ :=
  Units.map (inc c : D →* Algebra c) u * basisUnit c g

/-- Definitional unfolding of `CrossedSystem.Algebra.monomialUnit`. -/
theorem monomialUnit_def (u : Dˣ) (g : G) :
    monomialUnit c u g = Units.map (inc c : D →* Algebra c) u * basisUnit c g := (rfl)

/-- The underlying element of `monomialUnit c u g` is `(u : D) • basis c g`. -/
@[simp, grind =] theorem val_monomialUnit (u : Dˣ) (g : G) :
    (monomialUnit c u g : Algebra c) = (u : D) • basis c g := by
  rw [monomialUnit_def, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, val_basisUnit,
    ← smul_def]

/-- Explicit formula for the inverse of `monomialUnit c u g` in `Algebra c`. -/
@[simp, grind =] theorem val_inv_monomialUnit (u : Dˣ) (g : G) :
    (↑(monomialUnit c u g)⁻¹ : Algebra c) =
      ((↑(c.factor g⁻¹ g)⁻¹ : D) * c.action g⁻¹ (↑u⁻¹ : D)) • basis c g⁻¹ := by
  rw [monomialUnit_def, mul_inv_rev, Units.val_mul, Units.coe_map_inv, MonoidHom.coe_ofClass,
    val_inv_basisUnit, smul_mul_assoc, basis_mul_inc, ← smul_def, smul_smul]

private theorem isUnit_inc_iff_aux (d : D) : IsUnit (inc c d) ↔ IsUnit d := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hd ↦ hd.map (inc c)⟩
  have hrepr1 : (basis c).repr (1 : Algebra c) 1 = 1 := by
    rw [one_def, Module.Basis.repr_self, Finsupp.single_eq_same]
  refine ⟨⟨d, (basis c).repr (↑u⁻¹ : Algebra c) 1, ?_, ?_⟩, rfl⟩
  · have h1 : d • (↑u⁻¹ : Algebra c) = 1 := by rw [smul_def, ← hu, Units.mul_inv]
    simpa only [map_smul, smul_apply, smul_eq_mul, hrepr1] using
      congrArg (fun a ↦ (basis c).repr a 1) h1
  · have h2 : (↑u⁻¹ : Algebra c) * inc c d = 1 := by rw [← hu, Units.inv_mul]
    have hrepr : ∀ a : Algebra c, (basis c).repr (a * inc c d) 1 = (basis c).repr a 1 * d := by
      intro a
      induction a using induction_on with
      | zero => simp
      | add a b ha hb => simp [add_mul, ha, hb]
      | smul_basis g e =>
        rw [smul_mul_assoc, basis_mul_inc, ← smul_def, smul_smul]
        simp only [map_smul, Module.Basis.repr_self, smul_apply, smul_eq_mul]
        by_cases hg : g = 1
        · subst hg; simp
        · simp [Finsupp.single_eq_of_ne (Ne.symm hg)]
    have h2' := congrArg (fun a ↦ (basis c).repr a 1) h2
    rwa [hrepr, hrepr1] at h2'

/-- Over a group `G`, a monomial `d • basis c g` is a unit in `CrossedSystem.Algebra c` if and
only if the coefficient `d` is a unit in `D`. -/
@[simp] theorem isUnit_smul_basis_iff (d : D) (g : G) : IsUnit (d • basis c g) ↔ IsUnit d := by
  rw [smul_def, IsUnit.mul_right_iff (isUnit_basis c g), isUnit_inc_iff_aux]

end Algebra

end Group

end CrossedSystem

/-- Cocycle symmetry at `(σ, σ⁻¹)` for an unnormalized Galois `2`-cocycle `z`:
`σ(z(σ⁻¹, σ)) * σ(z(1, 1)) = z(σ, σ⁻¹) * z(1, 1)`. -/
theorem TwoCocycle.map_toFun_inv_mul_one {K : Type u} {L : Type v} [CommSemiring K] [CommRing L]
    [_root_.Algebra K L] (z : TwoCocycle K L) (σ : L ≃ₐ[K] L) :
    σ (z.toFun σ⁻¹ σ : L) * σ (z.toFun 1 1 : L) = z.toFun σ σ⁻¹ * z.toFun 1 1 := by
  have h := z.map_toFun_mul_toFun σ σ⁻¹ σ
  rwa [inv_mul_cancel, mul_inv_cancel, z.toFun_one_left, z.toFun_one_right] at h

namespace CrossedProduct

open _root_.TauCeti.CrossedProduct

section BasisUnit

variable {K : Type u} {L : Type v} [CommSemiring K] [CommRing L] [_root_.Algebra K L]
  (z : TwoCocycle K L)

private lemma cp_basis_mul_inv (σ : L ≃ₐ[K] L) :
    basis z σ *
        (((↑(z.toFun σ⁻¹ σ)⁻¹ : L) * ↑(z.toFun 1 1)⁻¹) • basis z σ⁻¹) = 1 := by
  rw [← one_smul L (basis z σ), smul_basis_mul_smul_basis, one_mul, mul_inv_cancel, one_def]
  congr 1
  have hu : Units.map (σ : L →* L) (z.toFun σ⁻¹ σ * z.toFun 1 1) =
      z.toFun σ σ⁻¹ * z.toFun 1 1 :=
    Units.ext <| by simpa [map_mul] using TwoCocycle.map_toFun_inv_mul_one z σ
  have hui : σ ((↑(z.toFun σ⁻¹ σ)⁻¹ : L) * ↑(z.toFun 1 1)⁻¹) =
      (↑(z.toFun σ σ⁻¹)⁻¹ : L) * ↑(z.toFun 1 1)⁻¹ := by
    simpa only [mul_inv, Units.val_mul, Units.coe_map_inv, MonoidHom.coe_ofClass,
      mul_comm (↑(z.toFun 1 1)⁻¹ : L)] using congrArg (fun u : Lˣ ↦ (↑u⁻¹ : L)) hu
  rw [hui, mul_right_comm, Units.inv_mul, one_mul]

private lemma cp_inv_mul_basis (σ : L ≃ₐ[K] L) :
    (((↑(z.toFun σ⁻¹ σ)⁻¹ : L) * ↑(z.toFun 1 1)⁻¹) • basis z σ⁻¹) *
        basis z σ = 1 := by
  rw [← one_smul L (basis z σ), smul_basis_mul_smul_basis, map_one, mul_one, inv_mul_cancel,
    one_def]
  congr 1; rw [mul_right_comm, Units.inv_mul, one_mul]

/-- Every basis element `basis z σ` of an unnormalized Galois crossed product `CrossedProduct z` is
a two-sided unit with inverse `(z(σ⁻¹, σ)⁻¹ * z(1, 1)⁻¹) • basis z σ⁻¹`. -/
noncomputable def basisUnit (σ : L ≃ₐ[K] L) : (CrossedProduct z)ˣ :=
  ⟨basis z σ, ((↑(z.toFun σ⁻¹ σ)⁻¹ : L) * ↑(z.toFun 1 1)⁻¹) • basis z σ⁻¹,
    cp_basis_mul_inv z σ, cp_inv_mul_basis z σ⟩

/-- The underlying element of `CrossedProduct.basisUnit z σ` is `basis z σ`. -/
@[simp, grind =] theorem val_basisUnit (σ : L ≃ₐ[K] L) :
    (basisUnit z σ : CrossedProduct z) = basis z σ := (rfl)

/-- The inverse of `CrossedProduct.basisUnit z σ` in `CrossedProduct z`. -/
@[simp, grind =] theorem val_inv_basisUnit (σ : L ≃ₐ[K] L) :
    (↑(basisUnit z σ)⁻¹ : CrossedProduct z) =
      ((↑(z.toFun σ⁻¹ σ)⁻¹ : L) * ↑(z.toFun 1 1)⁻¹) • basis z σ⁻¹ := (rfl)

/-- Definitional unfolding of `CrossedProduct.basisUnit`. -/
theorem basisUnit_def (σ : L ≃ₐ[K] L) :
    basisUnit z σ =
      ⟨basis z σ,
        ((↑(z.toFun σ⁻¹ σ)⁻¹ : L) * ↑(z.toFun 1 1)⁻¹) • basis z σ⁻¹,
        by rw [← val_basisUnit z σ, ← val_inv_basisUnit z σ, Units.mul_inv],
        by rw [← val_basisUnit z σ, ← val_inv_basisUnit z σ, Units.inv_mul]⟩ :=
  Units.ext (val_basisUnit z σ)

/-- Every basis element `basis z σ` in `CrossedProduct z` is a unit. -/
theorem isUnit_basis (σ : L ≃ₐ[K] L) : IsUnit (basis z σ) := (basisUnit z σ).isUnit

/-- A monomial `x • basis z σ` in `CrossedProduct z` is a unit if and only if `x` is a unit in
`L`. -/
@[simp] theorem isUnit_smul_basis_iff (x : L) (σ : L ≃ₐ[K] L) :
    IsUnit (x • basis z σ) ↔ IsUnit x := by
  rw [smul_def, IsUnit.mul_right_iff (isUnit_basis z σ)]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hx ↦ hx.map (inc z)⟩
  have h1 : x • (↑u⁻¹ : CrossedProduct z) = 1 := by rw [smul_def, ← hu, Units.mul_inv]
  have h1' := congrArg (fun a ↦ (basis z).repr a 1) h1
  simp only [map_smul, smul_apply, smul_eq_mul, one_def, Module.Basis.repr_self,
    Finsupp.single_eq_same, mul_one] at h1'
  exact IsUnit.of_mul_eq_one ((basis z).repr (↑u⁻¹ : CrossedProduct z) 1 * z.toFun 1 1) <| by
    rw [← mul_assoc, h1', Units.inv_mul]

end BasisUnit

end CrossedProduct

/-! ### 4. Opposite algebras of crossed products -/

private lemma mul_inv_conj_eq {R : Type*} [Semiring R] (u : Rˣ) (a b : R)
    (h : (u : R) * a = b * u) : a * ↑u⁻¹ = ↑u⁻¹ * b := by
  calc
    a * ↑u⁻¹ = ↑u⁻¹ * ((u : R) * a * ↑u⁻¹) := by
      rw [mul_assoc (u : R), Units.inv_mul_cancel_left]
    _ = ↑u⁻¹ * b := by rw [h, Units.mul_inv_cancel_right]

private noncomputable def algEquivOfOpHoms {k A B : Type*} [CommSemiring k]
    [Semiring A] [Semiring B] [_root_.Algebra k A] [_root_.Algebra k B]
    (toOp : A →ₐ[k] Bᵐᵒᵖ) (fromOp : B →ₐ[k] Aᵐᵒᵖ)
    (hB : (AlgHom.opComm toOp).comp fromOp = AlgHom.id k B)
    (hA : AlgHom.op.symm (fromOp.comp (AlgHom.opComm toOp)) = AlgHom.id k A) :
    Aᵐᵒᵖ ≃ₐ[k] B :=
  AlgEquiv.ofAlgHom (AlgHom.opComm toOp) fromOp hB <|
    AlgHom.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := opEquiv.surjective x; exact congrArg op (AlgHom.congr_fun hA a)

private lemma unit_inv_image_eq {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (u : Rˣ) (v : Sˣ) (h : φ u = ↑v⁻¹) : φ ↑u⁻¹ = v := by
  have hmul : φ (↑u⁻¹ * u) = 1 := by rw [Units.inv_mul, map_one]
  rw [map_mul, h] at hmul
  rw [← mul_one (φ ↑u⁻¹), ← Units.inv_mul v, ← mul_assoc, hmul, one_mul]

namespace CrossedSystem.Algebra

open _root_.TauCeti.CrossedSystem (Algebra)
open _root_.TauCeti.CrossedSystem.Algebra

section Opposite

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Group G] (c : CrossedSystem k D G)

private lemma val_inv_opInv_factor (g h : G) :
    (↑(c.opInv.factor g h)⁻¹ : Dᵐᵒᵖ) = op (c.factor g h : D) := by
  have hm : (c.opInv.factor g h : Dᵐᵒᵖ) * ↑(c.opInv.factor g h)⁻¹ = 1 := Units.mul_inv _
  rw [TauCeti.CrossedSystem.opInv_factor] at hm
  have hm' :
      op (c.factor g h : D) * (op (↑(c.factor g h)⁻¹ : D) * ↑(c.opInv.factor g h)⁻¹) =
        op (c.factor g h : D) := by rw [hm, mul_one]
  rwa [← mul_assoc, ← op_mul, Units.inv_mul, op_one, one_mul] at hm'

private lemma inv_basisUnit_mul_inv (c' : CrossedSystem k D G) (g h : G) :
    (↑(basisUnit c' h)⁻¹ : Algebra c') * ↑(basisUnit c' g)⁻¹ =
      ↑(basisUnit c' (g * h))⁻¹ * inc c' (↑(c'.factor g h)⁻¹ : D) := by
  have hb : basisUnit c' g * basisUnit c' h =
      Units.map (inc c' : D →* Algebra c') (c'.factor g h) * basisUnit c' (g * h) :=
    Units.ext (basis_mul_basis (c := c') g h)
  simpa only [mul_inv_rev, Units.val_mul, Units.coe_map_inv, MonoidHom.coe_ofClass] using
    congrArg (fun u : (Algebra c')ˣ ↦ (↑u⁻¹ : Algebra c')) hb

private noncomputable def opInvToOp : Algebra c.opInv →ₐ[k] (Algebra c)ᵐᵒᵖ :=
  lift ⟨(AlgHom.op (inc c), fun g ↦ op (↑(basisUnit c g)⁻¹ : Algebra c)),
    (fun g d ↦ unop_injective <| by
      simp only [unop_mul, unop_op, AlgHom.op_apply_apply, TauCeti.CrossedSystem.opInv_action]
      exact mul_inv_conj_eq (basisUnit c g) _ _ (basis_mul_inc (c := c) g d.unop)),
    (fun g h ↦ unop_injective <| by
      simp only [unop_mul, unop_op, AlgHom.op_apply_apply, TauCeti.CrossedSystem.opInv_factor]
      exact inv_basisUnit_mul_inv c g h),
    (unop_injective <| by simp [show basisUnit c 1 = 1 from Units.ext basis_one])⟩

private noncomputable def toOpInvOp : Algebra c →ₐ[k] (Algebra c.opInv)ᵐᵒᵖ :=
  lift ⟨((AlgHom.op (inc c.opInv)).comp (AlgEquiv.opOp k D).toAlgHom,
    fun g ↦ op (↑(basisUnit c.opInv g)⁻¹ : Algebra c.opInv)),
    (fun g d ↦ unop_injective <| by
      simp only [unop_mul, unop_op, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgHom.op_apply_apply, AlgEquiv.opOp_apply]
      refine mul_inv_conj_eq (basisUnit c.opInv g) _ _ ?_
      rw [val_basisUnit]
      simpa only [TauCeti.CrossedSystem.opInv_action, unop_op] using
        basis_mul_inc (c := c.opInv) g (op d)),
    (fun g h ↦ unop_injective <| by
      simp only [unop_mul, unop_op, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgHom.op_apply_apply, AlgEquiv.opOp_apply]
      simpa only [val_inv_opInv_factor] using inv_basisUnit_mul_inv c.opInv g h),
    (unop_injective <| by simp [show basisUnit c.opInv 1 = 1 from Units.ext basis_one])⟩

@[simp] private lemma opInvToOp_inc (d : Dᵐᵒᵖ) :
    opInvToOp c (inc c.opInv d) = op (inc c d.unop) := by simp [opInvToOp]

@[simp] private lemma opInvToOp_basis (g : G) :
    opInvToOp c (basis c.opInv g) = op (↑(basisUnit c g)⁻¹ : Algebra c) := by
  rw [opInvToOp, lift_basis]

@[simp] private lemma toOpInvOp_inc (d : D) :
    toOpInvOp c (inc c d) = op (inc c.opInv (op d)) := by simp [toOpInvOp]

@[simp] private lemma toOpInvOp_basis (g : G) :
    toOpInvOp c (basis c g) = op (↑(basisUnit c.opInv g)⁻¹ : Algebra c.opInv) := by
  rw [toOpInvOp, lift_basis]

/-- Over a group `G`, the opposite algebra `(CrossedSystem.Algebra c)ᵐᵒᵖ` is canonically
`k`-algebra isomorphic to `CrossedSystem.Algebra c.opInv`. -/
noncomputable def opAlgEquiv : (Algebra c)ᵐᵒᵖ ≃ₐ[k] Algebra c.opInv :=
  algEquivOfOpHoms (toOpInvOp c) (opInvToOp c)
    (algHom_ext (fun d ↦ by simp) fun g ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, opInvToOp_basis]
      exact unit_inv_image_eq (AlgHom.opComm (toOpInvOp c)).toRingHom
        (Units.opEquiv.symm (op (basisUnit c g))) (basisUnit c.opInv g)
        (by change unop (toOpInvOp c (basis c g)) = _; rw [toOpInvOp_basis, unop_op]))
    (algHom_ext (fun d ↦ by simp) fun g ↦ by
      simp only [AlgHom.id_apply]
      change (AlgHom.opComm (opInvToOp c)) (toOpInvOp c (basis c g)) = basis c g
      rw [toOpInvOp_basis]
      exact unit_inv_image_eq (AlgHom.opComm (opInvToOp c)).toRingHom
        (Units.opEquiv.symm (op (basisUnit c.opInv g))) (basisUnit c g)
        (by change unop (opInvToOp c (basis c.opInv g)) = _; rw [opInvToOp_basis, unop_op]))

/-- `opAlgEquiv c` maps `op (inc c d)` to `inc c.opInv (op d)`. -/
@[simp] theorem opAlgEquiv_op_inc (d : D) : opAlgEquiv c (op (inc c d)) = inc c.opInv (op d) := by
  change unop (toOpInvOp c (inc c d)) = _; rw [toOpInvOp_inc, unop_op]

/-- `opAlgEquiv c` maps `op (basis c g)` to `op (c.factor g⁻¹ g : D) • basis c.opInv g⁻¹`. -/
@[simp] theorem opAlgEquiv_op_basis (g : G) :
    opAlgEquiv c (op (basis c g)) = op (c.factor g⁻¹ g : D) • basis c.opInv g⁻¹ := by
  change unop (toOpInvOp c (basis c g)) = _
  rw [toOpInvOp_basis, unop_op, val_inv_basisUnit, val_inv_opInv_factor]

/-- Formula for `opAlgEquiv c` on an opposite monomial `op (d • basis c g)`. -/
theorem opAlgEquiv_op_smul_basis (g : G) (d : D) :
    opAlgEquiv c (op (d • basis c g)) =
      op (c.action g⁻¹ d * c.factor g⁻¹ g) • basis c.opInv g⁻¹ := by
  rw [smul_def, op_mul, map_mul, opAlgEquiv_op_basis, opAlgEquiv_op_inc, smul_mul_assoc,
    basis_mul_inc, TauCeti.CrossedSystem.opInv_action, unop_op, ← smul_def, smul_smul, ← op_mul]

/-- `(opAlgEquiv c).symm` maps `inc c.opInv d` to `op (inc c d.unop)`. -/
@[simp] theorem opAlgEquiv_symm_inc (d : Dᵐᵒᵖ) :
    (opAlgEquiv c).symm (inc c.opInv d) = op (inc c d.unop) := opInvToOp_inc c d

/-- `(opAlgEquiv c).symm` maps `basis c.opInv g` to `op (α(g⁻¹, g)⁻¹ • basis c g⁻¹)`. -/
@[simp] theorem opAlgEquiv_symm_basis (g : G) :
    (opAlgEquiv c).symm (basis c.opInv g) =
      op ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹) := by
  change opInvToOp c (basis c.opInv g) = _; rw [opInvToOp_basis, val_inv_basisUnit]

end Opposite

end CrossedSystem.Algebra

namespace CrossedProduct

open _root_.TauCeti.CrossedProduct

section Opposite

variable {K : Type u} {L : Type v} [CommSemiring K] [CommRing L] [_root_.Algebra K L]

private lemma cp_inv_basisUnit_mul_inv (z : TwoCocycle K L) (σ τ : L ≃ₐ[K] L) :
    (↑(basisUnit z τ)⁻¹ : CrossedProduct z) * ↑(basisUnit z σ)⁻¹ =
      ↑(basisUnit z (σ * τ))⁻¹ * inc z (↑(z.toFun σ τ)⁻¹ : L) := by
  have hb : basisUnit z σ * basisUnit z τ =
      Units.map (inc z : L →* CrossedProduct z) (z.toFun σ τ) * basisUnit z (σ * τ) :=
    Units.ext (basis_mul_basis σ τ)
  simpa only [mul_inv_rev, Units.val_mul, Units.coe_map_inv, MonoidHom.coe_ofClass] using
    congrArg (fun u : (CrossedProduct z)ˣ ↦ (↑u⁻¹ : CrossedProduct z)) hb

private lemma cp_inv_basisUnit_one (z : TwoCocycle K L) :
    (↑(basisUnit z 1)⁻¹ : CrossedProduct z) = inc z (↑(z.toFun 1 1)⁻¹ : L) := by
  have h1 : basisUnit z 1 = Units.map (inc z : L →* CrossedProduct z) (z.toFun 1 1) :=
    Units.ext basis_one
  simpa only [Units.coe_map_inv, MonoidHom.coe_ofClass] using
    congrArg (fun u : (CrossedProduct z)ˣ ↦ (↑u⁻¹ : CrossedProduct z)) h1

private noncomputable def invToOp (z : TwoCocycle K L) :
    CrossedProduct z⁻¹ →ₐ[K] (CrossedProduct z)ᵐᵒᵖ :=
  lift ⟨((AlgHom.op (inc z)).comp (AlgEquiv.toOpposite K L).toAlgHom,
    fun σ ↦ op (↑(basisUnit z σ)⁻¹ : CrossedProduct z)),
    (fun σ x ↦ unop_injective <| by
      simp only [unop_mul, unop_op, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgHom.op_apply_apply, AlgEquiv.toOpposite_apply]
      exact mul_inv_conj_eq (basisUnit z σ) _ _ (basis_mul_inc (c := z) σ x)),
    (fun σ τ ↦ unop_injective <| by
      simp only [unop_mul, unop_op, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgHom.op_apply_apply, AlgEquiv.toOpposite_apply, TauCeti.TwoCocycle.toFun_inv]
      exact cp_inv_basisUnit_mul_inv z σ τ),
    (unop_injective <| by
      simp only [unop_op, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgHom.op_apply_apply, AlgEquiv.toOpposite_apply, TauCeti.TwoCocycle.toFun_inv]
      exact cp_inv_basisUnit_one z)⟩

private noncomputable def toInvOp (z : TwoCocycle K L) :
    CrossedProduct z →ₐ[K] (CrossedProduct z⁻¹)ᵐᵒᵖ :=
  lift ⟨((AlgHom.op (inc z⁻¹)).comp (AlgEquiv.toOpposite K L).toAlgHom,
    fun σ ↦ op (↑(basisUnit z⁻¹ σ)⁻¹ : CrossedProduct z⁻¹)),
    (fun σ x ↦ unop_injective <| by
      simp only [unop_mul, unop_op, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgHom.op_apply_apply, AlgEquiv.toOpposite_apply]
      exact mul_inv_conj_eq (basisUnit z⁻¹ σ) _ _ (basis_mul_inc (c := z⁻¹) σ x)),
    (fun σ τ ↦ unop_injective <| by
      simp only [unop_mul, unop_op, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgHom.op_apply_apply, AlgEquiv.toOpposite_apply]
      simpa only [TauCeti.TwoCocycle.toFun_inv, inv_inv] using cp_inv_basisUnit_mul_inv z⁻¹ σ τ),
    (unop_injective <| by
      simp only [unop_op, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgHom.op_apply_apply, AlgEquiv.toOpposite_apply]
      simpa only [TauCeti.TwoCocycle.toFun_inv, inv_inv] using cp_inv_basisUnit_one z⁻¹)⟩

@[simp] private lemma invToOp_inc (z : TwoCocycle K L) (x : L) :
    invToOp z (inc z⁻¹ x) = op (inc z x) := by simp [invToOp]

@[simp] private lemma invToOp_basis (z : TwoCocycle K L) (σ : L ≃ₐ[K] L) :
    invToOp z (basis z⁻¹ σ) = op (↑(basisUnit z σ)⁻¹ : CrossedProduct z) := by
  rw [invToOp, lift_basis]

@[simp] private lemma toInvOp_inc (z : TwoCocycle K L) (x : L) :
    toInvOp z (inc z x) = op (inc z⁻¹ x) := by simp [toInvOp]

@[simp] private lemma toInvOp_basis (z : TwoCocycle K L) (σ : L ≃ₐ[K] L) :
    toInvOp z (basis z σ) = op (↑(basisUnit z⁻¹ σ)⁻¹ : CrossedProduct z⁻¹) := by
  rw [toInvOp, lift_basis]

/-- Canonical `K`-algebra isomorphism between `(CrossedProduct z)ᵐᵒᵖ` and `CrossedProduct z⁻¹`. -/
noncomputable def opAlgEquiv (z : TwoCocycle K L) :
    (CrossedProduct z)ᵐᵒᵖ ≃ₐ[K] CrossedProduct z⁻¹ :=
  algEquivOfOpHoms (toInvOp z) (invToOp z)
    (algHom_ext (fun x ↦ by simp) fun σ ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, invToOp_basis]
      exact unit_inv_image_eq (AlgHom.opComm (toInvOp z)).toRingHom
        (Units.opEquiv.symm (op (basisUnit z σ))) (basisUnit z⁻¹ σ)
        (by change unop (toInvOp z (basis z σ)) = _; rw [toInvOp_basis, unop_op]))
    (algHom_ext (fun x ↦ by simp) fun σ ↦ by
      simp only [AlgHom.id_apply]
      change (AlgHom.opComm (invToOp z)) (toInvOp z (basis z σ)) = basis z σ
      rw [toInvOp_basis]
      exact unit_inv_image_eq (AlgHom.opComm (invToOp z)).toRingHom
        (Units.opEquiv.symm (op (basisUnit z⁻¹ σ))) (basisUnit z σ)
        (by change unop (invToOp z (basis z⁻¹ σ)) = _; rw [invToOp_basis, unop_op]))

/-- `CrossedProduct.opAlgEquiv z` maps `op (inc z x)` to `inc z⁻¹ x`. -/
@[simp] theorem opAlgEquiv_op_inc (z : TwoCocycle K L) (x : L) :
    opAlgEquiv z (op (inc z x)) = inc z⁻¹ x := by
  change unop (toInvOp z (inc z x)) = _; rw [toInvOp_inc, unop_op]

/-- `CrossedProduct.opAlgEquiv z` maps `op (basis z σ)` to
`(z(σ⁻¹, σ) * z(1, 1)) • basis z⁻¹ σ⁻¹`. -/
@[simp] theorem opAlgEquiv_op_basis (z : TwoCocycle K L) (σ : L ≃ₐ[K] L) :
    opAlgEquiv z (op (basis z σ)) =
      ((z.toFun σ⁻¹ σ : L) * z.toFun 1 1) • basis z⁻¹ σ⁻¹ := by
  change unop (toInvOp z (basis z σ)) = _
  rw [toInvOp_basis, unop_op, val_inv_basisUnit, TauCeti.TwoCocycle.toFun_inv,
    TauCeti.TwoCocycle.toFun_inv, inv_inv, inv_inv]

/-- Formula for `CrossedProduct.opAlgEquiv z` on `op (x • basis z σ)`. -/
theorem opAlgEquiv_op_smul_basis (z : TwoCocycle K L) (σ : L ≃ₐ[K] L) (x : L) :
    opAlgEquiv z (op (x • basis z σ)) =
      (σ⁻¹ x * z.toFun σ⁻¹ σ * z.toFun 1 1) • basis z⁻¹ σ⁻¹ := by
  rw [smul_def, op_mul, map_mul, opAlgEquiv_op_basis, opAlgEquiv_op_inc, smul_mul_assoc,
    basis_mul_inc, ← smul_def, smul_smul]
  congr 1; ring

/-- `(CrossedProduct.opAlgEquiv z).symm` maps `inc z⁻¹ x` to `op (inc z x)`. -/
@[simp] theorem opAlgEquiv_symm_inc (z : TwoCocycle K L) (x : L) :
    (opAlgEquiv z).symm (inc z⁻¹ x) = op (inc z x) := invToOp_inc z x

/-- `(CrossedProduct.opAlgEquiv z).symm` maps `basis z⁻¹ σ` to
`op ((z(σ⁻¹, σ)⁻¹ * z(1, 1)⁻¹) • basis z σ⁻¹)`. -/
@[simp] theorem opAlgEquiv_symm_basis (z : TwoCocycle K L) (σ : L ≃ₐ[K] L) :
    (opAlgEquiv z).symm (basis z⁻¹ σ) =
      op (((↑(z.toFun σ⁻¹ σ)⁻¹ : L) * ↑(z.toFun 1 1)⁻¹) • basis z σ⁻¹) := by
  change invToOp z (basis z⁻¹ σ) = _; rw [invToOp_basis, val_inv_basisUnit]

end Opposite

end CrossedProduct

/-- The Brauer class of `z⁻¹` is the inverse in `BrauerGroup K` of the Brauer class of `z`. -/
@[simp] theorem BrauerGroup.crossedProductClass_inv {K L : Type u} [Field K] [Field L]
    [_root_.Algebra K L] [FiniteDimensional K L] [IsGalois K L] (z : TwoCocycle K L) :
    TauCeti.BrauerGroup.crossedProductClass z⁻¹ =
      (TauCeti.BrauerGroup.crossedProductClass z)⁻¹ := by
  rw [TauCeti.BrauerGroup.crossedProductClass_def, TauCeti.BrauerGroup.crossedProductClass_def,
    ← TauCeti.BrauerGroup.mk_op]
  exact TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv (CrossedProduct.opAlgEquiv z).symm

/-! ### 5. Separating nontrivial witnesses -/

namespace CrossedSystem.Algebra

open _root_.TauCeti.CrossedSystem (Algebra)
open _root_.TauCeti.CrossedSystem.Algebra

section Witnesses

private def ratProdSwapAlgEquiv : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ) :=
  AlgEquiv.ofCommutes (e := RingEquiv.prodComm) fun _ ↦ rfl

private def ratProdSwapAutHom :
    Multiplicative (ZMod 2) →* ((ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ)) where
  toFun g := if g.toAdd = 0 then 1 else ratProdSwapAlgEquiv
  map_one' := rfl
  map_mul' g h := by
    change (if (g * h).toAdd = 0 then _ else _) = _; rw [toAdd_mul]
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      rcases h.eq_one_or_eq_ofAdd_one with rfl | rfl
    · simp
    · simp
    · simp
    · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [toAdd_ofAdd, h11, ite_eq_left rfl, ite_eq_right h10]
      exact AlgEquiv.ext fun ⟨_, _⟩ ↦ rfl

/-- Concrete skew-action crossed system on `ℚ × ℚ` over `Multiplicative (ZMod 2)` acting by
coordinate swap `(a, b) ↦ (b, a)`. -/
def ratProdSwapSystem : CrossedSystem ℚ (ℚ × ℚ) (Multiplicative (ZMod 2)) :=
  CrossedSystem.ofAlgAutHom ratProdSwapAutHom

/-- Concrete nontrivial witness that the skew crossed product `Algebra ratProdSwapSystem` over
`ℚ × ℚ` and `Multiplicative (ZMod 2)` is noncommutative, even though both `ℚ × ℚ` and
`Multiplicative (ZMod 2)` are commutative. -/
private theorem ratProdSwap_noncomm_witness :
    ∃ x y : Algebra ratProdSwapSystem, x * y ≠ y * x := by
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  refine ⟨inc ratProdSwapSystem (1, 0), basis ratProdSwapSystem s, fun hcomm ↦ ?_⟩
  rw [basis_mul_inc] at hcomm
  have hs : ratProdSwapSystem.action s (1, 0) = (0, 1) := by
    have hs1 : s.toAdd ≠ 0 := by decide
    let idAut : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ) := 1
    change (if s.toAdd = 0 then idAut else ratProdSwapAlgEquiv) (1, 0) = (0, 1)
    rw [ite_eq_right hs1]; rfl
  rw [hs, ← smul_def, ← smul_def] at hcomm
  have hcoord := congrArg (fun a ↦ ((basis ratProdSwapSystem).repr a s).1) hcomm
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at hcoord
  norm_num at hcoord

/-- Concrete nontrivial witness that the untwisted crossed product over `ℚ × ℚ` and
`Multiplicative (ZMod 2)` is nontrivial and globally commutative, separating
`CrossedSystem.ofAlgAutHom` from `CrossedSystem.trivial`. -/
private theorem ratProdTrivial_comm_witness :
    (∃ x : Algebra (CrossedSystem.trivial ℚ (ℚ × ℚ) (Multiplicative (ZMod 2))), x ≠ 0) ∧
      ∀ x y : Algebra (CrossedSystem.trivial ℚ (ℚ × ℚ) (Multiplicative (ZMod 2))),
        x * y = y * x :=
  ⟨⟨1, one_ne_zero⟩, mul_comm⟩

end Witnesses

end CrossedSystem.Algebra

end PaperLib
