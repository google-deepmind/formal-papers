module

public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Divisibility
public import PaperLib.AlgebraicGeometry.IdealSheaf.Colon
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Desingularization
public import TauCeti.AlgebraicGeometry.Blowup.Product
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.RingTheory.Ideal.Order.Basic
public import TauCeti.RingTheory.Ideal.Order.RegularCentre
public import TauCeti.RingTheory.Ideal.Order.Topology

import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Basic
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Multiplicity
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Reduced
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Restriction

/-!
# Ideal Transforms, Marked Ideals, and Principalization

This module develops blowup ideal transforms (`exceptionalIdealSheaf`, `totalTransform`,
`controlledTransform`, `strictTransform`), stalk ideals and local vanishing orders (`stalkIdeal`,
`stalkOrder`), the commutative monoid `MarkedIdeal X` (`singularLocus`, `IsResolved`, `comap`,
`hadd`, `IsPermissibleCenter`, `markedTransform`), and `IsPrincipalization I f` across arbitrary
schemes, proving exact Cartier factorization, schematic-closure strict transform coincidence
(`ker_blowupMap`), affine chart order compatibility, open-immersion commutation, blowup and
product-center principalization, and nontrivial witnesses on `Spec (.of ℤ)`.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData`: `exceptionalIdealSheaf`, `totalTransform`,
  `controlledTransform`, `strictTransform`, `totalTransform_le_pow_iff_eq_mul_controlledTransform`,
  `isEffectiveCartier_controlledTransform`, `ker_blowupMap_subschemeι_eq_strictTransform`,
  `stalkIdeal_def`, `add_stalkOrder_le_mul`, `stalkOrder_eq_ideal_orderAt`,
  `isPrincipalization_blowupToBase`, `product_center_principalization_refinement`,
  `strict_chain_transforms_specInt_twelve_two`.
* `AlgebraicGeometry.MarkedIdeal`: `singularLocus`, `IsResolved`, `comap`, `hadd`, `instCommMonoid`,
  `IsPermissibleCenter`, `markedTransform`, `comap_markedTransform_blowupMap`,
  `exists_nontrivial_markedIdeal_not_isResolved`, `exists_nontrivial_markedIdeal_isResolved`.
* `AlgebraicGeometry.IsPrincipalization`, `AlgebraicGeometry.isPrincipalization_top_iff`,
  `AlgebraicGeometry.IsPrincipalization.comp_of_isStrongResolution`.
-/

@[expose] public section
universe u
open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme.IdealSheafData

/-! ### 1. Total, Controlled, and Strict Transforms of Ideal Sheaves -/
section Transforms
variable {X : Scheme.{u}}

/-- The exceptional effective Cartier divisor ideal sheaf `E_C = π_C^* C` on `C.blowup`. -/
noncomputable def exceptionalIdealSheaf (C : X.IdealSheafData) : C.blowup.IdealSheafData :=
  C.comap C.blowupToBase

/-- Definitional unfolding of `C.exceptionalIdealSheaf` as `C.comap C.blowupToBase`. -/
theorem exceptionalIdealSheaf_def (C : X.IdealSheafData) :
    C.exceptionalIdealSheaf = C.comap C.blowupToBase := rfl

/-- `C.exceptionalIdealSheaf` is unconditionally an effective Cartier divisor on `C.blowup`. -/
theorem isEffectiveCartier_exceptionalIdealSheaf (C : X.IdealSheafData) :
    C.exceptionalIdealSheaf.IsEffectiveCartier := C.isEffectiveCartier_comap_blowupToBase

/-- Every power `C.exceptionalIdealSheaf ^ b` (`b : ℕ`) is an effective Cartier divisor. -/
theorem isEffectiveCartier_exceptionalIdealSheaf_pow (C : X.IdealSheafData) (b : ℕ) :
    (C.exceptionalIdealSheaf ^ b).IsEffectiveCartier :=
  TauCeti.isEffectiveCartier_pow C.isEffectiveCartier_exceptionalIdealSheaf b

/-- `C.exceptionalIdealSheaf` has finite-type module sheaf on `C.blowup`. -/
instance instIsFiniteTypeSheafExceptionalIdealSheaf (C : X.IdealSheafData) :
    C.exceptionalIdealSheaf.sheaf.IsFiniteType :=
  C.isEffectiveCartier_exceptionalIdealSheaf.isFiniteType_sheaf

/-- The *total transform* `π_C^*(I)` of `I` along `C.blowupToBase`. -/
noncomputable def totalTransform (C I : X.IdealSheafData) : C.blowup.IdealSheafData :=
  I.comap C.blowupToBase

/-- Definitional unfolding of `C.totalTransform I` as `I.comap C.blowupToBase`. -/
theorem totalTransform_def (C I : X.IdealSheafData) :
    C.totalTransform I = I.comap C.blowupToBase := rfl

/-- The total transform of the blowup center `C` is `C.exceptionalIdealSheaf`. -/
@[simp, grind =] theorem totalTransform_self (C : X.IdealSheafData) :
    C.totalTransform C = C.exceptionalIdealSheaf := rfl

/-- The total transform of the unit ideal sheaf `⊤` is `⊤`. -/
@[simp, grind =] theorem totalTransform_top (C : X.IdealSheafData) : C.totalTransform ⊤ = ⊤ :=
  comap_top C.blowupToBase

/-- The total transform of the zero ideal sheaf `⊥` is `⊥`. -/
@[simp, grind =] theorem totalTransform_bot (C : X.IdealSheafData) : C.totalTransform ⊥ = ⊥ :=
  comap_bot C.blowupToBase

/-- Total transform preserves binary suprema (sums) of ideal sheaves. -/
@[simp, grind =] theorem totalTransform_sup (C I J : X.IdealSheafData) :
    C.totalTransform (I ⊔ J) = C.totalTransform I ⊔ C.totalTransform J :=
  comap_sup I J C.blowupToBase

/-- Total transform preserves products of ideal sheaves. -/
@[simp, grind =] theorem totalTransform_mul (C I J : X.IdealSheafData) :
    C.totalTransform (I * J) = C.totalTransform I * C.totalTransform J :=
  comap_mul I J C.blowupToBase

/-- Total transform preserves natural-number powers of ideal sheaves. -/
@[simp, grind =] theorem totalTransform_pow (C I : X.IdealSheafData) (n : ℕ) :
    C.totalTransform (I ^ n) = C.totalTransform I ^ n := comap_pow I C.blowupToBase n

/-- The *`b`-controlled transform* `π_C^{[-b]}(I) := (π_C^* I : E_C^b)` along `C.blowupToBase`. -/
noncomputable def controlledTransform (C I : X.IdealSheafData) (b : ℕ) : C.blowup.IdealSheafData :=
  (I.comap C.blowupToBase).colon (C.exceptionalIdealSheaf ^ b)

/-- Definitional unfolding of `C.controlledTransform I b` as a colon by `E_C^b`. -/
theorem controlledTransform_def (C I : X.IdealSheafData) (b : ℕ) :
    C.controlledTransform I b = (I.comap C.blowupToBase).colon (C.exceptionalIdealSheaf ^ b) := rfl

/-- The *strict transform* `π_C^{\mathrm{str}}(I) := (π_C^* I : E_C^∞)` along `C.blowupToBase`. -/
noncomputable def strictTransform (C I : X.IdealSheafData) : C.blowup.IdealSheafData :=
  (I.comap C.blowupToBase).saturation C.exceptionalIdealSheaf

/-- Definitional unfolding of `C.strictTransform I` as saturation by `C.exceptionalIdealSheaf`. -/
theorem strictTransform_def (C I : X.IdealSheafData) :
    C.strictTransform I = (I.comap C.blowupToBase).saturation C.exceptionalIdealSheaf := rfl

/-- At exponent `0`, the controlled transform equals the total transform. -/
@[simp, grind =] theorem controlledTransform_zero (C I : X.IdealSheafData) :
    C.controlledTransform I 0 = C.totalTransform I := by
  rw [controlledTransform_def, pow_zero, one_eq_top, colon_top, totalTransform_def]

/-- `C.controlledTransform I b` is monotone in the exponent `b : ℕ`. -/
theorem controlledTransform_mono_right (C I : X.IdealSheafData) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    C.controlledTransform I b₁ ≤ C.controlledTransform I b₂ :=
  monotone_colon_pow (I.comap C.blowupToBase) C.exceptionalIdealSheaf hb

/-- Every controlled transform contains the total transform. -/
theorem totalTransform_le_controlledTransform (C I : X.IdealSheafData) (b : ℕ) :
    C.totalTransform I ≤ C.controlledTransform I b :=
  (C.controlledTransform_zero I).symm.trans_le (C.controlledTransform_mono_right I (Nat.zero_le b))

/-- Every controlled transform is contained in the strict transform. -/
theorem controlledTransform_le_strictTransform (C I : X.IdealSheafData) (b : ℕ) :
    C.controlledTransform I b ≤ C.strictTransform I :=
  colon_pow_le_saturation (I.comap C.blowupToBase) C.exceptionalIdealSheaf b

/-- The total transform is contained in the strict transform. -/
theorem totalTransform_le_strictTransform (C I : X.IdealSheafData) :
    C.totalTransform I ≤ C.strictTransform I :=
  (C.totalTransform_le_controlledTransform I 0).trans (C.controlledTransform_le_strictTransform I 0)

/-- The strict transform equals `⨆ b : ℕ, C.controlledTransform I b`. -/
theorem strictTransform_eq_iSup_controlledTransform (C I : X.IdealSheafData) :
    C.strictTransform I = ⨆ b : ℕ, C.controlledTransform I b :=
  saturation_def (I.comap C.blowupToBase) C.exceptionalIdealSheaf

/-- Controlled transforms are monotone in `I`. -/
theorem controlledTransform_mono_left (C : X.IdealSheafData) {I J : X.IdealSheafData} (h : I ≤ J)
    (b : ℕ) : C.controlledTransform I b ≤ C.controlledTransform J b :=
  colon_mono_left (comap_mono C.blowupToBase h) (C.exceptionalIdealSheaf ^ b)

/-- **Exact factorization**: `C.totalTransform I ≤ C.exceptionalIdealSheaf ^ b` iff
`C.totalTransform I = C.exceptionalIdealSheaf ^ b * C.controlledTransform I b`. -/
theorem totalTransform_le_pow_iff_eq_mul_controlledTransform (C I : X.IdealSheafData) (b : ℕ) :
    C.totalTransform I ≤ C.exceptionalIdealSheaf ^ b ↔
      C.totalTransform I = C.exceptionalIdealSheaf ^ b * C.controlledTransform I b :=
  (C.isEffectiveCartier_exceptionalIdealSheaf_pow b).le_iff_eq_mul_colon

/-- Exact factorization specialized to `I ≤ C ^ b`. -/
theorem totalTransform_eq_mul_controlledTransform_of_le_pow {C I : X.IdealSheafData} {b : ℕ}
    (h : I ≤ C ^ b) :
    C.totalTransform I = C.exceptionalIdealSheaf ^ b * C.controlledTransform I b :=
  (C.totalTransform_le_pow_iff_eq_mul_controlledTransform I b).mp <|
    (comap_mono C.blowupToBase h).trans_eq (C.comap_pow C.blowupToBase b)

/-- Tower law: `(C.controlledTransform I b₁).colon (C.exceptionalIdealSheaf ^ b₂) =
C.controlledTransform I (b₁ + b₂)`. -/
theorem controlledTransform_colon_pow (C I : X.IdealSheafData) (b₁ b₂ : ℕ) :
    (C.controlledTransform I b₁).colon (C.exceptionalIdealSheaf ^ b₂) =
      C.controlledTransform I (b₁ + b₂) := by
  rw [controlledTransform_def, controlledTransform_def, pow_add, colon_mul]

/-- Cancellation law: `C.controlledTransform (C ^ b₁ * I) b₁ = C.totalTransform I`. -/
@[simp, grind =] theorem controlledTransform_pow_mul (C I : X.IdealSheafData) (b₁ : ℕ) :
    C.controlledTransform (C ^ b₁ * I) b₁ = C.totalTransform I := by
  rw [controlledTransform_def, comap_mul, comap_pow, ← exceptionalIdealSheaf_def,
    (C.isEffectiveCartier_exceptionalIdealSheaf_pow b₁).mul_colon_cancel_left, totalTransform_def]

/-- Right-handed cancellation law: `C.controlledTransform (I * C ^ b₁) b₁ = C.totalTransform I`. -/
@[simp, grind =] theorem controlledTransform_mul_pow (C I : X.IdealSheafData) (b₁ : ℕ) :
    C.controlledTransform (I * C ^ b₁) b₁ = C.totalTransform I := by
  rw [mul_comm, controlledTransform_pow_mul]

/-- In particular, `C.controlledTransform (C ^ b) b = ⊤`. -/
@[simp, grind =] theorem controlledTransform_pow_self (C : X.IdealSheafData) (b : ℕ) :
    C.controlledTransform (C ^ b) b = ⊤ := by
  simpa only [mul_top, totalTransform_top] using C.controlledTransform_pow_mul ⊤ b

/-- In particular, `C.controlledTransform C 1 = ⊤`. -/
@[simp, grind =] theorem controlledTransform_self_one (C : X.IdealSheafData) :
    C.controlledTransform C 1 = ⊤ := by simpa only [pow_one] using C.controlledTransform_pow_self 1

/-- **Multiplicative superadditivity**:
`C.controlledTransform I b₁ * C.controlledTransform J b₂ ≤ C.controlledTransform (I * J) (b₁ + b₂)`.
-/
theorem mul_controlledTransform_le (C I J : X.IdealSheafData) (b₁ b₂ : ℕ) :
    C.controlledTransform I b₁ * C.controlledTransform J b₂ ≤
      C.controlledTransform (I * J) (b₁ + b₂) := by
  rw [controlledTransform_def (C := C) (I := I * J), le_colon_iff, pow_add, comap_mul]
  refine (show C.controlledTransform I b₁ * C.controlledTransform J b₂ *
      (C.exceptionalIdealSheaf ^ b₁ * C.exceptionalIdealSheaf ^ b₂) =
      (C.controlledTransform I b₁ * C.exceptionalIdealSheaf ^ b₁) *
        (C.controlledTransform J b₂ * C.exceptionalIdealSheaf ^ b₂) by
      simp only [mul_assoc, mul_left_comm (C.controlledTransform J b₂)]).trans_le fun U ↦
    Ideal.mul_mono (colon_mul_le (I.comap C.blowupToBase) (C.exceptionalIdealSheaf ^ b₁) U)
      (colon_mul_le (J.comap C.blowupToBase) (C.exceptionalIdealSheaf ^ b₂) U)

/-- **Multiplicativity of controlled transforms under divisibility**: equality holds when
`C.totalTransform I ≤ C.exceptionalIdealSheaf ^ b₁` and
`C.totalTransform J ≤ C.exceptionalIdealSheaf ^ b₂`. -/
theorem controlledTransform_mul_of_totalTransform_le {C I J : X.IdealSheafData} {b₁ b₂ : ℕ}
    (hI : C.totalTransform I ≤ C.exceptionalIdealSheaf ^ b₁)
    (hJ : C.totalTransform J ≤ C.exceptionalIdealSheaf ^ b₂) :
    C.controlledTransform (I * J) (b₁ + b₂) =
      C.controlledTransform I b₁ * C.controlledTransform J b₂ := by
  have hfacI := (C.totalTransform_le_pow_iff_eq_mul_controlledTransform I b₁).mp hI
  have hfacJ := (C.totalTransform_le_pow_iff_eq_mul_controlledTransform J b₂).mp hJ
  have hprod : C.totalTransform (I * J) = C.exceptionalIdealSheaf ^ (b₁ + b₂) *
      (C.controlledTransform I b₁ * C.controlledTransform J b₂) := by
    rw [totalTransform_mul, hfacI, hfacJ, pow_add]
    simp only [mul_assoc, mul_left_comm (C.exceptionalIdealSheaf ^ b₂)]
  rw [controlledTransform_def, ← totalTransform_def, hprod]
  exact (C.isEffectiveCartier_exceptionalIdealSheaf_pow (b₁ + b₂)).mul_colon_cancel_left _

/-- When `I ≤ C ^ b₁` and `J ≤ C ^ b₂`, controlled transforms multiply strictly. -/
theorem controlledTransform_mul_of_le_pow {C I J : X.IdealSheafData} {b₁ b₂ : ℕ}
    (hI : I ≤ C ^ b₁) (hJ : J ≤ C ^ b₂) :
    C.controlledTransform (I * J) (b₁ + b₂) =
      C.controlledTransform I b₁ * C.controlledTransform J b₂ :=
  C.controlledTransform_mul_of_totalTransform_le
    ((comap_mono C.blowupToBase hI).trans_eq (C.comap_pow C.blowupToBase b₁))
    ((comap_mono C.blowupToBase hJ).trans_eq (C.comap_pow C.blowupToBase b₂))

/-- **Effective Cartier closure of controlled transforms**: if `C.totalTransform I` is effective
Cartier and `C.totalTransform I ≤ C.exceptionalIdealSheaf ^ b`, then `C.controlledTransform I b` is
effective Cartier. -/
theorem isEffectiveCartier_controlledTransform {C I : X.IdealSheafData} {b : ℕ}
    (hCart : (C.totalTransform I).IsEffectiveCartier)
    (hle : C.totalTransform I ≤ C.exceptionalIdealSheaf ^ b) :
    (C.controlledTransform I b).IsEffectiveCartier :=
  hCart.colon (C.isEffectiveCartier_exceptionalIdealSheaf_pow b).locallyPrincipal hle

/-- `C.strictTransform I` is invariant under colon division by `C.exceptionalIdealSheaf`. -/
@[simp, grind =] theorem strictTransform_colon_exceptionalIdealSheaf (C I : X.IdealSheafData) :
    (C.strictTransform I).colon C.exceptionalIdealSheaf = C.strictTransform I :=
  saturation_colon_self_of_isFiniteType_sheaf (I.comap C.blowupToBase) C.exceptionalIdealSheaf

/-- `C.strictTransform I` is idempotent under saturation by `C.exceptionalIdealSheaf`. -/
@[simp, grind =] theorem strictTransform_saturation_exceptionalIdealSheaf (C I : X.IdealSheafData) :
    (C.strictTransform I).saturation C.exceptionalIdealSheaf = C.strictTransform I :=
  saturation_idem_of_isFiniteType_sheaf (I.comap C.blowupToBase) C.exceptionalIdealSheaf

/-- Affine open evaluation of `(C.strictTransform I).ideal W` as a supremum of colons. -/
theorem ideal_strictTransform (C I : X.IdealSheafData) (W : C.blowup.affineOpens) :
    (C.strictTransform I).ideal W = ⨆ n : ℕ, ((C.totalTransform I).ideal W).colon
      ((C.exceptionalIdealSheaf.ideal W ^ n : Ideal Γ(C.blowup, W)) : Set Γ(C.blowup, W)) :=
  ideal_saturation_of_isFiniteType_sheaf (I.comap C.blowupToBase) C.exceptionalIdealSheaf W

/-- Affine open evaluation of `((C.strictTransform I).ideal W : Set Γ(C.blowup, W))` as an
ascending union of colons. -/
theorem coe_ideal_strictTransform (C I : X.IdealSheafData) (W : C.blowup.affineOpens) :
    ((C.strictTransform I).ideal W : Set Γ(C.blowup, W)) =
      ⋃ n : ℕ, (((C.totalTransform I).ideal W).colon
        ((C.exceptionalIdealSheaf.ideal W ^ n : Ideal Γ(C.blowup, W)) : Set Γ(C.blowup, W)) :
          Set Γ(C.blowup, W)) :=
  coe_ideal_saturation_of_isFiniteType_sheaf (I.comap C.blowupToBase) C.exceptionalIdealSheaf W

/-- Away from `V(E_C)`, the strict transform agrees with the total transform. -/
theorem comap_compl_ι_strictTransform (C I : X.IdealSheafData) :
    (C.strictTransform I).comap (Scheme.Opens.ι C.exceptionalIdealSheaf.support.compl) =
      (C.totalTransform I).comap (Scheme.Opens.ι C.exceptionalIdealSheaf.support.compl) := by
  let j := Scheme.Opens.ι C.exceptionalIdealSheaf.support.compl
  refine le_antisymm ?_ (comap_mono j (C.totalTransform_le_strictTransform I))
  rw [strictTransform_def,
    ← map_comap_compl_ι_eq_saturation (I.comap C.blowupToBase) C.exceptionalIdealSheaf]
  exact comap_map_le ((I.comap C.blowupToBase).comap j) j

/-- **Schematic-closure strict transform bridge**: `(C.blowupMap I.subschemeι).ker =
C.strictTransform I`. -/
theorem ker_blowupMap_subschemeι_eq_strictTransform (C I : X.IdealSheafData) :
    (C.blowupMap I.subschemeι).ker = C.strictTransform I := by
  let g := I.subschemeι; let p₁ := pullback.fst g C.blowupToBase
  let p₂ := pullback.snd g C.blowupToBase; let E := C.exceptionalIdealSheaf
  have hW : (p₁ ≫ g) ⁻¹ᵁ C.support.compl = p₂ ⁻¹ᵁ E.support.compl := by
    rw [pullback.condition, Scheme.Hom.comp_preimage, ← C.compl_support_comap C.blowupToBase]; rfl
  have hp₂ : p₂.ker = I.comap C.blowupToBase := by
    rw [ker_eq_comap_of_isPullback g (IsPullback.of_hasPullback g C.blowupToBase).flip,
      I.ker_subschemeι]
  rw [C.ker_blowupMap g, hW, ← morphismRestrict_ι p₂ E.support.compl, Scheme.Hom.ker_comp,
    ker_eq_comap_of_isPullback p₂ (isPullback_morphismRestrict p₂ E.support.compl), hp₂]
  exact map_comap_compl_ι_eq_saturation (I.comap C.blowupToBase) E
end Transforms

/-! ### 2. Stalk Ideals and Local Vanishing Orders of Ideal Sheaves -/
section StalkOrder
private lemma map_ringEquiv_orderAt {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) (q : PrimeSpectrum B) :
    (I.map e.toRingHom).orderAt q = I.orderAt (PrimeSpectrum.comap e.toRingHom q) := by
  let p := PrimeSpectrum.comap e.toRingHom q
  have hsub : p.asIdeal.primeCompl.map e.toMonoidHom = q.asIdeal.primeCompl := by
    ext b; refine ⟨fun ⟨a, ha, hab⟩ hbq ↦ ha ?_,
      fun hbq ↦ ⟨e.symm b, fun hap ↦ hbq ?_, e.apply_symm_apply b⟩⟩
    · have hab' : e a = b := hab; change e a ∈ q.asIdeal; rwa [hab']
    · have hb : e (e.symm b) ∈ q.asIdeal := hap; rwa [e.apply_symm_apply] at hb
  let fLoc := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime q.asIdeal) e hsub
  have hf : fLoc.toRingHom.comp (algebraMap A (Localization.AtPrime p.asIdeal)) =
      (algebraMap B (Localization.AtPrime q.asIdeal)).comp e.toRingHom :=
    RingHom.ext (IsLocalization.ringEquivOfRingEquiv_eq hsub)
  rw [Ideal.orderAt_def, Ideal.orderAt_def, Ideal.map_map, ← hf, ← Ideal.map_map,
    RingEquiv.toRingHom_eq_coe, Ideal.localOrder_map_equiv]

variable {X Y : Scheme.{u}}
private lemma exists_affineOpen_mem (X : Scheme.{u}) (x : X) : ∃ U : X.affineOpens, x ∈ U.val := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  exact ⟨⟨U, hU⟩, hxU⟩

/-- Supremum characterization of `I.stalkIdeal x` over affine opens containing `x`. -/
theorem stalkIdeal_def (I : X.IdealSheafData) (x : X) : I.stalkIdeal x =
    ⨆ (U : X.affineOpens) (hx : x ∈ U.val), (I.ideal U).map (X.presheaf.germ U.val x hx).hom := by
  obtain ⟨U, hxU⟩ := exists_affineOpen_mem X x
  refine le_antisymm ?_ (iSup₂_le fun V hxV ↦ (I.stalkIdeal_eq_map V x hxV).symm.le)
  exact (I.stalkIdeal_eq_map U x hxU).le.trans <| le_iSup₂
    (f := fun (V : X.affineOpens) (hxV : x ∈ V.val) ↦
      (I.ideal V).map (X.presheaf.germ V.val x hxV).hom) U hxU

/-- Superadditivity of local order under multiplication:
`I.stalkOrder x + J.stalkOrder x ≤ (I * J).stalkOrder x`. -/
theorem add_stalkOrder_le_mul (I J : X.IdealSheafData) (x : X) :
    I.stalkOrder x + J.stalkOrder x ≤ (I * J).stalkOrder x := by
  by_cases hI : I.stalkOrder x = ⊤
  · rw [hI, top_add, top_le_iff, stalkOrder_def, Ideal.localOrder_eq_top_iff]
    exact fun n ↦ stalkIdeal_mul I J x ▸
      Ideal.mul_le_left.trans ((natCast_le_stalkOrder_iff I x n).mp (hI ▸ le_top))
  · by_cases hJ : J.stalkOrder x = ⊤
    · rw [hJ, add_top, top_le_iff, stalkOrder_def, Ideal.localOrder_eq_top_iff]
      exact fun n ↦ stalkIdeal_mul I J x ▸
        Ideal.mul_le_right.trans ((natCast_le_stalkOrder_iff J x n).mp (hJ ▸ le_top))
    · obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hI
      obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hJ
      rw [← ha, ← hb, ← Nat.cast_add, natCast_le_stalkOrder_iff, stalkIdeal_mul, pow_add]
      exact Ideal.mul_mono
        ((natCast_le_stalkOrder_iff I x a).mp ha.le) ((natCast_le_stalkOrder_iff J x b).mp hb.le)

/-- **Affine chart compatibility**: `I.stalkOrder (U.2.fromSpec p) = (I.ideal U).orderAt p`. -/
theorem stalkOrder_eq_ideal_orderAt (I : X.IdealSheafData) (U : X.affineOpens)
    (p : PrimeSpectrum Γ(X, U)) : I.stalkOrder (U.property.fromSpec p) = (I.ideal U).orderAt p := by
  have hU : IsAffineOpen U.val := U.property
  let x : U.val := ⟨hU.fromSpec p, hU.range_fromSpec.le ⟨p, rfl⟩⟩
  have hp : hU.primeIdealOf x = p :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf x)
  simpa only [hp] using I.stalkOrder_eq_orderAt U x.val x.property

/-- On `Spec R`, the local vanishing order of `ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)` at
`p` equals `I.orderAt p`. -/
theorem stalkOrder_ofIdealTop_map_ΓSpecIso_inv {R : CommRingCat.{u}} (I : Ideal R)
    (p : PrimeSpectrum R) :
    (ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)).stalkOrder (p : Spec R) = I.orderAt p := by
  let htop : IsAffineOpen (⊤ : (Spec R).Opens) := isAffineOpen_top (Spec R)
  let U : (Spec R).affineOpens := ⟨⊤, htop⟩
  let e : R ≃+* Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  let q : PrimeSpectrum Γ(Spec R, U) := PrimeSpectrum.comap (Scheme.ΓSpecIso R).hom.hom p
  have hqp : PrimeSpectrum.comap e.toRingHom q = p := by
    change PrimeSpectrum.comap (Scheme.ΓSpecIso R).inv.hom
      (PrimeSpectrum.comap (Scheme.ΓSpecIso R).hom.hom p) = p
    rw [← PrimeSpectrum.comap_comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id,
      CommRingCat.hom_id, PrimeSpectrum.comap_id]
  have hfrom : htop.fromSpec q = (p : Spec R) := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]; exact hqp
  have hord := stalkOrder_eq_ideal_orderAt (ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)) U q
  change (ofIdealTop _).stalkOrder (htop.fromSpec q) = _ at hord; rw [hfrom] at hord
  rw [hord, show (ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)).ideal U = I.map e.toRingHom from
    equivOfIsAffine.apply_symm_apply _, map_ringEquiv_orderAt e I q, hqp]
end StalkOrder
end Scheme.IdealSheafData

/-! ### 3. Marked Ideals, Singular Loci, Permissible Centers, and Principalizations -/
/-- A *marked ideal* `(I, μ)` on a scheme `X` consists of a quasi-coherent ideal sheaf
`ideal : X.IdealSheafData` and a marking multiplicity threshold `mult : ℕ`. -/
@[ext] structure MarkedIdeal (X : Scheme.{u}) where
  /-- The underlying quasi-coherent ideal sheaf on `X`. -/
  ideal : X.IdealSheafData
  /-- The marking multiplicity threshold in `ℕ`. -/
  mult : ℕ

namespace MarkedIdeal
section Basic
variable {X X' X'' : Scheme.{u}}
/-- The *singular locus* `Sing(I, μ) = {x ∈ X | μ ≤ ord_x(I)}` of a marked ideal `M` on `X`. -/
def singularLocus (M : MarkedIdeal X) : Set X := {x : X | (M.mult : ℕ∞) ≤ M.ideal.stalkOrder x}

/-- Definitional unfolding of `M.singularLocus`. -/
theorem singularLocus_def (M : MarkedIdeal X) :
    M.singularLocus = {x : X | (M.mult : ℕ∞) ≤ M.ideal.stalkOrder x} := rfl

/-- Membership in `M.singularLocus` is equivalent to `(M.mult : ℕ∞) ≤ M.ideal.stalkOrder x`. -/
@[simp, grind =] theorem mem_singularLocus_iff {M : MarkedIdeal X} {x : X} :
    x ∈ M.singularLocus ↔ (M.mult : ℕ∞) ≤ M.ideal.stalkOrder x := Iff.rfl

/-- A marked ideal `M` on `X` is *resolved* if `M.singularLocus = ∅`. -/
def IsResolved (M : MarkedIdeal X) : Prop := M.singularLocus = ∅

/-- Definitional unfolding of `M.IsResolved` as `M.singularLocus = ∅`. -/
theorem isResolved_def (M : MarkedIdeal X) : M.IsResolved = (M.singularLocus = ∅) := rfl

/-- A marked ideal `M` is resolved iff its singular locus is empty. -/
@[simp, grind =] theorem isResolved_iff {M : MarkedIdeal X} :
    M.IsResolved ↔ M.singularLocus = ∅ := Iff.rfl

/-- A marked ideal `M` is resolved iff `M.ideal.stalkOrder x < M.mult` at every point `x : X`. -/
theorem isResolved_iff_forall_lt {M : MarkedIdeal X} :
    M.IsResolved ↔ ∀ x : X, M.ideal.stalkOrder x < M.mult := by
  rw [isResolved_iff, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun _ ↦ by rw [mem_singularLocus_iff, not_le]

/-- Pullback `g^*(I, μ) := (g^* I, μ)` of a marked ideal along `g : X' ⟶ X`. -/
noncomputable def comap (M : MarkedIdeal X) (g : X' ⟶ X) : MarkedIdeal X' :=
  ⟨M.ideal.comap g, M.mult⟩

/-- Definitional unfolding of `M.comap g` as `⟨M.ideal.comap g, M.mult⟩`. -/
theorem comap_def (M : MarkedIdeal X) (g : X' ⟶ X) : M.comap g = ⟨M.ideal.comap g, M.mult⟩ := rfl

/-- The underlying ideal sheaf of `M.comap g` is `M.ideal.comap g`. -/
@[simp, grind =] theorem comap_ideal (M : MarkedIdeal X) (g : X' ⟶ X) :
    (M.comap g).ideal = M.ideal.comap g := rfl

/-- Pulling back a marked ideal preserves its marking multiplicity. -/
@[simp, grind =] theorem comap_mult (M : MarkedIdeal X) (g : X' ⟶ X) :
    (M.comap g).mult = M.mult := rfl

/-- Pulling back a marked ideal along the identity morphism is the identity. -/
@[simp] theorem comap_id (M : MarkedIdeal X) : M.comap (𝟙 X) = M := by ext <;> simp

/-- Pulling back a marked ideal is contravariantly functorial under morphism composition. -/
@[simp] theorem comap_comp (M : MarkedIdeal X) (f : X'' ⟶ X') (g : X' ⟶ X) :
    M.comap (f ≫ g) = (M.comap g).comap f := by ext <;> simp

/-- Same-multiplicity addition `(I₁, μ) ⊕ (I₂, μ) := (I₁ ⊔ I₂, μ)` of marked ideals. -/
def hadd (M₁ M₂ : MarkedIdeal X) : MarkedIdeal X := ⟨M₁.ideal ⊔ M₂.ideal, M₁.mult⟩

/-- Definitional unfolding of `M₁.hadd M₂` as `⟨M₁.ideal ⊔ M₂.ideal, M₁.mult⟩`. -/
theorem hadd_def (M₁ M₂ : MarkedIdeal X) : M₁.hadd M₂ = ⟨M₁.ideal ⊔ M₂.ideal, M₁.mult⟩ := rfl

/-- The underlying ideal sheaf of `M₁.hadd M₂` is `M₁.ideal ⊔ M₂.ideal`. -/
@[simp, grind =] theorem hadd_ideal (M₁ M₂ : MarkedIdeal X) :
    (M₁.hadd M₂).ideal = M₁.ideal ⊔ M₂.ideal := rfl

/-- The marking multiplicity of `M₁.hadd M₂` is `M₁.mult`. -/
@[simp, grind =] theorem hadd_mult (M₁ M₂ : MarkedIdeal X) : (M₁.hadd M₂).mult = M₁.mult := rfl

/-- The identity marked ideal `(⊤, 0)` on `X`. -/
instance instOne : One (MarkedIdeal X) where one := ⟨⊤, 0⟩

/-- The underlying ideal sheaf of the unit marked ideal `1` is `⊤`. -/
@[simp, grind =] theorem one_ideal : (1 : MarkedIdeal X).ideal = ⊤ := rfl

/-- The marking multiplicity of the unit marked ideal `1` is `0`. -/
@[simp, grind =] theorem one_mult : (1 : MarkedIdeal X).mult = 0 := rfl

/-- Graded multiplication `(I₁, μ₁) ⊙ (I₂, μ₂) := (I₁ * I₂, μ₁ + μ₂)` on `MarkedIdeal X`. -/
instance instMul : Mul (MarkedIdeal X) where
  mul M₁ M₂ := ⟨M₁.ideal * M₂.ideal, M₁.mult + M₂.mult⟩

/-- The underlying ideal sheaf of `M₁ * M₂` is `M₁.ideal * M₂.ideal`. -/
@[simp, grind =] theorem mul_ideal (M₁ M₂ : MarkedIdeal X) :
    (M₁ * M₂).ideal = M₁.ideal * M₂.ideal := rfl

/-- The marking multiplicity of `M₁ * M₂` is `M₁.mult + M₂.mult`. -/
@[simp, grind =] theorem mul_mult (M₁ M₂ : MarkedIdeal X) :
    (M₁ * M₂).mult = M₁.mult + M₂.mult := rfl

/-- Scalar exponentiation `(I, μ)^{[k]} := (I^k, k * μ)` (`k : ℕ`). -/
instance instPowNat : Pow (MarkedIdeal X) ℕ where pow M k := ⟨M.ideal ^ k, k * M.mult⟩

/-- The underlying ideal sheaf of `M ^ k` is `M.ideal ^ k`. -/
@[simp, grind =] theorem pow_ideal (M : MarkedIdeal X) (k : ℕ) : (M ^ k).ideal = M.ideal ^ k := rfl

/-- The marking multiplicity of `M ^ k` is `k * M.mult`. -/
@[simp, grind =] theorem pow_mult (M : MarkedIdeal X) (k : ℕ) : (M ^ k).mult = k * M.mult := rfl

/-- `MarkedIdeal X` forms a commutative monoid under graded multiplication `(I₁ * I₂, μ₁ + μ₂)`. -/
instance instCommMonoid : CommMonoid (MarkedIdeal X) where
  mul_assoc a b c := by ext <;> simp [mul_assoc, add_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp [mul_comm, add_comm]
  npow k a := a ^ k
  npow_zero a := by ext <;> simp [Scheme.IdealSheafData.one_eq_top]
  npow_succ k a := by ext <;> simp [pow_succ, add_mul]

/-- A center `C` is *algebraically permissible* for `M = (I, μ)` if `I ≤ C ^ μ`. -/
def IsPermissibleCenter (M : MarkedIdeal X) (C : X.IdealSheafData) : Prop := M.ideal ≤ C ^ M.mult

/-- Definitional unfolding of `M.IsPermissibleCenter C` as `M.ideal ≤ C ^ M.mult`. -/
theorem isPermissibleCenter_def (M : MarkedIdeal X) (C : X.IdealSheafData) :
    M.IsPermissibleCenter C = (M.ideal ≤ C ^ M.mult) := rfl

/-- `C` is algebraically permissible for `M` iff `M.ideal ≤ C ^ M.mult`. -/
@[simp, grind =] theorem isPermissibleCenter_iff {M : MarkedIdeal X} {C : X.IdealSheafData} :
    M.IsPermissibleCenter C ↔ M.ideal ≤ C ^ M.mult := Iff.rfl

/-- Every algebraically permissible center `C` for `M` satisfies
`(C.support : Set X) ⊆ M.singularLocus`. -/
theorem support_subset_singularLocus_of_isPermissibleCenter {M : MarkedIdeal X}
    {C : X.IdealSheafData} (hC : M.IsPermissibleCenter C) :
    (C.support : Set X) ⊆ M.singularLocus := fun x hx ↦ by
  rw [mem_singularLocus_iff, Scheme.IdealSheafData.natCast_le_stalkOrder_iff]
  have hxC : C.stalkIdeal x ≤ maximalIdeal (X.presheaf.stalk x) :=
    ((C.natCast_le_stalkOrder_iff x 1).mp ((C.one_le_stalkOrder_iff x).mpr hx)).trans_eq (pow_one _)
  exact (Scheme.IdealSheafData.stalkIdeal_mono hC x).trans <|
    (C.stalkIdeal_pow M.mult x).trans_le (pow_le_pow_left₀ bot_le hxC M.mult)

/-- The *marked transform* `π_C^{\mathrm{mark}}(I, μ) := (π_C^{[-μ]}(I), μ)` on `C.blowup`. -/
noncomputable def markedTransform (M : MarkedIdeal X) (C : X.IdealSheafData) :
    MarkedIdeal C.blowup := ⟨C.controlledTransform M.ideal M.mult, M.mult⟩

/-- Definitional unfolding of `M.markedTransform C`. -/
theorem markedTransform_def (M : MarkedIdeal X) (C : X.IdealSheafData) :
    M.markedTransform C = ⟨C.controlledTransform M.ideal M.mult, M.mult⟩ := rfl

/-- The underlying ideal sheaf of `M.markedTransform C` is `C.controlledTransform M.ideal M.mult`.
-/
@[simp, grind =] theorem markedTransform_ideal (M : MarkedIdeal X) (C : X.IdealSheafData) :
    (M.markedTransform C).ideal = C.controlledTransform M.ideal M.mult := rfl

/-- The marked transform preserves the marking multiplicity `M.mult`. -/
@[simp, grind =] theorem markedTransform_mult (M : MarkedIdeal X) (C : X.IdealSheafData) :
    (M.markedTransform C).mult = M.mult := rfl

/-- Permissible total-transform factorization via `markedTransform`. -/
theorem totalTransform_eq_mul_markedTransform_of_isPermissibleCenter {M : MarkedIdeal X}
    {C : X.IdealSheafData} (hC : M.IsPermissibleCenter C) :
    C.totalTransform M.ideal = C.exceptionalIdealSheaf ^ M.mult * (M.markedTransform C).ideal :=
  Scheme.IdealSheafData.totalTransform_eq_mul_controlledTransform_of_le_pow hC
end Basic

section Calculus
variable {X U : Scheme.{u}}
/-- At multiplicity `0`, `Sing(I, 0) = Set.univ`. -/
@[simp, grind =] theorem singularLocus_zero (I : X.IdealSheafData) :
    (⟨I, 0⟩ : MarkedIdeal X).singularLocus = Set.univ := by ext x; simp

/-- At multiplicity `1`, `Sing(I, 1) = (I.support : Set X)`. -/
@[simp, grind =] theorem singularLocus_one (I : X.IdealSheafData) :
    (⟨I, 1⟩ : MarkedIdeal X).singularLocus = (I.support : Set X) := by ext x; simp

/-- For `1 ≤ μ`, `Sing(⊤, μ) = ∅`. -/
@[simp] theorem singularLocus_top_of_one_le {μ : ℕ} (hμ : 1 ≤ μ) :
    (⟨⊤, μ⟩ : MarkedIdeal X).singularLocus = ∅ := by
  ext x
  simp only [mem_singularLocus_iff, Scheme.IdealSheafData.stalkOrder_top, nonpos_iff_eq_zero,
    Nat.cast_eq_zero, Set.mem_empty_iff_false, iff_false]; omega

/-- For `1 ≤ μ`, `(⊤, μ)` is resolved on every scheme `X`. -/
theorem isResolved_top_of_one_le {μ : ℕ} (hμ : 1 ≤ μ) : (⟨⊤, μ⟩ : MarkedIdeal X).IsResolved :=
  isResolved_iff.mpr (singularLocus_top_of_one_le hμ)

/-- `Sing(I, μ)` is antitone in `μ`. -/
theorem singularLocus_anti_mult (I : X.IdealSheafData) {μ₁ μ₂ : ℕ} (hμ : μ₁ ≤ μ₂) :
    (⟨I, μ₂⟩ : MarkedIdeal X).singularLocus ⊆ (⟨I, μ₁⟩ : MarkedIdeal X).singularLocus := by
  intro x hx; rw [mem_singularLocus_iff] at hx ⊢; exact (Nat.cast_le.mpr hμ).trans hx

/-- Inclusion of ideal sheaves reverses singular loci. -/
theorem singularLocus_anti_ideal {I₁ I₂ : X.IdealSheafData} (h : I₁ ≤ I₂) (μ : ℕ) :
    (⟨I₂, μ⟩ : MarkedIdeal X).singularLocus ⊆ (⟨I₁, μ⟩ : MarkedIdeal X).singularLocus := by
  intro x hx; rw [mem_singularLocus_iff] at hx ⊢
  exact hx.trans (Scheme.IdealSheafData.stalkOrder_anti h x)

/-- **Singular locus of same-multiplicity sum**: when `M₁.mult = M₂.mult`,
`(M₁.hadd M₂).singularLocus = M₁.singularLocus ∩ M₂.singularLocus`. -/
theorem singularLocus_hadd {M₁ M₂ : MarkedIdeal X} (hμ : M₁.mult = M₂.mult) :
    (M₁.hadd M₂).singularLocus = M₁.singularLocus ∩ M₂.singularLocus := by
  ext x; simp [hadd_def, ← hμ]

/-- Specialization of `singularLocus_hadd` to explicit pairs `⟨I₁, μ⟩` and `⟨I₂, μ⟩`. -/
@[simp] theorem singularLocus_sup (I₁ I₂ : X.IdealSheafData) (μ : ℕ) :
    (⟨I₁ ⊔ I₂, μ⟩ : MarkedIdeal X).singularLocus =
      (⟨I₁, μ⟩ : MarkedIdeal X).singularLocus ∩ (⟨I₂, μ⟩ : MarkedIdeal X).singularLocus :=
  singularLocus_hadd (M₁ := ⟨I₁, μ⟩) (M₂ := ⟨I₂, μ⟩) rfl

/-- **Singular locus of graded product**:
`M₁.singularLocus ∩ M₂.singularLocus ⊆ (M₁ * M₂).singularLocus`. -/
theorem inter_singularLocus_subset_mul (M₁ M₂ : MarkedIdeal X) :
    M₁.singularLocus ∩ M₂.singularLocus ⊆ (M₁ * M₂).singularLocus := fun x ⟨hx₁, hx₂⟩ ↦ by
  rw [mem_singularLocus_iff, mul_mult, mul_ideal, Nat.cast_add]
  exact (add_le_add hx₁ hx₂).trans (M₁.ideal.add_stalkOrder_le_mul M₂.ideal x)

/-- **Singular locus of scalar power**: `M.singularLocus ⊆ (M ^ k).singularLocus` (`k : ℕ`). -/
theorem singularLocus_subset_pow (M : MarkedIdeal X) (k : ℕ) :
    M.singularLocus ⊆ (M ^ k).singularLocus := by
  induction k with
  | zero => rw [pow_zero]; intro _ _; simp
  | succ k ih =>
    rw [pow_succ]; exact fun _ hx ↦ inter_singularLocus_subset_mul (M ^ k) M ⟨ih hx, hx⟩

/-- Along an open immersion `j : U ⟶ X`, `(M.comap j).singularLocus = j ⁻¹' M.singularLocus`. -/
theorem singularLocus_comap_of_isOpenImmersion (M : MarkedIdeal X) (j : U ⟶ X)
    [IsOpenImmersion j] : (M.comap j).singularLocus = j ⁻¹' M.singularLocus := by
  ext u; rw [mem_singularLocus_iff, Set.mem_preimage, mem_singularLocus_iff, comap_mult,
    comap_ideal, M.ideal.stalkOrder_comap_of_isIso_stalkMap j u]

/-- **Open-immersion functoriality of marked blowup transforms**: pulling back `M.markedTransform C`
along `C.blowupMap j` equals `(M.comap j).markedTransform (C.comap j)`. -/
theorem comap_markedTransform_blowupMap (M : MarkedIdeal X) (C : X.IdealSheafData)
    (j : U ⟶ X) [IsOpenImmersion j] :
    (M.markedTransform C).comap (C.blowupMap j) = (M.comap j).markedTransform (C.comap j) := by
  refine MarkedIdeal.ext ?_ rfl
  rw [comap_ideal, markedTransform_ideal, markedTransform_ideal, comap_ideal, comap_mult,
    Scheme.IdealSheafData.controlledTransform_def, Scheme.IdealSheafData.controlledTransform_def,
    Scheme.IdealSheafData.comap_colon_of_isOpenImmersion _ _
      (C.isEffectiveCartier_exceptionalIdealSheaf_pow M.mult).fg_ideal (C.blowupMap j),
    ← Scheme.IdealSheafData.comap_comp, C.blowupMap_blowupToBase j,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_pow,
    Scheme.IdealSheafData.exceptionalIdealSheaf_def, C.comap_comap_blowupMap j,
    Scheme.IdealSheafData.exceptionalIdealSheaf_def]

/-- **Open-immersion preimage law for singular loci of marked transforms**. -/
theorem preimage_blowupMap_singularLocus_markedTransform (M : MarkedIdeal X) (C : X.IdealSheafData)
    (j : U ⟶ X) [IsOpenImmersion j] :
    C.blowupMap j ⁻¹' (M.markedTransform C).singularLocus =
      ((M.comap j).markedTransform (C.comap j)).singularLocus := by
  rw [← singularLocus_comap_of_isOpenImmersion (M.markedTransform C) (C.blowupMap j),
    comap_markedTransform_blowupMap]
end Calculus
end MarkedIdeal

/-! ### 4. Principalizations, Strong-Resolution Composition, and Product-Center Refinements -/
section Principalization
variable {Z Y X : Scheme.{u}}
/-- A *principalization* of a quasi-coherent ideal sheaf `I` on `X` is a desingularization
`f : Y ⟶ X` such that `I.comap f` is an effective Cartier divisor on `Y` and `f ∣_ U` is an
isomorphism for every open subscheme `U ⊆ Reg(X) \ V(I)`. -/
class IsPrincipalization (I : X.IdealSheafData) (f : Y ⟶ X) : Prop
    extends IsDesingularization f where
  /-- The total transform `I.comap f` is an effective Cartier divisor on `Y`. -/
  isEffectiveCartier_comap : (I.comap f).IsEffectiveCartier
  /-- `f` restricts to an isomorphism over every open subscheme inside `Reg(X) \ V(I)`. -/
  isIso_morphismRestrict_of_subset_regularLocus_diff_support :
    ∀ U : X.Opens, (U : Set X) ⊆ X.regularLocus ∩ (I.support : Set X)ᶜ → IsIso (f ∣_ U)

/-- Characterization of `IsPrincipalization I f` by desingularization, Cartier total transform,
and isomorphism over `Reg(X) \ V(I)`. -/
@[grind =] theorem isPrincipalization_iff (I : X.IdealSheafData) (f : Y ⟶ X) :
    IsPrincipalization I f ↔ IsDesingularization f ∧ (I.comap f).IsEffectiveCartier ∧
      ∀ U : X.Opens, (U : Set X) ⊆ X.regularLocus ∩ (I.support : Set X)ᶜ → IsIso (f ∣_ U) :=
  ⟨fun h ↦ ⟨h.toIsDesingularization, h.isEffectiveCartier_comap,
      h.isIso_morphismRestrict_of_subset_regularLocus_diff_support⟩,
    fun ⟨hd, hc, hiso⟩ ↦
      { toIsDesingularization := hd, isEffectiveCartier_comap := hc,
        isIso_morphismRestrict_of_subset_regularLocus_diff_support := hiso }⟩

/-- Principalizing `⊤` on `X` is equivalent to `IsStrongResolution f`. -/
@[grind =] theorem isPrincipalization_top_iff (f : Y ⟶ X) :
    IsPrincipalization ⊤ f ↔ IsStrongResolution f := by
  rw [isPrincipalization_iff, isStrongResolution_iff, Scheme.IdealSheafData.comap_top,
    Scheme.IdealSheafData.support_top, Closeds.coe_bot, Set.compl_empty, Set.inter_univ]
  exact ⟨fun ⟨hd, _, h⟩ ↦ ⟨hd, h⟩,
    fun ⟨hd, h⟩ ↦ ⟨hd, Scheme.IdealSheafData.isEffectiveCartier_top Y, h⟩⟩

/-- When `I = ⊤`, any principalization `f : Y ⟶ X` of `I` is a strong resolution of `X`. -/
theorem IsPrincipalization.isStrongResolution_of_eq_top {I : X.IdealSheafData} (f : Y ⟶ X)
    [hf : IsPrincipalization I f] (hI : I = ⊤) : IsStrongResolution f :=
  (isPrincipalization_top_iff f).mp (hI ▸ hf)
namespace IsStrongResolution
/-- Every strong resolution `f : Y ⟶ X` is a principalization of `⊤`. -/
instance isPrincipalization_top (f : Y ⟶ X) [IsStrongResolution f] :
    IsPrincipalization ⊤ f := (isPrincipalization_top_iff f).mpr ‹_›
end IsStrongResolution
/-- **Blowup principalization**: if `X` and `I.blowup` are regular and `I.support.compl` is dense
in `X`, then `I.blowupToBase` is a principalization of `I`. -/
theorem Scheme.IdealSheafData.isPrincipalization_blowupToBase [IsRegular X]
    (I : X.IdealSheafData) (hdense : Dense (I.support.compl : Set X)) [IsRegular I.blowup] :
    IsPrincipalization I I.blowupToBase :=
  have hmod := I.isModification_blowupToBase_of_isLocallyNoetherian hdense
  { toIsDesingularization := { toIsModification := hmod, isRegular_source := inferInstance }
    isEffectiveCartier_comap := I.isEffectiveCartier_comap_blowupToBase
    isIso_morphismRestrict_of_subset_regularLocus_diff_support := fun W hW ↦
      I.isIso_blowupToBase_restrict_of_disjoint_support
        (Set.disjoint_left.mpr fun _ (hxW : _ ∈ W) hxI ↦ (hW hxW).2 hxI) }

/-- Under the blowup along `I` itself, `⟨I, 1⟩` transforms to `⟨⊤, 1⟩`. -/
@[simp, grind =] theorem MarkedIdeal.markedTransform_one_self (I : X.IdealSheafData) :
    MarkedIdeal.markedTransform ⟨I, 1⟩ I = ⟨⊤, 1⟩ := by ext <;> simp

/-- Under the blowup along `I` itself, the marked transform of `⟨I, 1⟩` is resolved. -/
theorem MarkedIdeal.isResolved_markedTransform_one_self (I : X.IdealSheafData) :
    (MarkedIdeal.markedTransform ⟨I, 1⟩ I).IsResolved := by
  rw [MarkedIdeal.markedTransform_one_self]; exact MarkedIdeal.isResolved_top_of_one_le le_rfl

/-- **Composition of a strong resolution with a principalization**: if `f : Y ⟶ X` is a strong
resolution and `g : Z ⟶ Y` is a principalization of `I.comap f`, then `g ≫ f` is a
principalization of `I`. -/
theorem IsPrincipalization.comp_of_isStrongResolution (I : X.IdealSheafData)
    (f : Y ⟶ X) (g : Z ⟶ Y) [IsStrongResolution f] [IsPrincipalization (I.comap f) g] :
    IsPrincipalization I (g ≫ f) where
  isEffectiveCartier_comap := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact IsPrincipalization.isEffectiveCartier_comap (I := I.comap f) (f := g)
  isIso_morphismRestrict_of_subset_regularLocus_diff_support U hU := by
    have hfU : IsIso (f ∣_ U) := IsStrongResolution.isIso_morphismRestrict_of_subset_regularLocus U
      (hU.trans Set.inter_subset_left)
    have hgV : IsIso (g ∣_ f ⁻¹ᵁ U) :=
      IsPrincipalization.isIso_morphismRestrict_of_subset_regularLocus_diff_support
        (I := I.comap f) (f ⁻¹ᵁ U) fun y hy ↦ ⟨Y.regularLocus_eq_univ ▸ Set.mem_univ y, by
          rw [Scheme.IdealSheafData.support_comap]; exact (hU hy).2⟩
    rw [morphismRestrict_comp]; exact IsIso.comp_isIso' hgV hfU

private lemma dense_support_compl_mul {I J : X.IdealSheafData}
    (hI : Dense (I.support.compl : Set X)) (hJ : Dense (J.support.compl : Set X)) :
    Dense ((I * J).support.compl : Set X) := by
  have heq : ((I * J).support.compl : Set X) =
      (I.support.compl : Set X) ∩ (J.support.compl : Set X) := by
    ext x; simp [Closeds.compl, Scheme.IdealSheafData.support_mul]
  exact heq ▸ Dense.inter_of_isOpen_left hI hJ I.support.compl.isOpen

private lemma isModification_of_comp_blowupToBase [IsLocallyNoetherian X]
    {A : X.IdealSheafData} {B : Scheme.{u}} {m : B ⟶ A.blowup} [IsProper m]
    (hA : Dense (A.support.compl : Set X)) {U : X.Opens} (hU : Dense (U : Set X))
    (hdisj : Disjoint (U : Set X) (A.support : Set X)) [IsBirational (m ≫ A.blowupToBase)]
    [hiso : IsIso ((m ≫ A.blowupToBase) ∣_ U)] : IsModification m := by
  have : IsModification A.blowupToBase := A.isModification_blowupToBase_of_isLocallyNoetherian hA
  let V : A.blowup.Opens := A.blowupToBase ⁻¹ᵁ U
  have hdV : Dense (V : Set A.blowup) :=
    (IsModification.toIsBirational (f := A.blowupToBase)).dense_preimage hU
  have hdfV : Dense (m ⁻¹ᵁ V : Set B) := by
    rw [← Scheme.Hom.comp_preimage]
    exact (inferInstance : IsBirational (m ≫ A.blowupToBase)).dense_preimage hU
  have : IsIso (A.blowupToBase ∣_ U) := A.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have : IsIso (m ∣_ V ≫ A.blowupToBase ∣_ U) := by rwa [morphismRestrict_comp] at hiso
  have : IsIso (m ∣_ V) := IsIso.of_isIso_comp_right (m ∣_ V) (A.blowupToBase ∣_ U)
  have : IsBirational m := ⟨⟨V, hdV, hdfV, inferInstance⟩⟩
  exact IsBirational.isModification m

/-- On a locally Noetherian scheme `X`, if `I` and `J` have nowhere-dense supports, then
`I.blowupMulFst J : (I * J).blowup ⟶ I.blowup` is a proper birational modification. -/
theorem Scheme.IdealSheafData.isModification_blowupMulFst [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (hI : Dense (I.support.compl : Set X))
    (hJ : Dense (J.support.compl : Set X)) : IsModification (I.blowupMulFst J) := by
  have hIJ := dense_support_compl_mul hI hJ
  have : IsModification (I * J).blowupToBase :=
    (I * J).isModification_blowupToBase_of_isLocallyNoetherian hIJ
  have : IsBirational (I.blowupMulFst J ≫ I.blowupToBase) :=
    (I.blowupMulFst_blowupToBase J).symm ▸ inferInstance
  let U : X.Opens := (I * J).support.compl
  have : IsIso ((I.blowupMulFst J ≫ I.blowupToBase) ∣_ U) := by
    rw [I.blowupMulFst_blowupToBase J]; infer_instance
  exact isModification_of_comp_blowupToBase hI hIJ (U := U) (Set.disjoint_left.mpr fun _ hxU hxI ↦
    hxU (by rw [Scheme.IdealSheafData.support_mul]; exact Or.inl hxI))

/-- On a locally Noetherian scheme `X`, if `I` and `J` have nowhere-dense supports, then
`I.blowupMulSnd J : (I * J).blowup ⟶ J.blowup` is a proper birational modification. -/
theorem Scheme.IdealSheafData.isModification_blowupMulSnd [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (hI : Dense (I.support.compl : Set X))
    (hJ : Dense (J.support.compl : Set X)) : IsModification (I.blowupMulSnd J) := by
  have hIJ := dense_support_compl_mul hI hJ
  have : IsModification (I * J).blowupToBase :=
    (I * J).isModification_blowupToBase_of_isLocallyNoetherian hIJ
  have : IsBirational (I.blowupMulSnd J ≫ J.blowupToBase) :=
    (I.blowupMulSnd_blowupToBase J).symm ▸ inferInstance
  let U : X.Opens := (I * J).support.compl
  have : IsIso ((I.blowupMulSnd J ≫ J.blowupToBase) ∣_ U) := by
    rw [I.blowupMulSnd_blowupToBase J]; infer_instance
  exact isModification_of_comp_blowupToBase hJ hIJ (U := U) (Set.disjoint_left.mpr fun _ hxU hxJ ↦
    hxU (by rw [Scheme.IdealSheafData.support_mul]; exact Or.inr hxJ))

/-- On a regular scheme `X`, if `I` and `J` have nowhere-dense supports and `(I * J).blowup` is
regular, then `(I * J).blowupToBase` is a principalization of `I * J`. -/
theorem Scheme.IdealSheafData.isPrincipalization_mul_blowupToBase [IsRegular X]
    (I J : X.IdealSheafData) (hI : Dense (I.support.compl : Set X))
    (hJ : Dense (J.support.compl : Set X)) [IsRegular (I * J).blowup] :
    IsPrincipalization (I * J) (I * J).blowupToBase :=
  (I * J).isPrincipalization_blowupToBase (dense_support_compl_mul hI hJ)

/-- **Product-center common principalization and modification refinement**: on a regular scheme `X`,
if `I` and `J` have nowhere-dense supports and `(I * J).blowup` is regular, `(I * J).blowupToBase`
principalizes `I * J`, makes both `I` and `J` effective Cartier, and factors through `I.blowup` and
`J.blowup` via modifications `I.blowupMulFst J` and `I.blowupMulSnd J`. -/
theorem Scheme.IdealSheafData.product_center_principalization_refinement [IsRegular X]
    (I J : X.IdealSheafData) (hI : Dense (I.support.compl : Set X))
    (hJ : Dense (J.support.compl : Set X)) [IsRegular (I * J).blowup] :
    IsPrincipalization (I * J) (I * J).blowupToBase ∧
      (I.comap (I * J).blowupToBase).IsEffectiveCartier ∧
      (J.comap (I * J).blowupToBase).IsEffectiveCartier ∧
      IsModification (I.blowupMulFst J) ∧ IsModification (I.blowupMulSnd J) :=
  ⟨I.isPrincipalization_mul_blowupToBase J hI hJ,
    I.isEffectiveCartier_comap_blowupToBase_mul_left J,
    I.isEffectiveCartier_comap_blowupToBase_mul_right J,
    I.isModification_blowupMulFst J hI hJ, I.isModification_blowupMulSnd J hI hJ⟩
end Principalization

/-! ### 5. Concrete Transform and Marked-Ideal Witnesses on `Spec (.of ℤ)` -/
section Witnesses
private lemma specIntPrincipalIdealSheaf_eq_ofIdealTop_map (n : ℤ) :
    Scheme.IdealSheafData.specIntPrincipalIdealSheaf n = Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span {(n : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) := by
  have hn : (Scheme.ΓSpecIso (.of ℤ)).inv.hom (n : CommRingCat.of ℤ) =
      (n : Γ(Spec (.of ℤ), ⊤)) := map_intCast (Scheme.ΓSpecIso (.of ℤ)).inv.hom n
  rw [Scheme.IdealSheafData.specIntPrincipalIdealSheaf_def, Ideal.map_span,
    Set.image_singleton, hn]

private lemma comap_strict_lt_of_isIso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    {I J : B.IdealSheafData} (h : I < J) : I.comap f < J.comap f := by
  refine lt_of_le_of_ne (Scheme.IdealSheafData.comap_mono f h.le) fun heq ↦ h.ne ?_
  simpa only [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id,
    Scheme.IdealSheafData.comap_id] using congrArg (Scheme.IdealSheafData.comap · (inv f)) heq

/-- `Spec (.of ℤ)` is a nontrivial scheme, witnessed by `(0)` and `(2)`. -/
scoped instance instNontrivialSpecInt : Nontrivial (Spec (.of ℤ)) := by
  have hp2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  refine ⟨⟨(⊥ : PrimeSpectrum ℤ),
    ⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime hp2.ne_zero).mpr hp2⟩,
    fun h ↦ hp2.ne_zero ?_⟩⟩
  have hId : (⊥ : Ideal ℤ) = Ideal.span {(2 : ℤ)} := congrArg PrimeSpectrum.asIdeal h
  exact Ideal.mem_bot.mp (hId.symm ▸ Ideal.mem_span_singleton_self _)

/-- **Strict transform hierarchy on `Spec (.of ℤ)`**: for `C = (2)` and `I = (12)` on
`Spec (.of ℤ)`, `C.blowup` is nontrivial and
`C.totalTransform I < C.controlledTransform I 1 < C.strictTransform I < ⊤`. -/
theorem Scheme.IdealSheafData.strict_chain_transforms_specInt_twelve_two :
    let C := specIntPrincipalIdealSheaf 2; let I := specIntPrincipalIdealSheaf 12
    Nontrivial C.blowup ∧ C.totalTransform I < C.controlledTransform I 1 ∧
      C.controlledTransform I 1 < C.strictTransform I ∧ C.strictTransform I < ⊤ := by
  let C := specIntPrincipalIdealSheaf 2; let I := specIntPrincipalIdealSheaf 12
  have hC : C.IsEffectiveCartier := isEffectiveCartier_specIntPrincipalIdealSheaf (by decide)
  have hiso : IsIso C.blowupToBase := C.isIso_blowupToBase_iff.mpr hC
  obtain ⟨x₁, x₂, hne⟩ := (inferInstance : Nontrivial (Spec (.of ℤ)))
  have hnt : Nontrivial C.blowup := ⟨⟨inv C.blowupToBase x₁, inv C.blowupToBase x₂,
    fun h ↦ hne (by simpa [← Scheme.Hom.comp_apply] using congrArg C.blowupToBase h)⟩⟩
  have hctrl1 : C.controlledTransform I 1 = (I.colon C).comap C.blowupToBase := by
    rw [controlledTransform_def, pow_one, exceptionalIdealSheaf_def,
      ← comap_colon_of_isOpenImmersion I C hC.fg_ideal C.blowupToBase]
  have hstr : C.strictTransform I = (I.saturation C).comap C.blowupToBase := by
    refine le_antisymm (by
      rw [strictTransform_def, saturation_def]; refine iSup_le fun n ↦ ?_
      rw [exceptionalIdealSheaf_def, ← comap_pow,
        ← comap_colon_of_isOpenImmersion I (C ^ n)
          (TauCeti.isEffectiveCartier_pow hC n).fg_ideal C.blowupToBase]
      exact comap_mono C.blowupToBase (colon_pow_le_saturation I C n)) ?_
    have hinv : ((C.strictTransform I).comap (inv C.blowupToBase)).comap C.blowupToBase =
        C.strictTransform I := by rw [← comap_comp, IsIso.hom_inv_id, comap_id]
    rw [← hinv]; refine comap_mono C.blowupToBase (saturation_def I C ▸ iSup_le fun n ↦ ?_)
    have hcn : (I.colon (C ^ n)).comap C.blowupToBase ≤ C.strictTransform I := by
      rw [comap_colon_of_isOpenImmersion I (C ^ n)
          (TauCeti.isEffectiveCartier_pow hC n).fg_ideal C.blowupToBase,
        comap_pow, ← exceptionalIdealSheaf_def]
      exact C.controlledTransform_le_strictTransform I n
    simpa only [← comap_comp, IsIso.inv_hom_id, comap_id] using
      comap_mono (inv C.blowupToBase) hcn
  have hIeq := specIntPrincipalIdealSheaf_eq_ofIdealTop_map 12
  have hCeq := specIntPrincipalIdealSheaf_eq_ofIdealTop_map 2
  exact ⟨hnt,
    (totalTransform_def C I).symm ▸ hctrl1 ▸ comap_strict_lt_of_isIso C.blowupToBase
      (by rw [show I = _ from hIeq, show C = _ from hCeq]
          exact ofIdealTop_span_twelve_lt_colon_span_two_int),
    hctrl1 ▸ hstr ▸ comap_strict_lt_of_isIso C.blowupToBase
      (by rw [show I = _ from hIeq, show C = _ from hCeq]
          exact colon_lt_saturation_ofIdealTop_span_twelve_span_two_int),
    hstr ▸ (comap_top C.blowupToBase).symm ▸ comap_strict_lt_of_isIso C.blowupToBase
      (by rw [show I = _ from hIeq, show C = _ from hCeq]
          exact saturation_ofIdealTop_span_twelve_span_two_lt_top_int)⟩

/-- The prime point `(2) ∈ Spec (.of ℤ)`. -/
def specIntPrimeTwo : Spec (.of ℤ) :=
  (⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_two)⟩ : PrimeSpectrum ℤ)

private lemma orderAt_span_four_specIntPrimeTwo :
    (Ideal.span {(4 : ℤ)}).orderAt (specIntPrimeTwo : PrimeSpectrum ℤ) = 2 := by
  let p : PrimeSpectrum ℤ := specIntPrimeTwo
  have hmax : maximalIdeal (Localization.AtPrime p.asIdeal) = p.asIdeal.map (algebraMap ℤ _) :=
    Localization.AtPrime.map_eq_maximalIdeal.symm
  refine le_antisymm ?_ ?_
  · by_contra hnot
    have h3 : ((3 : ℕ) : ℕ∞) ≤ (Ideal.span {(4 : ℤ)}).orderAt p :=
      ENat.natCast_add_one_le_iff.mpr (not_le.mp hnot)
    rw [Ideal.natCast_le_orderAt_iff, Ideal.map_le_iff_le_comap] at h3
    have h4mem := h3 (Ideal.mem_span_singleton_self (4 : ℤ))
    rw [Ideal.mem_comap, hmax, ← Ideal.map_pow,
      IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl] at h4mem
    obtain ⟨m, hm, hm4⟩ := h4mem
    have hm4' : m * 4 ∈ Ideal.span {(2 : ℤ)} ^ 3 := hm4
    rw [Ideal.span_singleton_pow] at hm4'
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hm4'
    exact hm (Ideal.mem_span_singleton.mpr ⟨k, by omega⟩)
  · change ((2 : ℕ) : ℕ∞) ≤ (Ideal.span {(4 : ℤ)}).orderAt p
    rw [Ideal.natCast_le_orderAt_iff, hmax, ← Ideal.map_pow]; refine Ideal.map_mono ?_
    change Ideal.span {(4 : ℤ)} ≤ Ideal.span {(2 : ℤ)} ^ 2
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨1, by norm_num⟩

private lemma stalkOrder_specIntPrincipalIdealSheaf_four :
    (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4).stalkOrder specIntPrimeTwo = 2 := by
  let p : PrimeSpectrum ℤ := specIntPrimeTwo
  rw [specIntPrincipalIdealSheaf_eq_ofIdealTop_map 4]
  exact (Scheme.IdealSheafData.stalkOrder_ofIdealTop_map_ΓSpecIso_inv (R := .of ℤ)
    (Ideal.span {(4 : ℤ)}) p).trans orderAt_span_four_specIntPrimeTwo

/-- On `Spec (.of ℤ)`, `(2)` lies in `Sing((4), 2)`. -/
theorem MarkedIdeal.mem_singularLocus_specInt_four_two :
    specIntPrimeTwo ∈ (⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4, 2⟩ :
      MarkedIdeal (Spec (.of ℤ))).singularLocus := by
  rw [MarkedIdeal.mem_singularLocus_iff]
  change (2 : ℕ∞) ≤ (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4).stalkOrder specIntPrimeTwo
  rw [stalkOrder_specIntPrincipalIdealSheaf_four]

/-- On `Spec (.of ℤ)`, `(2)` does not lie in `Sing((4), 3)`. -/
theorem MarkedIdeal.notMem_singularLocus_specInt_four_three :
    specIntPrimeTwo ∉ (⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4, 3⟩ :
      MarkedIdeal (Spec (.of ℤ))).singularLocus := by
  rw [MarkedIdeal.mem_singularLocus_iff]
  change ¬ ((3 : ℕ) : ℕ∞) ≤
    (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4).stalkOrder specIntPrimeTwo
  rw [stalkOrder_specIntPrincipalIdealSheaf_four]; decide

/-- On `Spec (.of ℤ)`, the marked ideal `((2), 1)` is not resolved. -/
theorem MarkedIdeal.not_isResolved_specInt_two_one :
    ¬ (⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2, 1⟩ :
        MarkedIdeal (Spec (.of ℤ))).IsResolved := by
  let p : PrimeSpectrum ℤ := specIntPrimeTwo
  rw [MarkedIdeal.isResolved_iff, Set.eq_empty_iff_forall_notMem]
  intro hall; refine hall specIntPrimeTwo ?_
  rw [MarkedIdeal.mem_singularLocus_iff]
  change (1 : ℕ∞) ≤ (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2).stalkOrder specIntPrimeTwo
  rw [specIntPrincipalIdealSheaf_eq_ofIdealTop_map 2,
    Scheme.IdealSheafData.stalkOrder_ofIdealTop_map_ΓSpecIso_inv (R := .of ℤ)
      (Ideal.span {(2 : ℤ)}) p]
  exact (Ideal.one_le_orderAt_iff (Ideal.span {(2 : ℤ)}) p).mpr le_rfl

/-- On any scheme `X`, the unit marked ideal `(⊤, 1)` is resolved. -/
theorem MarkedIdeal.isResolved_top_one (X : Scheme.{u}) : (⟨⊤, 1⟩ : MarkedIdeal X).IsResolved :=
  MarkedIdeal.isResolved_top_of_one_le le_rfl

/-- Negative non-vacuity witness: there exists a `Nontrivial` regular scheme `X` and a marked ideal
`M : MarkedIdeal X` that is not resolved. -/
theorem MarkedIdeal.exists_nontrivial_markedIdeal_not_isResolved :
    ∃ (X : Scheme.{0}) (M : MarkedIdeal X), Nontrivial X ∧ IsRegular X ∧ ¬ M.IsResolved :=
  ⟨Spec (.of ℤ), ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2, 1⟩,
    inferInstance, inferInstance, MarkedIdeal.not_isResolved_specInt_two_one⟩

/-- Positive non-vacuity witness: there exists a `Nontrivial` regular scheme `X` and a marked ideal
`M : MarkedIdeal X` with `1 ≤ M.mult` that is resolved. -/
theorem MarkedIdeal.exists_nontrivial_markedIdeal_isResolved :
    ∃ (X : Scheme.{0}) (M : MarkedIdeal X),
      Nontrivial X ∧ IsRegular X ∧ 1 ≤ M.mult ∧ M.IsResolved :=
  ⟨Spec (.of ℤ), ⟨⊤, 1⟩, inferInstance, inferInstance, le_rfl,
    MarkedIdeal.isResolved_top_one (Spec (.of ℤ))⟩
end Witnesses
end AlgebraicGeometry
