module

public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import TauCeti.Algebra.Lie.SemiDirect.Basic

/-!
# Characteristic Lie Ideals, Outer Derivations, Holomorphs, and Characteristic Descent

This module develops characteristic Lie ideals, inner and outer derivations, Lie algebra
holomorphs, complete Lie algebras, and canonical descent of derivations to characteristic ideals
and quotients over any commutative ring `R`.

## Main declarations

* `LieIdeal.IsCharacteristic`, `LieIdeal.isCharacteristic_iff`,
  `LieIdeal.apply_mem_of_isCharacteristic`, `LieIdeal.mapCharacteristic`,
  `LieIdeal.instIsCharacteristicMapCharacteristic`: characteristic Lie ideals, lattice/bracket and
  series closure, and transitivity.
* `LieDerivation.innerIdeal`, `LieDerivation.OuterDerivation`, `LieDerivation.outerMk`,
  `LieDerivation.restrictCharacteristic`, `LieDerivation.quotientCharacteristic`,
  `LieDerivation.outerRestrictCenter`: inner/outer derivations and characteristic descent.
* `LieAlgebra.Holomorph`, `LieAlgebra.holomorph_lie_def`, `LieAlgebra.lie_inr_holomorph_inl`,
  `LieAlgebra.IsComplete`, `LieAlgebra.isComplete_iff`,
  `LieAlgebra.isComplete_iff_innerIdeal_eq_top`: Lie algebra holomorph and completeness predicate.
-/

public section

/-! ### 1. Characteristic Lie ideals, inner and outer derivations, holomorph, and completeness -/

namespace LieIdeal
section CharacteristicDefs
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie ideal `I` of an `R`-Lie algebra `L` is *characteristic* if `D x ∈ I` for every derivation
`D : LieDerivation R L L` and every `x ∈ I`. -/
class IsCharacteristic (I : LieIdeal R L) : Prop where
  /-- Every derivation of `L` maps elements of `I` back into `I`. -/
  apply_mem : ∀ (D : LieDerivation R L L) {x : L}, x ∈ I → D x ∈ I

/-- A Lie ideal `I` is characteristic if and only if every derivation of `L` preserves `I`. -/
@[simp, grind =] theorem isCharacteristic_iff {I : LieIdeal R L} :
    I.IsCharacteristic ↔ ∀ (D : LieDerivation R L L) {x : L}, x ∈ I → D x ∈ I :=
  ⟨fun h ↦ h.apply_mem, fun h ↦ ⟨h⟩⟩

/-- Every derivation of `L` maps elements of a characteristic Lie ideal `I` into `I`. -/
theorem apply_mem_of_isCharacteristic (I : LieIdeal R L) [I.IsCharacteristic]
    (D : LieDerivation R L L) {x : L} (hx : x ∈ I) : D x ∈ I :=
  IsCharacteristic.apply_mem D hx
end CharacteristicDefs
end LieIdeal

namespace LieDerivation
section InnerAndOuter
variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Lie ideal of *inner derivations* of an `R`-Lie algebra `L`. -/
def innerIdeal : LieIdeal R (LieDerivation R L L) := (LieDerivation.ad R L).idealRange

/-- Unfolded definition of `LieDerivation.innerIdeal`. -/
theorem innerIdeal_def : innerIdeal R L = (LieDerivation.ad R L).idealRange := (rfl)
variable {R L}
/-- Membership characterization for the inner derivation ideal `LieDerivation.innerIdeal`. -/
@[simp, grind =] theorem mem_innerIdeal_iff {D : LieDerivation R L L} :
    D ∈ innerIdeal R L ↔ ∃ x : L, LieDerivation.ad R L x = D :=
  LieDerivation.mem_ad_idealRange_iff

/-- Every adjoint derivation `LieDerivation.ad R L x` belongs to `LieDerivation.innerIdeal R L`. -/
theorem ad_mem_innerIdeal (x : L) : LieDerivation.ad R L x ∈ innerIdeal R L :=
  mem_innerIdeal_iff.mpr ⟨x, rfl⟩
variable (R L)
/-- The *outer derivation Lie algebra* `LieDerivation R L L ⧸ innerIdeal R L` of `L`. -/
abbrev OuterDerivation := LieDerivation R L L ⧸ innerIdeal R L

/-- Canonical surjective projection `LieDerivation R L L →ₗ⁅R⁆ OuterDerivation R L`. -/
def outerMk : LieDerivation R L L →ₗ⁅R⁆ OuterDerivation R L := (innerIdeal R L).mkQ

/-- Unfolded definition of `LieDerivation.outerMk`. -/
theorem outerMk_def : outerMk R L = (innerIdeal R L).mkQ := (rfl)

/-- The canonical outer projection `LieDerivation.outerMk R L` is surjective. -/
theorem outerMk_surjective : Function.Surjective (outerMk R L) :=
  (innerIdeal R L).surjective_mkQ

/-- The kernel of `LieDerivation.outerMk R L` is `LieDerivation.innerIdeal R L`. -/
@[simp, grind =] theorem ker_outerMk : (outerMk R L).ker = innerIdeal R L :=
  (innerIdeal R L).mkQ_ker
variable {R L}
/-- Every inner derivation vanishes in the outer derivation Lie algebra `OuterDerivation R L`. -/
@[simp, grind =] theorem outerMk_ad (x : L) : outerMk R L (LieDerivation.ad R L x) = 0 := by
  rw [← LieHom.mem_ker, ker_outerMk]; exact ad_mem_innerIdeal x

/-- A derivation has trivial outer class if and only if it is inner. -/
@[simp, grind =] theorem outerMk_eq_zero_iff {D : LieDerivation R L L} :
    outerMk R L D = 0 ↔ ∃ x : L, LieDerivation.ad R L x = D := by
  rw [← LieHom.mem_ker, ker_outerMk, mem_innerIdeal_iff]

/-- Two derivations represent the same outer class if and only if their difference is inner. -/
theorem outerMk_eq_outerMk_iff {D₁ D₂ : LieDerivation R L L} :
    outerMk R L D₁ = outerMk R L D₂ ↔ ∃ x : L, LieDerivation.ad R L x = D₁ - D₂ := by
  rw [← sub_eq_zero, ← map_sub, outerMk_eq_zero_iff]
end InnerAndOuter
end LieDerivation

namespace LieAlgebra
section HolomorphAndComplete
variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The *Lie algebra holomorph* `L ⋊⁅LieHom.id⁆ LieDerivation R L L` of `L`. -/
abbrev Holomorph :=
  L ⋊⁅(LieHom.id : LieDerivation R L L →ₗ⁅R⁆ LieDerivation R L L)⁆ LieDerivation R L L
variable {R L}
/-- Explicit component formula for the Lie bracket in `LieAlgebra.Holomorph R L`. -/
theorem holomorph_lie_def (z w : Holomorph R L) :
    ⁅z, w⁆ = ⟨⁅z.left, w.left⁆ + z.right w.left - w.right z.left, ⁅z.right, w.right⁆⟩ := (rfl)

/-- In `Holomorph R L`, bracketing an element of `LieDerivation R L L` with an element of `L`
evaluates the derivation on that element. -/
theorem lie_inr_holomorph_inl (D : LieDerivation R L L) (x : L) :
    ⁅SemiDirectSum.inr (LieHom.id : LieDerivation R L L →ₗ⁅R⁆ LieDerivation R L L) D,
      SemiDirectSum.inl (LieHom.id : LieDerivation R L L →ₗ⁅R⁆ LieDerivation R L L) x⁆ =
      SemiDirectSum.inl (LieHom.id : LieDerivation R L L →ₗ⁅R⁆ LieDerivation R L L) (D x) := by
  ext <;> simp
variable (R L)
/-- An `R`-Lie algebra `L` is *complete* if its center is trivial (`LieAlgebra.center R L = ⊥`) and
every derivation of `L` is inner (`Function.Surjective (LieDerivation.ad R L)`). -/
protected class IsComplete : Prop where
  /-- The center of a complete Lie algebra is trivial. -/
  center_eq_bot : LieAlgebra.center R L = ⊥
  /-- Every derivation of a complete Lie algebra is inner. -/
  ad_surjective : Function.Surjective (LieDerivation.ad R L)

/-- Unfolding characterization of `LieAlgebra.IsComplete R L`. -/
@[simp, grind =] theorem isComplete_iff :
    LieAlgebra.IsComplete R L ↔
      LieAlgebra.center R L = ⊥ ∧ Function.Surjective (LieDerivation.ad R L) :=
  ⟨fun h ↦ ⟨h.center_eq_bot, h.ad_surjective⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- An `R`-Lie algebra `L` is complete if and only if its center is trivial and its ideal of inner
derivations is all of `LieDerivation R L L`. -/
theorem isComplete_iff_innerIdeal_eq_top :
    LieAlgebra.IsComplete R L ↔ LieAlgebra.center R L = ⊥ ∧ LieDerivation.innerIdeal R L = ⊤ := by
  rw [isComplete_iff]; refine and_congr_right' ?_; rw [eq_top_iff]
  exact ⟨fun h D _ ↦ LieDerivation.mem_innerIdeal_iff.mpr (h D),
    fun h D ↦ LieDerivation.mem_innerIdeal_iff.mp (h (LieSubmodule.mem_top D))⟩
end HolomorphAndComplete
end LieAlgebra

/-! ### 2. Calculus of characteristic ideals and canonical descent of derivations -/

namespace LieIdeal
section CharacteristicCalculus
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The zero ideal `⊥` is characteristic in any Lie algebra. -/
instance instIsCharacteristicBot : IsCharacteristic (⊥ : LieIdeal R L) where
  apply_mem D {x} hx := by rw [LieSubmodule.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- The improper ideal `⊤` is characteristic in any Lie algebra. -/
instance instIsCharacteristicTop : IsCharacteristic (⊤ : LieIdeal R L) where
  apply_mem _ {_} _ := LieSubmodule.mem_top _

/-- The intersection `I ⊓ J` of two characteristic Lie ideals is characteristic. -/
instance instIsCharacteristicInf (I J : LieIdeal R L) [I.IsCharacteristic] [J.IsCharacteristic] :
    IsCharacteristic (I ⊓ J) where
  apply_mem D {x} hx := by
    rw [LieSubmodule.mem_inf] at hx ⊢
    exact ⟨I.apply_mem_of_isCharacteristic D hx.1, J.apply_mem_of_isCharacteristic D hx.2⟩

/-- The sum `I ⊔ J` of two characteristic Lie ideals is characteristic. -/
instance instIsCharacteristicSup (I J : LieIdeal R L) [I.IsCharacteristic] [J.IsCharacteristic] :
    IsCharacteristic (I ⊔ J) where
  apply_mem D {x} hx := by
    rw [LieSubmodule.mem_sup] at hx ⊢; obtain ⟨u, hu, v, hv, rfl⟩ := hx
    exact ⟨D u, I.apply_mem_of_isCharacteristic D hu, D v, J.apply_mem_of_isCharacteristic D hv,
      (map_add D u v).symm⟩

/-- The commutator ideal `⁅I, J⁆` of two characteristic Lie ideals is characteristic. -/
instance instIsCharacteristicBracket (I J : LieIdeal R L)
    [I.IsCharacteristic] [J.IsCharacteristic] : IsCharacteristic ⁅I, J⁆ where
  apply_mem D {x} hx := by
    let IJ : Submodule R L := (⁅I, J⁆ : LieIdeal R L).toSubmodule
    change x ∈ IJ at hx; change D x ∈ IJ
    have hIJ : IJ = Submodule.span R { ⁅u, v⁆ | (u ∈ I) (v ∈ J) } :=
      LieSubmodule.lieIdeal_oper_eq_linear_span' J I
    rw [hIJ] at hx
    refine Submodule.span_induction (p := fun y _ ↦ D y ∈ IJ) ?_ (by simp)
      (fun u v _ _ hu hv ↦ map_add D u v ▸ IJ.add_mem hu hv)
      (fun r u _ hu ↦ map_smul D r u ▸ IJ.smul_mem r hu) hx
    rintro _ ⟨u, hu, v, hv, rfl⟩; rw [LieDerivation.apply_lie_eq_add]
    exact IJ.add_mem
      (LieSubmodule.lie_mem_lie hu (J.apply_mem_of_isCharacteristic D hv))
      (LieSubmodule.lie_mem_lie (I.apply_mem_of_isCharacteristic D hu) hv)

/-- The center `LieAlgebra.center R L` is a characteristic Lie ideal of `L`. -/
instance instIsCharacteristicCenter : IsCharacteristic (LieAlgebra.center R L) where
  apply_mem D {z} hz := by
    rw [LieModule.mem_maxTrivSubmodule] at hz ⊢; intro x
    have h0 : D ⁅x, z⁆ = 0 := by rw [hz x, map_zero]
    rwa [LieDerivation.apply_lie_eq_add, hz (D x), add_zero] at h0

/-- Every term `LieSubmodule.lcs k I` of the lower central series of a characteristic ideal `I` is
characteristic. -/
instance instIsCharacteristicLcs (I : LieIdeal R L) [I.IsCharacteristic] (k : ℕ) :
    IsCharacteristic (LieSubmodule.lcs k I) := by
  induction k with
  | zero => rw [LieSubmodule.lcs_zero]; infer_instance
  | succ k ih => rw [LieSubmodule.lcs_succ]; infer_instance

/-- Every term `LieModule.lowerCentralSeries R L L k` of the lower central series of `L` is a
characteristic Lie ideal of `L`. -/
instance instIsCharacteristicLowerCentralSeries (k : ℕ) :
    IsCharacteristic (LieModule.lowerCentralSeries R L L k) := by
  change IsCharacteristic (LieSubmodule.lcs k (⊤ : LieIdeal R L)); infer_instance

/-- Every term `LieAlgebra.derivedSeriesOfIdeal R L k I` of the derived series of a characteristic
ideal `I` is characteristic. -/
instance instIsCharacteristicDerivedSeriesOfIdeal (I : LieIdeal R L) [I.IsCharacteristic] (k : ℕ) :
    IsCharacteristic (LieAlgebra.derivedSeriesOfIdeal R L k I) := by
  induction k with
  | zero => rw [LieAlgebra.derivedSeriesOfIdeal_zero]; infer_instance
  | succ k ih => rw [LieAlgebra.derivedSeriesOfIdeal_succ]; infer_instance

/-- Every term `LieAlgebra.derivedSeries R L k` of the derived series of `L` is a characteristic
Lie ideal of `L`. -/
instance instIsCharacteristicDerivedSeries (k : ℕ) :
    IsCharacteristic (LieAlgebra.derivedSeries R L k) := by
  rw [LieAlgebra.derivedSeries_def]; infer_instance

/-- Given a Lie ideal `J` of `L` and a characteristic Lie ideal `K` of `J` (viewed as an `R`-Lie
algebra), the image of `K` in `L` is a Lie ideal of `L`. -/
def mapCharacteristic (J : LieIdeal R L) (K : LieIdeal R J) [K.IsCharacteristic] :
    LieIdeal R L where
  toSubmodule := K.toSubmodule.map J.incl.toLinearMap
  lie_mem {x y} hy := by
    change y ∈ K.toSubmodule.map J.incl.toLinearMap at hy
    change ⁅x, y⁆ ∈ K.toSubmodule.map J.incl.toLinearMap
    rw [Submodule.mem_map] at hy ⊢; obtain ⟨k, hk, rfl⟩ := hy
    exact ⟨LieIdeal.ad J x k, K.apply_mem_of_isCharacteristic (LieIdeal.ad J x) hk,
      congrArg Subtype.val (LieIdeal.ad_apply_apply J x k)⟩

@[simp] theorem mapCharacteristic_toSubmodule (J : LieIdeal R L) (K : LieIdeal R J)
    [K.IsCharacteristic] :
    (J.mapCharacteristic K).toSubmodule = K.toSubmodule.map J.incl.toLinearMap := (rfl)

@[simp, grind =] theorem mem_mapCharacteristic_iff (J : LieIdeal R L) (K : LieIdeal R J)
    [K.IsCharacteristic] {x : L} :
    x ∈ J.mapCharacteristic K ↔ ∃ k : J, k ∈ K ∧ (k : L) = x := by
  rw [← LieSubmodule.mem_toSubmodule, mapCharacteristic_toSubmodule, Submodule.mem_map]
  simp only [LieSubmodule.mem_toSubmodule, LieHom.coe_toLinearMap, LieIdeal.incl_apply]
end CharacteristicCalculus
end LieIdeal

namespace LieDerivation
section CharacteristicDescent
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Restricting derivations of `L` to a characteristic Lie ideal `I` defines an `R`-Lie algebra
homomorphism `LieDerivation R L L →ₗ⁅R⁆ LieDerivation R I I`. -/
def restrictCharacteristic (I : LieIdeal R L) [I.IsCharacteristic] :
    LieDerivation R L L →ₗ⁅R⁆ LieDerivation R I I where
  toFun D :=
    { toLinearMap :=
        { toFun := fun x ↦ ⟨D x, I.apply_mem_of_isCharacteristic D x.property⟩
          map_add' := fun x y ↦ Subtype.ext (map_add D (x : L) (y : L))
          map_smul' := fun r x ↦ Subtype.ext (map_smul D r (x : L)) }
      leibniz' := fun x y ↦ Subtype.ext (D.apply_lie_eq_sub (x : L) (y : L)) }
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  map_lie' {_ _} := by ext x; rfl

@[simp, grind =] theorem coe_restrictCharacteristic_apply (I : LieIdeal R L) [I.IsCharacteristic]
    (D : LieDerivation R L L) (x : I) : (restrictCharacteristic I D x : L) = D x := (rfl)

/-- Passing derivations of `L` to the quotient by a characteristic Lie ideal `I` defines an `R`-Lie
algebra homomorphism `LieDerivation R L L →ₗ⁅R⁆ LieDerivation R (L ⧸ I) (L ⧸ I)`. -/
def quotientCharacteristic (I : LieIdeal R L) [I.IsCharacteristic] :
    LieDerivation R L L →ₗ⁅R⁆ LieDerivation R (L ⧸ I) (L ⧸ I) where
  toFun D :=
    { toLinearMap := I.toSubmodule.mapQ I.toSubmodule D.toLinearMap fun x hx ↦
        I.apply_mem_of_isCharacteristic D hx
      leibniz' := fun q₁ q₂ ↦ by
        obtain ⟨x, rfl⟩ := I.surjective_mkQ q₁; obtain ⟨y, rfl⟩ := I.surjective_mkQ q₂
        change I.mkQ (D ⁅x, y⁆) = ⁅I.mkQ x, I.mkQ (D y)⁆ - ⁅I.mkQ y, I.mkQ (D x)⁆
        rw [D.apply_lie_eq_sub, map_sub, LieHom.map_lie, LieHom.map_lie] }
  map_add' D₁ D₂ := by
    ext q; obtain ⟨x, rfl⟩ := I.surjective_mkQ q; exact map_add I.mkQ (D₁ x) (D₂ x)
  map_smul' r D := by
    ext q; obtain ⟨x, rfl⟩ := I.surjective_mkQ q; exact map_smul I.mkQ r (D x)
  map_lie' {D₁ D₂} := by
    ext q; obtain ⟨x, rfl⟩ := I.surjective_mkQ q; exact map_sub I.mkQ (D₁ (D₂ x)) (D₂ (D₁ x))

@[simp, grind =] theorem quotientCharacteristic_apply_mk (I : LieIdeal R L) [I.IsCharacteristic]
    (D : LieDerivation R L L) (x : L) :
    quotientCharacteristic I D (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk (D x) :=
  (rfl)

/-- Evaluation of `LieDerivation.quotientCharacteristic` on `I.mkQ x`. -/
theorem quotientCharacteristic_apply_mkQ (I : LieIdeal R L) [I.IsCharacteristic]
    (D : LieDerivation R L L) (x : L) :
    quotientCharacteristic I D (I.mkQ x) = I.mkQ (D x) := (rfl)

@[simp] theorem quotientCharacteristic_ad (I : LieIdeal R L) [I.IsCharacteristic] (x : L) :
    quotientCharacteristic I (LieDerivation.ad R L x) = LieDerivation.ad R (L ⧸ I) (I.mkQ x) := by
  ext q; obtain ⟨y, rfl⟩ := I.surjective_mkQ q
  rw [quotientCharacteristic_apply_mkQ, LieDerivation.ad_apply_apply, LieHom.map_lie,
    LieDerivation.ad_apply_apply]

@[simp] theorem restrictCharacteristic_center_ad (x : L) :
    restrictCharacteristic (LieAlgebra.center R L) (LieDerivation.ad R L x) = 0 := by
  refine LieDerivation.ext fun z ↦ Subtype.ext ?_
  rw [coe_restrictCharacteristic_apply, LieDerivation.zero_apply, ZeroMemClass.coe_zero,
    LieDerivation.ad_apply_apply]; exact z.property x

/-- Every inner derivation vanishes upon restriction to `LieAlgebra.center R L`. -/
theorem innerIdeal_le_ker_restrictCharacteristic_center :
    innerIdeal R L ≤ (restrictCharacteristic (LieAlgebra.center R L)).ker := by
  intro D hD; rw [LieHom.mem_ker]
  obtain ⟨x, rfl⟩ := mem_innerIdeal_iff.mp hD; exact restrictCharacteristic_center_ad x

variable (R L) in
/-- Canonical `R`-Lie algebra homomorphism `OuterDerivation R L →ₗ⁅R⁆ LieDerivation R Z(L) Z(L)`
obtained by descending restriction to the center along `outerMk R L`. -/
def outerRestrictCenter :
    OuterDerivation R L →ₗ⁅R⁆
      LieDerivation R (LieAlgebra.center R L) (LieAlgebra.center R L) :=
  (innerIdeal R L).liftQ (restrictCharacteristic (LieAlgebra.center R L))
    innerIdeal_le_ker_restrictCharacteristic_center

/-- Unfolded definition of `LieDerivation.outerRestrictCenter`. -/
theorem outerRestrictCenter_def :
    outerRestrictCenter R L =
      (innerIdeal R L).liftQ (restrictCharacteristic (LieAlgebra.center R L))
        innerIdeal_le_ker_restrictCharacteristic_center := (rfl)

@[simp, grind =] theorem outerRestrictCenter_outerMk (D : LieDerivation R L L) :
    outerRestrictCenter R L (outerMk R L D) =
      restrictCharacteristic (LieAlgebra.center R L) D :=
  (innerIdeal R L).liftQ_apply _ _ D

/-- Uniqueness of the descended center restriction along `outerMk R L`. -/
theorem outerRestrictCenter_unique
    (g : OuterDerivation R L →ₗ⁅R⁆
      LieDerivation R (LieAlgebra.center R L) (LieAlgebra.center R L))
    (hg : ∀ D : LieDerivation R L L,
      g (outerMk R L D) = restrictCharacteristic (LieAlgebra.center R L) D) :
    g = outerRestrictCenter R L :=
  (innerIdeal R L).eq_liftQ hg
end CharacteristicDescent
end LieDerivation

namespace LieIdeal
/-- **Transitivity of characteristic Lie ideals**: if `J` is a characteristic Lie ideal of `L` and
`K` is a characteristic Lie ideal of `J`, then `J.mapCharacteristic K` is a characteristic Lie ideal
of `L`. -/
instance instIsCharacteristicMapCharacteristic {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (J : LieIdeal R L) [J.IsCharacteristic] (K : LieIdeal R J)
    [K.IsCharacteristic] : (J.mapCharacteristic K).IsCharacteristic where
  apply_mem D {x} hx := by
    rw [mem_mapCharacteristic_iff] at hx ⊢; obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨LieDerivation.restrictCharacteristic J D k,
      K.apply_mem_of_isCharacteristic (LieDerivation.restrictCharacteristic J D) hk,
      LieDerivation.coe_restrictCharacteristic_apply J D k⟩
end LieIdeal

end
