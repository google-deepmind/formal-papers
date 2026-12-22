module

public import PaperLib.GroupTheory.GroupHomology.InnerConjugation

import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Mutual Commutator Quotients, Hopf Functoriality, and Integral Conjugation Coinvariants

Group-theoretic infrastructure for Hopf's second integral homology formula: normality and
commutativity of the mutual commutator quotient `R ⧸ [F, R]` and the Hopf commutator quotient
`(R ⊓ [F, F]) ⧸ [F, R]`, identification of the Hopf quotient with `ker(R ⧸ [F, R] → Fᵃᵇ)`,
functoriality of the Hopf quotient along subgroup-preserving homomorphisms and presentation lifts,
and the canonical integral conjugation-coinvariants isomorphism
`H₁(R, ℤ)_{F ⧸ R} ≃+ Additive (R ⧸ [F, R])`.

## Main declarations

* `groupHomology.instNormalMutualCommutatorSubgroupOf`,
  `groupHomology.commutator_le_mutualCommutatorSubgroupOf`,
  `groupHomology.mutualCommutator_le_inf_commutator`,
  `groupHomology.instCommGroupRelatorQuotient`, `groupHomology.instNormalMutualCommutatorInf`,
  `groupHomology.instCommGroupHopfQuotient`.
* `groupHomology.relatorQuotToAbelianization`, `groupHomology.hopfSubgroupAddEquivKer`.
* `groupHomology.map_mutualCommutator_le_of_le_comap`,
  `groupHomology.map_inf_commutator_le_of_le_comap`, `groupHomology.hopfQuotientMapOfLeComap`,
  `groupHomology.hopfQuotientMap`.
* `groupHomology.conjCoinvariantsTrivialIntAddEquiv`,
  `groupHomology.relatorQuotToAbelianization_conjCoinvariantsTrivialIntAddEquiv`.
-/

public noncomputable section
open CategoryTheory
open scoped TensorProduct commutatorElement
universe u
namespace groupHomology
section MutualCommutatorAndHopfQuotient
section GeneralGroup
variable (F : Type u) [Group F] (R : Subgroup F)
/-- For any subgroup `R ≤ F`, `⁅⊤, R⁆.subgroupOf R` is normal in `R`. -/
instance instNormalMutualCommutatorSubgroupOf : (⁅(⊤ : Subgroup F), R⁆.subgroupOf R).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer (Subgroup.normalizer_commutator_ge_right ⊤ R)

/-- The commutator subgroup `commutator R` is contained in `⁅⊤, R⁆.subgroupOf R`. -/
theorem commutator_le_mutualCommutatorSubgroupOf :
    commutator R ≤ ⁅(⊤ : Subgroup F), R⁆.subgroupOf R := fun x hx ↦ by
  have hmem : (x : F) ∈ (commutator R).map R.subtype := Subgroup.mem_map_of_mem R.subtype hx
  rw [R.map_subtype_commutator] at hmem; exact Subgroup.commutator_mono le_top le_rfl hmem

/-- When `R` is normal in `F`, `⁅⊤, R⁆ ≤ R ⊓ commutator F`. -/
theorem mutualCommutator_le_inf_commutator [R.Normal] : ⁅(⊤ : Subgroup F), R⁆ ≤ R ⊓ commutator F :=
  le_inf (Subgroup.commutator_le_right ⊤ R) (Subgroup.commutator_mono le_rfl le_top)

/-- The mutual commutator quotient `R ⧸ ⁅⊤, R⁆.subgroupOf R` is a commutative group. -/
instance instCommGroupRelatorQuotient : CommGroup (R ⧸ ⁅(⊤ : Subgroup F), R⁆.subgroupOf R) where
  mul_comm a b := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hc : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by simp [commutatorElement_def, mul_assoc]
    exact hc ▸ commutator_le_mutualCommutatorSubgroupOf F R
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))

/-- `⁅⊤, R⁆.subgroupOf (R ⊓ commutator F)` is normal in `R ⊓ commutator F`. -/
instance instNormalMutualCommutatorInf :
    (⁅(⊤ : Subgroup F), R⁆.subgroupOf (R ⊓ commutator F)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer (inf_le_left.trans
    (Subgroup.normalizer_commutator_ge_right ⊤ R))

/-- Hopf's commutator quotient `(R ⊓ commutator F) ⧸ ⁅⊤, R⁆.subgroupOf _` is commutative. -/
instance instCommGroupHopfQuotient :
    CommGroup (↥(R ⊓ commutator F) ⧸ ⁅(⊤ : Subgroup F), R⁆.subgroupOf (R ⊓ commutator F)) where
  mul_comm a b := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have hc : (((x * y)⁻¹ * (y * x) : ↥(R ⊓ commutator F)) : F) =
        ⁅(y.val : F)⁻¹, (x.val : F)⁻¹⁆ := by
      simp [commutatorElement_def, mul_assoc]
    exact hc ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (R.inv_mem x.property.1)

/-- Canonical map `Additive (R ⧸ [F, R]) →+ Additive (Abelianization F)` induced by `R ≤ F`. -/
def relatorQuotToAbelianization :
    Additive (R ⧸ ⁅(⊤ : Subgroup F), R⁆.subgroupOf R) →+ Additive (Group.Abelianization F) :=
  (QuotientGroup.lift (⁅(⊤ : Subgroup F), R⁆.subgroupOf R)
    ((Group.Abelianization.of (G := F)).comp R.subtype) fun _ hx ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, ← MonoidHom.mem_ker,
        Group.Abelianization.ker_of]
      exact Subgroup.commutator_mono le_top le_top hx).toAdditive

/-- Defining expression for `groupHomology.relatorQuotToAbelianization`. -/
theorem relatorQuotToAbelianization_def : relatorQuotToAbelianization F R =
    (QuotientGroup.lift (⁅(⊤ : Subgroup F), R⁆.subgroupOf R)
      ((Group.Abelianization.of (G := F)).comp R.subtype) fun _ hx ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, ← MonoidHom.mem_ker,
          Group.Abelianization.ker_of]
        exact Subgroup.commutator_mono le_top le_top hx).toAdditive := (rfl)

@[simp, grind =] theorem relatorQuotToAbelianization_mk (r : R) :
    relatorQuotToAbelianization F R (Additive.ofMul (QuotientGroup.mk r)) =
      Additive.ofMul (Group.Abelianization.of (r : F)) := (rfl)

/-- **Hopf Kernel Identification**: `Additive ((R ⊓ [F, F]) ⧸ [F, R]) ≃+ ker(R/[F,R] → F^ab)`. -/
def hopfSubgroupAddEquivKer :
    Additive (↥(R ⊓ commutator F) ⧸ ⁅(⊤ : Subgroup F), R⁆.subgroupOf (R ⊓ commutator F)) ≃+
      (relatorQuotToAbelianization F R).ker := by
  let fMul := (relatorQuotToAbelianization F R).toMultiplicative
  let hHom : ↥(R ⊓ commutator F) →* ↥fMul.ker :=
    ((QuotientGroup.mk' (⁅(⊤ : Subgroup F), R⁆.subgroupOf R)).comp
      (Subgroup.inclusion inf_le_left)).codRestrict _ fun x ↦ by
        change Multiplicative.ofAdd (Additive.ofMul (Group.Abelianization.of x.val)) = 1
        exact ofAdd_eq_one.2 <| ofMul_eq_zero.2 <| MonoidHom.mem_ker.1 <|
          (Group.Abelianization.ker_of F).symm ▸ x.property.2
  have hker : hHom.ker = ⁅(⊤ : Subgroup F), R⁆.subgroupOf (R ⊓ commutator F) := by
    ext x; rw [MonoidHom.mem_ker, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff _
  have hsurj : Function.Surjective hHom := fun ⟨q, hq⟩ ↦ by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    have hr : (r : F) ∈ (Group.Abelianization.of (G := F)).ker :=
      MonoidHom.mem_ker.2 (ofMul_eq_zero.1 (ofAdd_eq_one.1 (MonoidHom.mem_ker.1 hq)))
    rw [Group.Abelianization.ker_of] at hr; exact ⟨⟨r.val, r.property, hr⟩, rfl⟩
  exact ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hsurj)).toAdditive.trans
    ⟨⟨fun y ↦ ⟨Additive.ofMul y.val, ofAdd_eq_one.1 (MonoidHom.mem_ker.1 y.property)⟩,
      fun z ↦ ⟨Additive.toMul z.val, MonoidHom.mem_ker.2 (ofAdd_eq_one.2 z.property)⟩,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩, fun _ _ ↦ by ext; rfl⟩

@[simp, grind =] theorem coe_hopfSubgroupAddEquivKer_mk (x : ↥(R ⊓ commutator F)) :
    (hopfSubgroupAddEquivKer F R (Additive.ofMul (QuotientGroup.mk x)) :
        Additive (R ⧸ ⁅(⊤ : Subgroup F), R⁆.subgroupOf R)) =
      Additive.ofMul (QuotientGroup.mk ⟨x.val, x.property.1⟩) := (rfl)

@[simp, grind =] theorem hopfSubgroupAddEquivKer_symm_mk (x : ↥(R ⊓ commutator F))
    (hx : Additive.ofMul (QuotientGroup.mk (⟨x.val, x.property.1⟩ : R)) ∈
      (relatorQuotToAbelianization F R).ker) :
    (hopfSubgroupAddEquivKer F R).symm ⟨Additive.ofMul
        (QuotientGroup.mk ⟨x.val, x.property.1⟩), hx⟩ =
      Additive.ofMul (QuotientGroup.mk x) := by apply (AddEquiv.symm_apply_eq _).2; ext; rfl
end GeneralGroup
section Functoriality
variable {F₁ F₂ G₁ G₂ : Type*} [Group F₁] [Group F₂] [Group G₁] [Group G₂]
/-- If `R₁ ≤ R₂.comap ψ̃`, then `ψ̃` maps `⁅⊤, R₁⁆` into `⁅⊤, R₂⁆`. -/
theorem map_mutualCommutator_le_of_le_comap {R₁ : Subgroup F₁} {R₂ : Subgroup F₂}
    (ψt : F₁ →* F₂) (hR : R₁ ≤ R₂.comap ψt) :
    ∀ x ∈ ⁅(⊤ : Subgroup F₁), R₁⁆, ψt x ∈ ⁅(⊤ : Subgroup F₂), R₂⁆ := fun x hx ↦
  Subgroup.closure_induction
    (fun _ ⟨g, _, r, hr, h⟩ ↦ h ▸ (map_commutatorElement ψt g r).symm ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (hR hr))
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact Subgroup.mul_mem _ ha hb)
    (fun _ _ ha ↦ by rw [map_inv]; exact Subgroup.inv_mem _ ha) hx

/-- If `R₁ ≤ R₂.comap ψ̃`, then `ψ̃` maps `R₁ ⊓ commutator F₁` into `R₂ ⊓ commutator F₂`. -/
theorem map_inf_commutator_le_of_le_comap {R₁ : Subgroup F₁} {R₂ : Subgroup F₂}
    (ψt : F₁ →* F₂) (hR : R₁ ≤ R₂.comap ψt) :
    ∀ x ∈ R₁ ⊓ commutator F₁, ψt x ∈ R₂ ⊓ commutator F₂ := fun x ⟨hxR, hxc⟩ ↦
  ⟨hR hxR, map_mutualCommutator_le_of_le_comap ψt (fun _ _ ↦ Subgroup.mem_top _) x hxc⟩

/-- Induced additive map between Hopf quotients from `ψ̃ : F₁ →* F₂` with `R₁ ≤ R₂.comap ψ̃`. -/
def hopfQuotientMapOfLeComap {R₁ : Subgroup F₁} {R₂ : Subgroup F₂}
    (ψt : F₁ →* F₂) (hR : R₁ ≤ R₂.comap ψt) :
    Additive (↥(R₁ ⊓ commutator F₁) ⧸ ⁅(⊤ : Subgroup F₁), R₁⁆.subgroupOf (R₁ ⊓ commutator F₁)) →+
      Additive (↥(R₂ ⊓ commutator F₂) ⧸ ⁅(⊤ : Subgroup F₂), R₂⁆.subgroupOf (R₂ ⊓ commutator F₂)) :=
  (QuotientGroup.lift (⁅(⊤ : Subgroup F₁), R₁⁆.subgroupOf (R₁ ⊓ commutator F₁))
    ((QuotientGroup.mk' (⁅(⊤ : Subgroup F₂), R₂⁆.subgroupOf (R₂ ⊓ commutator F₂))).comp
      ((ψt.domRestrict (R₁ ⊓ commutator F₁)).codRestrict (R₂ ⊓ commutator F₂) fun x ↦
        map_inf_commutator_le_of_le_comap ψt hR x.val x.property))
    fun x hx ↦ (QuotientGroup.eq_one_iff _).2 (map_mutualCommutator_le_of_le_comap ψt hR x.val hx)
    ).toAdditive

@[simp, grind =] theorem hopfQuotientMapOfLeComap_mk {R₁ : Subgroup F₁} {R₂ : Subgroup F₂}
    (ψt : F₁ →* F₂) (hR : R₁ ≤ R₂.comap ψt) (x : ↥(R₁ ⊓ commutator F₁)) :
    hopfQuotientMapOfLeComap ψt hR (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk ⟨ψt x.val, map_inf_commutator_le_of_le_comap ψt hR x.val
          x.property⟩) :=
  (rfl)

/-- **Functoriality of the Hopf Quotient** along a lift `ψ̃` with `p₂.comp ψ̃ = ψ.comp p₁`. -/
def hopfQuotientMap {p₁ : F₁ →* G₁} {p₂ : F₂ →* G₂} {ψ : G₁ →* G₂}
    (ψt : F₁ →* F₂) (hcomm : p₂.comp ψt = ψ.comp p₁) : Additive (↥(p₁.ker ⊓ commutator F₁) ⧸
        ⁅(⊤ : Subgroup F₁), p₁.ker⁆.subgroupOf (p₁.ker ⊓ commutator F₁)) →+
      Additive (↥(p₂.ker ⊓ commutator F₂) ⧸
        ⁅(⊤ : Subgroup F₂), p₂.ker⁆.subgroupOf (p₂.ker ⊓ commutator F₂)) :=
  hopfQuotientMapOfLeComap ψt fun x hx ↦ Subgroup.mem_comap.2 <| MonoidHom.mem_ker.2 <|
    (DFunLike.congr_fun hcomm x).trans ((congrArg ψ hx).trans (map_one ψ))

/-- Defining expression for `groupHomology.hopfQuotientMap`. -/
theorem hopfQuotientMap_def {p₁ : F₁ →* G₁} {p₂ : F₂ →* G₂} {ψ : G₁ →* G₂}
    (ψt : F₁ →* F₂) (hcomm : p₂.comp ψt = ψ.comp p₁) :
    hopfQuotientMap ψt hcomm = hopfQuotientMapOfLeComap ψt fun x hx ↦
      Subgroup.mem_comap.2 (MonoidHom.mem_ker.2
        ((DFunLike.congr_fun hcomm x).trans ((congrArg ψ hx).trans (map_one ψ)))) := (rfl)

@[simp, grind =] theorem hopfQuotientMap_mk {p₁ : F₁ →* G₁} {p₂ : F₂ →* G₂} {ψ : G₁ →* G₂}
    (ψt : F₁ →* F₂) (hcomm : p₂.comp ψt = ψ.comp p₁) (x : ↥(p₁.ker ⊓ commutator F₁)) :
    hopfQuotientMap ψt hcomm (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk ⟨ψt x.val, map_inf_commutator_le_of_le_comap ψt
        (fun y hy ↦ Subgroup.mem_comap.2 (MonoidHom.mem_ker.2
          ((DFunLike.congr_fun hcomm y).trans ((congrArg ψ hy).trans (map_one ψ)))))
        x.val x.property⟩) := (rfl)
end Functoriality
section TrivialIntCoinvariants
variable (F : Type) [Group F] (R : Subgroup F) [R.Normal]
private def h1ResEquivAb : groupHomology (Rep.res R.subtype (Rep.trivial ℤ F ℤ)) 1 ≃+
    Additive (Group.Abelianization R) :=
  (H1AddEquivOfIsTrivial (Rep.res R.subtype (Rep.trivial ℤ F ℤ))).trans
    (TensorProduct.rid ℤ (Additive (Group.Abelianization R))).toAddEquiv

private def h1ResToRel : (quotientHomologyRep (Rep.trivial ℤ F ℤ) R 1).V →ₗ[ℤ]
    Additive (R ⧸ ⁅(⊤ : Subgroup F), R⁆.subgroupOf R) where
  toFun z := (Group.Abelianization.lift (QuotientGroup.mk' (⁅(⊤ : Subgroup F), R⁆.subgroupOf R))
    ).toAdditive (h1ResEquivAb F R z)
  map_add' _ _ := by simp only [map_add]
  map_smul' c z := by
    let φ := (Group.Abelianization.lift (QuotientGroup.mk' (⁅(⊤ : Subgroup F), R⁆.subgroupOf R))
      ).toAdditive.comp (h1ResEquivAb F R).toAddMonoidHom
    simpa [φ] using (congrArg φ (Int.cast_smul_eq_zsmul ℤ c z)).trans (map_zsmul φ c z)

private lemma h1ResToRel_conj (g : F) (z : (quotientHomologyRep (Rep.trivial ℤ F ℤ) R 1).V) :
    h1ResToRel F R ((quotientHomologyRep (Rep.trivial ℤ F ℤ) R 1).ρ (g : F ⧸ R) z) =
      h1ResToRel F R z := by
  rw [quotientHomologyRep_ρ_mk]
  change (Group.Abelianization.lift _).toAdditive ((TensorProduct.rid ℤ _).toAddEquiv
      (H1AddEquivOfIsTrivial _ ((conjActMap (Rep.trivial ℤ F ℤ) R g 1).hom z))) =
    (Group.Abelianization.lift _).toAdditive ((TensorProduct.rid ℤ _).toAddEquiv
      (H1AddEquivOfIsTrivial _ z))
  obtain ⟨t, rfl⟩ :=
    (H1AddEquivOfIsTrivial (Rep.res R.subtype (Rep.trivial ℤ F ℤ))).symm.surjective z
  rw [H1AddEquivOfIsTrivial_conjActMap, AddEquiv.apply_symm_apply]
  refine TensorProduct.inductionOn t (fun x c ↦ ?_)
    fun _ _ h₁ h₂ ↦ by simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  obtain ⟨r, rfl⟩ : ∃ r : R, Additive.ofMul (Group.Abelianization.of r) = x :=
    QuotientGroup.mk'_surjective _ x.toMul
  have htriv : ((Rep.trivial ℤ F ℤ).ρ g).restrictScalars ℤ c = c := rfl
  simp only [TensorProduct.map_tmul, htriv, AddMonoidHom.coe_toIntLinearMap,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of]
  let liftQ := (Group.Abelianization.lift (QuotientGroup.mk' (⁅(⊤ : Subgroup F), R⁆.subgroupOf R))
    ).toAdditive
  change liftQ (c • Additive.ofMul (Group.Abelianization.of (normalConjHom R g r))) =
    liftQ (c • Additive.ofMul (Group.Abelianization.of r))
  rw [map_zsmul, map_zsmul]; congr 1
  change Additive.ofMul (QuotientGroup.mk (normalConjHom R g r)) =
    Additive.ofMul (QuotientGroup.mk r)
  congr 1; rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have hval : (((normalConjHom R g r)⁻¹ * r : R) : F) = ⁅(r : F)⁻¹, g⁆⁻¹ := by
    simp [commutatorElement_def, mul_assoc]
  exact hval ▸ (⁅(⊤ : Subgroup F), R⁆).inv_mem (Subgroup.commutator_comm (⊤ : Subgroup F) R ▸
    Subgroup.commutator_mem_commutator (R.inv_mem r.property) (Subgroup.mem_top g))

private def relatorQuotToConjCoinvariants :
    Additive (R ⧸ ⁅(⊤ : Subgroup F), R⁆.subgroupOf R) →+
      conjCoinvariants (Rep.trivial ℤ F ℤ) R 1 := by
  let fromAb := (conjCoinvariantsMk (Rep.trivial ℤ F ℤ) R 1).hom.toAddMonoidHom.comp
    (h1ResEquivAb F R).symm.toAddMonoidHom
  have hfromAb : ∀ r : R, fromAb (Additive.ofMul (Group.Abelianization.of r)) =
      (conjCoinvariantsMk (Rep.trivial ℤ F ℤ) R 1).hom
        (mkH1OfIsTrivial (Rep.res R.subtype (Rep.trivial ℤ F ℤ))
          (Additive.ofMul (Group.Abelianization.of r)) (1 : ℤ)) := fun r ↦ by
    change (conjCoinvariantsMk (Rep.trivial ℤ F ℤ) R 1).hom
      ((H1AddEquivOfIsTrivial _).symm (Additive.ofMul (Group.Abelianization.of r) ⊗ₜ[ℤ] (1 : ℤ))) =
        _
    rw [H1AddEquivOfIsTrivial_symm_tmul, mkH1OfIsTrivial_apply]
  let mulHom := fromAb.toMultiplicative.comp (Group.Abelianization.of (G := R))
  refine (QuotientGroup.lift (⁅(⊤ : Subgroup F), R⁆.subgroupOf R) mulHom fun x hx ↦ ?_).toAdditive
  have hgen : ⁅(⊤ : Subgroup F), R⁆.subgroupOf R =
      Subgroup.closure {u : R | ∃ (g : F) (r : R), normalConjHom R g r * r⁻¹ = u} := by
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.2 (Subgroup.commutator_le_right ⊤ R),
      MonoidHom.map_closure, Subgroup.commutator_def]
    congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Subgroup.mem_top, true_and]
    exact ⟨fun ⟨g, r, hr, h⟩ ↦ ⟨normalConjHom R g ⟨r, hr⟩ * ⟨r, hr⟩⁻¹, ⟨g, ⟨r, hr⟩, rfl⟩,
        by simpa [commutatorElement_def, mul_assoc] using h⟩,
      fun ⟨_, ⟨g, r, rfl⟩, h⟩ ↦ ⟨g, r, r.property, by simpa [commutatorElement_def, mul_assoc]
          using h⟩⟩
  have hle : ⁅(⊤ : Subgroup F), R⁆.subgroupOf R ≤ mulHom.ker := by
    rw [hgen, Subgroup.closure_le]; rintro _ ⟨g, r, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    change Multiplicative.ofAdd
      (fromAb (Additive.ofMul (Group.Abelianization.of (normalConjHom R g r)))) =
      Multiplicative.ofAdd (fromAb (Additive.ofMul (Group.Abelianization.of r)))
    rw [hfromAb, hfromAb]; congr 1
    have hact := conjActMap_mkH1OfIsTrivial (Rep.trivial ℤ F ℤ) R g
      (Additive.ofMul (Group.Abelianization.of r)) (1 : ℤ)
    simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of] at hact
    rw [show (Rep.trivial ℤ F ℤ).ρ g (1 : ℤ) = 1 from rfl] at hact; rw [← hact]
    exact congr(($(conjActMap_comp_conjCoinvariantsMk (Rep.trivial ℤ F ℤ) R g 1)).hom _)
  exact hle hx

private def conjCoinvariantsToRel : conjCoinvariants (Rep.trivial ℤ F ℤ) R 1 →+
    Additive (R ⧸ ⁅(⊤ : Subgroup F), R⁆.subgroupOf R) :=
  (Representation.Coinvariants.lift (quotientHomologyRep (Rep.trivial ℤ F ℤ) R 1).ρ
    (h1ResToRel F R) fun q ↦ QuotientGroup.induction_on q fun g ↦
      LinearMap.ext (h1ResToRel_conj F R g)).toAddMonoidHom

private lemma conjCoinvariantsToRel_mk_ab (r : R) :
    conjCoinvariantsToRel F R ((conjCoinvariantsMk (Rep.trivial ℤ F ℤ) R 1).hom
      ((h1ResEquivAb F R).symm (Additive.ofMul (Group.Abelianization.of r)))) =
      Additive.ofMul (QuotientGroup.mk r) := by
  rw [conjCoinvariantsToRel, conjCoinvariantsMk_def]
  change (Group.Abelianization.lift _).toAdditive (h1ResEquivAb F R ((h1ResEquivAb F R).symm _)) = _
  rw [AddEquiv.apply_symm_apply]; rfl

/-- **Integral Conjugation-Coinvariants**: `H₁(R, ℤ)_{F/R} ≃+ Additive (R ⧸ [F, R])`. -/
def conjCoinvariantsTrivialIntAddEquiv :
    conjCoinvariants (Rep.trivial ℤ F ℤ) R 1 ≃+
      Additive (R ⧸ ⁅(⊤ : Subgroup F), R⁆.subgroupOf R) where
  toFun := conjCoinvariantsToRel F R
  invFun := relatorQuotToConjCoinvariants F R
  left_inv q := by
    obtain ⟨z, rfl⟩ : ∃ z, (conjCoinvariantsMk (Rep.trivial ℤ F ℤ) R 1).hom z = q := by
      rw [conjCoinvariantsMk_def]; exact Representation.Coinvariants.mk_surjective _ q
    obtain ⟨x, rfl⟩ := (h1ResEquivAb F R).symm.surjective z
    obtain ⟨r, rfl⟩ : ∃ r : R, Additive.ofMul (Group.Abelianization.of r) = x :=
      QuotientGroup.mk'_surjective _ x.toMul
    rw [conjCoinvariantsToRel_mk_ab]; rfl
  right_inv q := by
    obtain ⟨r, rfl⟩ : ∃ r : R, Additive.ofMul (QuotientGroup.mk r) = q :=
      ⟨Quotient.out q.toMul, by simp [QuotientGroup.mk]⟩
    exact conjCoinvariantsToRel_mk_ab F R r
  map_add' := map_add _

@[simp, grind =] theorem conjCoinvariantsTrivialIntAddEquiv_symm_mk (r : R) :
    (conjCoinvariantsTrivialIntAddEquiv F R).symm (Additive.ofMul (QuotientGroup.mk r)) =
      (conjCoinvariantsMk (Rep.trivial ℤ F ℤ) R 1).hom
        (mkH1OfIsTrivial (Rep.res R.subtype (Rep.trivial ℤ F ℤ))
          (Additive.ofMul (Group.Abelianization.of r)) (1 : ℤ)) := by
  change (conjCoinvariantsMk (Rep.trivial ℤ F ℤ) R 1).hom
    ((H1AddEquivOfIsTrivial _).symm (Additive.ofMul (Group.Abelianization.of r) ⊗ₜ[ℤ] (1 : ℤ))) = _
  rw [H1AddEquivOfIsTrivial_symm_tmul, mkH1OfIsTrivial_apply]

@[simp, grind =] theorem conjCoinvariantsTrivialIntAddEquiv_mk (r : R) :
    conjCoinvariantsTrivialIntAddEquiv F R
        ((conjCoinvariantsMk (Rep.trivial ℤ F ℤ) R 1).hom
          (mkH1OfIsTrivial (Rep.res R.subtype (Rep.trivial ℤ F ℤ))
            (Additive.ofMul (Group.Abelianization.of r)) (1 : ℤ))) =
      Additive.ofMul (QuotientGroup.mk r) := by
  rw [← conjCoinvariantsTrivialIntAddEquiv_symm_mk, AddEquiv.apply_symm_apply]

/-- Compatibility of `conjCoinvariantsTrivialIntAddEquiv` with `coresFromConjCoinvariants`. -/
theorem relatorQuotToAbelianization_conjCoinvariantsTrivialIntAddEquiv
    (q : conjCoinvariants (Rep.trivial ℤ F ℤ) R 1) :
    relatorQuotToAbelianization F R (conjCoinvariantsTrivialIntAddEquiv F R q) =
      TensorProduct.rid ℤ (Additive (Group.Abelianization F))
        (H1AddEquivOfIsTrivial (Rep.trivial ℤ F ℤ)
          ((coresFromConjCoinvariants (Rep.trivial ℤ F ℤ) R 1).hom q)) := by
  obtain ⟨r, hr⟩ := (conjCoinvariantsTrivialIntAddEquiv F R).symm.surjective q
  rw [← hr, AddEquiv.apply_symm_apply]
  obtain ⟨x, rfl⟩ : ∃ x : R, Additive.ofMul (QuotientGroup.mk x) = r :=
    ⟨Quotient.out r.toMul, by simp [QuotientGroup.mk]⟩
  rw [relatorQuotToAbelianization_mk, conjCoinvariantsTrivialIntAddEquiv_symm_mk,
    coresFromConjCoinvariants_mk, TauCeti.groupHomology.map_mkH1OfIsTrivial,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of]
  rw [show Rep.Hom.hom (𝟙 (Rep.res R.subtype (Rep.trivial ℤ F ℤ))) (1 : ℤ) = 1 from rfl,
    mkH1OfIsTrivial_apply, H1AddEquivOfIsTrivial_single, TensorProduct.rid_tmul, one_smul]; rfl
end TrivialIntCoinvariants
end MutualCommutatorAndHopfQuotient
end groupHomology
