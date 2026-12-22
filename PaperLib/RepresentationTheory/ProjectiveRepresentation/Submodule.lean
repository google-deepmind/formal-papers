module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.SchurMultiplier

import TauCeti.Data.ZMod.Two

/-!
# Projective Submodules, Intertwiners, Equivalence, and Contragredient Duals

Building on `TauCeti.RepresentationTheory.ProjectiveRepresentation`, this module develops the
submodule lattice, `twistedMonoidAlgebra` module dictionary, subrepresentations, quotients,
contragredient duality, intertwiners, linear/projective equivalence, and core irreducibility.

1. **Group inverses, rescaling, sums, and duals**: `ρ g⁻¹ (ρ g x)`, `ρ g (ρ g⁻¹ x)`, `(ρ g).symm x`,
   rescaling laws (`TauCeti.rescale_one`, `TauCeti.rescale_mul`, `TauCeti.rescale_inv_rescale`),
   products, direct sums (`⨁ i, Vᵢ i`), and contragredient duals (`TauCeti.dualProjectiveRep`).
2. **Invariant submodules, lattice, twisted modules, and quotients**:
   `TauCeti.IsProjectiveSubmodule`, `CompleteLattice` on
   `{W : Submodule k V // IsProjectiveSubmodule ρ W}`, `toTwistedModule`,
   `twistedSubmoduleOrderIso`, `W.map (ρ g) = W`, `projectiveSubrep`, and `projectiveQuotient`.
3. **Intertwiners, equivalence, irreducibility, and witnesses**: `TauCeti.IsProjectiveIntertwining`,
   `projectiveIntertwiningSubmodule`, `projectiveIntertwiningEndSubalgebra`,
   `projectiveIntertwiningEndSubring`, `ProjectiveLinearEquiv`, `IsLinearlyProjectiveEquiv`,
   `AreProjectivelyEquiv`, `IsIrreducibleProjectiveRep`, and `[Nontrivial]` `ℚ × ℚ` witnesses.

## Main declarations

* `TauCeti.IsProjectiveRep.inv_apply_apply`, `TauCeti.IsProjectiveRep.apply_inv_apply`,
  `TauCeti.IsProjectiveRep.symm_apply`, `TauCeti.rescale_one`, `TauCeti.rescale_mul`,
  `TauCeti.rescale_inv_rescale`.
* `TauCeti.IsProjectiveRep.prod`, `TauCeti.IsProjectiveRep.pi`,
  `TauCeti.IsProjectiveRep.directSum`, `TauCeti.dualProjectiveRep`, `TauCeti.IsProjectiveRep.dual`,
  `TauCeti.IsProjectiveRep.cohomologyClass_dual`.
* `TauCeti.IsProjectiveSubmodule`, `TauCeti.instCompleteLatticeIsProjectiveSubmodule`,
  `TauCeti.IsProjectiveRep.toTwistedModule`, `TauCeti.IsProjectiveRep.twistedSubmoduleOrderIso`,
  `TauCeti.projectiveSubrep`, `TauCeti.IsProjectiveRep.subrep`, `TauCeti.projectiveQuotient`,
  `TauCeti.IsProjectiveRep.quotient`.
* `TauCeti.IsProjectiveIntertwining`, `TauCeti.projectiveIntertwiningSubmodule`,
  `TauCeti.projectiveIntertwiningEndSubalgebra`, `TauCeti.projectiveIntertwiningEndSubring`,
  `TauCeti.ProjectiveLinearEquiv`, `TauCeti.IsLinearlyProjectiveEquiv`,
  `TauCeti.AreProjectivelyEquiv`, `TauCeti.IsIrreducibleProjectiveRep`,
  `TauCeti.swapZModTwoRatProdRep`, `TauCeti.isProjectiveRep_swapZModTwoRatProdRep`.

## References

* B. V. Rajarama Bhat, Purbayan Chakraborty, Uwe Franz, *Error Basis and Quantum Channel*,
  arXiv:2305.14274 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open scoped DirectSum

/-! ### 1. Group Inverse Laws, Rescaling Action, Products, Direct Sums, and Duals -/

section GroupInverse

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- Composing `ρ g⁻¹` after `ρ g` scales every vector by `α g⁻¹ g`. -/
theorem IsProjectiveRep.inv_apply_apply (hρ : IsProjectiveRep ρ α) (g : G) (x : V) :
    ρ g⁻¹ (ρ g x) = (α g⁻¹ g : k) • x := by
  rw [hρ.mul_apply, inv_mul_cancel, hρ.map_one, LinearEquiv.one_eq_refl, LinearEquiv.refl_apply]

/-- Composing `ρ g` after `ρ g⁻¹` scales every vector by `α g g⁻¹`. -/
theorem IsProjectiveRep.apply_inv_apply (hρ : IsProjectiveRep ρ α) (g : G) (x : V) :
    ρ g (ρ g⁻¹ x) = (α g g⁻¹ : k) • x := by
  rw [hρ.mul_apply, mul_inv_cancel, hρ.map_one, LinearEquiv.one_eq_refl, LinearEquiv.refl_apply]

/-- The inverse linear automorphism `(ρ g).symm` acts as `(α g⁻¹ g)⁻¹ • ρ g⁻¹`. -/
theorem IsProjectiveRep.symm_apply (hρ : IsProjectiveRep ρ α) (g : G) (x : V) :
    (ρ g).symm x = (((α g⁻¹ g)⁻¹ : kˣ) : k) • ρ g⁻¹ x := by
  let := hρ.isFactorSet
  rw [LinearEquiv.symm_apply_eq, map_smul, hρ.apply_inv_apply,
    IsFactorSet.apply_inv_eq_inv_apply α g, smul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul]

end GroupInverse

section RescaleAction

variable {k G V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- Rescaling a lift `ρ` by the trivial unit function `1 : G → kˣ` returns `ρ`. -/
theorem rescale_one (ρ : G → V ≃ₗ[k] V) :
    (fun g ↦ (ρ g).trans (LinearEquiv.smulOfUnit ((1 : G → kˣ) g))) = ρ := by
  funext g; ext x; simp [LinearEquiv.smulOfUnit_apply]

/-- Iterated unit rescaling of `ρ` by `c₂` and then `c₁` equals rescaling by `c₁ * c₂`. -/
theorem rescale_mul (ρ : G → V ≃ₗ[k] V) (c₁ c₂ : G → kˣ) :
    (fun g ↦ ((ρ g).trans (LinearEquiv.smulOfUnit (c₂ g))).trans (LinearEquiv.smulOfUnit (c₁ g))) =
      fun g ↦ (ρ g).trans (LinearEquiv.smulOfUnit ((c₁ * c₂) g)) := by
  funext g; ext x; simp [LinearEquiv.smulOfUnit_apply, smul_smul, Units.val_mul, mul_comm]

/-- Rescaling a lift `ρ` by `c` and then by `c⁻¹` recovers `ρ`. -/
theorem rescale_inv_rescale (ρ : G → V ≃ₗ[k] V) (c : G → kˣ) :
    (fun g ↦ ((ρ g).trans (LinearEquiv.smulOfUnit (c g))).trans (LinearEquiv.smulOfUnit (c⁻¹ g))) =
      ρ := by rw [rescale_mul, inv_mul_cancel, rescale_one]

end RescaleAction

section ProdPiDirectSum

variable {k G : Type*} [CommSemiring k] [Monoid G] {α : G → G → kˣ}

/-- Binary direct sum (product) of two projective representations sharing the factor set `α`. -/
theorem IsProjectiveRep.prod {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module k V₁]
    [AddCommMonoid V₂] [Module k V₂] {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂}
    (h₁ : IsProjectiveRep ρ₁ α) (h₂ : IsProjectiveRep ρ₂ α) :
    IsProjectiveRep (fun g ↦ LinearEquiv.prodCongr (ρ₁ g) (ρ₂ g)) α where
  isFactorSet := h₁.isFactorSet
  map_one := by ext x <;> simp [h₁.map_one, h₂.map_one, LinearEquiv.one_eq_refl]
  mul_apply g₁ g₂ x := by ext <;> simp [h₁.mul_apply, h₂.mul_apply]

/-- Indexed product of projective representations sharing a normalized factor set `α`. -/
theorem IsProjectiveRep.pi {ι : Type*} {Vᵢ : ι → Type*} [∀ i, AddCommMonoid (Vᵢ i)]
    [∀ i, Module k (Vᵢ i)] {ρᵢ : ∀ i, G → Vᵢ i ≃ₗ[k] Vᵢ i} [IsFactorSet α]
    (h : ∀ i, IsProjectiveRep (ρᵢ i) α) :
    IsProjectiveRep (fun g ↦ LinearEquiv.piCongrRight fun i ↦ ρᵢ i g) α where
  isFactorSet := inferInstance
  map_one := by ext x i; simp [(h i).map_one, LinearEquiv.one_eq_refl]
  mul_apply g₁ g₂ x := by ext i; exact (h i).mul_apply g₁ g₂ (x i)

/-- External direct sum `⨁ i, Vᵢ i` of projective representations sharing a normalized factor set
`α`, constructed via `DFinsupp.mapRange.linearEquiv` without `[DecidableEq ι]`. -/
theorem IsProjectiveRep.directSum {ι : Type*} {Vᵢ : ι → Type*} [∀ i, AddCommMonoid (Vᵢ i)]
    [∀ i, Module k (Vᵢ i)] {ρᵢ : ∀ i, G → Vᵢ i ≃ₗ[k] Vᵢ i} [IsFactorSet α]
    (h : ∀ i, IsProjectiveRep (ρᵢ i) α) : IsProjectiveRep (V := ⨁ i, Vᵢ i)
      (fun g ↦ (DFinsupp.mapRange.linearEquiv fun i ↦ ρᵢ i g : (⨁ i, Vᵢ i) ≃ₗ[k] ⨁ i, Vᵢ i))
      α where
  isFactorSet := inferInstance
  map_one := LinearEquiv.ext fun x ↦ DFinsupp.ext fun i ↦ by
    change ρᵢ i 1 (x i) = x i; simp [(h i).map_one, LinearEquiv.one_eq_refl]
  mul_apply g₁ g₂ x := DFinsupp.ext fun i ↦ (h i).mul_apply g₁ g₂ (x i)

end ProdPiDirectSum

section Dual

variable {k G V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- Contragredient (dual) projective lift on `Module.Dual k V`, acting via `(ρ g).symm`. -/
def dualProjectiveRep (ρ : G → V ≃ₗ[k] V) (g : G) : Module.Dual k V ≃ₗ[k] Module.Dual k V :=
  ((ρ g).symm).dualMap

/-- Definitional unfolding of `dualProjectiveRep`. -/
theorem dualProjectiveRep_def (ρ : G → V ≃ₗ[k] V) (g : G) :
    dualProjectiveRep ρ g = ((ρ g).symm).dualMap := (rfl)

/-- Pointwise evaluation of `dualProjectiveRep ρ g` on `φ : Module.Dual k V` and `v : V`. -/
@[simp, grind =] theorem dualProjectiveRep_apply (ρ : G → V ≃ₗ[k] V) (g : G)
    (φ : Module.Dual k V) (v : V) : dualProjectiveRep ρ g φ v = φ ((ρ g).symm v) := (rfl)

/-- Contragredient dual of a projective representation of a monoid `G`: its factor set is `α⁻¹`. -/
theorem IsProjectiveRep.dual [Monoid G] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}
    (hρ : IsProjectiveRep ρ α) : IsProjectiveRep (dualProjectiveRep ρ) α⁻¹ where
  isFactorSet := let := hρ.isFactorSet; inferInstance
  map_one := by ext φ v; simp [hρ.map_one, LinearEquiv.one_eq_refl]
  mul_apply g₁ g₂ φ := by
    ext v
    have hsymm : (ρ (g₁ * g₂)).symm v = (α g₁ g₂ : k) • (ρ g₂).symm ((ρ g₁).symm v) := by
      rw [LinearEquiv.symm_apply_eq, map_smul, ← hρ.mul_apply]; simp
    simp [hsymm]

end Dual

section DualCohomology

attribute [local instance] trivialMulDistribMulAction

variable {k G : Type} [CommSemiring k] [Group G] {V : Type*} [AddCommMonoid V] [Module k V]

private theorem factorSet_cohomologyClass_inv {α β : FactorSet G kˣ} (h : ∀ p, β p = (α p)⁻¹) :
    β.cohomologyClass = -α.cohomologyClass := by
  rw [← zero_sub, ← FactorSet.cohomologyClass_trivial (G := G) (M := kˣ),
    FactorSet.cohomologyClass_def, FactorSet.cohomologyClass_def, FactorSet.cohomologyClass_def,
    ← map_sub]
  refine congrArg _ (Subtype.ext ?_)
  rw [Submodule.coe_sub, groupCohomology.cocycles₂.val_eq_coe,
    groupCohomology.cocycles₂.val_eq_coe, groupCohomology.cocycles₂.val_eq_coe,
    FactorSet.coe_toCocycles₂, FactorSet.coe_toCocycles₂_sub]
  funext p; simp [h p]

/-- The Schur-multiplier cohomology class of the contragredient dual projective representation is
the negation of the original class in `schurMultiplier k G`. -/
theorem IsProjectiveRep.cohomologyClass_dual {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}
    (hρ : IsProjectiveRep ρ α) : hρ.dual.cohomologyClass = -hρ.cohomologyClass :=
  hρ.dual.cohomologyClass_def.trans <|
    (factorSet_cohomologyClass_inv (α := hρ.factorSet) fun _ ↦ by simp).trans
      (congrArg Neg.neg hρ.cohomologyClass_def.symm)

end DualCohomology

/-! ### 2. Invariant Submodules, Complete Lattice, Twisted Module Dictionary, and Quotients -/

section SubmoduleBasic

variable {k G V : Type*} [Semiring k] [AddCommMonoid V] [Module k V] {ρ : G → V ≃ₗ[k] V}

/-- A submodule `W` of `V` is **invariant** under `ρ : G → V ≃ₗ[k] V` if `ρ g w ∈ W` for all
`g : G` and `w ∈ W`. -/
def IsProjectiveSubmodule (ρ : G → V ≃ₗ[k] V) (W : Submodule k V) : Prop :=
  ∀ g : G, ∀ w ∈ W, ρ g w ∈ W

/-- Definitional unfolding of `IsProjectiveSubmodule`. -/
theorem isProjectiveSubmodule_def (ρ : G → V ≃ₗ[k] V) (W : Submodule k V) :
    IsProjectiveSubmodule ρ W = ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := (rfl)

/-- Pointwise membership characterization of `IsProjectiveSubmodule ρ W`. -/
@[grind =] theorem isProjectiveSubmodule_iff {W : Submodule k V} :
    IsProjectiveSubmodule ρ W ↔ ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := Iff.rfl

private theorem isProjectiveSubmodule_iff_map_le {W : Submodule k V} :
    IsProjectiveSubmodule ρ W ↔ ∀ g : G, W.map (ρ g : V →ₗ[k] V) ≤ W :=
  ⟨fun h g _ hw ↦ let ⟨w, hwW, hwx⟩ := Submodule.mem_map.mp hw; hwx ▸ h g w hwW,
   fun h g w hw ↦ h g (Submodule.mem_map.mpr ⟨w, hw, rfl⟩)⟩

/-- The zero submodule `⊥` is invariant under every lift `ρ`. -/
@[simp] theorem isProjectiveSubmodule_bot (ρ : G → V ≃ₗ[k] V) :
    IsProjectiveSubmodule ρ (⊥ : Submodule k V) := by
  intro g w hw; rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero]

/-- The whole module `⊤` is invariant under every lift `ρ`. -/
@[simp] theorem isProjectiveSubmodule_top (ρ : G → V ≃ₗ[k] V) :
    IsProjectiveSubmodule ρ (⊤ : Submodule k V) := fun _ _ _ ↦ Submodule.mem_top

/-- Binary supremum of `ρ`-invariant submodules is `ρ`-invariant. -/
theorem IsProjectiveSubmodule.sup {W₁ W₂ : Submodule k V}
    (h₁ : IsProjectiveSubmodule ρ W₁) (h₂ : IsProjectiveSubmodule ρ W₂) :
    IsProjectiveSubmodule ρ (W₁ ⊔ W₂) := by
  rw [isProjectiveSubmodule_iff_map_le] at h₁ h₂ ⊢
  intro g; rw [Submodule.map_sup]; exact sup_le_sup (h₁ g) (h₂ g)

/-- Binary infimum of `ρ`-invariant submodules is `ρ`-invariant. -/
theorem IsProjectiveSubmodule.inf {W₁ W₂ : Submodule k V}
    (h₁ : IsProjectiveSubmodule ρ W₁) (h₂ : IsProjectiveSubmodule ρ W₂) :
    IsProjectiveSubmodule ρ (W₁ ⊓ W₂) := fun g w hw ↦ ⟨h₁ g w hw.1, h₂ g w hw.2⟩

/-- Indexed supremum `⨆ i, W i` of `ρ`-invariant submodules is `ρ`-invariant. -/
theorem isProjectiveSubmodule_iSup {ι : Sort*} {W : ι → Submodule k V}
    (h : ∀ i, IsProjectiveSubmodule ρ (W i)) : IsProjectiveSubmodule ρ (⨆ i, W i) := by
  rw [isProjectiveSubmodule_iff_map_le]; intro g; rw [Submodule.map_iSup]
  exact iSup_mono fun i ↦ (isProjectiveSubmodule_iff_map_le.mp (h i)) g

/-- Indexed infimum `⨅ i, W i` of `ρ`-invariant submodules is `ρ`-invariant. -/
theorem isProjectiveSubmodule_iInf {ι : Sort*} {W : ι → Submodule k V}
    (h : ∀ i, IsProjectiveSubmodule ρ (W i)) : IsProjectiveSubmodule ρ (⨅ i, W i) := by
  intro g w hw; rw [Submodule.mem_iInf] at hw ⊢; exact fun i ↦ h i g w (hw i)

/-- Set supremum `sSup S` of `ρ`-invariant submodules is `ρ`-invariant. -/
theorem isProjectiveSubmodule_sSup {S : Set (Submodule k V)}
    (h : ∀ W ∈ S, IsProjectiveSubmodule ρ W) : IsProjectiveSubmodule ρ (sSup S) := by
  rw [sSup_eq_iSup]; exact isProjectiveSubmodule_iSup fun W ↦ isProjectiveSubmodule_iSup (h W)

/-- Set infimum `sInf S` of `ρ`-invariant submodules is `ρ`-invariant. -/
theorem isProjectiveSubmodule_sInf {S : Set (Submodule k V)}
    (h : ∀ W ∈ S, IsProjectiveSubmodule ρ W) : IsProjectiveSubmodule ρ (sInf S) := by
  rw [sInf_eq_iInf]; exact isProjectiveSubmodule_iInf fun W ↦ isProjectiveSubmodule_iInf (h W)

/-- Complete lattice structure on `{W : Submodule k V // IsProjectiveSubmodule ρ W}`, ordered by
inclusion. -/
instance instCompleteLatticeIsProjectiveSubmodule (ρ : G → V ≃ₗ[k] V) :
    CompleteLattice {W : Submodule k V // IsProjectiveSubmodule ρ W} where
  le := (· ≤ ·); lt := (· < ·); le_refl := le_refl; le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge; le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  sup W₁ W₂ := ⟨W₁.val ⊔ W₂.val, W₁.property.sup W₂.property⟩
  le_sup_left _ _ := le_sup_left (α := Submodule k V)
  le_sup_right _ _ := le_sup_right (α := Submodule k V)
  sup_le _ _ _ := sup_le (α := Submodule k V)
  inf W₁ W₂ := ⟨W₁.val ⊓ W₂.val, W₁.property.inf W₂.property⟩
  inf_le_left _ _ := inf_le_left (α := Submodule k V)
  inf_le_right _ _ := inf_le_right (α := Submodule k V)
  le_inf _ _ _ := le_inf (α := Submodule k V)
  sSup S := ⟨sSup (Subtype.val '' S), isProjectiveSubmodule_sSup fun _ ⟨W, _, hW⟩ ↦ hW ▸ W.property⟩
  isLUB_sSup _ := ⟨fun W hW ↦ le_sSup (α := Submodule k V) ⟨W, hW, rfl⟩,
    fun _ hU ↦ sSup_le (α := Submodule k V) fun _ ⟨_, hW, hval⟩ ↦ hval ▸ hU hW⟩
  sInf S := ⟨sInf (Subtype.val '' S), isProjectiveSubmodule_sInf fun _ ⟨W, _, hW⟩ ↦ hW ▸ W.property⟩
  isGLB_sInf _ := ⟨fun W hW ↦ sInf_le (α := Submodule k V) ⟨W, hW, rfl⟩,
    fun _ hU ↦ le_sInf (α := Submodule k V) fun _ ⟨_, hW, hval⟩ ↦ hval ▸ hU hW⟩
  top := ⟨⊤, isProjectiveSubmodule_top ρ⟩; le_top _ := le_top (α := Submodule k V)
  bot := ⟨⊥, isProjectiveSubmodule_bot ρ⟩; bot_le _ := bot_le (α := Submodule k V)

/-- Coercion of `⊥` in `{W : Submodule k V // IsProjectiveSubmodule ρ W}` to `Submodule k V`. -/
@[simp] theorem IsProjectiveSubmodule.coe_bot (ρ : G → V ≃ₗ[k] V) :
    ((⊥ : {W : Submodule k V // IsProjectiveSubmodule ρ W}) : Submodule k V) = ⊥ := (rfl)

/-- Coercion of `⊤` in `{W : Submodule k V // IsProjectiveSubmodule ρ W}` to `Submodule k V`. -/
@[simp] theorem IsProjectiveSubmodule.coe_top (ρ : G → V ≃ₗ[k] V) :
    ((⊤ : {W : Submodule k V // IsProjectiveSubmodule ρ W}) : Submodule k V) = ⊤ := (rfl)

/-- Coercion of `W₁ ⊔ W₂` in `{W : Submodule k V // IsProjectiveSubmodule ρ W}`. -/
@[simp] theorem IsProjectiveSubmodule.coe_sup
    (W₁ W₂ : {W : Submodule k V // IsProjectiveSubmodule ρ W}) :
    ((W₁ ⊔ W₂ : {W // IsProjectiveSubmodule ρ W}) : Submodule k V) = W₁.val ⊔ W₂.val := (rfl)

/-- Coercion of `W₁ ⊓ W₂` in `{W : Submodule k V // IsProjectiveSubmodule ρ W}`. -/
@[simp] theorem IsProjectiveSubmodule.coe_inf
    (W₁ W₂ : {W : Submodule k V // IsProjectiveSubmodule ρ W}) :
    ((W₁ ⊓ W₂ : {W // IsProjectiveSubmodule ρ W}) : Submodule k V) = W₁.val ⊓ W₂.val := (rfl)

/-- Coercion of `sSup S` in `{W : Submodule k V // IsProjectiveSubmodule ρ W}`. -/
@[simp] theorem IsProjectiveSubmodule.coe_sSup
    (S : Set {W : Submodule k V // IsProjectiveSubmodule ρ W}) :
    ((sSup S : {W // IsProjectiveSubmodule ρ W}) : Submodule k V) = sSup (Subtype.val '' S) := (rfl)

/-- Coercion of `sInf S` in `{W : Submodule k V // IsProjectiveSubmodule ρ W}`. -/
@[simp] theorem IsProjectiveSubmodule.coe_sInf
    (S : Set {W : Submodule k V // IsProjectiveSubmodule ρ W}) :
    ((sInf S : {W // IsProjectiveSubmodule ρ W}) : Submodule k V) = sInf (Subtype.val '' S) := (rfl)

/-- Coercion of `⨆ i, W i` in `{W : Submodule k V // IsProjectiveSubmodule ρ W}`. -/
@[simp] theorem IsProjectiveSubmodule.coe_iSup {ι : Sort*}
    (W : ι → {W : Submodule k V // IsProjectiveSubmodule ρ W}) :
    ((⨆ i, W i : {W // IsProjectiveSubmodule ρ W}) : Submodule k V) = ⨆ i, (W i).val := by
  rw [iSup, coe_sSup, ← Set.range_comp]; rfl

/-- Coercion of `⨅ i, W i` in `{W : Submodule k V // IsProjectiveSubmodule ρ W}`. -/
@[simp] theorem IsProjectiveSubmodule.coe_iInf {ι : Sort*}
    (W : ι → {W : Submodule k V // IsProjectiveSubmodule ρ W}) :
    ((⨅ i, W i : {W // IsProjectiveSubmodule ρ W}) : Submodule k V) = ⨅ i, (W i).val := by
  rw [iInf, coe_sInf, ← Set.range_comp]; rfl

end SubmoduleBasic

section SubmoduleCommSemiring

variable {k G V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- Rescaling a lift by units `c : G → kˣ` does not alter its invariant submodules. -/
@[simp] theorem isProjectiveSubmodule_rescale_iff (ρ : G → V ≃ₗ[k] V) (c : G → kˣ)
    (W : Submodule k V) :
    IsProjectiveSubmodule (fun g ↦ (ρ g).trans (LinearEquiv.smulOfUnit (c g))) W ↔
      IsProjectiveSubmodule ρ W :=
  ⟨fun h g w hw ↦ by
     simpa [LinearEquiv.smulOfUnit_apply, smul_smul, ← Units.val_mul] using
       W.smul_mem (((c g)⁻¹ : kˣ) : k) (h g w hw),
   fun h g w hw ↦ by simpa [LinearEquiv.smulOfUnit_apply] using W.smul_mem (c g : k) (h g w hw)⟩

section TwistedModule

variable [Monoid G] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- Invariance of `W` under `ρ` is equivalent to invariance under `hρ.toAlgHom` on `k_α[G]`. -/
theorem IsProjectiveRep.forall_toAlgHom_mem_iff (hρ : IsProjectiveRep ρ α) {W : Submodule k V} :
    (let := hρ.isFactorSet; ∀ a : twistedMonoidAlgebra k G α, ∀ w ∈ W, hρ.toAlgHom a w ∈ W) ↔
      IsProjectiveSubmodule ρ W := by
  let := hρ.isFactorSet
  refine ⟨fun h g w hw ↦ by simpa [hρ.toAlgHom_of] using h (TwistedMonoidAlgebra.of g) w hw,
    fun h a w hw ↦ ?_⟩
  rw [← (TwistedMonoidAlgebra.basis k G α).linearCombination_repr a,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine W.sum_mem fun g _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, TwistedMonoidAlgebra.basis_apply, hρ.toAlgHom_of]
  exact W.smul_mem _ (h g w hw)

/-- Left `twistedMonoidAlgebra k G α`-module structure on `V` attached to `hρ : IsProjectiveRep ρ α`
via `Module.compHom V hρ.toAlgHom.toRingHom`. -/
@[instance_reducible] noncomputable def IsProjectiveRep.toTwistedModule (hρ : IsProjectiveRep ρ α) :
    let := hρ.isFactorSet; Module (twistedMonoidAlgebra k G α) V :=
  let := hρ.isFactorSet; Module.compHom V hρ.toAlgHom.toRingHom

/-- Definitional unfolding of `IsProjectiveRep.toTwistedModule`. -/
theorem IsProjectiveRep.toTwistedModule_def (hρ : IsProjectiveRep ρ α) : let := hρ.isFactorSet
    hρ.toTwistedModule = Module.compHom V hρ.toAlgHom.toRingHom := (rfl)

/-- Scalar multiplication under `hρ.toTwistedModule` acts via `hρ.toAlgHom`. -/
@[simp] theorem IsProjectiveRep.toTwistedModule_smul (hρ : IsProjectiveRep ρ α) :
    let := hρ.isFactorSet; let := hρ.toTwistedModule
    ∀ (a : twistedMonoidAlgebra k G α) (v : V), a • v = hρ.toAlgHom a v := fun _ _ ↦ rfl

/-- Carrier-preserving order isomorphism between `twistedMonoidAlgebra k G α`-submodules of `V`
(equipped with `hρ.toTwistedModule`) and `ρ`-invariant `k`-submodules of `V`. -/
noncomputable def IsProjectiveRep.twistedSubmoduleOrderIso (hρ : IsProjectiveRep ρ α) :
    let := hρ.isFactorSet; (@Submodule (twistedMonoidAlgebra k G α) V _ _ hρ.toTwistedModule) ≃o
      {W : Submodule k V // IsProjectiveSubmodule ρ W} :=
  let := hρ.isFactorSet; let := hρ.toTwistedModule
  { toFun M := ⟨{ toAddSubmonoid := M.toAddSubmonoid
                  smul_mem' r _ hx := by
                    have hmem := M.smul_mem (algebraMap k (twistedMonoidAlgebra k G α) r) hx
                    rwa [hρ.toTwistedModule_smul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
                      LinearMap.smul_apply, one_apply_eq_self] at hmem },
      hρ.forall_toAlgHom_mem_iff.mp fun a _ hw ↦ M.smul_mem a hw⟩
    invFun W := { toAddSubmonoid := W.val.toAddSubmonoid
                  smul_mem' a w hw := hρ.forall_toAlgHom_mem_iff.mpr W.property a w hw }
    left_inv _ := SetLike.ext fun _ ↦ Iff.rfl
    right_inv _ := Subtype.ext (SetLike.ext fun _ ↦ Iff.rfl)
    map_rel_iff' := Iff.rfl }

/-- Membership in `hρ.twistedSubmoduleOrderIso M` coincides with membership in `M`. -/
@[simp] theorem IsProjectiveRep.mem_twistedSubmoduleOrderIso_apply (hρ : IsProjectiveRep ρ α) :
    let := hρ.isFactorSet
    ∀ (M : @Submodule (twistedMonoidAlgebra k G α) V _ _ hρ.toTwistedModule) (v : V),
      v ∈ (hρ.twistedSubmoduleOrderIso M : Submodule k V) ↔ v ∈ M := fun _ _ ↦ Iff.rfl

/-- Carrier set of `hρ.twistedSubmoduleOrderIso M`. -/
@[simp] theorem IsProjectiveRep.coe_twistedSubmoduleOrderIso_apply (hρ : IsProjectiveRep ρ α) :
    let := hρ.isFactorSet; ∀ M : @Submodule (twistedMonoidAlgebra k G α) V _ _ hρ.toTwistedModule,
      ((hρ.twistedSubmoduleOrderIso M : Submodule k V) : Set V) = (M : Set V) := fun _ ↦ rfl

/-- Membership in `hρ.twistedSubmoduleOrderIso.symm W` coincides with membership in `W`. -/
@[simp] theorem IsProjectiveRep.mem_twistedSubmoduleOrderIso_symm_apply (hρ : IsProjectiveRep ρ α)
    (W : {W : Submodule k V // IsProjectiveSubmodule ρ W}) (v : V) : let := hρ.isFactorSet
    v ∈ hρ.twistedSubmoduleOrderIso.symm W ↔ v ∈ (W : Submodule k V) := Iff.rfl

/-- Carrier set of `hρ.twistedSubmoduleOrderIso.symm W`. -/
@[simp] theorem IsProjectiveRep.coe_twistedSubmoduleOrderIso_symm_apply (hρ : IsProjectiveRep ρ α)
    (W : {W : Submodule k V // IsProjectiveSubmodule ρ W}) : let := hρ.isFactorSet
    (hρ.twistedSubmoduleOrderIso.symm W : Set V) = ((W : Submodule k V) : Set V) := (rfl)

end TwistedModule

end SubmoduleCommSemiring

section Subrep

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ} {W : Submodule k V}

/-- For a projective representation of a group `G`, any `ρ`-invariant submodule `W` is closed under
`(ρ g).symm`. -/
theorem IsProjectiveSubmodule.symm_mem (hW : IsProjectiveSubmodule ρ W)
    (hρ : IsProjectiveRep ρ α) (g : G) {w : V} (hw : w ∈ W) : (ρ g).symm w ∈ W := by
  rw [hρ.symm_apply]; exact W.smul_mem _ (hW g⁻¹ w hw)

/-- For a projective representation of a group `G`, `ρ g x ∈ W ↔ x ∈ W`. -/
theorem IsProjectiveSubmodule.apply_mem_iff (hW : IsProjectiveSubmodule ρ W)
    (hρ : IsProjectiveRep ρ α) (g : G) {x : V} : ρ g x ∈ W ↔ x ∈ W :=
  ⟨fun hx ↦ by simpa using hW.symm_mem hρ g hx, fun hx ↦ hW g x hx⟩

/-- For a projective representation of a group `G`, each `ρ g` maps `W` onto itself. -/
theorem IsProjectiveSubmodule.map_eq_self (hW : IsProjectiveSubmodule ρ W)
    (hρ : IsProjectiveRep ρ α) (g : G) : W.map (ρ g : V →ₗ[k] V) = W :=
  le_antisymm ((isProjectiveSubmodule_iff_map_le.mp hW) g) fun w hw ↦
    Submodule.mem_map.mpr ⟨(ρ g).symm w, hW.symm_mem hρ g hw, (ρ g).apply_symm_apply w⟩

/-- **Induced projective subrepresentation** on an invariant submodule `W` for a group `G`. -/
def projectiveSubrep (hρ : IsProjectiveRep ρ α) (hW : IsProjectiveSubmodule ρ W) (g : G) :
    W ≃ₗ[k] W where
  toLinearMap := (ρ g : V →ₗ[k] V).restrict (isProjectiveSubmodule_iff.mp hW g)
  invFun w := ⟨(ρ g).symm w, hW.symm_mem hρ g w.property⟩
  left_inv w := Subtype.ext ((ρ g).symm_apply_apply w)
  right_inv w := Subtype.ext ((ρ g).apply_symm_apply w)

/-- Underlying linear map of `projectiveSubrep hρ hW g`. -/
theorem projectiveSubrep_def (hρ : IsProjectiveRep ρ α) (hW : IsProjectiveSubmodule ρ W) (g : G) :
    (projectiveSubrep hρ hW g).toLinearMap =
      (ρ g : V →ₗ[k] V).restrict (isProjectiveSubmodule_iff.mp hW g) := (rfl)

/-- Coercion to `V` of `projectiveSubrep hρ hW g w`. -/
@[simp, grind =] theorem coe_projectiveSubrep_apply (hρ : IsProjectiveRep ρ α)
    (hW : IsProjectiveSubmodule ρ W) (g : G) (w : W) :
    (projectiveSubrep hρ hW g w : V) = ρ g w := (rfl)

/-- Coercion to `V` of `(projectiveSubrep hρ hW g).symm w`. -/
@[simp, grind =] theorem coe_projectiveSubrep_symm_apply (hρ : IsProjectiveRep ρ α)
    (hW : IsProjectiveSubmodule ρ W) (g : G) (w : W) :
    ((projectiveSubrep hρ hW g).symm w : V) = (ρ g).symm w := (rfl)

/-- Restricting a projective representation of a group `G` to an invariant submodule `W` produces a
projective representation on `W` with the same factor set `α`. -/
theorem IsProjectiveRep.subrep (hρ : IsProjectiveRep ρ α) (hW : IsProjectiveSubmodule ρ W) :
    IsProjectiveRep (projectiveSubrep hρ hW) α where
  isFactorSet := hρ.isFactorSet
  map_one := by ext w; simp [hρ.map_one, LinearEquiv.one_eq_refl]
  mul_apply g₁ g₂ w := by ext; simpa using hρ.mul_apply g₁ g₂ w

end Subrep

section Quotient

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ} {W : Submodule k V}

/-- **Induced quotient projective lift** on `V ⧸ W` for a group `G` and invariant submodule `W`. -/
def projectiveQuotient (hρ : IsProjectiveRep ρ α) (hW : IsProjectiveSubmodule ρ W) (g : G) :
    (V ⧸ W) ≃ₗ[k] (V ⧸ W) :=
  LinearEquiv.ofLinearMap
    (W.mapQ W (ρ g : V →ₗ[k] V) (fun w hw ↦ isProjectiveSubmodule_iff.mp hW g w hw))
    (W.mapQ W ((ρ g).symm : V →ₗ[k] V) (fun w hw ↦ hW.symm_mem hρ g hw))
    (by apply Submodule.linearMap_qext; ext v; simp)
    (by apply Submodule.linearMap_qext; ext v; simp)

/-- Underlying linear map of `projectiveQuotient hρ hW g`. -/
theorem projectiveQuotient_def (hρ : IsProjectiveRep ρ α) (hW : IsProjectiveSubmodule ρ W) (g : G) :
    (projectiveQuotient hρ hW g).toLinearMap =
      W.mapQ W (ρ g : V →ₗ[k] V) (fun w hw ↦ isProjectiveSubmodule_iff.mp hW g w hw) := (rfl)

/-- Action of `projectiveQuotient hρ hW g` on a quotient class `Submodule.Quotient.mk v`. -/
@[simp, grind =] theorem projectiveQuotient_mk (hρ : IsProjectiveRep ρ α)
    (hW : IsProjectiveSubmodule ρ W) (g : G) (v : V) :
    projectiveQuotient hρ hW g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v) := (rfl)

/-- Action of `(projectiveQuotient hρ hW g).symm` on `Submodule.Quotient.mk v`. -/
@[simp, grind =] theorem projectiveQuotient_symm_mk (hρ : IsProjectiveRep ρ α)
    (hW : IsProjectiveSubmodule ρ W) (g : G) (v : V) :
    (projectiveQuotient hρ hW g).symm (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((ρ g).symm v) := (rfl)

/-- Action of `projectiveQuotient hρ hW g` on `W.mkQ v`. -/
@[grind =] theorem projectiveQuotient_mkQ (hρ : IsProjectiveRep ρ α)
    (hW : IsProjectiveSubmodule ρ W) (g : G) (v : V) :
    projectiveQuotient hρ hW g (W.mkQ v) = W.mkQ (ρ g v) := (rfl)

/-- Action of `(projectiveQuotient hρ hW g).symm` on `W.mkQ v`. -/
@[grind =] theorem projectiveQuotient_symm_mkQ (hρ : IsProjectiveRep ρ α)
    (hW : IsProjectiveSubmodule ρ W) (g : G) (v : V) :
    (projectiveQuotient hρ hW g).symm (W.mkQ v) = W.mkQ ((ρ g).symm v) := (rfl)

/-- Passing to the quotient `V ⧸ W` by an invariant submodule `W` produces a projective
representation with the same factor set `α`. -/
theorem IsProjectiveRep.quotient (hρ : IsProjectiveRep ρ α) (hW : IsProjectiveSubmodule ρ W) :
    IsProjectiveRep (projectiveQuotient hρ hW) α where
  isFactorSet := hρ.isFactorSet
  map_one := by
    ext q; induction q using Submodule.Quotient.induction_on with | _ v =>
    simp [hρ.map_one, LinearEquiv.one_eq_refl]
  mul_apply g₁ g₂ q := by
    induction q using Submodule.Quotient.induction_on with | _ v =>
    rw [projectiveQuotient_mk, projectiveQuotient_mk, projectiveQuotient_mk, hρ.mul_apply,
      ← Submodule.Quotient.mk_smul]

end Quotient

/-! ### 3. Intertwiners, Endomorphism Algebra, Linear & Projective Equivalence, Irreducibility -/

section IntertwinersSemiring

variable {k G V₁ V₂ V₃ : Type*} [Semiring k] [AddCommMonoid V₁] [Module k V₁]
  [AddCommMonoid V₂] [Module k V₂] [AddCommMonoid V₃] [Module k V₃]
  {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂} {ρ₃ : G → V₃ ≃ₗ[k] V₃}

/-- A `k`-linear map `f : V₁ →ₗ[k] V₂` **intertwines** `ρ₁` and `ρ₂` if
`f (ρ₁ g x) = ρ₂ g (f x)` for all `g : G` and `x : V₁`. -/
def IsProjectiveIntertwining (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : G → V₂ ≃ₗ[k] V₂)
    (f : V₁ →ₗ[k] V₂) : Prop := ∀ (g : G) (x : V₁), f (ρ₁ g x) = ρ₂ g (f x)

/-- Definitional unfolding of `IsProjectiveIntertwining`. -/
theorem isProjectiveIntertwining_def (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : G → V₂ ≃ₗ[k] V₂)
    (f : V₁ →ₗ[k] V₂) :
    IsProjectiveIntertwining ρ₁ ρ₂ f = ∀ (g : G) (x : V₁), f (ρ₁ g x) = ρ₂ g (f x) := (rfl)

/-- Pointwise characterization of `IsProjectiveIntertwining ρ₁ ρ₂ f`. -/
@[grind =] theorem isProjectiveIntertwining_iff {f : V₁ →ₗ[k] V₂} :
    IsProjectiveIntertwining ρ₁ ρ₂ f ↔ ∀ (g : G) (x : V₁), f (ρ₁ g x) = ρ₂ g (f x) := Iff.rfl

/-- The identity linear map intertwines every lift `ρ₁` with itself. -/
@[simp] theorem isProjectiveIntertwining_id (ρ₁ : G → V₁ ≃ₗ[k] V₁) :
    IsProjectiveIntertwining ρ₁ ρ₁ LinearMap.id := fun _ _ ↦ rfl

/-- Composition of projective intertwining maps is intertwining. -/
theorem IsProjectiveIntertwining.comp {g : V₂ →ₗ[k] V₃} {f : V₁ →ₗ[k] V₂}
    (hg : IsProjectiveIntertwining ρ₂ ρ₃ g) (hf : IsProjectiveIntertwining ρ₁ ρ₂ f) :
    IsProjectiveIntertwining ρ₁ ρ₃ (g.comp f) :=
  fun s x ↦ by rw [LinearMap.comp_apply, hf s x, hg s (f x), LinearMap.comp_apply]

/-- The zero linear map intertwines any two lifts `ρ₁` and `ρ₂`. -/
@[simp] theorem isProjectiveIntertwining_zero (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : G → V₂ ≃ₗ[k] V₂) :
    IsProjectiveIntertwining ρ₁ ρ₂ 0 := fun _ _ ↦ by simp

/-- Sums of projective intertwining maps are intertwining. -/
theorem IsProjectiveIntertwining.add {f₁ f₂ : V₁ →ₗ[k] V₂}
    (h₁ : IsProjectiveIntertwining ρ₁ ρ₂ f₁) (h₂ : IsProjectiveIntertwining ρ₁ ρ₂ f₂) :
    IsProjectiveIntertwining ρ₁ ρ₂ (f₁ + f₂) := fun g x ↦ by simp [h₁ g x, h₂ g x]

/-- The kernel of an intertwining linear map is an invariant submodule of the source. -/
theorem IsProjectiveIntertwining.ker {f : V₁ →ₗ[k] V₂} (hf : IsProjectiveIntertwining ρ₁ ρ₂ f) :
    IsProjectiveSubmodule ρ₁ (LinearMap.ker f) := by
  intro g x hx; rw [LinearMap.mem_ker] at hx ⊢; rw [hf g x, hx, map_zero]

/-- The range of an intertwining linear map is an invariant submodule of the target. -/
theorem IsProjectiveIntertwining.range {f : V₁ →ₗ[k] V₂} (hf : IsProjectiveIntertwining ρ₁ ρ₂ f) :
    IsProjectiveSubmodule ρ₂ (LinearMap.range f) := by rintro g _ ⟨x, rfl⟩; exact ⟨ρ₁ g x, hf g x⟩

end IntertwinersSemiring

section IntertwinersRing

variable {k G V V₁ V₂ : Type*} [Ring k] [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂}

/-- Negation of a projective intertwining map is intertwining. -/
theorem IsProjectiveIntertwining.neg {f : V₁ →ₗ[k] V₂} (hf : IsProjectiveIntertwining ρ₁ ρ₂ f) :
    IsProjectiveIntertwining ρ₁ ρ₂ (-f) := fun g x ↦ by simp [hf g x]

/-- Difference of two projective intertwining maps is intertwining. -/
theorem IsProjectiveIntertwining.sub {f₁ f₂ : V₁ →ₗ[k] V₂}
    (h₁ : IsProjectiveIntertwining ρ₁ ρ₂ f₁) (h₂ : IsProjectiveIntertwining ρ₁ ρ₂ f₂) :
    IsProjectiveIntertwining ρ₁ ρ₂ (f₁ - f₂) := fun g x ↦ by simp [h₁ g x, h₂ g x]

/-- Subring of endomorphisms `Module.End k V` intertwining `ρ` with itself over a ring `k`. -/
def projectiveIntertwiningEndSubring (ρ : G → V ≃ₗ[k] V) : Subring (Module.End k V) where
  carrier := {f | IsProjectiveIntertwining ρ ρ f}
  one_mem' := isProjectiveIntertwining_id ρ; mul_mem' hf₁ hf₂ := hf₁.comp hf₂
  zero_mem' := isProjectiveIntertwining_zero ρ ρ; add_mem' hf₁ hf₂ := hf₁.add hf₂
  neg_mem' hf := hf.neg

/-- Carrier set of `projectiveIntertwiningEndSubring ρ`. -/
theorem projectiveIntertwiningEndSubring_def (ρ : G → V ≃ₗ[k] V) :
    (projectiveIntertwiningEndSubring ρ : Set (Module.End k V)) =
      {f | IsProjectiveIntertwining ρ ρ f} := (rfl)

/-- Membership in `projectiveIntertwiningEndSubring ρ` is `IsProjectiveIntertwining ρ ρ`. -/
@[simp, grind =] theorem mem_projectiveIntertwiningEndSubring {ρ : G → V ≃ₗ[k] V}
    {f : Module.End k V} :
    f ∈ projectiveIntertwiningEndSubring ρ ↔ IsProjectiveIntertwining ρ ρ f := Iff.rfl

end IntertwinersRing

section IntertwinersCommSemiring

variable {k G V V₁ V₂ : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
  {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂}

/-- Scalar multiples of a projective intertwining map are intertwining. -/
theorem IsProjectiveIntertwining.smul {f : V₁ →ₗ[k] V₂} (c : k)
    (hf : IsProjectiveIntertwining ρ₁ ρ₂ f) :
    IsProjectiveIntertwining ρ₁ ρ₂ (c • f) := fun g x ↦ by simp [hf g x]

/-- The `k`-submodule of linear maps `V₁ →ₗ[k] V₂` intertwining `ρ₁` and `ρ₂`. -/
def projectiveIntertwiningSubmodule (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : G → V₂ ≃ₗ[k] V₂) :
    Submodule k (V₁ →ₗ[k] V₂) where
  carrier := {f | IsProjectiveIntertwining ρ₁ ρ₂ f}
  zero_mem' := isProjectiveIntertwining_zero ρ₁ ρ₂
  add_mem' h₁ h₂ := h₁.add h₂; smul_mem' c _ hf := hf.smul c

/-- Carrier set of `projectiveIntertwiningSubmodule ρ₁ ρ₂`. -/
theorem projectiveIntertwiningSubmodule_def (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : G → V₂ ≃ₗ[k] V₂) :
    (projectiveIntertwiningSubmodule ρ₁ ρ₂ : Set (V₁ →ₗ[k] V₂)) =
      {f | IsProjectiveIntertwining ρ₁ ρ₂ f} := (rfl)

/-- Membership in `projectiveIntertwiningSubmodule ρ₁ ρ₂` is `IsProjectiveIntertwining ρ₁ ρ₂`. -/
@[simp, grind =] theorem mem_projectiveIntertwiningSubmodule {f : V₁ →ₗ[k] V₂} :
    f ∈ projectiveIntertwiningSubmodule ρ₁ ρ₂ ↔ IsProjectiveIntertwining ρ₁ ρ₂ f := Iff.rfl

/-- The `k`-subalgebra of endomorphisms `Module.End k V` intertwining `ρ` with itself. -/
def projectiveIntertwiningEndSubalgebra (ρ : G → V ≃ₗ[k] V) : Subalgebra k (Module.End k V) :=
  Submodule.toSubalgebra (projectiveIntertwiningSubmodule ρ ρ)
    (isProjectiveIntertwining_id ρ) fun _ _ hf₁ hf₂ ↦ hf₁.comp hf₂

/-- Carrier set of `projectiveIntertwiningEndSubalgebra ρ`. -/
theorem projectiveIntertwiningEndSubalgebra_def (ρ : G → V ≃ₗ[k] V) :
    (projectiveIntertwiningEndSubalgebra ρ : Set (Module.End k V)) =
      {f | IsProjectiveIntertwining ρ ρ f} := (rfl)

/-- Membership in `projectiveIntertwiningEndSubalgebra ρ` is `IsProjectiveIntertwining ρ ρ`. -/
@[simp, grind =] theorem mem_projectiveIntertwiningEndSubalgebra {ρ : G → V ≃ₗ[k] V}
    {f : Module.End k V} :
    f ∈ projectiveIntertwiningEndSubalgebra ρ ↔ IsProjectiveIntertwining ρ ρ f := Iff.rfl

end IntertwinersCommSemiring

section ProjectiveLinearEquiv

variable {k G V₁ V₂ V₃ : Type*} [Semiring k] [AddCommMonoid V₁] [Module k V₁]
  [AddCommMonoid V₂] [Module k V₂] [AddCommMonoid V₃] [Module k V₃]

/-- Bundled `k`-linear isomorphism intertwining two projective lifts `ρ₁` and `ρ₂` on the nose. -/
structure ProjectiveLinearEquiv (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : G → V₂ ≃ₗ[k] V₂)
    extends V₁ ≃ₗ[k] V₂ where
  /-- Pointwise equivariance with respect to `ρ₁` and `ρ₂`. -/
  map_apply' : ∀ (g : G) (x : V₁), toLinearEquiv (ρ₁ g x) = ρ₂ g (toLinearEquiv x)

namespace ProjectiveLinearEquiv

variable {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂} {ρ₃ : G → V₃ ≃ₗ[k] V₃}

/-- Injectivity of `ProjectiveLinearEquiv.toLinearEquiv`. -/
theorem toLinearEquiv_injective :
    Function.Injective (toLinearEquiv : ProjectiveLinearEquiv ρ₁ ρ₂ → V₁ ≃ₗ[k] V₂) := by
  rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h; congr

/-- `EquivLike` instance on `ProjectiveLinearEquiv ρ₁ ρ₂`. -/
instance instEquivLike : EquivLike (ProjectiveLinearEquiv ρ₁ ρ₂) V₁ V₂ where
  coe e := e.toLinearEquiv; inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv; right_inv e := e.toLinearEquiv.right_inv
  coe_injective' _ _ h _ := toLinearEquiv_injective (DFunLike.coe_injective h)

/-- `LinearEquivClass` instance on `ProjectiveLinearEquiv ρ₁ ρ₂`. -/
instance instLinearEquivClass : LinearEquivClass (ProjectiveLinearEquiv ρ₁ ρ₂) k V₁ V₂ where
  map_add e := map_add e.toLinearEquiv; map_smulₛₗ e := map_smulₛₗ e.toLinearEquiv

/-- Coercion from `ProjectiveLinearEquiv ρ₁ ρ₂` to `V₁ ≃ₗ[k] V₂`. -/
instance instCoeOutLinearEquiv : CoeOut (ProjectiveLinearEquiv ρ₁ ρ₂) (V₁ ≃ₗ[k] V₂) :=
  ⟨toLinearEquiv⟩

/-- Pointwise extensionality for `ProjectiveLinearEquiv`. -/
@[ext] theorem ext {e₁ e₂ : ProjectiveLinearEquiv ρ₁ ρ₂} (h : ∀ x : V₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercion of `e.toLinearEquiv` to a function coincides with `e`. -/
@[simp] theorem coe_toLinearEquiv (e : ProjectiveLinearEquiv ρ₁ ρ₂) : ⇑e.toLinearEquiv = e := (rfl)

/-- Coercion of `ProjectiveLinearEquiv.mk` to a function. -/
@[simp] theorem coe_mk (e : V₁ ≃ₗ[k] V₂) (h) : ⇑(⟨e, h⟩ : ProjectiveLinearEquiv ρ₁ ρ₂) = e := (rfl)

/-- Pointwise equivariance of `e : ProjectiveLinearEquiv ρ₁ ρ₂`. -/
theorem map_apply (e : ProjectiveLinearEquiv ρ₁ ρ₂) (g : G) (x : V₁) :
    e (ρ₁ g x) = ρ₂ g (e x) := e.map_apply' g x

/-- The underlying `k`-linear map of a `ProjectiveLinearEquiv` intertwines `ρ₁` and `ρ₂`. -/
theorem isProjectiveIntertwining_toLinearMap (e : ProjectiveLinearEquiv ρ₁ ρ₂) :
    IsProjectiveIntertwining ρ₁ ρ₂ e.toLinearEquiv.toLinearMap := e.map_apply

variable (ρ₁) in
/-- Identity `ProjectiveLinearEquiv` on `ρ₁`. -/
@[refl] def refl : ProjectiveLinearEquiv ρ₁ ρ₁ where
  toLinearEquiv := LinearEquiv.refl k V₁; map_apply' _ _ := rfl

/-- Evaluation of `ProjectiveLinearEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (x : V₁) : refl ρ₁ x = x := (rfl)

/-- Underlying `LinearEquiv` of `ProjectiveLinearEquiv.refl`. -/
@[simp] theorem toLinearEquiv_refl : (refl ρ₁).toLinearEquiv = LinearEquiv.refl k V₁ := (rfl)

/-- Inverse of a `ProjectiveLinearEquiv`. -/
@[symm] def symm (e : ProjectiveLinearEquiv ρ₁ ρ₂) : ProjectiveLinearEquiv ρ₂ ρ₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_apply' g y := e.toLinearEquiv.injective <| by
    simpa using (e.map_apply' g (e.toLinearEquiv.symm y)).symm

/-- Underlying `LinearEquiv` of `e.symm`. -/
@[simp] theorem toLinearEquiv_symm (e : ProjectiveLinearEquiv ρ₁ ρ₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := (rfl)

/-- Left inverse law for `ProjectiveLinearEquiv.symm`. -/
@[simp, grind =] theorem symm_apply_apply (e : ProjectiveLinearEquiv ρ₁ ρ₂) (x : V₁) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x

/-- Right inverse law for `ProjectiveLinearEquiv.symm`. -/
@[simp, grind =] theorem apply_symm_apply (e : ProjectiveLinearEquiv ρ₁ ρ₂) (y : V₂) :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

/-- Double symmetry of `ProjectiveLinearEquiv`. -/
@[simp] theorem symm_symm (e : ProjectiveLinearEquiv ρ₁ ρ₂) : e.symm.symm = e := (rfl)

/-- Composition of two `ProjectiveLinearEquiv`s. -/
@[trans] def trans (e₁₂ : ProjectiveLinearEquiv ρ₁ ρ₂) (e₂₃ : ProjectiveLinearEquiv ρ₂ ρ₃) :
    ProjectiveLinearEquiv ρ₁ ρ₃ where
  toLinearEquiv := e₁₂.toLinearEquiv.trans e₂₃.toLinearEquiv
  map_apply' g x := by
    change e₂₃ (e₁₂ (ρ₁ g x)) = ρ₃ g (e₂₃ (e₁₂ x)); rw [e₁₂.map_apply, e₂₃.map_apply]

/-- Evaluation of `ProjectiveLinearEquiv.trans`. -/
@[simp, grind =] theorem trans_apply (e₁₂ : ProjectiveLinearEquiv ρ₁ ρ₂)
    (e₂₃ : ProjectiveLinearEquiv ρ₂ ρ₃) (x : V₁) : e₁₂.trans e₂₃ x = e₂₃ (e₁₂ x) := (rfl)

/-- Underlying `LinearEquiv` of `ProjectiveLinearEquiv.trans`. -/
@[simp] theorem toLinearEquiv_trans (e₁₂ : ProjectiveLinearEquiv ρ₁ ρ₂)
    (e₂₃ : ProjectiveLinearEquiv ρ₂ ρ₃) :
    (e₁₂.trans e₂₃).toLinearEquiv = e₁₂.toLinearEquiv.trans e₂₃.toLinearEquiv := (rfl)

/-- Promote a bijective intertwining linear map to a `ProjectiveLinearEquiv`. -/
noncomputable def ofBijective (f : V₁ →ₗ[k] V₂) (hf : IsProjectiveIntertwining ρ₁ ρ₂ f)
    (hbij : Function.Bijective f) : ProjectiveLinearEquiv ρ₁ ρ₂ where
  toLinearEquiv := LinearEquiv.ofBijective f hbij; map_apply' g x := hf g x

/-- Evaluation of `ProjectiveLinearEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : V₁ →ₗ[k] V₂) (hf : IsProjectiveIntertwining ρ₁ ρ₂ f)
    (hbij : Function.Bijective f) (x : V₁) : ofBijective f hf hbij x = f x := (rfl)

end ProjectiveLinearEquiv

variable {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂} {ρ₃ : G → V₃ ≃ₗ[k] V₃}

/-- Existence of a bundled `ProjectiveLinearEquiv` between `ρ₁` and `ρ₂`. -/
def IsLinearlyProjectiveEquiv (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : G → V₂ ≃ₗ[k] V₂) : Prop :=
  Nonempty (ProjectiveLinearEquiv ρ₁ ρ₂)

/-- Definitional unfolding of `IsLinearlyProjectiveEquiv`. -/
theorem isLinearlyProjectiveEquiv_def (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : G → V₂ ≃ₗ[k] V₂) :
    IsLinearlyProjectiveEquiv ρ₁ ρ₂ = Nonempty (ProjectiveLinearEquiv ρ₁ ρ₂) := (rfl)

/-- Characterization of `IsLinearlyProjectiveEquiv ρ₁ ρ₂` via `Nonempty`. -/
@[simp, grind =] theorem isLinearlyProjectiveEquiv_iff :
    IsLinearlyProjectiveEquiv ρ₁ ρ₂ ↔ Nonempty (ProjectiveLinearEquiv ρ₁ ρ₂) := Iff.rfl

/-- Reflexivity of `IsLinearlyProjectiveEquiv`. -/
@[refl] theorem IsLinearlyProjectiveEquiv.refl (ρ₁ : G → V₁ ≃ₗ[k] V₁) :
    IsLinearlyProjectiveEquiv ρ₁ ρ₁ := ⟨ProjectiveLinearEquiv.refl ρ₁⟩

/-- Symmetry of `IsLinearlyProjectiveEquiv`. -/
@[symm] theorem IsLinearlyProjectiveEquiv.symm (h : IsLinearlyProjectiveEquiv ρ₁ ρ₂) :
    IsLinearlyProjectiveEquiv ρ₂ ρ₁ := let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `IsLinearlyProjectiveEquiv`. -/
@[trans] theorem IsLinearlyProjectiveEquiv.trans (h₁₂ : IsLinearlyProjectiveEquiv ρ₁ ρ₂)
    (h₂₃ : IsLinearlyProjectiveEquiv ρ₂ ρ₃) : IsLinearlyProjectiveEquiv ρ₁ ρ₃ :=
  let ⟨e₁₂⟩ := h₁₂; let ⟨e₂₃⟩ := h₂₃; ⟨e₁₂.trans e₂₃⟩

/-- `IsLinearlyProjectiveEquiv` is an equivalence relation on lifts on a fixed module `V₁`. -/
theorem IsLinearlyProjectiveEquiv.equivalence :
    Equivalence (IsLinearlyProjectiveEquiv (k := k) (G := G) (V₁ := V₁) (V₂ := V₁)) where
  refl := IsLinearlyProjectiveEquiv.refl; symm := IsLinearlyProjectiveEquiv.symm
  trans := IsLinearlyProjectiveEquiv.trans

end ProjectiveLinearEquiv

section FactorSetOfLinearEquiv

variable {k G V₁ V₂ : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V₁] [Module k V₁]
  [AddCommMonoid V₂] [Module k V₂] [FaithfulSMul kˣ V₂]
  {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂} {α₁ α₂ : G → G → kˣ}

/-- Linearly intertwined projective representations have identical factor sets whenever `kˣ` acts
faithfully on the target module. -/
theorem ProjectiveLinearEquiv.factorSet_eq (e : ProjectiveLinearEquiv ρ₁ ρ₂)
    (hρ₁ : IsProjectiveRep ρ₁ α₁) (hρ₂ : IsProjectiveRep ρ₂ α₂) : α₁ = α₂ := by
  funext g₁ g₂; refine FaithfulSMul.eq_of_smul_eq_smul fun y : V₂ ↦ ?_
  let x : V₁ := e.symm ((ρ₂ (g₁ * g₂)).symm y)
  have hy : ρ₂ (g₁ * g₂) (e x) = y := by simp [x]
  have h₁ : e (ρ₁ g₁ (ρ₁ g₂ x)) = (α₁ g₁ g₂ : k) • y := by
    rw [hρ₁.mul_apply, map_smul, e.map_apply, hy]
  have h₂ : e (ρ₁ g₁ (ρ₁ g₂ x)) = (α₂ g₁ g₂ : k) • y := by
    rw [e.map_apply, e.map_apply, hρ₂.mul_apply, hy]
  simp only [Units.smul_def]; exact h₁.symm.trans h₂

/-- Linearly equivalent projective representations share the same factor set whenever `kˣ` acts
faithfully on the target module. -/
theorem IsLinearlyProjectiveEquiv.factorSet_eq (h : IsLinearlyProjectiveEquiv ρ₁ ρ₂)
    (hρ₁ : IsProjectiveRep ρ₁ α₁) (hρ₂ : IsProjectiveRep ρ₂ α₂) : α₁ = α₂ :=
  let ⟨e⟩ := h; e.factorSet_eq hρ₁ hρ₂

end FactorSetOfLinearEquiv

section AreProjectivelyEquiv

variable {k G V₁ V₂ V₃ : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V₁] [Module k V₁]
  [AddCommMonoid V₂] [Module k V₂] [AddCommMonoid V₃] [Module k V₃]
  {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂} {ρ₃ : G → V₃ ≃ₗ[k] V₃}

/-- Two projective lifts `ρ₁` and `ρ₂` are **projectively equivalent** if there exist a linear
isomorphism `e : V₁ ≃ₗ[k] V₂` and normalized unit scalars `c : G → kˣ` (`c 1 = 1`) such that
`e (ρ₁ g x) = c g • ρ₂ g (e x)` for all `g` and `x`. -/
def AreProjectivelyEquiv (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : G → V₂ ≃ₗ[k] V₂) : Prop :=
  ∃ (e : V₁ ≃ₗ[k] V₂) (c : G → kˣ),
    c 1 = 1 ∧ ∀ (g : G) (x : V₁), e (ρ₁ g x) = (c g : k) • ρ₂ g (e x)

/-- Definitional unfolding of `AreProjectivelyEquiv`. -/
theorem areProjectivelyEquiv_def (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : G → V₂ ≃ₗ[k] V₂) :
    AreProjectivelyEquiv ρ₁ ρ₂ = ∃ (e : V₁ ≃ₗ[k] V₂) (c : G → kˣ),
      c 1 = 1 ∧ ∀ (g : G) (x : V₁), e (ρ₁ g x) = (c g : k) • ρ₂ g (e x) := (rfl)

/-- Explicit witness characterization of `AreProjectivelyEquiv ρ₁ ρ₂`. -/
@[grind =] theorem areProjectivelyEquiv_iff : AreProjectivelyEquiv ρ₁ ρ₂ ↔
    ∃ (e : V₁ ≃ₗ[k] V₂) (c : G → kˣ),
      c 1 = 1 ∧ ∀ (g : G) (x : V₁), e (ρ₁ g x) = (c g : k) • ρ₂ g (e x) := Iff.rfl

/-- Reflexivity of `AreProjectivelyEquiv`. -/
@[refl] theorem AreProjectivelyEquiv.refl (ρ₁ : G → V₁ ≃ₗ[k] V₁) : AreProjectivelyEquiv ρ₁ ρ₁ :=
  ⟨LinearEquiv.refl k V₁, 1, rfl, fun _ _ ↦ by simp⟩

/-- Symmetry of `AreProjectivelyEquiv`. -/
@[symm] theorem AreProjectivelyEquiv.symm (h : AreProjectivelyEquiv ρ₁ ρ₂) :
    AreProjectivelyEquiv ρ₂ ρ₁ := by
  rcases h with ⟨e, c, hc1, he⟩
  refine ⟨e.symm, c⁻¹, by simp [hc1], fun g y ↦ e.injective ?_⟩
  have hy := he g (e.symm y); rw [e.apply_symm_apply] at hy
  rw [map_smul, e.apply_symm_apply, hy, smul_smul, Pi.inv_apply, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul]

/-- Transitivity of `AreProjectivelyEquiv`. -/
@[trans] theorem AreProjectivelyEquiv.trans (h₁₂ : AreProjectivelyEquiv ρ₁ ρ₂)
    (h₂₃ : AreProjectivelyEquiv ρ₂ ρ₃) : AreProjectivelyEquiv ρ₁ ρ₃ := by
  rcases h₁₂ with ⟨e₁₂, c₁₂, hc₁₂, he₁₂⟩; rcases h₂₃ with ⟨e₂₃, c₂₃, hc₂₃, he₂₃⟩
  refine ⟨e₁₂.trans e₂₃, c₁₂ * c₂₃, by simp [hc₁₂, hc₂₃], fun g x ↦ ?_⟩
  simp [he₁₂ g x, he₂₃ g (e₁₂ x), smul_smul, Units.val_mul]

/-- `AreProjectivelyEquiv` is an equivalence relation on lifts on a fixed module `V₁`. -/
theorem AreProjectivelyEquiv.equivalence :
    Equivalence (AreProjectivelyEquiv (k := k) (G := G) (V₁ := V₁) (V₂ := V₁)) where
  refl := AreProjectivelyEquiv.refl; symm := AreProjectivelyEquiv.symm
  trans := AreProjectivelyEquiv.trans

/-- Linearly equivalent projective lifts are projectively equivalent (with unit scalar `1`). -/
theorem IsLinearlyProjectiveEquiv.areProjectivelyEquiv (h : IsLinearlyProjectiveEquiv ρ₁ ρ₂) :
    AreProjectivelyEquiv ρ₁ ρ₂ :=
  let ⟨e⟩ := h; ⟨e.toLinearEquiv, 1, rfl, fun g x ↦ by simp [e.map_apply]⟩

/-- Any projective lift is projectively equivalent to any normalized unit-scalar rescaling. -/
theorem IsProjectiveRep.areProjectivelyEquiv_rescale (c : G → kˣ) (hc : c 1 = 1) :
    AreProjectivelyEquiv (fun g ↦ (ρ₁ g).trans (LinearEquiv.smulOfUnit (c g))) ρ₁ :=
  ⟨LinearEquiv.refl k V₁, c, hc, fun _ _ ↦ by simp [LinearEquiv.smulOfUnit_apply]⟩

/-- `AreProjectivelyEquiv ρ₁ ρ₂` holds iff `ρ₁` is linearly equivalent to a normalized rescaling
of `ρ₂`. -/
theorem areProjectivelyEquiv_iff_exists_isLinearlyProjectiveEquiv_rescale :
    AreProjectivelyEquiv ρ₁ ρ₂ ↔ ∃ c : G → kˣ, c 1 = 1 ∧
      IsLinearlyProjectiveEquiv ρ₁ (fun g ↦ (ρ₂ g).trans (LinearEquiv.smulOfUnit (c g))) :=
  ⟨fun ⟨e, c, hc1, he⟩ ↦ ⟨c, hc1, ⟨⟨e, fun g x ↦ by
      simpa [LinearEquiv.smulOfUnit_apply] using he g x⟩⟩⟩,
   fun ⟨c, hc1, ⟨e⟩⟩ ↦ ⟨e.toLinearEquiv, c, hc1, fun g x ↦ by
      simpa [LinearEquiv.smulOfUnit_apply] using e.map_apply g x⟩⟩

end AreProjectivelyEquiv

section IrreducibilityCore

variable {k G V : Type*}

section Semiring

variable [Semiring k] [AddCommMonoid V] [Module k V] {ρ : G → V ≃ₗ[k] V}

/-- A projective lift `ρ : G → V ≃ₗ[k] V` is **irreducible** if `V` is nontrivial and the only
`ρ`-invariant submodules of `V` are `⊥` and `⊤`. -/
def IsIrreducibleProjectiveRep (ρ : G → V ≃ₗ[k] V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule k V, IsProjectiveSubmodule ρ W → W = ⊥ ∨ W = ⊤

/-- Definitional unfolding of `IsIrreducibleProjectiveRep`. -/
theorem isIrreducibleProjectiveRep_def (ρ : G → V ≃ₗ[k] V) : IsIrreducibleProjectiveRep ρ =
    (Nontrivial V ∧ ∀ W : Submodule k V, IsProjectiveSubmodule ρ W → W = ⊥ ∨ W = ⊤) := (rfl)

/-- Explicit characterization of `IsIrreducibleProjectiveRep ρ`. -/
@[grind =] theorem isIrreducibleProjectiveRep_iff : IsIrreducibleProjectiveRep ρ ↔
    Nontrivial V ∧ ∀ W : Submodule k V, IsProjectiveSubmodule ρ W → W = ⊥ ∨ W = ⊤ := Iff.rfl

/-- An irreducible projective lift acts on a nontrivial module. -/
theorem IsIrreducibleProjectiveRep.nontrivial (hρ : IsIrreducibleProjectiveRep ρ) : Nontrivial V :=
  hρ.1

/-- Every invariant submodule of an irreducible projective lift is `⊥` or `⊤`. -/
theorem IsIrreducibleProjectiveRep.eq_bot_or_eq_top (hρ : IsIrreducibleProjectiveRep ρ)
    {W : Submodule k V} (hW : IsProjectiveSubmodule ρ W) : W = ⊥ ∨ W = ⊤ := hρ.2 W hW

end Semiring

section CommSemiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- Rescaling a projective lift by units `c : G → kˣ` preserves irreducibility. -/
@[simp] theorem isIrreducibleProjectiveRep_rescale_iff (ρ : G → V ≃ₗ[k] V) (c : G → kˣ) :
    IsIrreducibleProjectiveRep (fun g ↦ (ρ g).trans (LinearEquiv.smulOfUnit (c g))) ↔
      IsIrreducibleProjectiveRep ρ := by
  simp only [isIrreducibleProjectiveRep_iff, isProjectiveSubmodule_rescale_iff]

end CommSemiring

end IrreducibilityCore

/-! ### 4. Domain-Authentic `[Nontrivial]` Separation Witnesses -/

section Witnesses

/-- The coordinate-swap projective lift of `Multiplicative (ZMod 2)` on `ℚ × ℚ`, sending `1` to
`1` and `Multiplicative.ofAdd 1` to `LinearEquiv.prodComm ℚ ℚ ℚ`. -/
def swapZModTwoRatProdRep (g : Multiplicative (ZMod 2)) : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
  if g = 1 then 1 else LinearEquiv.prodComm ℚ ℚ ℚ

/-- Definitional unfolding of `swapZModTwoRatProdRep`. -/
theorem swapZModTwoRatProdRep_def (g : Multiplicative (ZMod 2)) :
    swapZModTwoRatProdRep g = if g = 1 then 1 else LinearEquiv.prodComm ℚ ℚ ℚ := (rfl)

/-- At `1 : Multiplicative (ZMod 2)`, `swapZModTwoRatProdRep` is the identity automorphism. -/
@[simp, grind =] theorem swapZModTwoRatProdRep_one : swapZModTwoRatProdRep 1 = 1 := by
  simp [swapZModTwoRatProdRep_def]

/-- At `Multiplicative.ofAdd 1`, `swapZModTwoRatProdRep` swaps the coordinates of `ℚ × ℚ`. -/
@[simp, grind =] theorem swapZModTwoRatProdRep_ofAdd_one :
    swapZModTwoRatProdRep (Multiplicative.ofAdd 1) = LinearEquiv.prodComm ℚ ℚ ℚ := by
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  simp [swapZModTwoRatProdRep_def, hne]

/-- `swapZModTwoRatProdRep` is a projective representation of `Multiplicative (ZMod 2)` on `ℚ × ℚ`
with the trivial factor set `1`. -/
theorem isProjectiveRep_swapZModTwoRatProdRep : IsProjectiveRep swapZModTwoRatProdRep
    (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ) := by
  refine IsProjectiveRep.of_map_one_mul_apply swapZModTwoRatProdRep_one fun g₁ g₂ x ↦ ?_
  have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  rcases g₁.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
    rcases g₂.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
    ext <;> simp [hsq]

/-- Positive and negative `[Nontrivial]` witnesses for `IsProjectiveSubmodule` on `ℚ × ℚ` under
`Multiplicative (ZMod 2)`. -/
theorem exists_nontrivial_isProjectiveSubmodule_and_not :
    ∃ ρ : Multiplicative (ZMod 2) → ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)), Nontrivial (ℚ × ℚ) ∧
      IsProjectiveRep ρ (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ) ∧
      (∃ W : Submodule ℚ (ℚ × ℚ), W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsProjectiveSubmodule ρ W) ∧
      (∃ W : Submodule ℚ (ℚ × ℚ), ¬ IsProjectiveSubmodule ρ W) := by
  let diag : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ)
  let axis : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
  refine ⟨swapZModTwoRatProdRep, inferInstance, isProjectiveRep_swapZModTwoRatProdRep,
    ⟨diag, ?_, ?_, fun g x hx ↦ ?_⟩, ⟨axis, fun haxis ↦ ?_⟩⟩
  · intro hbot; have hmem : ((1 : ℚ), (1 : ℚ)) ∈ diag := by simp [diag]
    rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero (congrArg Prod.fst hmem)
  · intro htop; have hmem : ((1 : ℚ), (0 : ℚ)) ∈ diag := by rw [htop]; exact Submodule.mem_top
    simp [diag] at hmem
  · rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
    · simpa using hx
    · simpa [diag, sub_eq_zero, eq_comm] using hx
  · have hmem := haxis (Multiplicative.ofAdd 1) (1, 0) (by simp [axis])
    simp [axis] at hmem

/-- Positive and negative `[Nontrivial]` witnesses for `IsProjectiveIntertwining` on `ℚ × ℚ`
under `Multiplicative (ZMod 2)`. -/
theorem exists_nontrivial_isProjectiveIntertwining_and_not :
    ∃ ρ : Multiplicative (ZMod 2) → ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)), Nontrivial (ℚ × ℚ) ∧
      IsProjectiveRep ρ (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ) ∧
      (∃ f : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ), f ≠ 0 ∧ IsProjectiveIntertwining ρ ρ f) ∧
      (∃ f : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ), ¬ IsProjectiveIntertwining ρ ρ f) := by
  refine ⟨swapZModTwoRatProdRep, inferInstance, isProjectiveRep_swapZModTwoRatProdRep,
    ⟨LinearMap.id, ?_, isProjectiveIntertwining_id swapZModTwoRatProdRep⟩,
    ⟨(LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ), ?_⟩⟩
  · intro hid; have h10 := congrArg Prod.fst (DFunLike.congr_fun hid (1, 0)); simp at h10
  · intro hint
    have hfst := congrArg Prod.fst (hint (Multiplicative.ofAdd 1) (0, 1))
    simp at hfst

end Witnesses

end TauCeti
