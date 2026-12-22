module

public import PaperLib.GroupTheory.Finite.Fitting
public import PaperLib.GroupTheory.QuotientGroup.Butterfly
public import TauCeti.GroupTheory.CompositionSeries.Basic
public import TauCeti.GroupTheory.CompositionSeries.JordanHolder

import TauCeti.GroupTheory.DerivedCentralQuotient
import TauCeti.GroupTheory.Perm.FinThree.Alternating
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical

/-!
# Subnormal Composition Series and Jordan–Hölder Factor Multiplicities

Subnormal composition steps (`Subgroup.IsCompositionStep`, from
`TauCeti.GroupTheory.CompositionSeries.Basic`) and composition series in `Subgroup G` without
ambient finiteness: `JordanHolderLattice` on `Subgroup G`, the Jordan–Hölder theorem,
normal-extension splicing, factor multiplicities (`Group.compositionMultiplicity`) and short-exact
additivity, and solvability along a composition series via abelian and prime-order cyclic factors.

## Main declarations

* `Subgroup.isCompositionStep_iff`, `Subgroup.isCompositionStep_iff_maximal_normal`,
  `Subgroup.quotientInfMulEquivSupQuotientOfIsNormalStep`,
  `Subgroup.IsCompositionStep.quotientLeftMulEquivInfRight`,
  `Subgroup.IsCompositionStep.quotientRightMulEquivInfLeft`: composition steps and `MulEquiv`s.
* `Subgroup.instJordanHolderLattice`, `CompositionSeries.StepFactor`,
  `CompositionSeries.IsJordanHolderEquiv`, `JordanHolderLattice.Iso.subgroupStepMulEquiv`,
  `CompositionSeries.subgroup_jordan_holder`: `JordanHolderLattice` and Jordan–Hölder theorem.
* `Subgroup.IsCompositionSeries`, `Group.HasCompositionSeries`,
  `CompositionSeries.mapSubgroupMulEquiv`, `Group.hasCompositionSeries_of_finite`,
  `CompositionSeries.spliceNormal`: full-group series, transport, finite existence, and splicing.
* `CompositionSeries.factorMultiplicity`, `Group.compositionMultiplicity`,
  `Group.compositionMultiplicity_eq_add_of_normal`,
  `Subgroup.IsCompositionSeries.tfae_isSolvable`: multiplicities, additivity, and solvability.
* `Equiv.Perm.finThreeCompositionSeries`, `Group.hasCompositionSeries_alternatingGroup_fin_five`,
  `Group.not_hasCompositionSeries_multiplicative_int`: `S₃`, `A₅`, and `Multiplicative ℤ` witnesses
  (`alternatingGroup.not_isSolvable_fin_five` is re-exported from
  `PaperLib.GroupTheory.Finite.Fitting`).
-/

public section
open scoped Pointwise IsMulCommutative

/-! ### Subnormal composition steps and the second isomorphism theorem -/
namespace Subgroup
section CompositionStep
variable {G : Type*} [Group G] {H K H₁ H₂ : Subgroup G}

/-- Characterization of `Subgroup.IsCompositionStep` via `Subgroup.IsNormalStep`. -/
@[grind =] theorem isCompositionStep_iff : H.IsCompositionStep K ↔
    ∃ h : H.IsNormalStep K, have := h.normal_subgroupOf;
      IsSimpleGroup (K ⧸ H.subgroupOf K) :=
  ⟨fun h ↦ ⟨⟨h.lt.le, h.normal⟩, h.isSimpleGroup_quotient⟩,
   fun ⟨h, hS⟩ ↦
    { lt := lt_of_le_of_ne h.le fun hEq ↦ by
        subst hEq; have := h.normal_subgroupOf
        exact not_subsingleton _ (H.subgroupOf_self ▸ QuotientGroup.subsingleton_quotient_top)
      normal := h.normal_subgroupOf
      isSimpleGroup_quotient := hS }⟩

/-- Underlying normal step `H ⊴ K` of `H.IsCompositionStep K`. -/
theorem IsCompositionStep.isNormalStep (h : H.IsCompositionStep K) : H.IsNormalStep K :=
  ⟨h.lt.le, h.normal⟩

/-- Underlying inclusion `H ≤ K` of `H.IsCompositionStep K`. -/
theorem IsCompositionStep.le (h : H.IsCompositionStep K) : H ≤ K := h.lt.le

/-- Maximal proper normal-step characterization of `Subgroup.IsCompositionStep`. -/
theorem isCompositionStep_iff_maximal_normal : H.IsCompositionStep K ↔
    H < K ∧ H.IsNormalStep K ∧ ∀ L : Subgroup G, L.IsNormalStep K → H < L → L = K := by
  refine ⟨fun h ↦ ⟨h.lt, h.isNormalStep, fun L hLK hHL ↦ ?_⟩,
    fun ⟨hHK_lt, hHK, hmax⟩ ↦ ⟨hHK_lt, hHK.normal_subgroupOf, ?_⟩⟩
  · have := h.normal; have := h.isSimpleGroup_quotient
    let π := QuotientGroup.mk' (H.subgroupOf K)
    have := hLK.normal_subgroupOf.map π (QuotientGroup.mk'_surjective _)
    have hsup := sup_eq_right.mpr (subgroupOf_mono K hHL.le)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((L.subgroupOf K).map π) with hbot | htop
    · have hc : ((L.subgroupOf K).map π).comap π = π.ker := congrArg (comap π) hbot
      rw [QuotientGroup.comap_map_mk', hsup, QuotientGroup.ker_mk'] at hc
      exact (not_le_of_gt hHL fun x hx ↦
        mem_subgroupOf.mp (hc ▸ mem_subgroupOf.mpr hx : ⟨x, hLK.le hx⟩ ∈ H.subgroupOf K)).elim
    · have hc := congrArg (comap π) htop; rw [QuotientGroup.comap_map_mk', hsup, comap_top] at hc
      exact le_antisymm hLK.le fun x hx ↦ mem_subgroupOf.mp (hc.symm ▸ mem_top (⟨x, hx⟩ : K))
  · have := hHK.normal_subgroupOf
    have : Nontrivial (↥K ⧸ H.subgroupOf K) :=
      QuotientGroup.nontrivial_iff.mpr (by rw [Ne, subgroupOf_eq_top]; exact not_le_of_gt hHK_lt)
    refine ⟨fun Q hQ ↦ ?_⟩; let π := QuotientGroup.mk' (H.subgroupOf K)
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
    let M : Subgroup K := Q.comap π; let L : Subgroup G := M.map K.subtype
    have hHM : H.subgroupOf K ≤ M := QuotientGroup.le_comap_mk' (H.subgroupOf K) Q
    have hLsub : L.subgroupOf K = M := Subgroup.ext fun ⟨x, hx⟩ ↦
      ⟨fun ⟨y, hyM, hyx⟩ ↦ K.subtype_injective hyx ▸ hyM, fun hxM ↦ ⟨⟨x, hx⟩, hxM, rfl⟩⟩
    have hLK : L.IsNormalStep K :=
      ⟨by rintro _ ⟨y, _, rfl⟩; exact y.property, hLsub.symm ▸ hQ.comap π⟩
    have hHL : H ≤ L := fun x hx ↦ mem_map.mpr ⟨⟨x, hHK.le hx⟩, hHM (mem_subgroupOf.mpr hx), rfl⟩
    rw [← map_comap_eq_self_of_surjective hπ Q]; change M.map π = ⊥ ∨ M.map π = ⊤
    rcases eq_or_lt_of_le hHL with hEq | hHL_lt
    · rw [hLsub.symm.trans (congrArg (subgroupOf · K) hEq.symm), QuotientGroup.map_mk'_self]; simp
    · rw [show M = ⊤ by rw [← hLsub, hmax L hLK hHL_lt, K.subgroupOf_self],
        map_top_of_surjective π hπ]; exact Or.inr rfl

/-- If `H ⊴ H ⊔ K`, then `H ⊓ K ⊴ K`. -/
theorem isNormalStep_inf_right_of_isNormalStep_sup (h : H.IsNormalStep (H ⊔ K)) :
    (H ⊓ K).IsNormalStep K := ⟨inf_le_right, inf_subgroupOf_right H K ▸
      normal_subgroupOf_of_le_normalizer (le_sup_right.trans h.le_normalizer)⟩

/-- Second isomorphism `(K ⧸ (H ⊓ K).subgroupOf K) ≃* ((H ⊔ K) ⧸ H.subgroupOf (H ⊔ K))`. -/
@[expose] noncomputable def quotientInfMulEquivSupQuotientOfIsNormalStep
    (h : H.IsNormalStep (H ⊔ K)) :
    have := (isNormalStep_inf_right_of_isNormalStep_sup h).normal_subgroupOf
    have := h.normal_subgroupOf
    (↥K ⧸ (H ⊓ K).subgroupOf K) ≃* (↥(H ⊔ K) ⧸ H.subgroupOf (H ⊔ K)) :=
  have := (isNormalStep_inf_right_of_isNormalStep_sup h).normal_subgroupOf
  have := normal_subgroupOf_of_le_normalizer (le_sup_right.trans h.le_normalizer)
  have := normal_subgroupOf_sup_of_le_normalizer (le_sup_right.trans h.le_normalizer)
  have := h.normal_subgroupOf
  (QuotientGroup.quotientMulEquivOfEq (inf_subgroupOf_right H K)).trans <|
    (QuotientGroup.quotientInfEquivProdNormalizerQuotient K H
      (le_sup_right.trans h.le_normalizer)).trans
      (QuotientGroup.equivQuotientSubgroupOfOfEq rfl (sup_comm K H))

/-- Evaluation of `quotientInfMulEquivSupQuotientOfIsNormalStep` on cosets of `K`. -/
@[simp, grind =] theorem quotientInfMulEquivSupQuotientOfIsNormalStep_mk
    (h : H.IsNormalStep (H ⊔ K)) (x : K) :
    quotientInfMulEquivSupQuotientOfIsNormalStep h (QuotientGroup.mk x) =
      QuotientGroup.mk (inclusion le_sup_right x) := rfl

/-- Inverse evaluation of `quotientInfMulEquivSupQuotientOfIsNormalStep` on included elements of
`K`. -/
@[simp, grind =] theorem quotientInfMulEquivSupQuotientOfIsNormalStep_symm_mk_inclusion
    (h : H.IsNormalStep (H ⊔ K)) (x : K) :
    @MulEquiv.symm _ _ (@QuotientGroup.Quotient.group _ _ _
        (isNormalStep_inf_right_of_isNormalStep_sup h).normal_subgroupOf).toMul
      (@QuotientGroup.Quotient.group _ _ _ h.normal_subgroupOf).toMul
      (quotientInfMulEquivSupQuotientOfIsNormalStep h)
      (QuotientGroup.mk (inclusion le_sup_right x)) = QuotientGroup.mk x := by
  have := (isNormalStep_inf_right_of_isNormalStep_sup h).normal_subgroupOf
  have := h.normal_subgroupOf; exact (MulEquiv.symm_apply_eq _).mpr rfl

/-- Pointwise product `(H₁ : Set G) * H₂ = K` for distinct composition steps into `K`. -/
theorem IsCompositionStep.coe_mul_eq (h₁ : H₁.IsCompositionStep K) (h₂ : H₂.IsCompositionStep K)
    (hne : H₁ ≠ H₂) : (H₁ : Set G) * H₂ = K := by
  rw [← coe_sup_of_isNormalStep_left h₁.isNormalStep h₂.le,
    sup_eq_of_isCompositionStep_of_ne h₁ h₂ hne]

/-- Relative normality `(H₁ ⊓ H₂) ⊴ H₂` for distinct composition steps into `K`. -/
theorem IsCompositionStep.isNormalStep_inf_right (h₁ : H₁.IsCompositionStep K)
    (h₂ : H₂.IsCompositionStep K) (hne : H₁ ≠ H₂) : (H₁ ⊓ H₂).IsNormalStep H₂ :=
  isNormalStep_inf_right_of_isNormalStep_sup
    ((sup_eq_of_isCompositionStep_of_ne h₁ h₂ hne).symm ▸ h₁.isNormalStep)

/-- Relative normality `(H₁ ⊓ H₂) ⊴ H₁` for distinct composition steps into `K`. -/
theorem IsCompositionStep.isNormalStep_inf_left (h₁ : H₁.IsCompositionStep K)
    (h₂ : H₂.IsCompositionStep K) (hne : H₁ ≠ H₂) : (H₁ ⊓ H₂).IsNormalStep H₁ :=
  inf_comm H₁ H₂ ▸ h₂.isNormalStep_inf_right h₁ hne.symm

/-- Isomorphism `(K ⧸ H₁.subgroupOf K) ≃* (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂)` for `H₁, H₂ ⊲ K`. -/
@[expose] noncomputable def IsCompositionStep.quotientLeftMulEquivInfRight
    (h₁ : H₁.IsCompositionStep K) (h₂ : H₂.IsCompositionStep K) (hne : H₁ ≠ H₂) :
    have := h₁.normal; have := (h₁.isNormalStep_inf_right h₂ hne).normal_subgroupOf
    (↥K ⧸ H₁.subgroupOf K) ≃* (↥H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) :=
  have hsup := sup_eq_of_isCompositionStep_of_ne h₁ h₂ hne
  have h₁' : H₁.IsNormalStep (H₁ ⊔ H₂) := hsup.symm ▸ h₁.isNormalStep
  have := h₁.normal; have := h₁'.normal_subgroupOf
  have := (h₁.isNormalStep_inf_right h₂ hne).normal_subgroupOf
  (QuotientGroup.equivQuotientSubgroupOfOfEq rfl hsup.symm).trans
    (quotientInfMulEquivSupQuotientOfIsNormalStep h₁').symm

/-- Inverse evaluation of `quotientLeftMulEquivInfRight` on cosets of `H₂`. -/
@[simp, grind =] theorem IsCompositionStep.quotientLeftMulEquivInfRight_symm_mk
    (h₁ : H₁.IsCompositionStep K) (h₂ : H₂.IsCompositionStep K) (hne : H₁ ≠ H₂) (x : H₂) :
    @MulEquiv.symm _ _ (@QuotientGroup.Quotient.group _ _ _ h₁.normal).toMul
      (@QuotientGroup.Quotient.group _ _ _
        (h₁.isNormalStep_inf_right h₂ hne).normal_subgroupOf).toMul
      (h₁.quotientLeftMulEquivInfRight h₂ hne) (QuotientGroup.mk x) =
      QuotientGroup.mk (inclusion h₂.le x) := rfl

/-- Forward evaluation of `quotientLeftMulEquivInfRight` on included elements of `H₂`. -/
@[simp, grind =] theorem IsCompositionStep.quotientLeftMulEquivInfRight_mk_inclusion
    (h₁ : H₁.IsCompositionStep K) (h₂ : H₂.IsCompositionStep K) (hne : H₁ ≠ H₂) (x : H₂) :
    h₁.quotientLeftMulEquivInfRight h₂ hne (QuotientGroup.mk (inclusion h₂.le x)) =
      QuotientGroup.mk x := by
  have := h₁.normal; have := (h₁.isNormalStep_inf_right h₂ hne).normal_subgroupOf
  exact (h₁.quotientLeftMulEquivInfRight h₂ hne).apply_symm_apply (QuotientGroup.mk x)

/-- Isomorphism `(K ⧸ H₂.subgroupOf K) ≃* (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁)` for `H₁, H₂ ⊲ K`. -/
@[expose] noncomputable def IsCompositionStep.quotientRightMulEquivInfLeft
    (h₁ : H₁.IsCompositionStep K) (h₂ : H₂.IsCompositionStep K) (hne : H₁ ≠ H₂) :
    have := h₂.normal; have := (h₁.isNormalStep_inf_left h₂ hne).normal_subgroupOf
    (↥K ⧸ H₂.subgroupOf K) ≃* (↥H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) :=
  have := h₂.normal; have := (h₂.isNormalStep_inf_right h₁ hne.symm).normal_subgroupOf
  have := (h₁.isNormalStep_inf_left h₂ hne).normal_subgroupOf
  (h₂.quotientLeftMulEquivInfRight h₁ hne.symm).trans
    (QuotientGroup.quotientMulEquivOfEq (congrArg (subgroupOf · H₁) (inf_comm H₂ H₁)))

/-- Inverse evaluation of `quotientRightMulEquivInfLeft` on cosets of `H₁`. -/
@[simp, grind =] theorem IsCompositionStep.quotientRightMulEquivInfLeft_symm_mk
    (h₁ : H₁.IsCompositionStep K) (h₂ : H₂.IsCompositionStep K) (hne : H₁ ≠ H₂) (x : H₁) :
    @MulEquiv.symm _ _ (@QuotientGroup.Quotient.group _ _ _ h₂.normal).toMul
      (@QuotientGroup.Quotient.group _ _ _
        (h₁.isNormalStep_inf_left h₂ hne).normal_subgroupOf).toMul
      (h₁.quotientRightMulEquivInfLeft h₂ hne) (QuotientGroup.mk x) =
      QuotientGroup.mk (inclusion h₁.le x) := rfl

/-- Forward evaluation of `quotientRightMulEquivInfLeft` on included elements of `H₁`. -/
@[simp, grind =] theorem IsCompositionStep.quotientRightMulEquivInfLeft_mk_inclusion
    (h₁ : H₁.IsCompositionStep K) (h₂ : H₂.IsCompositionStep K) (hne : H₁ ≠ H₂) (x : H₁) :
    h₁.quotientRightMulEquivInfLeft h₂ hne (QuotientGroup.mk (inclusion h₁.le x)) =
      QuotientGroup.mk x := by
  have := h₂.normal; have := (h₁.isNormalStep_inf_left h₂ hne).normal_subgroupOf
  exact (h₁.quotientRightMulEquivInfLeft h₂ hne).apply_symm_apply (QuotientGroup.mk x)

/-- Canonical `JordanHolderLattice` structure on `Subgroup G` (`IsMaximal = IsCompositionStep`). -/
instance instJordanHolderLattice : JordanHolderLattice (Subgroup G) :=
  Subgroup.isCompositionStepJordanHolderLattice
end CompositionStep
end Subgroup

/-! ### Jordan–Hölder equivalence and step factors of subgroup composition series -/
/-- In `Subgroup G`, `JordanHolderLattice.IsMaximal` coincides with `Subgroup.IsCompositionStep`. -/
@[simp, grind =] theorem JordanHolderLattice.isMaximal_subgroup_iff
    {G : Type*} [Group G] {H K : Subgroup G} :
    JordanHolderLattice.IsMaximal H K ↔ H.IsCompositionStep K := Iff.rfl

/-- A `JordanHolderLattice.Iso` between normal-step pairs induces a `MulEquiv` of subquotients. -/
noncomputable def JordanHolderLattice.Iso.subgroupStepMulEquiv {G : Type*} [Group G]
    {X Y : Subgroup G × Subgroup G} [(X.1.subgroupOf X.2).Normal] [(Y.1.subgroupOf Y.2).Normal]
    (h : JordanHolderLattice.Iso X Y) :
    (↥X.2 ⧸ X.1.subgroupOf X.2) ≃* (↥Y.2 ⧸ Y.1.subgroupOf Y.2) :=
  Classical.choice <| by
    let rel (A B : Subgroup G × Subgroup G) : Prop :=
      A = B ∨ ∃ (_ : (A.1.subgroupOf A.2).Normal) (_ : (B.1.subgroupOf B.2).Normal),
        Nonempty ((↥A.2 ⧸ A.1.subgroupOf A.2) ≃* (↥B.2 ⧸ B.1.subgroupOf B.2))
    have hrel : rel X Y := JordanHolderLattice.Iso.rel rel (Or.inl rfl)
      (by rintro _ _ (rfl | ⟨hA, hB, ⟨e⟩⟩); exacts [Or.inl rfl, Or.inr ⟨hB, hA, ⟨e.symm⟩⟩])
      (by rintro _ _ _ (rfl | ⟨hA, hB₁, ⟨e₁⟩⟩) hBC
          · exact hBC
          · rcases hBC with rfl | ⟨_, hC, ⟨e₂⟩⟩
            exacts [Or.inr ⟨hA, hB₁, ⟨e₁⟩⟩, Or.inr ⟨hA, hC, ⟨e₁.trans e₂⟩⟩])
      (fun {A B} (hstep : A.IsCompositionStep (A ⊔ B)) ↦
        have := hstep.normal
        have hinf :=
          (Subgroup.isNormalStep_inf_right_of_isNormalStep_sup hstep.isNormalStep).normal_subgroupOf
        Or.inr ⟨this, hinf,
          ⟨(Subgroup.quotientInfMulEquivSupQuotientOfIsNormalStep hstep.isNormalStep).symm⟩⟩) h
    rcases hrel with hEq | ⟨_, _, ⟨e⟩⟩
    · rcases X with ⟨_, _⟩; rcases Y with ⟨_, _⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨MulEquiv.refl _⟩
    · exact ⟨e⟩
namespace CompositionSeries
section JordanHolder
variable {G : Type*} [Group G] {s₁ s₂ s₃ : CompositionSeries (Subgroup G)}
/-- Each consecutive pair `(s i.castSucc, s i.succ)` in `s` is a composition step. -/
theorem isCompositionStep (s : CompositionSeries (Subgroup G)) (i : Fin s.length) :
    (s i.castSucc).IsCompositionStep (s i.succ) := s.step i

/-- Automatic normality of `(s i.castSucc).subgroupOf (s i.succ)` along a composition series. -/
instance instNormalSubgroupOfStep (s : CompositionSeries (Subgroup G)) (i : Fin s.length) :
    ((s i.castSucc).subgroupOf (s i.succ)).Normal := (s.isCompositionStep i).normal

/-- The `i`-th simple step factor group `s (i.succ) / s (i.castSucc)` of `s`. -/
@[expose] def StepFactor (s : CompositionSeries (Subgroup G)) (i : Fin s.length) : Type _ :=
  ↥(s i.succ) ⧸ (s i.castSucc).subgroupOf (s i.succ)

/-- Definitional equality unfolding `CompositionSeries.StepFactor`. -/
theorem stepFactor_def (s : CompositionSeries (Subgroup G)) (i : Fin s.length) :
    s.StepFactor i = (↥(s i.succ) ⧸ (s i.castSucc).subgroupOf (s i.succ)) := rfl

/-- Group structure on `s.StepFactor i`. -/
instance instGroupStepFactor (s : CompositionSeries (Subgroup G)) (i : Fin s.length) :
    Group (s.StepFactor i) :=
  inferInstanceAs (Group (↥(s i.succ) ⧸ (s i.castSucc).subgroupOf (s i.succ)))

/-- Every step factor `s.StepFactor i` is a simple group. -/
instance instIsSimpleGroupStepFactor (s : CompositionSeries (Subgroup G)) (i : Fin s.length) :
    IsSimpleGroup (s.StepFactor i) := (s.isCompositionStep i).isSimpleGroup_quotient

/-- Subgroup composition series are *Jordan–Hölder equivalent* via isomorphic step factors. -/
@[expose] def IsJordanHolderEquiv (s₁ s₂ : CompositionSeries (Subgroup G)) : Prop :=
  ∃ σ : Fin s₁.length ≃ Fin s₂.length, ∀ i, Nonempty (s₁.StepFactor i ≃* s₂.StepFactor (σ i))

/-- Definitional equality unfolding `CompositionSeries.IsJordanHolderEquiv`. -/
theorem isJordanHolderEquiv_def (s₁ s₂ : CompositionSeries (Subgroup G)) :
    s₁.IsJordanHolderEquiv s₂ = (∃ σ : Fin s₁.length ≃ Fin s₂.length,
      ∀ i, Nonempty (s₁.StepFactor i ≃* s₂.StepFactor (σ i))) := rfl

/-- Characterization unfolding `CompositionSeries.IsJordanHolderEquiv`. -/
@[grind =] theorem isJordanHolderEquiv_iff : s₁.IsJordanHolderEquiv s₂ ↔
    ∃ σ : Fin s₁.length ≃ Fin s₂.length, ∀ i, Nonempty (s₁.StepFactor i ≃* s₂.StepFactor (σ i)) :=
  Iff.rfl

/-- Reflexivity of `CompositionSeries.IsJordanHolderEquiv`. -/
@[refl] theorem IsJordanHolderEquiv.refl (s : CompositionSeries (Subgroup G)) :
    s.IsJordanHolderEquiv s := ⟨Equiv.refl _, fun i ↦ ⟨MulEquiv.refl (s.StepFactor i)⟩⟩

/-- Symmetry of `CompositionSeries.IsJordanHolderEquiv`. -/
@[symm] theorem IsJordanHolderEquiv.symm (h : s₁.IsJordanHolderEquiv s₂) :
    s₂.IsJordanHolderEquiv s₁ :=
  let ⟨σ, hσ⟩ := h; ⟨σ.symm, fun j ↦ let ⟨e⟩ := hσ (σ.symm j); ⟨(σ.apply_symm_apply j ▸ e).symm⟩⟩

/-- Transitivity of `CompositionSeries.IsJordanHolderEquiv`. -/
@[trans] theorem IsJordanHolderEquiv.trans (h₁₂ : s₁.IsJordanHolderEquiv s₂)
    (h₂₃ : s₂.IsJordanHolderEquiv s₃) : s₁.IsJordanHolderEquiv s₃ :=
  let ⟨σ, hσ⟩ := h₁₂; let ⟨τ, hτ⟩ := h₂₃
  ⟨σ.trans τ, fun i ↦ let ⟨e₁⟩ := hσ i; let ⟨e₂⟩ := hτ (σ i); ⟨e₁.trans e₂⟩⟩

/-- Jordan–Hölder equivalent subgroup composition series have equal length. -/
theorem IsJordanHolderEquiv.length_eq (h : s₁.IsJordanHolderEquiv s₂) : s₁.length = s₂.length :=
  let ⟨σ, _⟩ := h; by simpa only [Fintype.card_fin] using Fintype.card_congr σ

/-- `CompositionSeries.Equivalent` implies `CompositionSeries.IsJordanHolderEquiv`. -/
theorem Equivalent.isJordanHolderEquiv (h : s₁.Equivalent s₂) : s₁.IsJordanHolderEquiv s₂ :=
  let ⟨σ, hσ⟩ := h; ⟨σ, fun i ↦ ⟨(hσ i).subgroupStepMulEquiv⟩⟩

/-- **Jordan–Hölder theorem**: composition series in `Subgroup G` with equal endpoints have equal
length and are Jordan–Hölder equivalent. -/
theorem subgroup_jordan_holder (s₁ s₂ : CompositionSeries (Subgroup G))
    (hhead : s₁.head = s₂.head) (hlast : s₁.last = s₂.last) :
    s₁.length = s₂.length ∧ s₁.IsJordanHolderEquiv s₂ :=
  have h := jordan_holder s₁ s₂ hhead hlast; ⟨h.length_eq, h.isJordanHolderEquiv⟩
end JordanHolder
end CompositionSeries

/-! ### Full-group composition series, isomorphism transport, finite existence, and splicing -/
section FullGroupDefs
variable {G : Type*} [Group G] {s : CompositionSeries (Subgroup G)}
/-- `s` in `Subgroup G` is a *composition series of `G`* if `s.head = ⊥` and `s.last = ⊤`. -/
@[expose] def Subgroup.IsCompositionSeries (s : CompositionSeries (Subgroup G)) : Prop :=
  s.head = ⊥ ∧ s.last = ⊤

/-- Definitional equality unfolding `Subgroup.IsCompositionSeries`. -/
theorem Subgroup.isCompositionSeries_def (s : CompositionSeries (Subgroup G)) :
    Subgroup.IsCompositionSeries s = (s.head = ⊥ ∧ s.last = ⊤) := rfl

/-- Characterization unfolding `Subgroup.IsCompositionSeries`. -/
@[simp, grind =] theorem Subgroup.isCompositionSeries_iff :
    Subgroup.IsCompositionSeries s ↔ s.head = ⊥ ∧ s.last = ⊤ := Iff.rfl

/-- Initial endpoint `s.head = ⊥` of a full-group composition series. -/
theorem Subgroup.IsCompositionSeries.head_eq_bot (hs : Subgroup.IsCompositionSeries s) :
    s.head = ⊥ := hs.1

/-- Terminal endpoint `s.last = ⊤` of a full-group composition series. -/
theorem Subgroup.IsCompositionSeries.last_eq_top (hs : Subgroup.IsCompositionSeries s) :
    s.last = ⊤ := hs.2

variable (G) in
/-- `G` *admits a composition series* if there exists `s` with `Subgroup.IsCompositionSeries s`. -/
@[expose] def Group.HasCompositionSeries : Prop :=
  ∃ s : CompositionSeries (Subgroup G), Subgroup.IsCompositionSeries s

variable (G) in
/-- Definitional equality unfolding `Group.HasCompositionSeries`. -/
theorem Group.hasCompositionSeries_def : Group.HasCompositionSeries G =
    (∃ s : CompositionSeries (Subgroup G), Subgroup.IsCompositionSeries s) := rfl

/-- Characterization unfolding `Group.HasCompositionSeries`. -/
@[grind =] theorem Group.hasCompositionSeries_iff : Group.HasCompositionSeries G ↔
    ∃ s : CompositionSeries (Subgroup G), Subgroup.IsCompositionSeries s := Iff.rfl
end FullGroupDefs
section TransportAndSplicing
variable {G G' Q : Type*} [Group G] [Group G'] [Group Q]
private theorem map_subgroupOf_equivMapOfInjective (f : G →* G') (hf : Function.Injective f)
    (H K : Subgroup G) : (H.subgroupOf K).map (K.equivMapOfInjective f hf).toMonoidHom =
      (H.map f).subgroupOf (K.map f) := by
  ext ⟨y, hy⟩; obtain ⟨x, hxK, rfl⟩ := Subgroup.mem_map.mp hy
  refine ⟨fun h ↦ ?_, fun hxH ↦ Subgroup.mem_map.mpr
    ⟨⟨x, hxK⟩, (Subgroup.mem_map_iff_mem hf).mp hxH, rfl⟩⟩
  obtain ⟨⟨z, _⟩, hzH, hfz⟩ := Subgroup.mem_map.mp h
  exact (Subgroup.mem_map_iff_mem hf).mpr (hf (Subtype.ext_iff.mp hfz) ▸ hzH)

/-- An injective group homomorphism preserves relative normal steps. -/
theorem Subgroup.IsNormalStep.map_of_injective (f : G →* G') (hf : Function.Injective f)
    {H K : Subgroup G} (h : H.IsNormalStep K) : (H.map f).IsNormalStep (K.map f) := by
  refine ⟨Subgroup.map_mono h.le, ?_⟩; rw [← map_subgroupOf_equivMapOfInjective f hf H K]
  have := h.normal_subgroupOf
  exact Subgroup.Normal.map inferInstance _ (K.equivMapOfInjective f hf).surjective

private noncomputable def mapSubquotientMulEquivOfInjective (f : G →* G')
    (hf : Function.Injective f) {H K : Subgroup G} (h : H.IsNormalStep K) :
    have := h.normal_subgroupOf; have := (h.map_of_injective f hf).normal_subgroupOf
    (↥K ⧸ H.subgroupOf K) ≃* (↥(K.map f) ⧸ (H.map f).subgroupOf (K.map f)) :=
  have := h.normal_subgroupOf; have := (h.map_of_injective f hf).normal_subgroupOf
  QuotientGroup.congr (H.subgroupOf K) ((H.map f).subgroupOf (K.map f))
    (K.equivMapOfInjective f hf) (map_subgroupOf_equivMapOfInjective f hf H K)

/-- An injective group homomorphism preserves composition steps. -/
theorem Subgroup.IsCompositionStep.map_of_injective (f : G →* G') (hf : Function.Injective f)
    {H K : Subgroup G} (h : H.IsCompositionStep K) : (H.map f).IsCompositionStep (K.map f) :=
  Subgroup.isCompositionStep_iff.mpr ⟨h.isNormalStep.map_of_injective f hf, by
    have := h.normal; have := h.isSimpleGroup_quotient
    have := (h.isNormalStep.map_of_injective f hf).normal_subgroupOf
    exact (mapSubquotientMulEquivOfInjective f hf h.isNormalStep).symm.isSimpleGroup⟩

/-- Pulling back a normal step along any group homomorphism yields a normal step. -/
theorem Subgroup.IsNormalStep.comap (f : G →* Q) {A B : Subgroup Q} (h : A.IsNormalStep B) :
    (A.comap f).IsNormalStep (B.comap f) :=
  have := h.normal_subgroupOf; ⟨Subgroup.comap_mono h.le, inferInstance⟩

/-- Transport of a subgroup composition series along `e : G ≃* G'`. -/
@[expose] def CompositionSeries.mapSubgroupMulEquiv (e : G ≃* G')
    (s : CompositionSeries (Subgroup G)) : CompositionSeries (Subgroup G') :=
  s.map ⟨fun H ↦ H.map e.toMonoidHom, fun h ↦ h.map_of_injective e.toMonoidHom e.injective⟩

/-- Definitional equality unfolding `CompositionSeries.mapSubgroupMulEquiv`. -/
theorem CompositionSeries.mapSubgroupMulEquiv_def (e : G ≃* G')
    (s : CompositionSeries (Subgroup G)) : s.mapSubgroupMulEquiv e =
      s.map ⟨fun H ↦ H.map e.toMonoidHom, fun h ↦ h.map_of_injective e.toMonoidHom e.injective⟩ :=
  rfl

/-- Transporting a subgroup composition series along `e : G ≃* G'` preserves its length. -/
@[simp, grind =] theorem CompositionSeries.mapSubgroupMulEquiv_length (e : G ≃* G')
    (s : CompositionSeries (Subgroup G)) : (s.mapSubgroupMulEquiv e).length = s.length := rfl

/-- Entrywise image formula for `CompositionSeries.mapSubgroupMulEquiv`. -/
@[simp, grind =] theorem CompositionSeries.mapSubgroupMulEquiv_apply (e : G ≃* G')
    (s : CompositionSeries (Subgroup G)) (i : Fin (s.length + 1)) :
    s.mapSubgroupMulEquiv e i = (s i).map e.toMonoidHom := rfl

/-- Head subgroup of `s.mapSubgroupMulEquiv e`. -/
@[simp, grind =] theorem CompositionSeries.head_mapSubgroupMulEquiv (e : G ≃* G')
    (s : CompositionSeries (Subgroup G)) : (s.mapSubgroupMulEquiv e).head = s.head.map e := rfl

/-- Last subgroup of `s.mapSubgroupMulEquiv e`. -/
@[simp, grind =] theorem CompositionSeries.last_mapSubgroupMulEquiv (e : G ≃* G')
    (s : CompositionSeries (Subgroup G)) : (s.mapSubgroupMulEquiv e).last = s.last.map e := rfl

/-- Step-factor `MulEquiv` preserving each `StepFactor` under `mapSubgroupMulEquiv`. -/
noncomputable def CompositionSeries.mapSubgroupMulEquivStepFactor (e : G ≃* G')
    (s : CompositionSeries (Subgroup G)) (i : Fin s.length) :
    @MulEquiv (s.StepFactor i) ((s.mapSubgroupMulEquiv e).StepFactor i) _
      ((s.mapSubgroupMulEquiv e).instGroupStepFactor i).toMul :=
  mapSubquotientMulEquivOfInjective e.toMonoidHom e.injective (s.isCompositionStep i).isNormalStep

/-- Coset evaluation formula for `CompositionSeries.mapSubgroupMulEquivStepFactor`. -/
@[simp, grind =] theorem CompositionSeries.mapSubgroupMulEquivStepFactor_mk (e : G ≃* G')
    (s : CompositionSeries (Subgroup G)) (i : Fin s.length) (x : s i.succ) :
    @DFunLike.coe _ (s.StepFactor i) (fun _ ↦ (s.mapSubgroupMulEquiv e).StepFactor i)
      (@EquivLike.toFunLike _ _ _
        (@MulEquiv.instEquivLike _ _ _ ((s.mapSubgroupMulEquiv e).instGroupStepFactor i).toMul))
      (s.mapSubgroupMulEquivStepFactor e i) (QuotientGroup.mk x) =
      QuotientGroup.mk (s := ((s i.castSucc).map e.toMonoidHom).subgroupOf ((s i.succ).map e))
        ((s i.succ).equivMapOfInjective e.toMonoidHom e.injective x) := by exact rfl

/-- `mapSubgroupMulEquiv` sends a composition series of `G` to a composition series of `G'`. -/
theorem Subgroup.IsCompositionSeries.mapSubgroupMulEquiv {s : CompositionSeries (Subgroup G)}
    (hs : Subgroup.IsCompositionSeries s) (e : G ≃* G') :
    Subgroup.IsCompositionSeries (s.mapSubgroupMulEquiv e) :=
  ⟨by rw [CompositionSeries.head_mapSubgroupMulEquiv, hs.head_eq_bot, Subgroup.map_bot],
   by rw [CompositionSeries.last_mapSubgroupMulEquiv, hs.last_eq_top,
        Subgroup.map_top_of_surjective _ e.surjective]⟩

/-- `Group.HasCompositionSeries` transports along `e : G ≃* G'`. -/
theorem Group.HasCompositionSeries.of_mulEquiv (h : Group.HasCompositionSeries G) (e : G ≃* G') :
    Group.HasCompositionSeries G' :=
  let ⟨s, hs⟩ := h; ⟨s.mapSubgroupMulEquiv e, hs.mapSubgroupMulEquiv e⟩

/-- Isomorphic groups admit composition series simultaneously. -/
theorem MulEquiv.hasCompositionSeries_congr (e : G ≃* G') :
    Group.HasCompositionSeries G ↔ Group.HasCompositionSeries G' :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- `(⊥ : Subgroup G) ⊲ ⊤` if and only if `G` is a simple group. -/
theorem Subgroup.isCompositionStep_bot_top_iff : (⊥ : Subgroup G).IsCompositionStep ⊤ ↔
    IsSimpleGroup G := ⟨fun h ↦ by
      have := h.normal; have := h.isSimpleGroup_quotient
      exact (Subgroup.subquotientEquivOfEqTopOfEqBot (G := G) rfl rfl).symm.isSimpleGroup,
    fun _ ↦ Subgroup.isCompositionStep_bot_top⟩

private def botTopCompositionSeries [IsSimpleGroup G] : CompositionSeries (Subgroup G) :=
  ⟨1, ![⊥, ⊤], fun i ↦ by fin_cases i; exact Subgroup.isCompositionStep_bot_top_iff.mpr ‹_›⟩

variable (G) in
/-- Every simple group admits a composition series (of length `1`). -/
theorem Group.hasCompositionSeries_of_isSimpleGroup [IsSimpleGroup G] :
    Group.HasCompositionSeries G := ⟨botTopCompositionSeries, rfl, rfl⟩

/-- A composition series of `G` has length `0` if and only if `Subsingleton G`. -/
theorem Subgroup.IsCompositionSeries.length_eq_zero_iff {s : CompositionSeries (Subgroup G)}
    (hs : Subgroup.IsCompositionSeries s) : s.length = 0 ↔ Subsingleton G := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ ?_⟩
  · have hbt := hs.head_eq_bot.symm.trans ((congrArg s (Fin.ext h0.symm)).trans hs.last_eq_top)
    exact subsingleton_of_forall_eq 1 fun g ↦ Subgroup.mem_bot.mp (hbt.symm ▸ Subgroup.mem_top g)
  · by_contra hne; exact (s.lt_succ ⟨0, Nat.pos_of_ne_zero hne⟩).ne (Subsingleton.elim _ _)

/-- `G` admits a composition series of length `0` if and only if `Subsingleton G`. -/
theorem Subgroup.exists_isCompositionSeries_length_eq_zero_iff :
    (∃ s : CompositionSeries (Subgroup G), Subgroup.IsCompositionSeries s ∧ s.length = 0) ↔
      Subsingleton G := ⟨fun ⟨_, hs, h0⟩ ↦ hs.length_eq_zero_iff.mp h0,
    fun _ ↦ ⟨RelSeries.singleton _ ⊥, ⟨rfl, Subsingleton.elim _ _⟩, rfl⟩⟩

variable (G) in
/-- Every subsingleton group admits a composition series (of length `0`). -/
theorem Group.hasCompositionSeries_of_subsingleton [Subsingleton G] :
    Group.HasCompositionSeries G := ⟨RelSeries.singleton _ ⊥, rfl, Subsingleton.elim _ _⟩

/-- A composition series of `G` has length `1` if and only if `G` is a simple group. -/
theorem Subgroup.IsCompositionSeries.length_eq_one_iff {s : CompositionSeries (Subgroup G)}
    (hs : Subgroup.IsCompositionSeries s) : s.length = 1 ↔ IsSimpleGroup G := by
  refine ⟨fun h1 ↦ ?_, fun _ ↦ (CompositionSeries.subgroup_jordan_holder s botTopCompositionSeries
    hs.head_eq_bot hs.last_eq_top).1⟩
  let i0 : Fin s.length := ⟨0, by omega⟩; have hstep := s.isCompositionStep i0
  rw [(congrArg s (Fin.ext (by simp [i0]))).trans hs.head_eq_bot,
    (congrArg s (Fin.ext (by simp [i0, h1]))).trans hs.last_eq_top] at hstep
  exact Subgroup.isCompositionStep_bot_top_iff.mp hstep

/-- `G` admits a composition series of length `1` if and only if `G` is a simple group. -/
theorem Subgroup.exists_isCompositionSeries_length_eq_one_iff :
    (∃ s : CompositionSeries (Subgroup G), Subgroup.IsCompositionSeries s ∧ s.length = 1) ↔
      IsSimpleGroup G := ⟨fun ⟨_, hs, h1⟩ ↦ hs.length_eq_one_iff.mp h1,
    fun _ ↦ ⟨botTopCompositionSeries, ⟨rfl, rfl⟩, rfl⟩⟩

/-- Pushforward of `sN : CompositionSeries (Subgroup N)` into `Subgroup G`. -/
@[expose] def CompositionSeries.mapNormalSubtype (N : Subgroup G)
    (sN : CompositionSeries (Subgroup N)) : CompositionSeries (Subgroup G) :=
  sN.map ⟨fun K ↦ K.map N.subtype, fun h ↦ h.map_of_injective N.subtype N.subtype_injective⟩

variable (G) in
/-- Every finite group `G` admits a composition series from `⊥` to `⊤`. -/
theorem Group.hasCompositionSeries_of_finite [Finite G] : Group.HasCompositionSeries G :=
  let ⟨s⟩ := TauCeti.nonempty_groupCompositionSeries (G := G)
  ⟨s.toRelSeries.ofLE fun _ h ↦ h, s.head_eq_bot, s.last_eq_top⟩

/-- Pullback of `sQ : CompositionSeries (Subgroup (G ⧸ N))` into `Subgroup G`. -/
@[expose] def CompositionSeries.comapQuotientMk (N : Subgroup G) [N.Normal]
    (sQ : CompositionSeries (Subgroup (G ⧸ N))) : CompositionSeries (Subgroup G) :=
  sQ.map ⟨fun A ↦ A.comap (QuotientGroup.mk' N),
    fun h ↦ h.comap (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)⟩

/-- Endpoint compatibility `last = N = head` for splicing normal-subgroup and quotient series. -/
theorem CompositionSeries.spliceNormal_connect (N : Subgroup G) [N.Normal]
    {sN : CompositionSeries (Subgroup N)} (hsN : Subgroup.IsCompositionSeries sN)
    {sQ : CompositionSeries (Subgroup (G ⧸ N))} (hsQ : Subgroup.IsCompositionSeries sQ) :
    (sN.mapNormalSubtype N).last = (sQ.comapQuotientMk N).head := by
  change sN.last.map N.subtype = sQ.head.comap (QuotientGroup.mk' N)
  rw [hsN.last_eq_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hsQ.head_eq_bot]
  exact (QuotientGroup.ker_mk' N).symm

/-- Normal-extension splicing of `sN` on `N` (`N ⊴ G`) and `sQ` on `G ⧸ N` into `Subgroup G`. -/
@[expose] def CompositionSeries.spliceNormal (N : Subgroup G) [N.Normal]
    (sN : CompositionSeries (Subgroup N)) (hsN : Subgroup.IsCompositionSeries sN)
    (sQ : CompositionSeries (Subgroup (G ⧸ N))) (hsQ : Subgroup.IsCompositionSeries sQ) :
    CompositionSeries (Subgroup G) :=
  (sN.mapNormalSubtype N).smash (sQ.comapQuotientMk N) (spliceNormal_connect N hsN hsQ)

/-- Definitional equality unfolding `CompositionSeries.spliceNormal`. -/
theorem CompositionSeries.spliceNormal_def (N : Subgroup G) [N.Normal]
    (sN : CompositionSeries (Subgroup N)) (hsN : Subgroup.IsCompositionSeries sN)
    (sQ : CompositionSeries (Subgroup (G ⧸ N))) (hsQ : Subgroup.IsCompositionSeries sQ) :
    spliceNormal N sN hsN sQ hsQ =
      (sN.mapNormalSubtype N).smash (sQ.comapQuotientMk N) (spliceNormal_connect N hsN hsQ) := rfl

/-- The length of `CompositionSeries.spliceNormal` is the sum of the constituent lengths. -/
@[simp, grind =] theorem CompositionSeries.spliceNormal_length (N : Subgroup G) [N.Normal]
    (sN : CompositionSeries (Subgroup N)) (hsN : Subgroup.IsCompositionSeries sN)
    (sQ : CompositionSeries (Subgroup (G ⧸ N))) (hsQ : Subgroup.IsCompositionSeries sQ) :
    (CompositionSeries.spliceNormal N sN hsN sQ hsQ).length = sN.length + sQ.length := rfl

/-- `CompositionSeries.spliceNormal N sN hsN sQ hsQ` is a composition series of `G`. -/
theorem Subgroup.isCompositionSeries_spliceNormal (N : Subgroup G) [N.Normal]
    (sN : CompositionSeries (Subgroup N)) (hsN : Subgroup.IsCompositionSeries sN)
    (sQ : CompositionSeries (Subgroup (G ⧸ N))) (hsQ : Subgroup.IsCompositionSeries sQ) :
    Subgroup.IsCompositionSeries (CompositionSeries.spliceNormal N sN hsN sQ hsQ) :=
  ⟨by rw [CompositionSeries.spliceNormal_def, RelSeries.head_smash]
      change sN.head.map N.subtype = ⊥; rw [hsN.head_eq_bot, Subgroup.map_bot],
   by rw [CompositionSeries.spliceNormal_def, RelSeries.last_smash]
      change sQ.last.comap (QuotientGroup.mk' N) = ⊤; rw [hsQ.last_eq_top, Subgroup.comap_top]⟩

/-- `MulEquiv` identifying `StepFactor` of `spliceNormal` at `Fin.castAdd sQ.length i`. -/
noncomputable def CompositionSeries.spliceNormalStepFactorCastAdd (N : Subgroup G) [N.Normal]
    (sN : CompositionSeries (Subgroup N)) (hsN : Subgroup.IsCompositionSeries sN)
    (sQ : CompositionSeries (Subgroup (G ⧸ N))) (hsQ : Subgroup.IsCompositionSeries sQ)
    (i : Fin sN.length) : (spliceNormal N sN hsN sQ hsQ).StepFactor
      (Fin.cast (spliceNormal_length N sN hsN sQ hsQ).symm (Fin.castAdd sQ.length i)) ≃*
      sN.StepFactor i :=
  let s := spliceNormal N sN hsN sQ hsQ; have hc := spliceNormal_connect N hsN hsQ
  let k : Fin s.length := Fin.cast (spliceNormal_length N sN hsN sQ hsQ).symm (Fin.castAdd _ i)
  have h1 : s k.castSucc = (sN i.castSucc).map N.subtype := RelSeries.smash_castAdd hc i
  have h2 : s k.succ = (sN i.succ).map N.subtype := RelSeries.smash_succ_castAdd hc i
  have := ((sN.isCompositionStep i).isNormalStep.map_of_injective _
    N.subtype_injective).normal_subgroupOf
  (QuotientGroup.equivQuotientSubgroupOfOfEq h1 h2).trans (mapSubquotientMulEquivOfInjective _
    N.subtype_injective (sN.isCompositionStep i).isNormalStep).symm

/-- `MulEquiv` identifying `StepFactor` of `spliceNormal` at `Fin.natAdd sN.length j`. -/
noncomputable def CompositionSeries.spliceNormalStepFactorNatAdd (N : Subgroup G) [N.Normal]
    (sN : CompositionSeries (Subgroup N)) (hsN : Subgroup.IsCompositionSeries sN)
    (sQ : CompositionSeries (Subgroup (G ⧸ N))) (hsQ : Subgroup.IsCompositionSeries sQ)
    (j : Fin sQ.length) : (spliceNormal N sN hsN sQ hsQ).StepFactor
      (Fin.cast (spliceNormal_length N sN hsN sQ hsQ).symm (Fin.natAdd sN.length j)) ≃*
      sQ.StepFactor j :=
  let s := spliceNormal N sN hsN sQ hsQ; have hc := spliceNormal_connect N hsN hsQ
  let k : Fin s.length := Fin.cast (spliceNormal_length N sN hsN sQ hsQ).symm (Fin.natAdd _ j)
  have h1 : s k.castSucc = (sQ j.castSucc).comap _ := RelSeries.smash_natAdd hc j
  have h2 : s k.succ = (sQ j.succ).comap (QuotientGroup.mk' N) := RelSeries.smash_succ_natAdd hc j
  (QuotientGroup.equivQuotientSubgroupOfOfEq h1 h2).trans
    ((QuotientGroup.mk' N).comapSubquotientEquivOfSurjective
      (QuotientGroup.mk'_surjective N) (sQ j.castSucc) (sQ j.succ))
end TransportAndSplicing

/-! ### Jordan–Hölder factor multiplicities and short-exact additivity -/
section Multiplicities
variable {Q Q' G G' : Type*} [Group Q] [Group Q'] [Group G] [Group G']
section SeriesMultiplicity
variable (Q) {s₁ s₂ : CompositionSeries (Subgroup G)}
/-- Multiplicity of `Q` among the step factors of a subgroup composition series `s`. -/
@[expose] noncomputable def CompositionSeries.factorMultiplicity
    (s : CompositionSeries (Subgroup G)) : ℕ :=
  Nat.card { i : Fin s.length // Nonempty (s.StepFactor i ≃* Q) }

/-- Definitional equality unfolding `CompositionSeries.factorMultiplicity`. -/
theorem CompositionSeries.factorMultiplicity_def (s : CompositionSeries (Subgroup G)) :
    s.factorMultiplicity Q = Nat.card { i : Fin s.length // Nonempty (s.StepFactor i ≃* Q) } := rfl

/-- The multiplicity of `Q` in `s` never exceeds `s.length`. -/
theorem CompositionSeries.factorMultiplicity_le_length (s : CompositionSeries (Subgroup G)) :
    s.factorMultiplicity Q ≤ s.length :=
  (Finite.card_subtype_le _).trans_eq (Nat.card_eq_fintype_card.trans (Fintype.card_fin _))

/-- Jordan–Hölder equivalent subgroup composition series have identical factor multiplicities. -/
theorem CompositionSeries.IsJordanHolderEquiv.factorMultiplicity_eq
    (h : s₁.IsJordanHolderEquiv s₂) : s₁.factorMultiplicity Q = s₂.factorMultiplicity Q := by
  obtain ⟨σ, hσ⟩ := h; refine Nat.card_congr (Equiv.subtypeEquiv σ fun i ↦ ?_)
  obtain ⟨e⟩ := hσ i; exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Composition series in `Subgroup G` between the same endpoints have equal multiplicities. -/
theorem CompositionSeries.factorMultiplicity_eq_of_head_eq_of_last_eq (hhead : s₁.head = s₂.head)
    (hlast : s₁.last = s₂.last) : s₁.factorMultiplicity Q = s₂.factorMultiplicity Q :=
  (CompositionSeries.subgroup_jordan_holder s₁ s₂ hhead hlast).2.factorMultiplicity_eq Q
end SeriesMultiplicity
/-- `CompositionSeries.factorMultiplicity` is invariant under `Q ≃* Q'`. -/
theorem CompositionSeries.factorMultiplicity_congr (e : Q ≃* Q')
    (s : CompositionSeries (Subgroup G)) : s.factorMultiplicity Q = s.factorMultiplicity Q' :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨f.trans e⟩, fun ⟨f⟩ ↦ ⟨f.trans e.symm⟩⟩)

/-- A group `Q` that is not simple has multiplicity `0` in every subgroup composition series. -/
theorem CompositionSeries.factorMultiplicity_eq_zero_of_not_isSimpleGroup (hQ : ¬ IsSimpleGroup Q)
    (s : CompositionSeries (Subgroup G)) : s.factorMultiplicity Q = 0 := by
  have : IsEmpty { i : Fin s.length // Nonempty (s.StepFactor i ≃* Q) } :=
    ⟨fun ⟨_, ⟨e⟩⟩ ↦ hQ e.symm.isSimpleGroup⟩
  simp [CompositionSeries.factorMultiplicity_def]
section GroupMultiplicity
variable (Q)
/-- Transporting a subgroup composition series along `e : G ≃* G'` preserves factor multiplicity. -/
@[simp] theorem CompositionSeries.factorMultiplicity_mapSubgroupMulEquiv (e : G ≃* G')
    (s : CompositionSeries (Subgroup G)) :
    (s.mapSubgroupMulEquiv e).factorMultiplicity Q = s.factorMultiplicity Q := by
  symm; refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  let i' : Fin (s.mapSubgroupMulEquiv e).length := i
  have he : s.StepFactor i ≃* (s.mapSubgroupMulEquiv e).StepFactor i' :=
    s.mapSubgroupMulEquivStepFactor e i
  exact ⟨fun ⟨f⟩ ↦ ⟨he.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨he.trans f⟩⟩

private theorem factorMultiplicity_eq_sum_ite (s : CompositionSeries (Subgroup G))
    [∀ i, Decidable (Nonempty (s.StepFactor i ≃* Q))] : s.factorMultiplicity Q =
      ∑ i : Fin s.length, if Nonempty (s.StepFactor i ≃* Q) then 1 else 0 := by
  rw [CompositionSeries.factorMultiplicity_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]

/-- Splicing across `N ⊴ G` adds factor multiplicities of `sN` and `sQ`. -/
@[simp] theorem CompositionSeries.factorMultiplicity_spliceNormal (N : Subgroup G) [N.Normal]
    (sN : CompositionSeries (Subgroup N)) (hsN : Subgroup.IsCompositionSeries sN)
    (sQ : CompositionSeries (Subgroup (G ⧸ N))) (hsQ : Subgroup.IsCompositionSeries sQ) :
    (CompositionSeries.spliceNormal N sN hsN sQ hsQ).factorMultiplicity Q =
      sN.factorMultiplicity Q + sQ.factorMultiplicity Q := by
  classical
  let s := CompositionSeries.spliceNormal N sN hsN sQ hsQ
  have hlen := CompositionSeries.spliceNormal_length N sN hsN sQ hsQ
  have hcast : (∑ k : Fin s.length, if Nonempty (s.StepFactor k ≃* Q) then 1 else 0) =
      ∑ k : Fin (sN.length + sQ.length),
        if Nonempty (s.StepFactor (Fin.cast hlen.symm k) ≃* Q) then 1 else 0 :=
    Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl
  rw [show (CompositionSeries.spliceNormal N sN hsN sQ hsQ).factorMultiplicity Q =
      s.factorMultiplicity Q from rfl, factorMultiplicity_eq_sum_ite Q s,
    factorMultiplicity_eq_sum_ite Q sN, factorMultiplicity_eq_sum_ite Q sQ, hcast, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ if_congr ?_ rfl rfl)
    (Finset.sum_congr rfl fun j _ ↦ if_congr ?_ rfl rfl)
  · have e := CompositionSeries.spliceNormalStepFactorCastAdd N sN hsN sQ hsQ i
    exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
  · have e := CompositionSeries.spliceNormalStepFactorNatAdd N sN hsN sQ hsQ j
    exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

variable (G) in
/-- Jordan–Hölder factor multiplicity `μ_Q(G)` (`0` when `¬ Group.HasCompositionSeries G`). -/
@[expose] noncomputable def Group.compositionMultiplicity : ℕ :=
  @dite ℕ (Group.HasCompositionSeries G) (Classical.propDecidable _)
    (fun h ↦ h.choose.factorMultiplicity Q) (fun _ ↦ 0)

variable (G) in
/-- Definitional equality unfolding `Group.compositionMultiplicity`. -/
theorem Group.compositionMultiplicity_def : Group.compositionMultiplicity Q G =
    @dite ℕ (Group.HasCompositionSeries G) (Classical.propDecidable _)
      (fun h ↦ h.choose.factorMultiplicity Q) (fun _ ↦ 0) := rfl

/-- Every composition series `s` of `G` computes `Group.compositionMultiplicity Q G`. -/
theorem CompositionSeries.factorMultiplicity_eq_compositionMultiplicity
    {s : CompositionSeries (Subgroup G)} (hs : Subgroup.IsCompositionSeries s) :
    s.factorMultiplicity Q = Group.compositionMultiplicity Q G := by
  have hG : Group.HasCompositionSeries G := ⟨s, hs⟩
  simp only [Group.compositionMultiplicity_def, hG, ↓reduceDIte]
  exact CompositionSeries.factorMultiplicity_eq_of_head_eq_of_last_eq Q
    (hs.head_eq_bot.trans hG.choose_spec.head_eq_bot.symm)
    (hs.last_eq_top.trans hG.choose_spec.last_eq_top.symm)

/-- When `G` admits no composition series, `Group.compositionMultiplicity Q G = 0`. -/
theorem Group.compositionMultiplicity_eq_zero_of_not_hasCompositionSeries
    (hG : ¬ Group.HasCompositionSeries G) : Group.compositionMultiplicity Q G = 0 := by
  simp only [Group.compositionMultiplicity_def, hG, ↓reduceDIte]

/-- Invariance of `Group.compositionMultiplicity` across `eG : G ≃* G'`. -/
theorem Group.compositionMultiplicity_congr_right (eG : G ≃* G') :
    Group.compositionMultiplicity Q G = Group.compositionMultiplicity Q G' := by
  by_cases hG : Group.HasCompositionSeries G
  · obtain ⟨s, hs⟩ := hG; rw [← s.factorMultiplicity_eq_compositionMultiplicity Q hs,
      ← (s.mapSubgroupMulEquiv eG).factorMultiplicity_eq_compositionMultiplicity Q
        (hs.mapSubgroupMulEquiv eG), CompositionSeries.factorMultiplicity_mapSubgroupMulEquiv]
  · rw [compositionMultiplicity_eq_zero_of_not_hasCompositionSeries Q hG,
      compositionMultiplicity_eq_zero_of_not_hasCompositionSeries Q
        fun h' ↦ hG (h'.of_mulEquiv eG.symm)]

/-- **Short-exact additivity of factor multiplicities**: `μ_Q(G) = μ_Q(N) + μ_Q(G ⧸ N)` whenever
`N ⊴ G` and both `N` and `G ⧸ N` admit composition series. -/
theorem Group.compositionMultiplicity_eq_add_of_normal (N : Subgroup G) [N.Normal]
    (hN : Group.HasCompositionSeries N) (hGN : Group.HasCompositionSeries (G ⧸ N)) :
    Group.compositionMultiplicity Q G =
      Group.compositionMultiplicity Q N + Group.compositionMultiplicity Q (G ⧸ N) := by
  obtain ⟨sN, hsN⟩ := hN; obtain ⟨sQ, hsQ⟩ := hGN
  let s := CompositionSeries.spliceNormal N sN hsN sQ hsQ
  rw [← s.factorMultiplicity_eq_compositionMultiplicity Q
      (Subgroup.isCompositionSeries_spliceNormal N sN hsN sQ hsQ),
    ← sN.factorMultiplicity_eq_compositionMultiplicity Q hsN,
    ← sQ.factorMultiplicity_eq_compositionMultiplicity Q hsQ,
    CompositionSeries.factorMultiplicity_spliceNormal]

/-- Specialization of `Group.compositionMultiplicity_eq_add_of_normal` to finite groups. -/
theorem Group.compositionMultiplicity_eq_add_of_normal_of_finite [Finite G]
    (N : Subgroup G) [N.Normal] : Group.compositionMultiplicity Q G =
      Group.compositionMultiplicity Q N + Group.compositionMultiplicity Q (G ⧸ N) :=
  Group.compositionMultiplicity_eq_add_of_normal Q N
    (Group.hasCompositionSeries_of_finite N) (Group.hasCompositionSeries_of_finite (G ⧸ N))
end GroupMultiplicity
section TargetMultiplicity
variable (G)
/-- A group `Q` that is not simple has `Group.compositionMultiplicity Q G = 0` in every `G`. -/
theorem Group.compositionMultiplicity_eq_zero_of_not_isSimpleGroup (hQ : ¬ IsSimpleGroup Q) :
    Group.compositionMultiplicity Q G = 0 := by
  by_cases hG : Group.HasCompositionSeries G
  · obtain ⟨s, hs⟩ := hG; rw [← s.factorMultiplicity_eq_compositionMultiplicity Q hs]
    exact s.factorMultiplicity_eq_zero_of_not_isSimpleGroup hQ
  · exact Group.compositionMultiplicity_eq_zero_of_not_hasCompositionSeries Q hG

/-- Invariance of `Group.compositionMultiplicity` across `eQ : Q ≃* Q'`. -/
theorem Group.compositionMultiplicity_congr_left (eQ : Q ≃* Q') :
    Group.compositionMultiplicity Q G = Group.compositionMultiplicity Q' G := by
  by_cases hG : Group.HasCompositionSeries G
  · obtain ⟨s, hs⟩ := hG; rw [← s.factorMultiplicity_eq_compositionMultiplicity Q hs,
      ← s.factorMultiplicity_eq_compositionMultiplicity Q' hs, s.factorMultiplicity_congr eQ]
  · rw [compositionMultiplicity_eq_zero_of_not_hasCompositionSeries Q hG,
      compositionMultiplicity_eq_zero_of_not_hasCompositionSeries Q' hG]
end TargetMultiplicity
/-- Invariance of `Group.compositionMultiplicity` across `eQ : Q ≃* Q'` and `eG : G ≃* G'`. -/
theorem Group.compositionMultiplicity_congr (eQ : Q ≃* Q') (eG : G ≃* G') :
    Group.compositionMultiplicity Q G = Group.compositionMultiplicity Q' G' :=
  (Group.compositionMultiplicity_congr_left G eQ).trans
    (Group.compositionMultiplicity_congr_right Q' eG)

/-- If `N ⊴ G` and both `N` and `G ⧸ N` admit composition series, then `G` admits one. -/
theorem Group.HasCompositionSeries.of_normal_quotient (N : Subgroup G) [N.Normal]
    (hN : Group.HasCompositionSeries N) (hGN : Group.HasCompositionSeries (G ⧸ N)) :
    Group.HasCompositionSeries G :=
  let ⟨sN, hsN⟩ := hN; let ⟨sQ, hsQ⟩ := hGN
  ⟨CompositionSeries.spliceNormal N sN hsN sQ hsQ,
    Subgroup.isCompositionSeries_spliceNormal N sN hsN sQ hsQ⟩
end Multiplicities

/-! ### Solvability via abelian and prime-order cyclic step factors -/
section Solvability
variable {G : Type*} [Group G] {s : CompositionSeries (Subgroup G)}
/-- A step factor `s.StepFactor i` is abelian iff it is cyclic of prime order. -/
theorem CompositionSeries.isMulCommutative_stepFactor_iff (s : CompositionSeries (Subgroup G))
    (i : Fin s.length) : IsMulCommutative (s.StepFactor i) ↔
      ∃ p : ℕ, p.Prime ∧ Nonempty (s.StepFactor i ≃* Multiplicative (ZMod p)) := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _, ⟨e⟩⟩ ↦ ⟨⟨fun a b ↦ e.injective (by simp [mul_comm])⟩⟩⟩
  have hp : (Nat.card (s.StepFactor i)).Prime := Group.is_simple_iff_prime_card.mp inferInstance
  let _ : Fact (Nat.card (s.StepFactor i)).Prime := ⟨hp⟩
  exact ⟨Nat.card (s.StepFactor i), hp, ⟨(zmodCyclicMulEquiv (isCyclic_of_prime_card rfl)).symm⟩⟩

/-- Every step factor of a subgroup composition series in a solvable group is commutative. -/
theorem CompositionSeries.isMulCommutative_stepFactor_of_isSolvable [Group.IsSolvable G]
    (s : CompositionSeries (Subgroup G)) (i : Fin s.length) :
    IsMulCommutative (s.StepFactor i) := by
  have : Group.IsSolvable (s.StepFactor i) :=
    inferInstanceAs (Group.IsSolvable (↥(s i.succ) ⧸ (s i.castSucc).subgroupOf (s i.succ)))
  by_contra hnc; exact (Group.IsSolvable.commutator_lt_top_of_nontrivial (s.StepFactor i)).ne
    (TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative hnc).commutator_eq_top

/-- Pairwise equivalence `(ii) ↔ (iii)` on step factors of any subgroup composition series. -/
theorem CompositionSeries.forall_isMulCommutative_stepFactor_iff
    (s : CompositionSeries (Subgroup G)) : (∀ i, IsMulCommutative (s.StepFactor i)) ↔
      ∀ i, ∃ p : ℕ, p.Prime ∧ Nonempty (s.StepFactor i ≃* Multiplicative (ZMod p)) :=
  forall_congr' s.isMulCommutative_stepFactor_iff

private theorem finite_solvable_card_of_prime_stepFactors (hhead : s.head = ⊥)
    (hprime : ∀ i, ∃ p : ℕ, p.Prime ∧ Nonempty (s.StepFactor i ≃* Multiplicative (ZMod p)))
    (k : ℕ) (hk : k ≤ s.length) :
    Finite ↥(s ⟨k, Nat.lt_succ_of_le hk⟩) ∧ Group.IsSolvable ↥(s ⟨k, Nat.lt_succ_of_le hk⟩) ∧
      Nat.card ↥(s ⟨k, Nat.lt_succ_of_le hk⟩) =
        ∏ i : Fin k, Nat.card (s.StepFactor ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  induction k with
  | zero =>
    have hsub : Subsingleton ↥(s ⟨0, Nat.lt_succ_of_le hk⟩) := by
      rw [show s ⟨0, Nat.lt_succ_of_le hk⟩ = ⊥ from s.apply_zero.trans hhead]; infer_instance
    refine ⟨Finite.of_subsingleton, inferInstance, ?_⟩
    rw [Fintype.prod_empty]; exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩
  | succ k ih =>
    obtain ⟨hfin_k, hsolv_k, hcard_k⟩ := ih (Nat.le_of_succ_le hk)
    let ik : Fin s.length := ⟨k, hk⟩; let N : Subgroup ↥(s ik.succ) := (s ik.castSucc).subgroupOf _
    have : N.Normal := s.instNormalSubgroupOfStep ik
    have eN : ↥N ≃* ↥(s ik.castSucc) := Subgroup.subgroupOfEquivOfLe (s.isCompositionStep ik).le
    have : Finite ↥(s ik.castSucc) := hfin_k; have hN_fin := Finite.of_equiv _ eN.symm.toEquiv
    obtain ⟨p, hp, ⟨eQ⟩⟩ := hprime ik; have : NeZero p := ⟨hp.ne_zero⟩
    have : Finite (↥(s ik.succ) ⧸ N) := Finite.of_equiv _ eQ.symm.toEquiv
    refine ⟨(QuotientGroup.mk' N).finite_iff_finite_ker_range.mpr
        ⟨by rw [QuotientGroup.ker_mk']; exact hN_fin,
         by rw [QuotientGroup.range_mk']; exact Finite.of_equiv _ Subgroup.topEquiv.symm.toEquiv⟩,
      @Group.isSolvable_of_subgroup_quotient _ _ N ‹_› (eN.symm.isSolvable_congr.mp hsolv_k)
        (eQ.isSolvable_congr.mpr inferInstance), ?_⟩
    change Nat.card ↥(s ik.succ) = _
    rw [← Subgroup.card_mul_index N, Nat.card_congr eN.toEquiv, Subgroup.index_eq_card]
    change Nat.card ↥(s ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) *
      Nat.card (s.StepFactor ik) = _; rw [hcard_k, Fin.prod_univ_castSucc]; rfl

/-- Under prime-order cyclicity of step factors, `G` is finite solvable of order `∏ i, |Fᵢ|`. -/
theorem Subgroup.IsCompositionSeries.finite_and_isSolvable_and_natCard_of_forall_prime_mulEquiv
    (hs : Subgroup.IsCompositionSeries s)
    (hprime : ∀ i, ∃ p : ℕ, p.Prime ∧ Nonempty (s.StepFactor i ≃* Multiplicative (ZMod p))) :
    Finite G ∧ Group.IsSolvable G ∧ Nat.card G = ∏ i, Nat.card (s.StepFactor i) := by
  obtain ⟨hfin, hsolv, hcard⟩ :=
    finite_solvable_card_of_prime_stepFactors hs.head_eq_bot hprime s.length le_rfl
  have : Finite ↥s.last := hfin
  have eTop : ↥s.last ≃* G := (MulEquiv.subgroupCongr hs.last_eq_top).trans Subgroup.topEquiv
  exact ⟨Finite.of_equiv _ eTop.toEquiv, eTop.isSolvable_congr.mp hsolv,
    (Nat.card_congr eTop.symm.toEquiv).trans hcard⟩

/-- **Characterization of solvability along a composition series** (`List.TFAE`). -/
theorem Subgroup.IsCompositionSeries.tfae_isSolvable (hs : Subgroup.IsCompositionSeries s) :
    List.TFAE [Group.IsSolvable G, ∀ i, IsMulCommutative (s.StepFactor i),
      ∀ i, ∃ p : ℕ, p.Prime ∧ Nonempty (s.StepFactor i ≃* Multiplicative (ZMod p))] := by
  tfae_have 1 → 2 := fun _ i ↦ s.isMulCommutative_stepFactor_of_isSolvable i
  tfae_have 2 → 3 := fun h i ↦ (s.isMulCommutative_stepFactor_iff i).mp (h i)
  tfae_have 3 → 1 := fun h ↦ (hs.finite_and_isSolvable_and_natCard_of_forall_prime_mulEquiv h).2.1
  tfae_finish

/-- Pairwise equivalence `(i) ↔ (ii)` of `Subgroup.IsCompositionSeries.tfae_isSolvable`. -/
theorem Subgroup.IsCompositionSeries.isSolvable_iff_forall_isMulCommutative_stepFactor
    (hs : Subgroup.IsCompositionSeries s) :
    Group.IsSolvable G ↔ ∀ i, IsMulCommutative (s.StepFactor i) := hs.tfae_isSolvable.out 1 2

/-- Pairwise equivalence `(i) ↔ (iii)` of `Subgroup.IsCompositionSeries.tfae_isSolvable`. -/
theorem Subgroup.IsCompositionSeries.isSolvable_iff_forall_exists_prime_stepFactor_mulEquiv
    (hs : Subgroup.IsCompositionSeries s) : Group.IsSolvable G ↔
      ∀ i, ∃ p : ℕ, p.Prime ∧ Nonempty (s.StepFactor i ≃* Multiplicative (ZMod p)) :=
  hs.tfae_isSolvable.out 1 3

/-- Any solvable group `G` admitting a composition series `s` is automatically finite. -/
theorem Subgroup.IsCompositionSeries.finite_of_isSolvable [Group.IsSolvable G]
    (hs : Subgroup.IsCompositionSeries s) : Finite G :=
  (hs.finite_and_isSolvable_and_natCard_of_forall_prime_mulEquiv
    (hs.isSolvable_iff_forall_exists_prime_stepFactor_mulEquiv.mp inferInstance)).1

/-- Any solvable group `G` admitting `s` has order `∏ i, Nat.card (s.StepFactor i)`. -/
theorem Subgroup.IsCompositionSeries.natCard_eq_prod_stepFactor_of_isSolvable [Group.IsSolvable G]
    (hs : Subgroup.IsCompositionSeries s) : Nat.card G = ∏ i, Nat.card (s.StepFactor i) :=
  (hs.finite_and_isSolvable_and_natCard_of_forall_prime_mulEquiv
    (hs.isSolvable_iff_forall_exists_prime_stepFactor_mulEquiv.mp inferInstance)).2.2

/-- Under abelian step factors, `G` is finite of order `∏ i, Nat.card (s.StepFactor i)`. -/
theorem Subgroup.IsCompositionSeries.finite_and_natCard_eq_prod_of_forall_isMulCommutative
    (hs : Subgroup.IsCompositionSeries s) (hcomm : ∀ i, IsMulCommutative (s.StepFactor i)) :
    Finite G ∧ Nat.card G = ∏ i, Nat.card (s.StepFactor i) := by
  have := hs.isSolvable_iff_forall_isMulCommutative_stepFactor.mpr hcomm
  exact ⟨hs.finite_of_isSolvable, hs.natCard_eq_prod_stepFactor_of_isSolvable⟩
end Solvability

/-! ### Non-vacuity and separating witnesses (`Perm (Fin 3)`, `A₅`, and `Multiplicative ℤ`) -/
section Witnesses
private noncomputable def permFinThreeBotAltMulEquiv :
    (↥(alternatingGroup (Fin 3)) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 3))).subgroupOf _) ≃*
      Multiplicative (ZMod 3) :=
  (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf _)).trans
    (QuotientGroup.quotientBot.trans TauCeti.alternatingGroupFinThreeZModMulEquiv.symm)

private noncomputable def permFinThreeAltTopQuotMulEquiv :
    (↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) ⧸ (alternatingGroup (Fin 3)).subgroupOf ⊤) ≃*
      (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
  QuotientGroup.congr _ _ Subgroup.topEquiv (by ext x; simp [Subgroup.mem_subgroupOf])

private theorem natCard_permFinThree_quotient_alt :
    Nat.card (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 :=
  (Subgroup.index_eq_card (alternatingGroup (Fin 3))).symm.trans alternatingGroup.index_eq_two

/-- `⊥ ⊲ alternatingGroup (Fin 3)` is a composition step in `Equiv.Perm (Fin 3)`. -/
theorem Equiv.Perm.isCompositionStep_bot_alternatingGroup_fin_three :
    (⊥ : Subgroup (Equiv.Perm (Fin 3))).IsCompositionStep (alternatingGroup (Fin 3)) :=
  Subgroup.isCompositionStep_iff.mpr ⟨Subgroup.isNormalStep_bot _, by
    have : IsSimpleGroup (Multiplicative (ZMod 3)) :=
      Group.is_simple_iff_prime_card.mpr (by simp [Nat.prime_three])
    exact permFinThreeBotAltMulEquiv.isSimpleGroup⟩

/-- `alternatingGroup (Fin 3) ⊲ ⊤` is a composition step in `Equiv.Perm (Fin 3)`. -/
theorem Equiv.Perm.isCompositionStep_alternatingGroup_top_fin_three :
    (alternatingGroup (Fin 3)).IsCompositionStep ⊤ := by
  have hnorm := Subgroup.isNormalStep_top_iff (H := alternatingGroup (Fin 3)).mpr inferInstance
  refine Subgroup.isCompositionStep_iff.mpr ⟨hnorm, ?_⟩
  have := hnorm.normal_subgroupOf; let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := isSimpleGroup_of_prime_card natCard_permFinThree_quotient_alt
  exact permFinThreeAltTopQuotMulEquiv.isSimpleGroup

/-- `(⊥, ⊤)` is *not* a composition step in `Equiv.Perm (Fin 3)`. -/
theorem Equiv.Perm.not_isCompositionStep_bot_top_fin_three :
    ¬ (⊥ : Subgroup (Equiv.Perm (Fin 3))).IsCompositionStep ⊤ := by
  rw [Subgroup.isCompositionStep_bot_top_iff]; intro hS
  rcases hS.eq_bot_or_eq_top_of_normal (alternatingGroup (Fin 3)) with hbot | htop
  · exact (by decide : finRotate 3 ≠ 1) (Subgroup.mem_bot.mp
      (hbot ▸ Equiv.Perm.mem_alternatingGroup.mpr (by decide)))
  · exact mt Equiv.Perm.mem_alternatingGroup.mp (by decide)
      (htop.symm ▸ Subgroup.mem_top (Equiv.swap (0 : Fin 3) 1))

/-- Explicit length-`2` composition series `⊥ ⊲ A₃ ⊲ ⊤` of `Equiv.Perm (Fin 3)`. -/
@[expose] def Equiv.Perm.finThreeCompositionSeries :
    CompositionSeries (Subgroup (Equiv.Perm (Fin 3))) :=
  ⟨2, ![⊥, alternatingGroup (Fin 3), ⊤], fun i ↦ by
    fin_cases i; exacts [Equiv.Perm.isCompositionStep_bot_alternatingGroup_fin_three,
      Equiv.Perm.isCompositionStep_alternatingGroup_top_fin_three]⟩

/-- The explicit composition series of `Equiv.Perm (Fin 3)` has length `2`. -/
@[simp, grind =] theorem Equiv.Perm.finThreeCompositionSeries_length :
    Equiv.Perm.finThreeCompositionSeries.length = 2 := rfl

/-- `Equiv.Perm.finThreeCompositionSeries` is a full-group composition series of `Perm (Fin 3)`. -/
theorem Equiv.Perm.isCompositionSeries_finThreeCompositionSeries :
    Subgroup.IsCompositionSeries Equiv.Perm.finThreeCompositionSeries := ⟨rfl, rfl⟩

private noncomputable def permFinThreeStepZeroMulEquiv :
    Equiv.Perm.finThreeCompositionSeries.StepFactor ⟨0, by decide⟩ ≃* Multiplicative (ZMod 3) :=
  permFinThreeBotAltMulEquiv

private noncomputable def permFinThreeStepOneMulEquiv :
    Equiv.Perm.finThreeCompositionSeries.StepFactor ⟨1, by decide⟩ ≃* Multiplicative (ZMod 2) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  permFinThreeAltTopQuotMulEquiv.trans
    (mulEquivOfPrimeCardEq natCard_permFinThree_quotient_alt (by simp))

private theorem isEmpty_zmodThree_mulEquiv_zmodTwo :
    IsEmpty (Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 2)) :=
  ⟨fun e ↦ by have h := Nat.card_congr e.toEquiv; simp at h⟩

/-- In `Equiv.Perm (Fin 3)`, `Multiplicative (ZMod 3)` occurs with multiplicity `1`. -/
theorem Equiv.Perm.compositionMultiplicity_zmod_three_fin_three :
    Group.compositionMultiplicity (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 3)) = 1 := by
  rw [← Equiv.Perm.finThreeCompositionSeries.factorMultiplicity_eq_compositionMultiplicity _
      Equiv.Perm.isCompositionSeries_finThreeCompositionSeries,
    CompositionSeries.factorMultiplicity_def]
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ Subtype.ext ?_⟩,
    ⟨⟨⟨0, by decide⟩, ⟨permFinThreeStepZeroMulEquiv⟩⟩⟩⟩
  fin_cases i <;> fin_cases j <;> first | rfl |
    (obtain ⟨e⟩ := hj; exact (isEmpty_zmodThree_mulEquiv_zmodTwo.false
      (e.symm.trans permFinThreeStepOneMulEquiv)).elim) |
    (obtain ⟨e⟩ := hi; exact (isEmpty_zmodThree_mulEquiv_zmodTwo.false
      (e.symm.trans permFinThreeStepOneMulEquiv)).elim)

/-- In `Equiv.Perm (Fin 3)`, `Multiplicative (ZMod 2)` occurs with multiplicity `1`. -/
theorem Equiv.Perm.compositionMultiplicity_zmod_two_fin_three :
    Group.compositionMultiplicity (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) = 1 := by
  rw [← Equiv.Perm.finThreeCompositionSeries.factorMultiplicity_eq_compositionMultiplicity _
      Equiv.Perm.isCompositionSeries_finThreeCompositionSeries,
    CompositionSeries.factorMultiplicity_def]
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ Subtype.ext ?_⟩,
    ⟨⟨⟨1, by decide⟩, ⟨permFinThreeStepOneMulEquiv⟩⟩⟩⟩
  fin_cases i <;> fin_cases j <;> first | rfl |
    (obtain ⟨e⟩ := hi; exact (isEmpty_zmodThree_mulEquiv_zmodTwo.false
      (permFinThreeStepZeroMulEquiv.symm.trans e)).elim) |
    (obtain ⟨e⟩ := hj; exact (isEmpty_zmodThree_mulEquiv_zmodTwo.false
      (permFinThreeStepZeroMulEquiv.symm.trans e)).elim)

/-- The alternating group `alternatingGroup (Fin 5)` admits a composition series. -/
theorem Group.hasCompositionSeries_alternatingGroup_fin_five :
    Group.HasCompositionSeries (alternatingGroup (Fin 5)) :=
  Group.hasCompositionSeries_of_finite (alternatingGroup (Fin 5))

/-- The infinite cyclic group `Multiplicative ℤ` does *not* admit a composition series. -/
theorem Group.not_hasCompositionSeries_multiplicative_int :
    ¬ Group.HasCompositionSeries (Multiplicative ℤ) := by
  rintro ⟨_, hs⟩; have := hs.finite_of_isSolvable; exact not_finite (Multiplicative ℤ)
end Witnesses
