module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.OrbitEquivalence.Profinite
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Mod-Zero Measurable Factors, Conjugacy, and Amenable Kolmogorov–Sinai Entropy

Mod-zero measurable factor maps (`MulAction.IsModZeroFactorMap`), mod-zero measurable factorhood
(`MulAction.IsModZeroFactor`), mod-zero measurable conjugacy (`MulAction.IsModZeroConjugate`),
strict `G`-invariant conull Borel realization for countable group actions on standard Borel
probability spaces, factor transfer of ergodicity (`ErgodicSMul`) and essential freeness
(`MulAction.IsEssentiallyFree`), finite-subset dynamical partition refinements
(`Finpartition.groupRefinement`), and Ornstein–Weiss amenable Kolmogorov–Sinai entropy
(`MeasureTheory.amenablePartitionEntropy`, `MeasureTheory.amenableKSEntropy`) with Rokhlin–Sinai
conditional subadditivity, factor monotonicity, mod-zero conjugacy invariance, and vanishing on
trivial actions of infinite groups.

## Main declarations

- `MulAction.IsModZeroFactorMap`, `MulAction.IsModZeroFactor`, `MulAction.IsModZeroConjugate`:
  mod-zero measurable factor maps, factorhood, and conjugacy for group actions on measure spaces.
- `MulAction.isModZeroConjugate_iff_exists_invariant_conull_equiv`: invariant conull measurable
  realization of mod-zero measurable conjugacy on standard Borel probability spaces.
- `MulAction.IsModZeroFactorMap.ergodicSMul`, `MulAction.IsModZeroFactorMap.isEssentiallyFree`,
  `MulAction.IsModZeroConjugate.ergodicSMul_iff`,
  `MulAction.IsModZeroConjugate.isEssentiallyFree_iff`: downward ergodicity transfer and upward
  essential-freeness transfer along mod-zero factor maps.
- `Finpartition.groupRefinement`: finite-subset dynamical refinement
  `P^F = ⨅_{g ∈ F} P.preimage (g • ·)`.
- `MeasureTheory.amenablePartitionEntropy`, `MeasureTheory.amenableKSEntropy`: Ornstein–Weiss
  amenable dynamical partition entropy and amenable Kolmogorov–Sinai entropy.
- `MeasureTheory.partitionEntropy_groupRefinement_le_add`,
  `MeasureTheory.amenablePartitionEntropy_le_add`,
  `MeasureTheory.partitionEntropy_groupRefinement_preimage_eq`,
  `MeasureTheory.amenableKSEntropy_le_of_isModZeroFactor`,
  `MeasureTheory.amenableKSEntropy_congr`,
  `MeasureTheory.amenableKSEntropy_eq_zero_of_trivial`: fundamental conditional-entropy,
  factor-monotonicity, conjugacy-invariance, and trivial-action laws.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal Pointwise symmDiff Topology

namespace MulAction

section ModZeroFactorsAndConjugacy

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable map `π : X → Y` is a mod-zero measurable factor map for `G`-actions on `(X, μ)` and
`(Y, ν)` if `MeasurePreserving π μ ν` and for every `g : G`, `π (g • x) = g • π x` holds for
`μ`-almost every `x`. -/
def IsModZeroFactorMap (G : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (μ : Measure X) (ν : Measure Y) (π : X → Y) : Prop :=
  MeasurePreserving π μ ν ∧ ∀ g : G, ∀ᵐ x ∂μ, π (g • x) = g • π x

/-- `(Y, ν)` is a mod-zero measurable factor of `(X, μ)` if there exists a mod-zero measurable
factor map `π : X → Y` from `(X, μ)` onto `(Y, ν)`. -/
def IsModZeroFactor (G : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (ν : Measure Y) (μ : Measure X) : Prop :=
  ∃ π : X → Y, IsModZeroFactorMap G μ ν π

/-- Two `G`-actions `(X, μ)` and `(Y, ν)` are mod-zero measurably conjugate if there exist mod-zero
measurable factor maps `φ : X → Y` and `ψ : Y → X` that are mutually inverse almost everywhere. -/
def IsModZeroConjugate (G : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (μ : Measure X) (ν : Measure Y) : Prop :=
  ∃ (φ : X → Y) (ψ : Y → X),
    IsModZeroFactorMap G μ ν φ ∧ IsModZeroFactorMap G ν μ ψ ∧
      (∀ᵐ x ∂μ, ψ (φ x) = x) ∧ (∀ᵐ y ∂ν, φ (ψ y) = y)

variable {G Z : Type*} [Group G] [MeasurableSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- Definitional characterization of `MulAction.IsModZeroFactorMap`. -/
@[simp, grind =]
lemma isModZeroFactorMap_iff {μ : Measure X} {ν : Measure Y} {π : X → Y} :
    IsModZeroFactorMap G μ ν π ↔
      MeasurePreserving π μ ν ∧ ∀ g : G, ∀ᵐ x ∂μ, π (g • x) = g • π x := Iff.rfl

/-- Measure preservation extracted from `MulAction.IsModZeroFactorMap`. -/
theorem IsModZeroFactorMap.measurePreserving {μ : Measure X} {ν : Measure Y} {π : X → Y}
    (hπ : IsModZeroFactorMap G μ ν π) : MeasurePreserving π μ ν := hπ.1

/-- Almost-everywhere `G`-equivariance extracted from `MulAction.IsModZeroFactorMap`. -/
theorem IsModZeroFactorMap.ae_equivariant {μ : Measure X} {ν : Measure Y} {π : X → Y}
    (hπ : IsModZeroFactorMap G μ ν π) (g : G) : ∀ᵐ x ∂μ, π (g • x) = g • π x := hπ.2 g

/-- The identity map is a mod-zero measurable factor map on `(X, μ)`. -/
theorem IsModZeroFactorMap.id (μ : Measure X) : IsModZeroFactorMap G μ μ (id : X → X) :=
  ⟨MeasurePreserving.id μ, fun _ ↦ Eventually.of_forall fun _ ↦ rfl⟩

/-- Composition of mod-zero measurable factor maps is a mod-zero measurable factor map. -/
theorem IsModZeroFactorMap.comp {μ : Measure X} {ν : Measure Y} {η : Measure Z}
    {π₂ : Y → Z} {π₁ : X → Y}
    (h₂ : IsModZeroFactorMap G ν η π₂) (h₁ : IsModZeroFactorMap G μ ν π₁) :
    IsModZeroFactorMap G μ η (π₂ ∘ π₁) := by
  refine ⟨h₂.1.comp h₁.1, fun g ↦ ?_⟩
  filter_upwards [h₁.2 g, h₁.1.quasiMeasurePreserving.ae_eq_comp (h₂.2 g)] with x hx₁ hx₂
  change π₂ (π₁ (g • x)) = g • π₂ (π₁ x)
  rw [hx₁]
  exact hx₂

/-- Definitional characterization of `MulAction.IsModZeroFactor`. -/
@[simp, grind =]
lemma isModZeroFactor_iff {μ : Measure X} {ν : Measure Y} :
    IsModZeroFactor G ν μ ↔ ∃ π : X → Y, IsModZeroFactorMap G μ ν π := Iff.rfl

/-- Mod-zero measurable factorhood is reflexive. -/
theorem IsModZeroFactor.refl (μ : Measure X) : IsModZeroFactor G μ μ :=
  ⟨id, IsModZeroFactorMap.id μ⟩

/-- Mod-zero measurable factorhood is transitive. -/
theorem IsModZeroFactor.trans {μ : Measure X} {ν : Measure Y} {η : Measure Z}
    (h₁ : IsModZeroFactor G η ν) (h₂ : IsModZeroFactor G ν μ) :
    IsModZeroFactor G η μ := by
  obtain ⟨π₁, hπ₁⟩ := h₁
  obtain ⟨π₂, hπ₂⟩ := h₂
  exact ⟨π₁ ∘ π₂, hπ₁.comp hπ₂⟩

/-- Definitional characterization of `MulAction.IsModZeroConjugate`. -/
@[simp, grind =]
lemma isModZeroConjugate_iff {μ : Measure X} {ν : Measure Y} :
    IsModZeroConjugate G μ ν ↔
      ∃ (φ : X → Y) (ψ : Y → X),
        IsModZeroFactorMap G μ ν φ ∧ IsModZeroFactorMap G ν μ ψ ∧
          (∀ᵐ x ∂μ, ψ (φ x) = x) ∧ (∀ᵐ y ∂ν, φ (ψ y) = y) := Iff.rfl

/-- Mod-zero measurable conjugacy is reflexive. -/
theorem IsModZeroConjugate.refl (μ : Measure X) : IsModZeroConjugate G μ μ :=
  ⟨id, id, IsModZeroFactorMap.id μ, IsModZeroFactorMap.id μ,
    Eventually.of_forall fun _ ↦ rfl, Eventually.of_forall fun _ ↦ rfl⟩

/-- Mod-zero measurable conjugacy is symmetric. -/
theorem IsModZeroConjugate.symm {μ : Measure X} {ν : Measure Y}
    (h : IsModZeroConjugate G μ ν) : IsModZeroConjugate G ν μ := by
  obtain ⟨φ, ψ, hφ, hψ, hleft, hright⟩ := h
  exact ⟨ψ, φ, hψ, hφ, hright, hleft⟩

/-- Mod-zero measurable conjugacy is transitive. -/
theorem IsModZeroConjugate.trans {μ : Measure X} {ν : Measure Y} {η : Measure Z}
    (h₁ : IsModZeroConjugate G μ ν) (h₂ : IsModZeroConjugate G ν η) :
    IsModZeroConjugate G μ η := by
  obtain ⟨φ₁, ψ₁, hφ₁, hψ₁, hl₁, hr₁⟩ := h₁
  obtain ⟨φ₂, ψ₂, hφ₂, hψ₂, hl₂, hr₂⟩ := h₂
  refine ⟨φ₂ ∘ φ₁, ψ₁ ∘ ψ₂, hφ₂.comp hφ₁, hψ₁.comp hψ₂, ?_, ?_⟩
  · filter_upwards [hl₁, hφ₁.1.quasiMeasurePreserving.ae_eq_comp hl₂] with x hx₁ hx₂
    change ψ₁ (ψ₂ (φ₂ (φ₁ x))) = x
    have hx₂' : ψ₂ (φ₂ (φ₁ x)) = φ₁ x := hx₂
    rw [hx₂', hx₁]
  · filter_upwards [hr₂, hψ₂.1.quasiMeasurePreserving.ae_eq_comp hr₁] with z hz₂ hz₁
    change φ₂ (φ₁ (ψ₁ (ψ₂ z))) = z
    have hz₁' : φ₁ (ψ₁ (ψ₂ z)) = ψ₂ z := hz₁
    rw [hz₁', hz₂]

/-- Every everywhere `G`-equivariant measure-preserving measurable equivalence `X ≃ᵐ Y` induces a
mod-zero measurable conjugacy. -/
theorem IsModZeroConjugate.of_measurableEquiv {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (heq : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    IsModZeroConjugate G μ ν := by
  refine ⟨e, e.symm, ⟨he, fun g ↦ Eventually.of_forall (heq g)⟩,
    ⟨he.symm e, fun g ↦ Eventually.of_forall fun y ↦ ?_⟩,
    Eventually.of_forall e.symm_apply_apply, Eventually.of_forall e.apply_symm_apply⟩
  apply e.injective
  rw [e.apply_symm_apply, heq g (e.symm y), e.apply_symm_apply]

/-- Mod-zero measurable conjugacy `(X, μ) ≃ (Y, ν)` makes `(Y, ν)` a mod-zero factor of `(X, μ)`. -/
theorem IsModZeroConjugate.isModZeroFactor_right {μ : Measure X} {ν : Measure Y}
    (h : IsModZeroConjugate G μ ν) : IsModZeroFactor G ν μ := by
  obtain ⟨φ, _, hφ, _, _, _⟩ := h
  exact ⟨φ, hφ⟩

/-- Mod-zero measurable conjugacy `(X, μ) ≃ (Y, ν)` makes `(X, μ)` a mod-zero factor of `(Y, ν)`. -/
theorem IsModZeroConjugate.isModZeroFactor_left {μ : Measure X} {ν : Measure Y}
    (h : IsModZeroConjugate G μ ν) : IsModZeroFactor G μ ν :=
  h.symm.isModZeroFactor_right

private lemma measurePreserving_dite_of_comap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hsc : μ sᶜ = 0) (htc : ν tᶜ = 0)
    [DecidablePred (· ∈ s)] (y₀ : β) (Φ : s ≃ᵐ t)
    (hΦ : MeasurePreserving Φ (μ.comap Subtype.val) (ν.comap Subtype.val)) :
    MeasurePreserving (fun x ↦ if hx : x ∈ s then (Φ ⟨x, hx⟩).val else y₀) μ ν := by
  let f : α → β := fun x ↦ if hx : x ∈ s then (Φ ⟨x, hx⟩).val else y₀
  have hf_meas : Measurable f :=
    Measurable.dite (measurable_subtypeVal.comp Φ.measurable) measurable_const hs
  refine ⟨hf_meas, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hf_meas hB]
  have hae_B : (f ⁻¹' B : Set α) =ᵐ[μ] Subtype.val '' (Φ ⁻¹' (Subtype.val ⁻¹' B)) := by
    filter_upwards [mem_ae_iff.mpr hsc] with x hx
    refine ⟨fun hm ↦ ⟨⟨x, hx⟩, by simpa [f, hx] using hm, rfl⟩, ?_⟩
    rintro ⟨⟨x', hx'⟩, hm, rfl⟩
    simpa [f, hx'] using hm
  have hae_t : (Subtype.val '' (Subtype.val ⁻¹' B : Set t) : Set β) =ᵐ[ν] B := by
    filter_upwards [mem_ae_iff.mpr htc] with y hy
    exact ⟨fun ⟨⟨_, _⟩, hm, rfl⟩ ↦ hm, fun hm ↦ ⟨⟨y, hy⟩, hm, rfl⟩⟩
  rw [measure_congr hae_B, ← Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ ↦ hs.subtype_image) _ (Φ.measurable (hB.preimage measurable_subtypeVal)),
    hΦ.measure_preimage (hB.preimage measurable_subtypeVal).nullMeasurableSet,
    Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ ↦ ht.subtype_image) _ (hB.preimage measurable_subtypeVal),
    measure_congr hae_t]

private lemma exists_invariant_conull_equiv_of_isModZeroConjugate
    [Countable G] [MeasurableConstSMul G X] [MeasurableConstSMul G Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    {μ : Measure X} {ν : Measure Y}
    [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G Y ν]
    (h : IsModZeroConjugate G μ ν) :
    ∃ (X₀ : Set X) (Y₀ : Set Y) (_ : MeasurableSet X₀) (_ : MeasurableSet Y₀),
      μ X₀ᶜ = 0 ∧ ν Y₀ᶜ = 0 ∧
      ∃ (hX₀_inv : ∀ g : G, ∀ x ∈ X₀, g • x ∈ X₀),
        (∀ g : G, ∀ y ∈ Y₀, g • y ∈ Y₀) ∧
        ∃ Φ : X₀ ≃ᵐ Y₀,
          MeasurePreserving Φ (μ.comap Subtype.val) (ν.comap Subtype.val) ∧
          ∀ (g : G) (x : X₀), (Φ ⟨g • x.val, hX₀_inv g x.val x.property⟩ : Y) = g • (Φ x : Y) := by
  rcases h with ⟨φ, ψ, hφ, hψ, hleft, hright⟩
  let A₀ : Set X := {x | ψ (φ x) = x} ∩ ⋂ g : G, {x | φ (g • x) = g • φ x}
  let B₀ : Set Y := {y | φ (ψ y) = y} ∩ ⋂ g : G, {y | ψ (g • y) = g • ψ y}
  have hA₀_meas : MeasurableSet A₀ :=
    (measurableSet_eq_fun (hψ.1.measurable.comp hφ.1.measurable) measurable_id).inter
      (MeasurableSet.iInter fun g ↦
        measurableSet_eq_fun (hφ.1.measurable.comp (measurable_const_smul g))
          ((measurable_const_smul g).comp hφ.1.measurable))
  have hB₀_meas : MeasurableSet B₀ :=
    (measurableSet_eq_fun (hφ.1.measurable.comp hψ.1.measurable) measurable_id).inter
      (MeasurableSet.iInter fun g ↦
        measurableSet_eq_fun (hψ.1.measurable.comp (measurable_const_smul g))
          ((measurable_const_smul g).comp hψ.1.measurable))
  have hA₀_ae : ∀ᵐ x ∂μ, x ∈ A₀ :=
    hleft.and ((ae_all_iff.mpr hφ.2).mono fun _ hx ↦ Set.mem_iInter.mpr hx)
  have hB₀_ae : ∀ᵐ y ∂ν, y ∈ B₀ :=
    hright.and ((ae_all_iff.mpr hψ.2).mono fun _ hy ↦ Set.mem_iInter.mpr hy)
  let A₁ : Set X := A₀ ∩ φ ⁻¹' B₀
  have hA₁_meas : MeasurableSet A₁ := hA₀_meas.inter (hB₀_meas.preimage hφ.1.measurable)
  have hA₁_ae : ∀ᵐ x ∂μ, x ∈ A₁ :=
    hA₀_ae.and (hφ.1.quasiMeasurePreserving.tendsto_ae.eventually hB₀_ae)
  let X₀ : Set X := ⋂ h : G, (h • ·) ⁻¹' A₁
  let B₁ : Set Y := B₀ ∩ ψ ⁻¹' A₁
  have hB₁_meas : MeasurableSet B₁ := hB₀_meas.inter (hA₁_meas.preimage hψ.1.measurable)
  have hB₁_ae : ∀ᵐ y ∂ν, y ∈ B₁ :=
    hB₀_ae.and (hψ.1.quasiMeasurePreserving.tendsto_ae.eventually hA₁_ae)
  let Y₀ : Set Y := ⋂ h : G, (h • ·) ⁻¹' B₁
  have hX₀_meas : MeasurableSet X₀ :=
    MeasurableSet.iInter fun h ↦ hA₁_meas.preimage (measurable_const_smul h)
  have hY₀_meas : MeasurableSet Y₀ :=
    MeasurableSet.iInter fun h ↦ hB₁_meas.preimage (measurable_const_smul h)
  have hX₀_ae : ∀ᵐ x ∂μ, x ∈ X₀ :=
    (ae_all_iff.mpr fun h : G ↦
      (measurePreserving_smul h μ).quasiMeasurePreserving.tendsto_ae.eventually hA₁_ae).mono
      fun _ hx ↦ Set.mem_iInter.mpr hx
  have hY₀_ae : ∀ᵐ y ∂ν, y ∈ Y₀ :=
    (ae_all_iff.mpr fun h : G ↦
      (measurePreserving_smul h ν).quasiMeasurePreserving.tendsto_ae.eventually hB₁_ae).mono
      fun _ hy ↦ Set.mem_iInter.mpr hy
  have hX₀_inv : ∀ (g : G), ∀ x ∈ X₀, g • x ∈ X₀ := fun g x hx ↦
    Set.mem_iInter.mpr fun h ↦ by simpa [mul_smul] using Set.mem_iInter.mp hx (h * g)
  have hY₀_inv : ∀ (g : G), ∀ y ∈ Y₀, g • y ∈ Y₀ := fun g y hy ↦
    Set.mem_iInter.mpr fun h ↦ by simpa [mul_smul] using Set.mem_iInter.mp hy (h * g)
  have hφ_to : ∀ x ∈ X₀, φ x ∈ Y₀ := fun x hx ↦ Set.mem_iInter.mpr fun h ↦ by
    have hx_one : x ∈ A₁ := by simpa using Set.mem_iInter.mp hx 1
    have hx_h : h • x ∈ A₁ := Set.mem_iInter.mp hx h
    rw [Set.mem_preimage, ← Set.mem_iInter.mp hx_one.1.2 h]
    exact ⟨hx_h.2, show ψ (φ (h • x)) ∈ A₁ from hx_h.1.1.symm ▸ hx_h⟩
  have hψ_to : ∀ y ∈ Y₀, ψ y ∈ X₀ := fun y hy ↦ Set.mem_iInter.mpr fun h ↦ by
    have hy_one : y ∈ B₁ := by simpa using Set.mem_iInter.mp hy 1
    rw [Set.mem_preimage, ← Set.mem_iInter.mp hy_one.1.2 h]
    exact (Set.mem_iInter.mp hy h).2
  let Φ : X₀ ≃ᵐ Y₀ :=
    { toFun := fun x ↦ ⟨φ x.val, hφ_to x.val x.property⟩
      invFun := fun y ↦ ⟨ψ y.val, hψ_to y.val y.property⟩
      left_inv := fun x ↦ Subtype.ext (by simpa using (mem_iInter.mp x.property (1 : G)).1.1)
      right_inv := fun y ↦ Subtype.ext (by simpa using (mem_iInter.mp y.property (1 : G)).1.1)
      measurable_toFun := (hφ.1.measurable.comp measurable_subtypeVal).subtype_mk
      measurable_invFun := (hψ.1.measurable.comp measurable_subtypeVal).subtype_mk }
  have hΦ_mp : MeasurePreserving Φ (μ.comap Subtype.val) (ν.comap Subtype.val) := by
    refine ⟨Φ.measurable, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply Φ.measurable hs,
      Measure.comap_apply Subtype.val Subtype.coe_injective
        (fun _ ↦ hX₀_meas.subtype_image) _ (Φ.measurable hs),
      Measure.comap_apply Subtype.val Subtype.coe_injective
        (fun _ ↦ hY₀_meas.subtype_image) _ hs]
    have hpre_sub : (Subtype.val '' (Φ ⁻¹' s) : Set X) = X₀ ∩ φ ⁻¹' (Subtype.val '' s) := by
      ext x
      refine ⟨fun ⟨⟨x', hx'⟩, hm, h⟩ ↦ h ▸ ⟨hx', ⟨φ x', hφ_to x' hx'⟩, hm, rfl⟩, ?_⟩
      rintro ⟨hx, ⟨y, hy⟩, hys, hyx⟩
      have hxy : (⟨φ x, hφ_to x hx⟩ : Y₀) = ⟨y, hy⟩ := Subtype.ext hyx.symm
      exact ⟨⟨x, hx⟩, by simpa [Φ, hxy] using hys, rfl⟩
    have hae_X : (X₀ ∩ φ ⁻¹' (Subtype.val '' s) : Set X) =ᵐ[μ] φ ⁻¹' (Subtype.val '' s) := by
      filter_upwards [hX₀_ae] with x hx using ⟨And.right, fun h ↦ ⟨hx, h⟩⟩
    rw [hpre_sub, measure_congr hae_X,
      hφ.1.measure_preimage (hY₀_meas.subtype_image hs).nullMeasurableSet]
  refine ⟨X₀, Y₀, hX₀_meas, hY₀_meas, mem_ae_iff.mp hX₀_ae, mem_ae_iff.mp hY₀_ae,
    hX₀_inv, hY₀_inv, Φ, hΦ_mp, fun g x ↦ ?_⟩
  have hx_one : x.val ∈ A₁ := by simpa using mem_iInter.mp x.property 1
  exact mem_iInter.mp hx_one.1.2 g

/-- **Invariant conull realization of mod-zero measurable conjugacy**: for countable `G`-actions on
standard Borel probability spaces `(X, μ)` and `(Y, ν)`, mod-zero measurable conjugacy is
equivalent to the existence of strictly `G`-invariant conull measurable subsets `X₀ ⊆ X` and
`Y₀ ⊆ Y` together with an everywhere `G`-equivariant measure-preserving measurable equivalence
`Φ : X₀ ≃ᵐ Y₀` between `μ.comap Subtype.val` and `ν.comap Subtype.val`. -/
theorem isModZeroConjugate_iff_exists_invariant_conull_equiv
    [Countable G] [MeasurableConstSMul G X] [MeasurableConstSMul G Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G Y ν] :
    IsModZeroConjugate G μ ν ↔
      ∃ (X₀ : Set X) (Y₀ : Set Y) (_ : MeasurableSet X₀) (_ : MeasurableSet Y₀),
        μ X₀ᶜ = 0 ∧ ν Y₀ᶜ = 0 ∧
        ∃ (hX₀_inv : ∀ g : G, ∀ x ∈ X₀, g • x ∈ X₀),
          (∀ g : G, ∀ y ∈ Y₀, g • y ∈ Y₀) ∧
          ∃ Φ : X₀ ≃ᵐ Y₀,
            MeasurePreserving Φ (μ.comap Subtype.val) (ν.comap Subtype.val) ∧
            ∀ (g : G) (x : X₀), (Φ ⟨g • x.val, hX₀_inv g x.val x.property⟩ : Y) =
                g • (Φ x : Y) := by
  refine ⟨exists_invariant_conull_equiv_of_isModZeroConjugate, ?_⟩
  rintro ⟨X₀, Y₀, hX₀, hY₀, hX₀c, hY₀c, hX₀_inv, hY₀_inv, Φ, hΦ, hΦ_eq⟩
  classical
  let x_def : X := Classical.choice (nonempty_of_isProbabilityMeasure μ)
  let y_def : Y := Classical.choice (nonempty_of_isProbabilityMeasure ν)
  let φ : X → Y := fun x ↦ if hx : x ∈ X₀ then (Φ ⟨x, hx⟩).val else y_def
  let ψ : Y → X := fun y ↦ if hy : y ∈ Y₀ then (Φ.symm ⟨y, hy⟩).val else x_def
  have hX₀_ae : ∀ᵐ x ∂μ, x ∈ X₀ := mem_ae_iff.mpr hX₀c
  have hY₀_ae : ∀ᵐ y ∂ν, y ∈ Y₀ := mem_ae_iff.mpr hY₀c
  have hφ_mp : MeasurePreserving φ μ ν :=
    measurePreserving_dite_of_comap hX₀ hY₀ hX₀c hY₀c y_def Φ hΦ
  have hψ_mp : MeasurePreserving ψ ν μ :=
    measurePreserving_dite_of_comap hY₀ hX₀ hY₀c hX₀c x_def Φ.symm (hΦ.symm Φ)
  refine ⟨φ, ψ, ⟨hφ_mp, fun g ↦ ?_⟩, ⟨hψ_mp, fun g ↦ ?_⟩, ?_, ?_⟩
  · filter_upwards [hX₀_ae] with x hx
    have hgx : g • x ∈ X₀ := hX₀_inv g x hx
    simp only [φ, hx, hgx, dite_true]
    exact hΦ_eq g ⟨x, hx⟩
  · filter_upwards [hY₀_ae] with y hy
    have hgy : g • y ∈ Y₀ := hY₀_inv g y hy
    simp only [ψ, hy, hgy, dite_true]
    let x₀ : X₀ := Φ.symm ⟨y, hy⟩
    have h1 : Φ ⟨g • x₀.val, hX₀_inv g x₀.val x₀.property⟩ = ⟨g • y, hgy⟩ := by
      apply Subtype.ext
      have heq := hΦ_eq g x₀
      rwa [congrArg Subtype.val (Φ.apply_symm_apply ⟨y, hy⟩)] at heq
    exact congrArg Subtype.val ((congrArg Φ.symm h1).symm.trans (Φ.symm_apply_apply _))
  · filter_upwards [hX₀_ae] with x hx
    simp [φ, ψ, hx, (Φ ⟨x, hx⟩).property]
  · filter_upwards [hY₀_ae] with y hy
    simp [φ, ψ, hy, (Φ.symm ⟨y, hy⟩).property]

/-- **Ergodicity passes downward along mod-zero measurable factor maps**: if `(X, μ)` is ergodic
and `(Y, ν)` carries an invariant measure pushed forward from `μ` via a mod-zero factor map `π`,
then `(Y, ν)` is ergodic. -/
theorem IsModZeroFactorMap.ergodicSMul {μ : Measure X} {ν : Measure Y} {π : X → Y}
    [ErgodicSMul G X μ] [SMulInvariantMeasure G Y ν]
    (hπ : IsModZeroFactorMap G μ ν π) : ErgodicSMul G Y ν where
  toSMulInvariantMeasure := inferInstance
  aeconst_of_forall_preimage_smul_ae_eq {s} hs hinv := by
    rw [← hπ.1.aeconst_preimage hs.nullMeasurableSet]
    refine ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G) (hs.preimage hπ.1.measurable)
      fun g ↦ ?_
    have hpre_eq : ((g • ·) ⁻¹' (π ⁻¹' s) : Set X) =ᵐ[μ] π ⁻¹' ((g • ·) ⁻¹' s) := by
      filter_upwards [hπ.2 g] with x hx
      simp [hx]
    exact hpre_eq.trans (hπ.1.quasiMeasurePreserving.preimage_ae_eq (hinv g))

/-- **Essential freeness passes upward along mod-zero measurable factor maps**: if `G` is countable
and `(Y, ν)` is essentially free, then any `(X, μ)` factoring mod-zero onto `(Y, ν)` is essentially
free. -/
theorem IsModZeroFactorMap.isEssentiallyFree [Countable G] {μ : Measure X} {ν : Measure Y}
    {π : X → Y} [IsEssentiallyFree G Y ν] (hπ : IsModZeroFactorMap G μ ν π) :
    IsEssentiallyFree G X μ := by
  rw [isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero]
  intro g hg
  have hfixY : ν (fixedBy Y g) = 0 :=
    (isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero.mp inferInstance) g hg
  have hnot_fixY : ∀ᵐ y ∂ν, g • y ≠ y := by
    rw [ae_iff]
    simpa [fixedBy] using hfixY
  have hpull : ∀ᵐ x ∂μ, g • π x ≠ π x :=
    hπ.1.quasiMeasurePreserving.tendsto_ae.eventually hnot_fixY
  have hnot_fixX : ∀ᵐ x ∂μ, g • x ≠ x := by
    filter_upwards [hπ.2 g, hpull] with x hx hne hgx
    exact hne (hx.symm.trans (congrArg π hgx))
  rw [ae_iff] at hnot_fixX
  simpa [fixedBy] using hnot_fixX

/-- Mod-zero measurable conjugacy preserves ergodicity (`ErgodicSMul`). -/
theorem IsModZeroConjugate.ergodicSMul_iff {μ : Measure X} {ν : Measure Y}
    [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G Y ν]
    (h : IsModZeroConjugate G μ ν) : ErgodicSMul G X μ ↔ ErgodicSMul G Y ν := by
  obtain ⟨φ, ψ, hφ, hψ, _, _⟩ := h
  exact ⟨fun _ ↦ hφ.ergodicSMul, fun _ ↦ hψ.ergodicSMul⟩

/-- For countable `G`, mod-zero measurable conjugacy preserves `MulAction.IsEssentiallyFree`. -/
theorem IsModZeroConjugate.isEssentiallyFree_iff [Countable G] {μ : Measure X} {ν : Measure Y}
    (h : IsModZeroConjugate G μ ν) : IsEssentiallyFree G X μ ↔ IsEssentiallyFree G Y ν := by
  obtain ⟨φ, ψ, hφ, hψ, _, _⟩ := h
  exact ⟨fun _ ↦ hψ.isEssentiallyFree, fun _ ↦ hφ.isEssentiallyFree⟩

end ModZeroFactorsAndConjugacy

end MulAction

namespace Finpartition

section GroupRefinement

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- The finite-subset dynamical refinement `P^F = ⨅ g ∈ F, P.preimage (g • ·)` of a finite
partition `P` of `Set.univ` under a `G`-action. When `F = ∅`, this is the indiscrete partition
`⊤`. -/
noncomputable def groupRefinement (P : Finpartition (Set.univ : Set X)) (F : Finset G) :
    Finpartition (Set.univ : Set X) :=
  F.inf fun g ↦ P.preimage (g • ·)

/-- Definitional equality unfolding `Finpartition.groupRefinement`. -/
lemma groupRefinement_def (P : Finpartition (Set.univ : Set X)) (F : Finset G) :
    P.groupRefinement F = F.inf fun g ↦ P.preimage (g • ·) := rfl

/-- Refining over the empty subset yields the indiscrete partition `⊤`. -/
@[simp, grind =]
lemma groupRefinement_empty (P : Finpartition (Set.univ : Set X)) :
    P.groupRefinement (∅ : Finset G) = ⊤ := rfl

/-- Refining over a singleton `{g}` equals `P.preimage (g • ·)`. -/
@[simp, grind =]
lemma groupRefinement_singleton (P : Finpartition (Set.univ : Set X)) (g : G) :
    P.groupRefinement ({g} : Finset G) = P.preimage (g • ·) :=
  Finset.inf_singleton

/-- Pulling back a finite partition along `fun x ↦ x` leaves it unchanged. -/
@[simp]
lemma preimage_id' (P : Finpartition (Set.univ : Set X)) : P.preimage (fun x ↦ x) = P :=
  P.preimage_id

/-- Refining over `{1}` leaves `P` unchanged. -/
@[grind =]
lemma groupRefinement_singleton_one (P : Finpartition (Set.univ : Set X)) :
    P.groupRefinement ({1} : Finset G) = P := by
  simp

/-- Refining over `insert g F` splits as `P.preimage (g • ·) ⊓ P.groupRefinement F`. -/
lemma groupRefinement_insert [DecidableEq G] (P : Finpartition (Set.univ : Set X))
    (g : G) (F : Finset G) :
    P.groupRefinement (insert g F) = P.preimage (g • ·) ⊓ P.groupRefinement F :=
  Finset.inf_insert

/-- Refining over `F₁ ∪ F₂` equals `P.groupRefinement F₁ ⊓ P.groupRefinement F₂`. -/
lemma groupRefinement_union [DecidableEq G] (P : Finpartition (Set.univ : Set X))
    (F₁ F₂ : Finset G) :
    P.groupRefinement (F₁ ∪ F₂) = P.groupRefinement F₁ ⊓ P.groupRefinement F₂ :=
  Finset.inf_union

/-- Larger finite subsets of `G` produce finer partitions (`F₁ ⊆ F₂ → P^{F₂} ≤ P^{F₁}`). -/
theorem groupRefinement_anti_subset (P : Finpartition (Set.univ : Set X))
    {F₁ F₂ : Finset G} (hF : F₁ ⊆ F₂) :
    P.groupRefinement F₂ ≤ P.groupRefinement F₁ :=
  Finset.inf_mono hF

/-- For every `g ∈ F`, `P.groupRefinement F ≤ P.preimage (g • ·)`. -/
theorem groupRefinement_le_preimage (P : Finpartition (Set.univ : Set X))
    {F : Finset G} {g : G} (hg : g ∈ F) :
    P.groupRefinement F ≤ P.preimage (g • ·) :=
  Finset.inf_le hg

/-- Monotonicity of `Finpartition.groupRefinement` in the partition argument. -/
@[gcongr]
theorem groupRefinement_mono {P Q : Finpartition (Set.univ : Set X)} (hPQ : P ≤ Q) (F : Finset G) :
    P.groupRefinement F ≤ Q.groupRefinement F :=
  Finset.inf_mono_fun fun g _ ↦ preimage_mono hPQ (g • ·)

/-- Iterated group refinement `(P^S)^F` is refined by `P^{S * F}` (`P^{S * F} ≤ (P^S)^F`). -/
theorem groupRefinement_mul_le [DecidableEq G] (P : Finpartition (Set.univ : Set X))
    (S F : Finset G) :
    P.groupRefinement (S * F) ≤ (P.groupRefinement S).groupRefinement F := by
  refine Finset.le_inf fun g hg ↦ ?_
  have hpre : (P.groupRefinement S).preimage (g • ·) =
      S.inf fun s ↦ P.preimage ((s * g) • ·) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert s S hs ih =>
      rw [groupRefinement_insert, preimage_inf, ih, Finset.inf_insert, ← preimage_comp]
      have hcomp : ((s • ·) ∘ (g • ·) : X → X) = ((s * g) • ·) :=
        funext fun x ↦ (mul_smul s g x).symm
      rw [hcomp]
  rw [hpre]
  exact Finset.le_inf fun s hs ↦ P.groupRefinement_le_preimage (Finset.mul_mem_mul hs hg)

/-- Every atom of `P.groupRefinement F` is measurable when `P` is measurable and `G` acts by
measurable maps. -/
theorem measurableSet_of_mem_groupRefinement [MeasurableSpace X] [MeasurableConstSMul G X]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (F : Finset G) {B : Set X} (hB : B ∈ (P.groupRefinement F).parts) :
    MeasurableSet B := by
  classical
  induction F using Finset.induction_on generalizing B with
  | empty =>
    rw [groupRefinement_empty] at hB
    exact (Finset.mem_singleton.mp (parts_top_subset Set.univ hB)) ▸ MeasurableSet.univ
  | insert g F hg ih =>
    rw [groupRefinement_insert] at hB
    exact measurableSet_of_mem_inf
      (fun _ ↦ measurableSet_of_mem_preimage hP (measurable_const_smul g))
      (fun _ ↦ ih) hB

/-- Under a trivial `G`-action (`∀ g x, g • x = x`), `P.groupRefinement F = P` for every nonempty
`F : Finset G`. -/
theorem groupRefinement_eq_self_of_trivial (P : Finpartition (Set.univ : Set X))
    (htriv : ∀ (g : G) (x : X), g • x = x) {F : Finset G} (hF : F.Nonempty) :
    P.groupRefinement F = P := by
  classical
  induction F using Finset.induction_on with
  | empty => exact absurd hF Finset.not_nonempty_empty
  | insert g F hg ih =>
    have hpre : P.preimage (g • ·) = P := by
      have hid : (g • · : X → X) = id := funext (htriv g)
      rw [hid, preimage_id]
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp [hpre]
    · rw [groupRefinement_insert, hpre, ih hFne, inf_idem]

end GroupRefinement

end Finpartition

namespace MeasureTheory

section AmenableEntropy

variable {X : Type*} [MeasurableSpace X]

/-- **Amenable dynamical partition entropy** `h_μ(G, P) = inf_{∅ ≠ F ⊆ G} H_μ(P^F) / |F|` of a
finite partition `P` of `Set.univ` under a `G`-action on `(X, μ)`. -/
noncomputable def amenablePartitionEntropy (G : Type*) [Group G] [MulAction G X]
    (μ : Measure X) (P : Finpartition (Set.univ : Set X)) : ℝ :=
  sInf ((fun F : Finset G ↦ partitionEntropy μ (P.groupRefinement F) / (F.card : ℝ)) ''
    {F : Finset G | F.Nonempty})

/-- Definitional equality unfolding `MeasureTheory.amenablePartitionEntropy`. -/
lemma amenablePartitionEntropy_def (G : Type*) [Group G] [MulAction G X]
    (μ : Measure X) (P : Finpartition (Set.univ : Set X)) :
    amenablePartitionEntropy G μ P =
      sInf ((fun F : Finset G ↦ partitionEntropy μ (P.groupRefinement F) / (F.card : ℝ)) ''
        {F : Finset G | F.Nonempty}) := rfl

/-- **Amenable Kolmogorov–Sinai entropy** `h_μ(G ↷ X) = sup_P h_μ(G, P) ∈ ℝ≥0∞` over all finite
measurable partitions `P` of `X`. -/
noncomputable def amenableKSEntropy (G : Type*) [Group G] [MulAction G X]
    (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (P : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ P.parts, MeasurableSet A),
    ENNReal.ofReal (amenablePartitionEntropy G μ P)

/-- Definitional equality unfolding `MeasureTheory.amenableKSEntropy`. -/
lemma amenableKSEntropy_def (G : Type*) [Group G] [MulAction G X] (μ : Measure X) :
    amenableKSEntropy G μ =
      ⨆ (P : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ P.parts, MeasurableSet A),
        ENNReal.ofReal (amenablePartitionEntropy G μ P) := rfl

private lemma nonempty_amenablePartitionEntropy_set (G : Type*) [Group G] [MulAction G X]
    (μ : Measure X) (P : Finpartition (Set.univ : Set X)) :
    ((fun F : Finset G ↦ partitionEntropy μ (P.groupRefinement F) / (F.card : ℝ)) ''
      {F : Finset G | F.Nonempty}).Nonempty :=
  ⟨_, ⟨{1}, Finset.singleton_nonempty 1, rfl⟩⟩

variable {G Y : Type*} [Group G] [MeasurableSpace Y] [MulAction G X] [MulAction G Y]

private lemma bddBelow_amenablePartitionEntropy_set {μ : Measure X} [IsProbabilityMeasure μ]
    (P : Finpartition (Set.univ : Set X)) :
    BddBelow ((fun F : Finset G ↦ partitionEntropy μ (P.groupRefinement F) / (F.card : ℝ)) ''
      {F : Finset G | F.Nonempty}) :=
  ⟨0, by rintro _ ⟨F, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg _)⟩

/-- Amenable dynamical partition entropy is nonnegative on any probability space. -/
theorem amenablePartitionEntropy_nonneg {μ : Measure X} [IsProbabilityMeasure μ]
    (P : Finpartition (Set.univ : Set X)) :
    0 ≤ amenablePartitionEntropy G μ P :=
  le_csInf (nonempty_amenablePartitionEntropy_set G μ P) fun _ ⟨F, _, hr⟩ ↦
    hr ▸ div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg F.card)

/-- For every nonempty finite `F : Finset G`, `h_μ(G, P) ≤ H_μ(P^F) / |F|`. -/
theorem amenablePartitionEntropy_le_div {μ : Measure X} [IsProbabilityMeasure μ]
    (P : Finpartition (Set.univ : Set X)) {F : Finset G} (hF : F.Nonempty) :
    amenablePartitionEntropy G μ P ≤
      partitionEntropy μ (P.groupRefinement F) / (F.card : ℝ) :=
  csInf_le (bddBelow_amenablePartitionEntropy_set P) ⟨F, hF, rfl⟩

/-- Greatest-lower-bound criterion for `MeasureTheory.amenablePartitionEntropy`. -/
theorem le_amenablePartitionEntropy_iff {μ : Measure X} [IsProbabilityMeasure μ]
    {P : Finpartition (Set.univ : Set X)} {c : ℝ} :
    c ≤ amenablePartitionEntropy G μ P ↔
      ∀ F : Finset G, F.Nonempty →
        c ≤ partitionEntropy μ (P.groupRefinement F) / (F.card : ℝ) := by
  rw [amenablePartitionEntropy_def, le_csInf_iff (bddBelow_amenablePartitionEntropy_set P)
    (nonempty_amenablePartitionEntropy_set G μ P)]
  exact ⟨fun h F hF ↦ h _ ⟨F, hF, rfl⟩, fun h _ ⟨F, hF, hr⟩ ↦ hr ▸ h F hF⟩

/-- Single-element upper bound `h_μ(G, P) ≤ H_μ(P)` on any probability space. -/
theorem amenablePartitionEntropy_le_partitionEntropy {μ : Measure X} [IsProbabilityMeasure μ]
    (P : Finpartition (Set.univ : Set X)) :
    amenablePartitionEntropy G μ P ≤ partitionEntropy μ P := by
  have h := amenablePartitionEntropy_le_div (G := G) (μ := μ) P (Finset.singleton_nonempty 1)
  rwa [Finpartition.groupRefinement_singleton_one, Finset.card_singleton, Nat.cast_one, div_one]
    at h

/-- For any measurable finite partition `P`, `ENNReal.ofReal (h_μ(G, P)) ≤ h_μ(G ↷ X)`. -/
theorem ofReal_amenablePartitionEntropy_le_amenableKSEntropy {μ : Measure X}
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ENNReal.ofReal (amenablePartitionEntropy G μ P) ≤ amenableKSEntropy G μ :=
  le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set X))
    (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦ ENNReal.ofReal (amenablePartitionEntropy G μ P₁)) P hP

/-- Conditional subadditivity along finite subsets: for measurable partitions `P, Q` on an
invariant probability space `(X, μ)` and any `F : Finset G`,
`H_μ(Q^F) ≤ H_μ(P^F) + |F| · H_μ(Q | P)`. -/
theorem partitionEntropy_groupRefinement_le_add
    [MeasurableConstSMul G X] {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    (F : Finset G) :
    partitionEntropy μ (Q.groupRefinement F) ≤
      partitionEntropy μ (P.groupRefinement F) + (F.card : ℝ) * condPartitionEntropy μ Q P := by
  classical
  have hPF : ∀ A ∈ (P.groupRefinement F).parts, MeasurableSet A :=
    fun _ ↦ P.measurableSet_of_mem_groupRefinement hP F
  have hQF : ∀ B ∈ (Q.groupRefinement F).parts, MeasurableSet B :=
    fun _ ↦ Q.measurableSet_of_mem_groupRefinement hQ F
  have hcond_step : ∀ E : Finset G, E ⊆ F →
      condPartitionEntropy μ (Q.groupRefinement E) (P.groupRefinement F) ≤
        (E.card : ℝ) * condPartitionEntropy μ Q P := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro _
      simp [condPartitionEntropy_eq_zero_of_le μ le_top]
    | insert g E hg ih =>
      intro hEF
      have hgF : g ∈ F := hEF (Finset.mem_insert_self g E)
      have hEF' : E ⊆ F := (Finset.subset_insert g E).trans hEF
      have hQg : ∀ B ∈ (Q.preimage (g • ·)).parts, MeasurableSet B :=
        fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ (measurable_const_smul g)
      have hQE : ∀ B ∈ (Q.groupRefinement E).parts, MeasurableSet B :=
        fun _ ↦ Q.measurableSet_of_mem_groupRefinement hQ E
      have hmp : MeasurePreserving (g • ·) μ μ := measurePreserving_smul g μ
      have hcond_pre : condPartitionEntropy μ (Q.preimage (g • ·)) (P.preimage (g • ·)) =
          condPartitionEntropy μ Q P := by
        rw [condPartitionEntropy_def, condPartitionEntropy_def, ← Finpartition.preimage_inf,
          hmp.partitionEntropy_preimage (fun _ ↦ Finpartition.measurableSet_of_mem_inf hQ hP),
          hmp.partitionEntropy_preimage hP]
      rw [Q.groupRefinement_insert g E, Finset.card_insert_of_notMem hg, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm]
      exact (condPartitionEntropy_inf_le_add hQg hQE hPF).trans
        (add_le_add
          ((condPartitionEntropy_mono_right hQg hPF (P.groupRefinement_le_preimage hgF)).trans_eq
            hcond_pre)
          (ih hEF'))
  calc partitionEntropy μ (Q.groupRefinement F)
      ≤ partitionEntropy μ (Q.groupRefinement F ⊓ P.groupRefinement F) :=
        partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf hQF hPF) inf_le_left
    _ = partitionEntropy μ (P.groupRefinement F) +
          condPartitionEntropy μ (Q.groupRefinement F) (P.groupRefinement F) :=
        partitionEntropy_inf_eq_add_condPartitionEntropy μ _ _
    _ ≤ partitionEntropy μ (P.groupRefinement F) + (F.card : ℝ) * condPartitionEntropy μ Q P :=
        add_le_add le_rfl (hcond_step F Finset.Subset.rfl)

/-- **Rokhlin–Sinai conditional refinement inequality** for amenable dynamical partition entropy:
`h_μ(G, Q) ≤ h_μ(G, P) + H_μ(Q | P)`. -/
theorem amenablePartitionEntropy_le_add
    [MeasurableConstSMul G X] {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    amenablePartitionEntropy G μ Q ≤
      amenablePartitionEntropy G μ P + condPartitionEntropy μ Q P := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : amenablePartitionEntropy G μ P < amenablePartitionEntropy G μ P + ε := by linarith
  obtain ⟨_, ⟨F, hF, rfl⟩, hPF⟩ := (csInf_lt_iff (bddBelow_amenablePartitionEntropy_set P)
    (nonempty_amenablePartitionEntropy_set G μ P)).mp hlt
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hle := amenablePartitionEntropy_le_div (G := G) (μ := μ) Q hF
  have hstep := (div_le_div_of_nonneg_right
    (partitionEntropy_groupRefinement_le_add (G := G) (μ := μ) hP hQ F) hF_pos.le).trans_eq
    (by rw [add_div, mul_div_cancel_left₀ _ hF_pos.ne'])
  linarith

end AmenableEntropy

section GroupRefinementSum

private lemma sum_parts_eq_sum_erase_empty {α Z M : Type*} [AddCommMonoid M]
    (s : Finset α) (φ : α → Set Z) (hdisj : (s : Set α).PairwiseDisjoint φ)
    (g : Set Z → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩, fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (mem_filter.mp ha).2, hg], add_zero]

/-- Sum over the nonempty atoms of `R.groupRefinement F` equals the sum over all `F`-tuples of
atoms of `R` whenever `g ∅ = 0`. -/
theorem sum_parts_groupRefinement {G Z M : Type*} [Group G] [AddCommMonoid M]
    [TopologicalSpace M] [MulAction G Z]
    (R : Finpartition (Set.univ : Set Z)) (F : Finset G)
    (g : Set Z → M) (hg : g ∅ = 0) :
    ∑ B ∈ (R.groupRefinement F).parts, g B =
      ∑' f : F → R.parts, g (⋂ i : F, (i.val • ·) ⁻¹' (f i).val) := by
  classical
  rw [tsum_fintype]
  induction F using Finset.induction_on generalizing g with
  | empty =>
    rw [Finpartition.groupRefinement_empty]
    let f₀ : (∅ : Finset G) → R.parts := fun i ↦ (Finset.notMem_empty i.val i.property).elim
    have huniv_singleton : (Finset.univ : Finset ((∅ : Finset G) → R.parts)) = {f₀} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i ↦ (Finset.notMem_empty i.val i.property).elim
    rw [huniv_singleton, Finset.sum_singleton]
    rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
    · have huniv : (Set.univ : Set Z) = ⊥ := Set.eq_empty_of_isEmpty Set.univ
      have hparts : (⊤ : Finpartition (Set.univ : Set Z)).parts = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun B hB ↦ Finpartition.ne_bot _ hB
          ((Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hB)).trans huniv)
      change ∑ B ∈ (⊤ : Finpartition (Set.univ : Set Z)).parts, g B = _
      rw [hparts, Finset.sum_empty, Set.eq_empty_of_isEmpty (⋂ i : (∅ : Finset G), _), hg]
    · have huniv : (Set.univ : Set Z) ≠ ⊥ := Set.ne_empty_iff_nonempty.mpr ⟨z₀, Set.mem_univ _⟩
      change ∑ B ∈ (⊤ : Finpartition (Set.univ : Set Z)).parts, g B = _
      rw [Finpartition.parts_top huniv, Finset.sum_singleton, Set.iInter_of_empty]
  | insert a F ha ih =>
    rw [Finpartition.groupRefinement_insert, Finpartition.parts_inf, Set.bot_eq_empty]
    have hdisj_inf : (((R.preimage (a • ·)).parts ×ˢ (R.groupRefinement F).parts :
        Finset (Set Z × Set Z)) : Set (Set Z × Set Z)).PairwiseDisjoint
        (fun pq ↦ pq.1 ∩ pq.2) := fun pq₁ h₁ pq₂ h₂ hne ↦ by
      rcases ne_or_eq pq₁.1 pq₂.1 with h1 | h1
      · exact ((R.preimage (a • ·)).disjoint (mem_product.mp h₁).1 (mem_product.mp h₂).1 h1).mono
          Set.inter_subset_left Set.inter_subset_left
      · exact ((R.groupRefinement F).disjoint (mem_product.mp h₁).2 (mem_product.mp h₂).2
          fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right
    rw [sum_parts_eq_sum_erase_empty _ _ hdisj_inf g hg, Finset.sum_product]
    have hpre_sum (B : Set Z) :
        ∑ A ∈ (R.preimage (a • ·)).parts, g (A ∩ B) =
          ∑ A ∈ R.parts, g (((a • ·) ⁻¹' A) ∩ B) := by
      rw [Finpartition.parts_preimage]
      exact sum_parts_eq_sum_erase_empty R.parts ((a • ·) ⁻¹' ·)
        (fun _ h₁ _ h₂ hne ↦ (R.disjoint h₁ h₂ hne).preimage (a • ·))
        (fun C ↦ g (C ∩ B)) (by simp [hg])
    rw [Finset.sum_comm]; simp_rw [hpre_sum]; rw [Finset.sum_comm]
    simp_rw [fun A : Set Z ↦ ih (fun B ↦ g (((a • ·) ⁻¹' A) ∩ B)) (by simp [hg])]
    rw [← Finset.sum_coe_sort R.parts, ← Fintype.sum_prod_type']
    let e : R.parts × (F → R.parts) ≃ (↥(insert a F) → R.parts) :=
      { toFun := fun ⟨A, f⟩ i ↦
          if hia : i.val =
              a then A else f ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left hia⟩
        invFun := fun f ↦
          (f ⟨a, Finset.mem_insert_self a F⟩, fun i ↦ f ⟨i.val, Finset.mem_insert_of_mem
              i.property⟩)
        left_inv := fun ⟨A, f⟩ ↦ Prod.ext (by simp)
          (funext fun i ↦ by simp [show i.val ≠ a from fun h ↦ ha (h ▸ i.property)])
        right_inv := fun f ↦ funext fun i ↦ by
          by_cases hia : i.val = a
          · simp [show i = ⟨a, Finset.mem_insert_self a F⟩ from Subtype.ext hia]
          · simp [hia] }
    refine Fintype.sum_equiv e _ _ fun ⟨A, f⟩ ↦ congrArg g ?_
    ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, e, Equiv.coe_fn_mk]
    refine ⟨fun ⟨hzA, hzf⟩ ⟨b, hb⟩ ↦ ?_, fun h ↦
      ⟨by simpa using h ⟨a, Finset.mem_insert_self a F⟩, fun ⟨b, hb⟩ ↦ by
        simpa [show b ≠ a from fun heq ↦ ha (heq ▸ hb)] using
          h ⟨b, Finset.mem_insert_of_mem hb⟩⟩⟩
    by_cases hba : b = a
    · subst hba; simpa using hzA
    · simpa [hba] using hzf ⟨b, (Finset.mem_insert.mp hb).resolve_left hba⟩

end GroupRefinementSum

section AmenableEntropyFactor

variable {G X Y : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]
  [MulAction G X] [MulAction G Y]

/-- Under a mod-zero measurable factor map `π : X → Y`, pulling back any finite measurable partition
`Q` of `Y` preserves `F`-refinement Shannon entropy:
`H_μ((Q.preimage π)^F) = H_ν(Q^F)` for every `F : Finset G`. -/
theorem partitionEntropy_groupRefinement_preimage_eq
    [MeasurableConstSMul G Y] {μ : Measure X} {ν : Measure Y} {π : X → Y}
    (hπ : MulAction.IsModZeroFactorMap G μ ν π)
    {Q : Finpartition (Set.univ : Set Y)} (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    (F : Finset G) :
    partitionEntropy μ ((Q.preimage π).groupRefinement F) =
      partitionEntropy ν (Q.groupRefinement F) := by
  classical
  rw [partitionEntropy_def, partitionEntropy_def,
    sum_parts_groupRefinement (Q.preimage π) F _ (by simp),
    sum_parts_groupRefinement Q F _ (by simp), tsum_fintype, tsum_fintype]
  let Qpos : Finset (Set Y) := Q.parts.filter fun B ↦ π ⁻¹' B ≠ ∅
  have hinj : Set.InjOn (fun B : Set Y ↦ π ⁻¹' B) (Qpos : Set (Set Y)) := fun B₁ h₁ B₂ h₂ hpre ↦ by
    dsimp only at hpre; rw [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp h₁.2
    have hx₂ : x ∈ π ⁻¹' B₂ := by rwa [← hpre]
    exact Set.disjoint_left.mp (Q.disjoint h₁.1 h₂.1 hne) hx hx₂
  have hparts_eq : (Q.preimage π).parts = Qpos.image (fun B ↦ π ⁻¹' B) := by
    ext C; simp only [Finpartition.mem_parts_preimage_iff, Finset.mem_image, mem_filter, Qpos]
    exact ⟨fun ⟨hC, B, hB, hBC⟩ ↦ ⟨B, ⟨hB, hBC ▸ hC⟩, hBC⟩,
      fun ⟨B, ⟨hB, hne⟩, hBC⟩ ↦ ⟨hBC ▸ hne, B, hB, hBC⟩⟩
  let ePart : Qpos ≃ (Q.preimage π).parts := Equiv.ofBijective
    (fun B ↦ ⟨π ⁻¹' B.val, by rw [hparts_eq]; exact Finset.mem_image_of_mem _ B.property⟩)
    ⟨fun B₁ B₂ h12 ↦ Subtype.ext (hinj B₁.property B₂.property
        (congrArg Subtype.val h12)), fun C ↦ by
      have hCmem : C.val ∈ Qpos.image (fun B ↦ π ⁻¹' B) := hparts_eq ▸ C.property
      obtain ⟨B, hB, hBC⟩ := Finset.mem_image.mp hCmem; exact ⟨⟨B, hB⟩, Subtype.ext hBC⟩⟩
  let eTuple : (F → Qpos) ≃ (F → (Q.preimage π).parts) :=
    Equiv.arrowCongr (Equiv.refl F) ePart
  rw [← Fintype.sum_equiv eTuple
    (fun f : F → Qpos ↦ Real.negMulLog (μ.real (⋂ i : F, (i.val • ·) ⁻¹' (π ⁻¹' (f i).val))))
    (fun f : F → (Q.preimage π).parts ↦
      Real.negMulLog (μ.real (⋂ i : F, (i.val • ·) ⁻¹' (f i).val)))
    (fun f ↦ rfl)]
  let ι : (F → Qpos) → (F → Q.parts) :=
    fun f i ↦ ⟨(f i).val, (mem_filter.mp (f i).property).1⟩
  have hι_inj : Function.Injective ι := fun f₁ f₂ h ↦
    funext fun i ↦ Subtype.ext (congrArg (Subtype.val : Q.parts → Set Y) (congrFun h i))
  have hatom_eq (f : F → Q.parts) :
      μ.real (⋂ i : F, (i.val • ·) ⁻¹' (π ⁻¹' (f i).val)) =
        ν.real (⋂ i : F, (i.val • ·) ⁻¹' (f i).val) := by
    have hae : (⋂ i : F, (i.val • ·) ⁻¹' (π ⁻¹' (f i).val) : Set X) =ᵐ[μ]
        π ⁻¹' (⋂ i : F, (i.val • ·) ⁻¹' (f i).val) := by
      rw [Set.preimage_iInter]
      have h_all : ∀ᵐ x ∂μ, ∀ i : F,
          x ∈ (i.val • ·) ⁻¹' (π ⁻¹' (f i).val) ↔ x ∈ π ⁻¹' ((i.val • ·) ⁻¹' (f i).val) :=
        ae_all_iff.mpr fun i ↦ (hπ.2 i.val).mono fun x hx ↦ by simp [hx]
      filter_upwards [h_all] with x hx
      exact ⟨fun h ↦ Set.mem_iInter.mpr fun i ↦ (hx i).mp (Set.mem_iInter.mp h i),
        fun h ↦ Set.mem_iInter.mpr fun i ↦ (hx i).mpr (Set.mem_iInter.mp h i)⟩
    have hmeas_Y : MeasurableSet (⋂ i : F, (i.val • ·) ⁻¹' (f i).val : Set Y) :=
      MeasurableSet.iInter fun i ↦ (hQ (f i).val (f i).property).preimage
          (measurable_const_smul i.val)
    rw [Measure.real, Measure.real, measure_congr hae,
      hπ.1.measure_preimage hmeas_Y.nullMeasurableSet]
  have hsum_ι :
      ∑ f : F → Qpos, Real.negMulLog (μ.real (⋂ i : F, (i.val • ·) ⁻¹' (π ⁻¹' (f i).val))) =
        ∑ f ∈ (Finset.univ : Finset (F → Qpos)).image ι,
          Real.negMulLog (ν.real (⋂ i : F, (i.val • ·) ⁻¹' (f i).val)) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hι_inj h)]
    exact Finset.sum_congr rfl fun f _ ↦ congrArg Real.negMulLog (hatom_eq (ι f))
  rw [hsum_ι]
  refine Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) fun f _ hfnot ↦ ?_
  have hex : ∃ i : F, π ⁻¹' (f i).val = ∅ := by
    by_contra hall
    exact hfnot (Finset.mem_image.mpr
      ⟨fun i ↦ ⟨(f i).val, mem_filter.mpr ⟨(f i).property, fun h0 ↦ hall ⟨i, h0⟩⟩⟩, mem_univ _,
          rfl⟩)
  obtain ⟨i, hi⟩ := hex
  have hnull : ν (⋂ j : F, (j.val • ·) ⁻¹' (f j).val) = 0 := by
    have hgi : ν ((i.val • ·) ⁻¹' (f i).val) = 0 := by
      rw [← hπ.1.measure_preimage
        ((hQ (f i).val (f i).property).preimage (measurable_const_smul i.val)).nullMeasurableSet]
      have hae_i : (π ⁻¹' ((i.val • ·) ⁻¹' (f i).val) : Set X) =ᵐ[μ]
          (i.val • ·) ⁻¹' (π ⁻¹' (f i).val) := by
        filter_upwards [hπ.2 i.val] with x hx
        simp [hx]
      rw [measure_congr hae_i, hi, Set.preimage_empty, measure_empty]
    exact measure_mono_null (Set.iInter_subset _ i) hgi
  simp [Measure.real, hnull]

/-- Under a mod-zero measurable factor map `π : X → Y`,
`h_μ(G, Q.preimage π) = h_ν(G, Q)` for every measurable finite partition `Q` of `Y`. -/
theorem amenablePartitionEntropy_preimage_eq
    [MeasurableConstSMul G Y] {μ : Measure X} {ν : Measure Y} {π : X → Y}
    (hπ : MulAction.IsModZeroFactorMap G μ ν π)
    {Q : Finpartition (Set.univ : Set Y)} (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    amenablePartitionEntropy G μ (Q.preimage π) = amenablePartitionEntropy G ν Q := by
  rw [amenablePartitionEntropy_def, amenablePartitionEntropy_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  exact exists_congr fun F ↦ and_congr_right fun _ ↦ by
    rw [partitionEntropy_groupRefinement_preimage_eq hπ hQ F]

/-- **Factor monotonicity of amenable Kolmogorov–Sinai entropy**: if `(Y, ν)` is a mod-zero
measurable factor of `(X, μ)`, then `h_ν(G ↷ Y) ≤ h_μ(G ↷ X)`. -/
theorem amenableKSEntropy_le_of_isModZeroFactor
    [MeasurableConstSMul G Y] {μ : Measure X} {ν : Measure Y}
    (hfac : MulAction.IsModZeroFactor G ν μ) :
    amenableKSEntropy G ν ≤ amenableKSEntropy G μ := by
  obtain ⟨π, hπ⟩ := hfac
  refine iSup₂_le fun Q hQ ↦ ?_
  rw [← amenablePartitionEntropy_preimage_eq hπ hQ]
  exact ofReal_amenablePartitionEntropy_le_amenableKSEntropy
    (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ hπ.1.measurable)

/-- **Mod-zero conjugacy invariance of amenable Kolmogorov–Sinai entropy**: mod-zero measurably
conjugate actions have identical amenable Kolmogorov–Sinai entropy. -/
theorem amenableKSEntropy_congr
    [MeasurableConstSMul G X] [MeasurableConstSMul G Y] {μ : Measure X} {ν : Measure Y}
    (hconj : MulAction.IsModZeroConjugate G μ ν) :
    amenableKSEntropy G μ = amenableKSEntropy G ν :=
  le_antisymm (amenableKSEntropy_le_of_isModZeroFactor hconj.isModZeroFactor_left)
    (amenableKSEntropy_le_of_isModZeroFactor hconj.isModZeroFactor_right)

/-- When an infinite group `G` acts trivially on a probability space `(X, μ)`, every finite
partition `P` has zero amenable dynamical partition entropy. -/
theorem amenablePartitionEntropy_eq_zero_of_trivial [Infinite G]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (htriv : ∀ (g : G) (x : X), g • x = x) (P : Finpartition (Set.univ : Set X)) :
    amenablePartitionEntropy G μ P = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (amenablePartitionEntropy_nonneg P)
  rw [zero_add]
  obtain ⟨N, hN⟩ := exists_nat_gt (partitionEntropy μ P / ε)
  obtain ⟨F, hFcard⟩ := Infinite.exists_subset_card_eq G (N + 1)
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hle := amenablePartitionEntropy_le_div (G := G) (μ := μ) P hFne
  rw [P.groupRefinement_eq_self_of_trivial htriv hFne, hFcard] at hle
  refine hle.trans ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))).mpr ?_)
  have hlt : partitionEntropy μ P < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  push_cast
  nlinarith

/-- **Zero amenable entropy of trivial actions of infinite groups**: if `G` is infinite and acts
trivially on a probability space `(X, μ)`, then `h_μ(G ↷ X) = 0`. -/
theorem amenableKSEntropy_eq_zero_of_trivial [Infinite G]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (htriv : ∀ (g : G) (x : X), g • x = x) :
    amenableKSEntropy G μ = 0 :=
  le_antisymm
    (iSup₂_le fun P _ ↦ by
      rw [amenablePartitionEntropy_eq_zero_of_trivial htriv P, ENNReal.ofReal_zero])
    bot_le

end AmenableEntropyFactor

end MeasureTheory
