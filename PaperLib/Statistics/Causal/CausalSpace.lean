module

public import PaperLib.Probability.GraphicalModel.Graphoid
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Measure-Theoretic Causal Spaces, Interventions, Causal Effects, and Sources

This module develops the measure-theoretic axiomatization of interventional causality due to
Park, Buchholz, Schölkopf, and Muandet (2023) and Buchholz, Park, Schölkopf, and Muandet (2024)
on arbitrary product measurable spaces `∀ t : T, E t` equipped with `MeasurableSpace.pi` and
coordinate cylinder sub-$\sigma$-algebras `MeasureTheory.cylinderEvents S`.

## Main declarations

- `ProbabilityTheory.cylinderEvents_empty`, `ProbabilityTheory.cylinderEvents_union`,
  `ProbabilityTheory.cylinderEvents_eq_comap_domRestrict`,
  `ProbabilityTheory.mem_of_measurableSet_cylinderEvents`,
  `ProbabilityTheory.patchConfig_mem_cylinderEvents_iff`,
  `ProbabilityTheory.indicator_patchConfig_of_measurableSet_cylinderEvents`,
  `ProbabilityTheory.kernel_apply_eq_of_eqOn_cylinderEvents`,
  `ProbabilityTheory.measurable_patchConfig_cylinderEvents`: coordinate invariance of cylinder
  events and cylinder-measurable kernels, and joint measurability of `patchConfig`.
- `ProbabilityTheory.CausalSpace`, `ProbabilityTheory.CausalSpace.ofObs`: causal spaces
  $(\Omega, \mathscr{H}, \mathbb{P}, \mathbb{K})$ satisfying the trivial-intervention and
  interventional-determinism axioms, together with the canonical clamp-and-resample constructor.
- `ProbabilityTheory.CausalSpace.interveneObs`, `ProbabilityTheory.CausalSpace.interveneKernel`,
  `ProbabilityTheory.CausalSpace.intervene`, `ProbabilityTheory.CausalSpace.interveneObs_trim_eq`,
  `ProbabilityTheory.CausalSpace.interveneObs_dirac`: stochastic and hard Dirac interventions on
  $\mathscr{H}_U$ and preservation of the causal-space axioms.
- `ProbabilityTheory.CausalSpace.marginalize`: marginalization of a causal space onto any subset of
  coordinates $R \subseteq T$.
- `ProbabilityTheory.CausalSpace.HasNoCausalEffect`,
  `ProbabilityTheory.CausalSpace.HasActiveCausalEffect`,
  `ProbabilityTheory.CausalSpace.HasDormantCausalEffect`,
  `ProbabilityTheory.CausalSpace.HasNoCausalEffectSigma`,
  `ProbabilityTheory.CausalSpace.HasActiveCausalEffectSigma`,
  `ProbabilityTheory.CausalSpace.HasDormantCausalEffectSigma`,
  `ProbabilityTheory.CausalSpace.HasActiveCondCausalEffect`,
  `ProbabilityTheory.CausalSpace.HasNoCondCausalEffect`: unconditional and conditional causal
  effects and their mutually exclusive, exhaustive trichotomy.
- `ProbabilityTheory.CausalSpace.CausallyIndepSet`,
  `ProbabilityTheory.CausalSpace.CausallyIndep`: kernel-level causal independence on
  $\mathscr{H}_U$.
- `ProbabilityTheory.CausalSpace.IsLocalSource`,
  `ProbabilityTheory.CausalSpace.IsSourceOn`,
  `ProbabilityTheory.CausalSpace.IsGlobalSource`,
  `ProbabilityTheory.CausalSpace.intervene_kernel_self`,
  `ProbabilityTheory.CausalSpace.isGlobalSource_intervene`: local and global sources and the
  fundamental theorem of causal spaces showing that intervening on $\mathscr{H}_U$ leaves $K_U$
  invariant and makes $\mathscr{H}_U$ a global source of the intervened causal space.

## References

* Junhyung Park, Fanny Yang, Thomas Icard, *Counterfactual Spaces*, arXiv:2601.00507 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

universe u v

/-! ### 1. Cylinder $\sigma$-Algebras, Coordinate Patching, and Kernel Coordinate Invariance -/

section CylinderInfrastructure

variable {T : Type u} {E : T → Type v} [∀ t, MeasurableSpace (E t)]

/-- The cylinder $\sigma$-algebra over the empty coordinate set is the trivial $\sigma$-algebra
`⊥`. -/
theorem cylinderEvents_empty : cylinderEvents (X := E) (∅ : Set T) = ⊥ := by
  simp [cylinderEvents]

/-- The cylinder $\sigma$-algebra over a union `S₁ ∪ S₂` is the supremum of the cylinder
$\sigma$-algebras over `S₁` and `S₂`. -/
theorem cylinderEvents_union (S₁ S₂ : Set T) :
    cylinderEvents (X := E) (S₁ ∪ S₂) = cylinderEvents S₁ ⊔ cylinderEvents S₂ := by
  simp only [cylinderEvents, Set.mem_union, iSup_or, iSup_sup_eq]

/-- `MeasureTheory.cylinderEvents S` equals the pullback of the product $\sigma$-algebra on
`∀ s : S, E s` along coordinate restriction `S.domRestrict`. -/
theorem cylinderEvents_eq_comap_domRestrict (S : Set T) :
    cylinderEvents (X := E) S = MeasurableSpace.comap S.domRestrict MeasurableSpace.pi := by
  rw [cylinderEvents, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, iSup_subtype, Function.comp_def, Set.domRestrict]

/-- Any event `A` measurable with respect to `cylinderEvents S` depends only on coordinates in
`S`: if `ω₁` and `ω₂` agree on `S`, then `ω₁ ∈ A ↔ ω₂ ∈ A`. -/
theorem mem_of_measurableSet_cylinderEvents {S : Set T} {A : Set (∀ t, E t)}
    (hA : MeasurableSet[cylinderEvents S] A) {ω₁ ω₂ : ∀ t, E t}
    (hω : ∀ s ∈ S, ω₁ s = ω₂ s) : ω₁ ∈ A ↔ ω₂ ∈ A := by
  rw [cylinderEvents_eq_comap_domRestrict] at hA
  rcases hA with ⟨B, _, rfl⟩
  have heq : S.domRestrict ω₁ = S.domRestrict ω₂ := funext fun s ↦ hω s.val s.property
  simp [heq]

/-- Membership of a patched configuration `patchConfig S ω ω'` in a `cylinderEvents S`-measurable
event `A` depends solely on `ω`. -/
@[simp]
theorem patchConfig_mem_cylinderEvents_iff {S : Set T} {A : Set (∀ t, E t)}
    (hA : MeasurableSet[cylinderEvents S] A) (ω ω' : ∀ t, E t) :
    patchConfig S ω ω' ∈ A ↔ ω ∈ A :=
  mem_of_measurableSet_cylinderEvents hA fun _ hs ↦ patchConfig_of_mem ω ω' hs

/-- Indicator of a `cylinderEvents S`-measurable event evaluated at `patchConfig S ω ω'` equals its
indicator at `ω`. -/
theorem indicator_patchConfig_of_measurableSet_cylinderEvents {α : Type*} [Zero α]
    {S : Set T} {A : Set (∀ t, E t)} (hA : MeasurableSet[cylinderEvents S] A)
    (c : α) (ω ω' : ∀ t, E t) :
    A.indicator (fun _ ↦ c) (patchConfig S ω ω') = A.indicator (fun _ ↦ c) ω := by
  by_cases hω : ω ∈ A
  · have hp : patchConfig S ω ω' ∈ A := (patchConfig_mem_cylinderEvents_iff hA ω ω').mpr hω
    rw [Set.indicator_of_mem hp, Set.indicator_of_mem hω]
  · have hp : patchConfig S ω ω' ∉ A :=
      fun h ↦ hω ((patchConfig_mem_cylinderEvents_iff hA ω ω').mp h)
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hω]

/-- Any transition kernel from `(∀ t, E t, cylinderEvents S)` into an arbitrary measurable space
depends at `ω` only on the coordinates `ω s` for `s ∈ S`. -/
theorem kernel_apply_eq_of_eqOn_cylinderEvents {β : Type*} {mβ : MeasurableSpace β}
    {S : Set T} (κ : @Kernel (∀ t, E t) β (cylinderEvents S) mβ)
    {ω₁ ω₂ : ∀ t, E t} (hω : ∀ s ∈ S, ω₁ s = ω₂ s) :
    κ ω₁ = κ ω₂ := by
  ext B hB
  let f : (∀ t, E t) → ℝ≥0∞ := fun ω ↦ κ ω B
  have hf : @Measurable (∀ t, E t) ℝ≥0∞ (cylinderEvents S) _ f := κ.measurable_coe hB
  have hset : MeasurableSet[cylinderEvents S] {ω | f ω = f ω₁} :=
    hf (measurableSet_singleton (f ω₁))
  exact ((mem_of_measurableSet_cylinderEvents hset hω).mp rfl).symm

/-- Joint measurability of `(ω, ω') ↦ patchConfig S ω ω'` from
`(cylinderEvents S).prod (cylinderEvents U)` into `cylinderEvents (S ∪ U)`. -/
theorem measurable_patchConfig_cylinderEvents (S U : Set T) :
    @Measurable ((∀ t, E t) × (∀ t, E t)) (∀ t, E t)
      ((cylinderEvents S).prod (cylinderEvents U)) (cylinderEvents (S ∪ U))
      (fun p ↦ patchConfig S p.1 p.2) := by
  rw [measurable_cylinderEvents_iff]
  intro t ht
  classical
  by_cases htS : t ∈ S
  · have heq : (fun p : (∀ t, E t) × (∀ t, E t) ↦ patchConfig S p.1 p.2 t) =
        fun p ↦ p.1 t := funext fun p ↦ patchConfig_of_mem p.1 p.2 htS
    rw [heq]
    exact (measurable_cylinderEvent_apply htS).comp
      (@measurable_fst _ _ (cylinderEvents S) (cylinderEvents U))
  · have htU : t ∈ U := ht.resolve_left htS
    have heq : (fun p : (∀ t, E t) × (∀ t, E t) ↦ patchConfig S p.1 p.2 t) =
        fun p ↦ p.2 t := funext fun p ↦ patchConfig_of_notMem p.1 p.2 htS
    rw [heq]
    exact (measurable_cylinderEvent_apply htU).comp
      (@measurable_snd _ _ (cylinderEvents S) (cylinderEvents U))

end CylinderInfrastructure

/-! ### 2. Causal Spaces and Canonical Clamp-and-Resample Constructor -/

/-- A **causal space** $(\Omega, \mathscr{H}, \mathbb{P}, \mathbb{K})$ in the sense of Park,
Buchholz, Schölkopf, and Muandet (2023) on the product measurable space
`Ω = ∀ t : T, E t` (`MeasurableSpace.pi`), consisting of an observational probability measure
`obs` and a family of Markov causal kernels `kernel S` from `(Ω, cylinderEvents S)` into
`(Ω, MeasurableSpace.pi)` indexed by `S : Set T`, satisfying:
1. **Trivial intervention** (`kernel_empty`): `kernel ∅ ω = obs` for every `ω : Ω`;
2. **Interventional determinism** (`kernel_inter_eq_indicator_mul`): for every `S : Set T`,
   `ω : Ω`, `A` measurable in `cylinderEvents S`, and measurable `B`,
   `kernel S ω (A ∩ B) = A.indicator 1 ω * kernel S ω B`. -/
@[ext]
structure CausalSpace {T : Type u} (E : T → Type v) [∀ t, MeasurableSpace (E t)] where
  /-- Observational probability measure $\mathbb{P}$ on `(∀ t, E t, MeasurableSpace.pi)`. -/
  obs : Measure (∀ t, E t)
  /-- Proof that `obs` is a probability measure. -/
  isProbabilityMeasure_obs : IsProbabilityMeasure obs := by infer_instance
  /-- Family of causal kernels $K_S$ from `(Ω, cylinderEvents S)` into `(Ω, MeasurableSpace.pi)`. -/
  kernel : ∀ S : Set T, @Kernel (∀ t, E t) (∀ t, E t) (cylinderEvents S) MeasurableSpace.pi
  /-- Proof that each causal kernel `kernel S` is a Markov (transition probability) kernel. -/
  isMarkovKernel_kernel : ∀ S : Set T, IsMarkovKernel (kernel S) := by infer_instance
  /-- Axiom (i) (trivial intervention): intervening on `∅` leaves `obs` unchanged. -/
  kernel_empty : ∀ ω : ∀ t, E t, kernel ∅ ω = obs
  /-- Axiom (ii) (interventional determinism): for `A` in `cylinderEvents S` and `B` in `pi`,
  `kernel S ω (A ∩ B) = A.indicator 1 ω * kernel S ω B`. -/
  kernel_inter_eq_indicator_mul :
    ∀ (S : Set T) (ω : ∀ t, E t) {A B : Set (∀ t, E t)},
      MeasurableSet[cylinderEvents S] A → MeasurableSet B →
      kernel S ω (A ∩ B) = A.indicator 1 ω * kernel S ω B

namespace CausalSpace

section BasicAPI

variable {T : Type u} {E : T → Type v} [∀ t, MeasurableSpace (E t)]

/-- `C.obs` is a probability measure on `∀ t, E t`. -/
instance instIsProbabilityMeasureObs (C : CausalSpace E) : IsProbabilityMeasure C.obs :=
  C.isProbabilityMeasure_obs

/-- Every causal kernel `C.kernel S` is a Markov kernel. -/
instance instIsMarkovKernel (C : CausalSpace E) (S : Set T) : IsMarkovKernel (C.kernel S) :=
  C.isMarkovKernel_kernel S

/-- Every fiber measure `C.kernel S ω` is a probability measure on `∀ t, E t`. -/
instance instIsProbabilityMeasureKernelApply (C : CausalSpace E) (S : Set T) (ω : ∀ t, E t) :
    IsProbabilityMeasure (C.kernel S ω) :=
  IsMarkovKernel.isProbabilityMeasure ω

/-- Evaluation of `C.kernel ∅ ω` equals `C.obs`. -/
@[simp, grind =]
theorem kernel_empty_apply (C : CausalSpace E) (ω : ∀ t, E t) :
    C.kernel ∅ ω = C.obs :=
  C.kernel_empty ω

/-- On any `cylinderEvents S`-measurable event `A`, interventional determinism forces
`C.kernel S ω A = A.indicator 1 ω`. -/
@[simp, grind =]
theorem kernel_apply_self (C : CausalSpace E) (S : Set T) (ω : ∀ t, E t)
    {A : Set (∀ t, E t)} (hA : MeasurableSet[cylinderEvents S] A) :
    C.kernel S ω A = A.indicator 1 ω := by
  have h := C.kernel_inter_eq_indicator_mul S ω hA MeasurableSet.univ
  simpa only [Set.inter_univ, measure_univ, mul_one] using h

/-- Real-valued interventional determinism on `cylinderEvents S`-measurable events. -/
theorem kernel_real_apply_self (C : CausalSpace E) (S : Set T) (ω : ∀ t, E t)
    {A : Set (∀ t, E t)} (hA : MeasurableSet[cylinderEvents S] A) :
    (C.kernel S ω).real A = A.indicator (fun _ ↦ (1 : ℝ)) ω := by
  rw [Measure.real, C.kernel_apply_self S ω hA]
  by_cases hω : ω ∈ A <;> simp [hω]

/-- Fiber measure congruence across equal coordinate sets `S₁ = S₂`. -/
theorem kernel_eq_of_eq (C : CausalSpace E) {S₁ S₂ : Set T} (h : S₁ = S₂) (ω : ∀ t, E t) :
    (C.kernel S₁ ω : Measure (∀ t, E t)) = C.kernel S₂ ω := by
  cases h; rfl

/-- Coordinate invariance of causal kernels: if `ω₁` and `ω₂` agree on `S`, then
`C.kernel S ω₁ = C.kernel S ω₂`. -/
theorem kernel_congr (C : CausalSpace E) {S : Set T} {ω₁ ω₂ : ∀ t, E t}
    (hω : ∀ s ∈ S, ω₁ s = ω₂ s) : C.kernel S ω₁ = C.kernel S ω₂ :=
  kernel_apply_eq_of_eqOn_cylinderEvents (C.kernel S) hω

/-- Nonemptiness of the outcome space `∀ t, E t` of any causal space. -/
theorem nonempty_space (C : CausalSpace E) : Nonempty (∀ t, E t) :=
  C.obs.nonempty_of_neZero

private lemma measurable_patchConfig_pi (S : Set T) :
    @Measurable ((∀ t, E t) × (∀ t, E t)) (∀ t, E t)
      ((cylinderEvents S).prod MeasurableSpace.pi) MeasurableSpace.pi
      (fun p ↦ patchConfig S p.1 p.2) := by
  have h := measurable_patchConfig_cylinderEvents (E := E) S Set.univ
  rwa [Set.union_univ, cylinderEvents_univ] at h

private lemma measurable_patchConfig_second (S U : Set T) (ω : ∀ t, E t) :
    @Measurable (∀ t, E t) (∀ t, E t) (cylinderEvents U) (cylinderEvents (S ∪ U))
      (patchConfig S ω) := by
  rw [measurable_cylinderEvents_iff]
  intro t ht
  classical
  by_cases htS : t ∈ S
  · have heq : (fun ω' : ∀ t, E t ↦ patchConfig S ω ω' t) = fun _ ↦ ω t :=
      funext fun ω' ↦ patchConfig_of_mem ω ω' htS
    rw [heq]
    exact @measurable_const _ _ _ (cylinderEvents U) (ω t)
  · have htU : t ∈ U := ht.resolve_left htS
    have heq : (fun ω' : ∀ t, E t ↦ patchConfig S ω ω' t) = fun ω' ↦ ω' t :=
      funext fun ω' ↦ patchConfig_of_notMem ω ω' htS
    rw [heq]
    exact measurable_cylinderEvent_apply htU

private lemma measurable_patchConfig_right (S : Set T) (ω : ∀ t, E t) :
    Measurable (patchConfig S ω) := by
  have h := measurable_patchConfig_second (E := E) S Set.univ ω
  rwa [Set.union_univ, cylinderEvents_univ] at h

/-- Canonical clamp-and-resample causal space induced by any observational probability measure `P`
on `∀ t, E t`: intervening on `S` clamps coordinates in `S` to `ω` and resamples coordinates
outside `S` from `P` via `P.map (patchConfig S ω)`. -/
noncomputable def ofObs (P : Measure (∀ t, E t)) [IsProbabilityMeasure P] : CausalSpace E where
  obs := P
  kernel S :=
    (@Kernel.deterministic ((∀ t, E t) × (∀ t, E t)) (∀ t, E t)
      ((cylinderEvents S).prod MeasurableSpace.pi) MeasurableSpace.pi
      (fun p ↦ patchConfig S p.1 p.2) (by
        have h := measurable_patchConfig_cylinderEvents (E := E) S Set.univ
        rwa [Set.union_univ, cylinderEvents_univ] at h)) ∘ₖ
      (@Kernel.id (∀ t, E t) (cylinderEvents S) ×ₖ
        @Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents S) MeasurableSpace.pi P)
  isMarkovKernel_kernel S := inferInstance
  kernel_empty ω := by
    ext B hB
    let κdet := @Kernel.deterministic ((∀ t, E t) × (∀ t, E t)) (∀ t, E t)
      ((cylinderEvents (X := E) ∅).prod MeasurableSpace.pi) MeasurableSpace.pi
      (fun p ↦ patchConfig ∅ p.1 p.2) (measurable_patchConfig_pi ∅)
    let κP := @Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents (X := E) ∅) MeasurableSpace.pi P
    change (κdet ∘ₖ (@Kernel.id (∀ t, E t) (cylinderEvents ∅) ×ₖ κP)) ω B = P B
    rw [Kernel.comp_apply' _ _ _ hB,
      Kernel.lintegral_id_prod (Kernel.measurable_coe κdet hB) κP ω]
    simp [κdet, κP, Kernel.deterministic_apply, hB]
  kernel_inter_eq_indicator_mul S ω {A B} hA hB := by
    let κdet := @Kernel.deterministic ((∀ t, E t) × (∀ t, E t)) (∀ t, E t)
      ((cylinderEvents S).prod MeasurableSpace.pi) MeasurableSpace.pi
      (fun p ↦ patchConfig S p.1 p.2) (measurable_patchConfig_pi S)
    let κP := @Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents S) MeasurableSpace.pi P
    have heval : ∀ D : Set (∀ t, E t), MeasurableSet D →
        (κdet ∘ₖ (@Kernel.id (∀ t, E t) (cylinderEvents S) ×ₖ κP)) ω D =
          P (patchConfig S ω ⁻¹' D) := fun D hD ↦ by
      rw [Kernel.comp_apply' _ _ _ hD,
        Kernel.lintegral_id_prod (Kernel.measurable_coe κdet hD) κP ω]
      simp only [κdet, κP, Kernel.const_apply, Kernel.deterministic_apply,
        Measure.dirac_apply' _ hD]
      exact lintegral_indicator_one ((measurable_patchConfig_right S ω) hD)
    change (κdet ∘ₖ (@Kernel.id (∀ t, E t) (cylinderEvents S) ×ₖ κP)) ω (A ∩ B) =
      A.indicator 1 ω * (κdet ∘ₖ (@Kernel.id (∀ t, E t) (cylinderEvents S) ×ₖ κP)) ω B
    rw [heval (A ∩ B) ((cylinderEvents_le_pi A hA).inter hB), heval B hB]
    by_cases hω : ω ∈ A
    · have hpre : patchConfig S ω ⁻¹' A = Set.univ := by
        ext ω'; simp [patchConfig_mem_cylinderEvents_iff hA ω ω', hω]
      simp [Set.preimage_inter, hpre, hω]
    · have hpre : patchConfig S ω ⁻¹' A = ∅ := by
        ext ω'; simp [patchConfig_mem_cylinderEvents_iff hA ω ω', hω]
      simp [Set.preimage_inter, hpre, hω]

/-- Evaluation of `(ofObs P).kernel S ω` equals the pushforward `P.map (patchConfig S ω)`. -/
@[simp]
theorem ofObs_kernel_apply (P : Measure (∀ t, E t)) [IsProbabilityMeasure P]
    (S : Set T) (ω : ∀ t, E t) :
    (ofObs P).kernel S ω = P.map (patchConfig S ω) := by
  ext B hB
  let κdet := @Kernel.deterministic ((∀ t, E t) × (∀ t, E t)) (∀ t, E t)
    ((cylinderEvents S).prod MeasurableSpace.pi) MeasurableSpace.pi
    (fun p ↦ patchConfig S p.1 p.2) (measurable_patchConfig_pi S)
  let κP := @Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents S) MeasurableSpace.pi P
  change (κdet ∘ₖ (@Kernel.id (∀ t, E t) (cylinderEvents S) ×ₖ κP)) ω B = P.map (patchConfig S ω) B
  rw [Kernel.comp_apply' _ _ _ hB,
    Kernel.lintegral_id_prod (Kernel.measurable_coe κdet hB) κP ω,
    Measure.map_apply (measurable_patchConfig_right S ω) hB]
  simp only [κdet, κP, Kernel.const_apply, Kernel.deterministic_apply, Measure.dirac_apply' _ hB]
  exact lintegral_indicator_one ((measurable_patchConfig_right S ω) hB)

end BasicAPI

/-! ### 3. Stochastic and Dirac Interventions and Marginalization -/

section InterventionsAndMarginalization

variable {T : Type u} {E : T → Type v} [∀ t, MeasurableSpace (E t)]

/-- **Intervention probability measure** $\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})} \coloneqq
K_U \circ_{\mathrm{m}} \mathbb{Q}$ obtained by intervening on `cylinderEvents U` via a measure
`Q` on `(∀ t, E t, cylinderEvents U)`. -/
noncomputable def interveneObs (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) : Measure (∀ t, E t) :=
  @Measure.bind _ _ (cylinderEvents U) MeasurableSpace.pi Q (C.kernel U)

/-- Definitional equation for `CausalSpace.interveneObs`. -/
theorem interveneObs_def (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) :
    C.interveneObs U Q = @Measure.bind _ _ (cylinderEvents U) MeasurableSpace.pi Q (C.kernel U) :=
  rfl

/-- Integral evaluation of `C.interveneObs U Q` on a measurable event `A`:
`C.interveneObs U Q A = ∫⁻ ω, C.kernel U ω A ∂Q`. -/
theorem interveneObs_apply (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) {A : Set (∀ t, E t)} (hA : MeasurableSet A) :
    C.interveneObs U Q A = ∫⁻ ω, C.kernel U ω A ∂Q :=
  @Measure.bind_apply _ _ (cylinderEvents U) MeasurableSpace.pi Q (C.kernel U) A hA
    (C.kernel U).aemeasurable

/-- `C.interveneObs U Q` is a probability measure whenever `Q` is a probability measure on
`cylinderEvents U`. -/
instance instIsProbabilityMeasureInterveneObs (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [hQ : @IsProbabilityMeasure _ (cylinderEvents U) Q] :
    IsProbabilityMeasure (C.interveneObs U Q) := by
  refine ⟨?_⟩
  rw [interveneObs_apply C U Q MeasurableSet.univ]
  simp only [measure_univ]
  rw [@lintegral_const _ (cylinderEvents U) Q 1, hQ.measure_univ, mul_one]

/-- **Intervention causal kernel** $K^{\mathrm{do}(U, \mathbb{Q})}_S$ from
`(∀ t, E t, cylinderEvents S)` into `(∀ t, E t, MeasurableSpace.pi)`. -/
noncomputable def interveneKernel (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) (S : Set T) :
    @Kernel (∀ t, E t) (∀ t, E t) (cylinderEvents S) MeasurableSpace.pi :=
  (@Kernel.comap (∀ t, E t) (∀ t, E t)
    (cylinderEvents (S ∪ U)) MeasurableSpace.pi
    ((∀ t, E t) × (∀ t, E t)) ((cylinderEvents S).prod (cylinderEvents U))
    (C.kernel (S ∪ U)) (fun p ↦ patchConfig S p.1 p.2)
    (measurable_patchConfig_cylinderEvents S U)) ∘ₖ
    (@Kernel.id (∀ t, E t) (cylinderEvents S) ×ₖ
      @Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents S) (cylinderEvents U) Q)

/-- `C.interveneKernel U Q S` is a Markov kernel whenever `Q` is a probability measure on
`cylinderEvents U`. -/
instance instIsMarkovKernelInterveneKernel (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [hQ : @IsProbabilityMeasure _ (cylinderEvents U) Q] (S : Set T) :
    IsMarkovKernel (C.interveneKernel U Q S) := by
  have hK : @IsMarkovKernel (∀ t, E t) (∀ t, E t) (cylinderEvents S) (cylinderEvents U)
    (@Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents S) (cylinderEvents U) Q) := ⟨fun _ ↦ hQ⟩
  dsimp only [interveneKernel]
  infer_instance

/-- Integral evaluation of `C.interveneKernel U Q S ω` on a measurable event `A`:
`C.interveneKernel U Q S ω A = ∫⁻ ω', C.kernel (S ∪ U) (patchConfig S ω ω') A ∂Q`. -/
theorem interveneKernel_apply (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [hQ : @IsProbabilityMeasure _ (cylinderEvents U) Q]
    (S : Set T) (ω : ∀ t, E t) {A : Set (∀ t, E t)} (hA : MeasurableSet A) :
    C.interveneKernel U Q S ω A =
      ∫⁻ ω', C.kernel (S ∪ U) (patchConfig S ω ω') A ∂Q := by
  have hK : @IsMarkovKernel (∀ t, E t) (∀ t, E t) (cylinderEvents S) (cylinderEvents U)
    (@Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents S) (cylinderEvents U) Q) := ⟨fun _ ↦ hQ⟩
  let κcom := @Kernel.comap (∀ t, E t) (∀ t, E t)
    (cylinderEvents (S ∪ U)) MeasurableSpace.pi
    ((∀ t, E t) × (∀ t, E t)) ((cylinderEvents S).prod (cylinderEvents U))
    (C.kernel (S ∪ U)) (fun p ↦ patchConfig S p.1 p.2)
    (measurable_patchConfig_cylinderEvents S U)
  let κQ := @Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents S) (cylinderEvents U) Q
  change (κcom ∘ₖ (@Kernel.id (∀ t, E t) (cylinderEvents S) ×ₖ κQ)) ω A = _
  rw [Kernel.comp_apply' _ _ _ hA,
    Kernel.lintegral_id_prod (Kernel.measurable_coe κcom hA) κQ ω]
  simp [κcom, κQ, Kernel.comap_apply]

/-- **Intervention closure theorem**: intervening on `cylinderEvents U` via a probability measure
`Q` yields a new causal space `C.intervene U Q`. -/
noncomputable def intervene (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [hQ : @IsProbabilityMeasure _ (cylinderEvents U) Q] : CausalSpace E where
  obs := C.interveneObs U Q
  kernel := C.interveneKernel U Q
  kernel_empty ω := by
    ext A hA
    rw [C.interveneKernel_apply U Q ∅ ω hA, C.interveneObs_apply U Q hA]
    have hcongr : ∀ ω' : ∀ t, E t,
        C.kernel (∅ ∪ U) (patchConfig ∅ ω ω') A = C.kernel U ω' A := fun ω' ↦ by
      rw [patchConfig_empty]
      exact congrArg (· A) (C.kernel_eq_of_eq (Set.empty_union U) ω')
    simp_rw [hcongr]
  kernel_inter_eq_indicator_mul S ω {A B} hA hB := by
    have hAB : MeasurableSet (A ∩ B) := (cylinderEvents_le_pi A hA).inter hB
    have hAU : MeasurableSet[cylinderEvents (S ∪ U)] A :=
      cylinderEvents_mono Set.subset_union_left A hA
    rw [C.interveneKernel_apply U Q S ω hAB, C.interveneKernel_apply U Q S ω hB]
    have hcongr : ∀ ω' : ∀ t, E t,
        C.kernel (S ∪ U) (patchConfig S ω ω') (A ∩ B) =
          A.indicator 1 ω * C.kernel (S ∪ U) (patchConfig S ω ω') B := fun ω' ↦ by
      rw [C.kernel_inter_eq_indicator_mul (S ∪ U) (patchConfig S ω ω') hAU hB]
      have hind : A.indicator (1 : (∀ t, E t) → ℝ≥0∞) (patchConfig S ω ω') =
          A.indicator (1 : (∀ t, E t) → ℝ≥0∞) ω :=
        indicator_patchConfig_of_measurableSet_cylinderEvents hA (1 : ℝ≥0∞) ω ω'
      rw [hind]
    simp_rw [hcongr]
    exact @lintegral_const_mul _ (cylinderEvents U) Q (A.indicator 1 ω) _
      (((C.kernel (S ∪ U)).measurable_coe hB).comp (measurable_patchConfig_second S U ω))

/-- `(C.intervene U Q).obs` equals `C.interveneObs U Q`. -/
@[simp, grind =]
theorem intervene_obs (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (C.intervene U Q).obs = C.interveneObs U Q := rfl

/-- `(C.intervene U Q).kernel S` equals `C.interveneKernel U Q S`. -/
@[simp, grind =]
theorem intervene_kernel (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] (S : Set T) :
    (C.intervene U Q).kernel S = C.interveneKernel U Q S := rfl

/-- Restricting the post-intervention probability measure `C.interveneObs U Q` back to the
intervened sub-$\sigma$-algebra `cylinderEvents U` recovers `Q` identically. -/
@[simp]
theorem interveneObs_trim_eq (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) :
    (C.interveneObs U Q).trim cylinderEvents_le_pi = Q := by
  refine @Measure.ext _ (cylinderEvents U) _ _ fun A hA ↦ ?_
  rw [trim_measurableSet_eq cylinderEvents_le_pi hA,
    C.interveneObs_apply U Q (cylinderEvents_le_pi A hA)]
  simp_rw [C.kernel_apply_self U _ hA]
  exact @lintegral_indicator_one _ (cylinderEvents U) Q A hA

/-- A hard point-mass intervention via `@Measure.dirac _ (cylinderEvents U) ω` produces the
interventional measure `C.kernel U ω`. -/
@[simp, grind =]
theorem interveneObs_dirac (C : CausalSpace E) (U : Set T) (ω : ∀ t, E t) :
    C.interveneObs U (@Measure.dirac _ (cylinderEvents U) ω) = C.kernel U ω := by
  ext A hA
  rw [C.interveneObs_apply U _ hA]
  exact @lintegral_dirac' _ (cylinderEvents U) ω _ ((C.kernel U).measurable_coe hA)

private lemma measurableSet_preimage_domRestrict_cylinderEvents (R : Set T) (S : Set R)
    {A : Set (∀ r : R, E r.val)}
    (hA : MeasurableSet[cylinderEvents (X := fun r : R ↦ E r.val) S] A) :
    MeasurableSet[cylinderEvents (X := E) (Subtype.val '' S)] (R.domRestrict ⁻¹' A) := by
  have hm : @Measurable (∀ t, E t) (∀ r : R, E r.val)
      (cylinderEvents (X := E) (Subtype.val '' S))
      (cylinderEvents (X := fun r : R ↦ E r.val) S) R.domRestrict := by
    rw [measurable_cylinderEvents_iff]
    intro r hr
    exact measurable_cylinderEvent_apply ⟨r, hr, rfl⟩
  exact hm hA

/-- **Coordinate marginalization** of a causal space `C` onto any subset `R : Set T` of
coordinates, pushing `C.obs` and `C.kernel (Subtype.val '' S)` forward along `R.domRestrict`. -/
noncomputable def marginalize (C : CausalSpace E) (R : Set T) :
    CausalSpace (fun r : R ↦ E r.val) :=
  let ω₀ : ∀ t, E t := Classical.choice C.nonempty_space
  let extFn : (∀ r : R, E r.val) → ∀ t, E t := fun x t ↦ by
    classical exact if ht : t ∈ R then x ⟨t, ht⟩ else ω₀ t
  let hrm : Measurable (R.domRestrict : (∀ t, E t) → ∀ r : R, E r.val) :=
    (measurable_restrict_cylinderEvents R).mono cylinderEvents_le_pi le_rfl
  { obs := C.obs.map R.domRestrict
    isProbabilityMeasure_obs :=
      (Measure.isProbabilityMeasure_map_iff hrm.aemeasurable).mpr C.isProbabilityMeasure_obs
    kernel := fun S ↦
      (@Kernel.comap (∀ t, E t) (∀ t, E t)
        (cylinderEvents (X := E) (Subtype.val '' S)) MeasurableSpace.pi
        (∀ r : R, E r.val) (cylinderEvents (X := fun r : R ↦ E r.val) S)
        (C.kernel (Subtype.val '' S)) extFn (by
          rw [measurable_cylinderEvents_iff]
          rintro t ⟨r, hrS, rfl⟩
          have heq : (fun x : ∀ r' : R, E r'.val ↦ extFn x r.val) = fun x ↦ x r := by
            funext x; dsimp [extFn]; simp [r.property]
          rw [heq]
          exact measurable_cylinderEvent_apply hrS)).map R.domRestrict
    isMarkovKernel_kernel := fun S ↦ Kernel.IsMarkovKernel.map _ hrm
    kernel_empty := fun x ↦ by
      rw [Kernel.map_apply _ hrm, Kernel.comap_apply,
        C.kernel_eq_of_eq (Set.image_empty Subtype.val) _, C.kernel_empty_apply]
    kernel_inter_eq_indicator_mul := fun S x {A B} hA hB ↦ by
      rw [Kernel.map_apply _ hrm, Kernel.comap_apply,
        Measure.map_apply hrm ((cylinderEvents_le_pi A hA).inter hB),
        Measure.map_apply hrm hB, Set.preimage_inter]
      have hpreA := measurableSet_preimage_domRestrict_cylinderEvents R S hA
      rw [C.kernel_inter_eq_indicator_mul (Subtype.val '' S) _ hpreA (hrm hB)]
      have hmem : extFn x ∈ R.domRestrict ⁻¹' A ↔ x ∈ A := by
        have hres : R.domRestrict (extFn x) = x := by
          funext r; dsimp [Set.domRestrict, extFn]; simp [r.property]
        simp [hres]
      by_cases hx : x ∈ A
      · simp [hx, hmem.mpr hx]
      · simp [hx, mt hmem.mp hx] }

/-- `(C.marginalize R).obs` equals `C.obs.map R.domRestrict`. -/
@[simp]
theorem marginalize_obs (C : CausalSpace E) (R : Set T) :
    (C.marginalize R).obs = C.obs.map R.domRestrict := rfl

/-- Extension-independence of `(C.marginalize R).kernel S x`: for any `ω : ∀ t, E t` agreeing with
`x` on `S`, `(C.marginalize R).kernel S x = (C.kernel (Subtype.val '' S) ω).map R.domRestrict`. -/
theorem marginalize_kernel_apply (C : CausalSpace E) (R : Set T) (S : Set R)
    (x : ∀ r : R, E r.val) (ω : ∀ t, E t) (hω : ∀ r ∈ S, ω r.val = x r) :
    (C.marginalize R).kernel S x = (C.kernel (Subtype.val '' S) ω).map R.domRestrict := by
  have hrm : Measurable (R.domRestrict : (∀ t, E t) → ∀ r : R, E r.val) :=
    (measurable_restrict_cylinderEvents R).mono cylinderEvents_le_pi le_rfl
  dsimp [marginalize]
  rw [Kernel.map_apply _ hrm, Kernel.comap_apply]
  congr 1
  refine C.kernel_congr ?_
  rintro t ⟨r, hrS, rfl⟩
  rw [dite_eq_left r.property, hω r hrS]
end InterventionsAndMarginalization

/-! ### 4. Unconditional and Conditional Causal Effects and Causal Independence -/

section EffectsAndIndependence

variable {T : Type u} {E : T → Type v} [∀ t, MeasurableSpace (E t)]

/-- $\mathscr{H}_U$ has **no causal effect** on an event `A` if for all `S : Set T` and `ω`,
`C.kernel S ω A = C.kernel (S \ U) ω A`. -/
def HasNoCausalEffect (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t)) : Prop :=
  ∀ (S : Set T) (ω : ∀ t, E t), C.kernel S ω A = C.kernel (S \ U) ω A

/-- Definitional equation for `HasNoCausalEffect`. -/
theorem hasNoCausalEffect_def (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t)) :
    C.HasNoCausalEffect U A =
      (∀ (S : Set T) (ω : ∀ t, E t), C.kernel S ω A = C.kernel (S \ U) ω A) := rfl

/-- Characterization of `HasNoCausalEffect`. -/
@[simp, grind =]
theorem hasNoCausalEffect_iff {C : CausalSpace E} {U : Set T} {A : Set (∀ t, E t)} :
    C.HasNoCausalEffect U A ↔
      ∀ (S : Set T) (ω : ∀ t, E t), C.kernel S ω A = C.kernel (S \ U) ω A := Iff.rfl

/-- $\mathscr{H}_U$ has an **active causal effect** on an event `A` if there exists `ω` such that
`C.kernel U ω A ≠ C.obs A`. -/
def HasActiveCausalEffect (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t)) : Prop :=
  ∃ ω : ∀ t, E t, C.kernel U ω A ≠ C.obs A

/-- Definitional equation for `HasActiveCausalEffect`. -/
theorem hasActiveCausalEffect_def (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t)) :
    C.HasActiveCausalEffect U A = (∃ ω : ∀ t, E t, C.kernel U ω A ≠ C.obs A) := rfl

/-- Characterization of `HasActiveCausalEffect`. -/
@[simp, grind =]
theorem hasActiveCausalEffect_iff {C : CausalSpace E} {U : Set T} {A : Set (∀ t, E t)} :
    C.HasActiveCausalEffect U A ↔ ∃ ω : ∀ t, E t, C.kernel U ω A ≠ C.obs A := Iff.rfl

/-- $\mathscr{H}_U$ has a **dormant causal effect** on an event `A` if it has neither no causal
effect nor an active causal effect on `A`. -/
def HasDormantCausalEffect (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t)) : Prop :=
  ¬ C.HasNoCausalEffect U A ∧ ¬ C.HasActiveCausalEffect U A

/-- Definitional equation for `HasDormantCausalEffect`. -/
theorem hasDormantCausalEffect_def (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t)) :
    C.HasDormantCausalEffect U A =
      (¬ C.HasNoCausalEffect U A ∧ ¬ C.HasActiveCausalEffect U A) := rfl

/-- Characterization of `HasDormantCausalEffect`. -/
@[simp, grind =]
theorem hasDormantCausalEffect_iff {C : CausalSpace E} {U : Set T} {A : Set (∀ t, E t)} :
    C.HasDormantCausalEffect U A ↔
      ¬ C.HasNoCausalEffect U A ∧ ¬ C.HasActiveCausalEffect U A := Iff.rfl

/-- $\mathscr{H}_U$ cannot simultaneously have no causal effect and an active causal effect on
`A`. -/
theorem HasNoCausalEffect.not_hasActiveCausalEffect {C : CausalSpace E} {U : Set T}
    {A : Set (∀ t, E t)} (h : C.HasNoCausalEffect U A) : ¬ C.HasActiveCausalEffect U A := by
  rintro ⟨ω, hne⟩
  have hU := h U ω
  rw [Set.sdiff_self, C.kernel_empty_apply] at hU
  exact hne hU

/-- Exhaustive trichotomy of unconditional causal effects on an event `A`. -/
theorem causalEffect_trichotomy (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t)) :
    C.HasNoCausalEffect U A ∨ C.HasActiveCausalEffect U A ∨ C.HasDormantCausalEffect U A := by
  by_cases h1 : C.HasNoCausalEffect U A
  · exact .inl h1
  · by_cases h2 : C.HasActiveCausalEffect U A
    · exact .inr (.inl h2)
    · exact .inr (.inr ⟨h1, h2⟩)

/-- $\mathscr{H}_U$ has **no causal effect** on a sub-$\sigma$-algebra `mF` if it has no causal
effect on every `mF`-measurable event. -/
def HasNoCausalEffectSigma (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) : Prop :=
  ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF] A → C.HasNoCausalEffect U A

/-- Characterization of `HasNoCausalEffectSigma`. -/
@[simp, grind =]
theorem hasNoCausalEffectSigma_iff {C : CausalSpace E} {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} :
    C.HasNoCausalEffectSigma U mF ↔
      ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF] A → C.HasNoCausalEffect U A := Iff.rfl

/-- $\mathscr{H}_U$ has an **active causal effect** on a sub-$\sigma$-algebra `mF` if it has an
active causal effect on some `mF`-measurable event. -/
def HasActiveCausalEffectSigma (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) : Prop :=
  ∃ A : Set (∀ t, E t), MeasurableSet[mF] A ∧ C.HasActiveCausalEffect U A

/-- Characterization of `HasActiveCausalEffectSigma`. -/
@[simp, grind =]
theorem hasActiveCausalEffectSigma_iff {C : CausalSpace E} {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} :
    C.HasActiveCausalEffectSigma U mF ↔
      ∃ A : Set (∀ t, E t), MeasurableSet[mF] A ∧ C.HasActiveCausalEffect U A := Iff.rfl

/-- $\mathscr{H}_U$ has a **dormant causal effect** on a sub-$\sigma$-algebra `mF` if it has no
active causal effect on `mF` and has a dormant causal effect on some `mF`-measurable event. -/
def HasDormantCausalEffectSigma (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) : Prop :=
  ¬ C.HasActiveCausalEffectSigma U mF ∧
    ∃ A : Set (∀ t, E t), MeasurableSet[mF] A ∧ C.HasDormantCausalEffect U A

/-- Characterization of `HasDormantCausalEffectSigma` as neither no-effect nor active-effect on
`mF`. -/
theorem hasDormantCausalEffectSigma_iff_neither {C : CausalSpace E} {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} :
    C.HasDormantCausalEffectSigma U mF ↔
      ¬ C.HasNoCausalEffectSigma U mF ∧ ¬ C.HasActiveCausalEffectSigma U mF := by
  refine ⟨fun ⟨hnoAct, A, hAm, hdorm⟩ ↦ ⟨fun hno ↦ hdorm.1 (hno hAm), hnoAct⟩,
    fun ⟨hnotNo, hnoAct⟩ ↦ ⟨hnoAct, ?_⟩⟩
  rw [hasNoCausalEffectSigma_iff] at hnotNo
  push Not at hnotNo
  rcases hnotNo with ⟨A, hAm, hnotNoA⟩
  exact ⟨A, hAm, hnotNoA, fun hactA ↦ hnoAct ⟨A, hAm, hactA⟩⟩

/-- $\mathscr{H}_U$ cannot simultaneously have no causal effect and an active causal effect on a
sub-$\sigma$-algebra `mF`. -/
theorem HasNoCausalEffectSigma.not_hasActiveCausalEffectSigma {C : CausalSpace E} {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} (h : C.HasNoCausalEffectSigma U mF) :
    ¬ C.HasActiveCausalEffectSigma U mF := by
  rintro ⟨A, hAm, hact⟩
  exact (h hAm).not_hasActiveCausalEffect hact

/-- $\mathscr{H}_U$ has an **active conditional causal effect** on `A` conditioned on `G` if there
exists `ω` such that `C.obs G ≠ 0`, `C.kernel U ω G ≠ 0`, and
`(C.kernel U ω)[A | G] ≠ C.obs[A | G]`. -/
def HasActiveCondCausalEffect (C : CausalSpace E) (U : Set T)
    (A G : Set (∀ t, E t)) : Prop :=
  ∃ ω : ∀ t, E t, C.obs G ≠ 0 ∧ C.kernel U ω G ≠ 0 ∧ (C.kernel U ω)[A | G] ≠ C.obs[A | G]

/-- Characterization of `HasActiveCondCausalEffect`. -/
@[simp, grind =]
theorem hasActiveCondCausalEffect_iff {C : CausalSpace E} {U : Set T}
    {A G : Set (∀ t, E t)} :
    C.HasActiveCondCausalEffect U A G ↔
      ∃ ω : ∀ t, E t, C.obs G ≠ 0 ∧ C.kernel U ω G ≠ 0 ∧
        (C.kernel U ω)[A | G] ≠ C.obs[A | G] := Iff.rfl

/-- $\mathscr{H}_U$ has **no conditional causal effect** on `A` conditioned on `G` if for every
`S : Set T` and `ω` with `C.kernel S ω G ≠ 0` and `C.kernel (S \ U) ω G ≠ 0`,
`(C.kernel S ω)[A | G] = (C.kernel (S \ U) ω)[A | G]`. -/
def HasNoCondCausalEffect (C : CausalSpace E) (U : Set T)
    (A G : Set (∀ t, E t)) : Prop :=
  ∀ (S : Set T) (ω : ∀ t, E t), C.kernel S ω G ≠ 0 → C.kernel (S \ U) ω G ≠ 0 →
    (C.kernel S ω)[A | G] = (C.kernel (S \ U) ω)[A | G]

/-- Characterization of `HasNoCondCausalEffect`. -/
@[simp, grind =]
theorem hasNoCondCausalEffect_iff {C : CausalSpace E} {U : Set T}
    {A G : Set (∀ t, E t)} :
    C.HasNoCondCausalEffect U A G ↔
      ∀ (S : Set T) (ω : ∀ t, E t), C.kernel S ω G ≠ 0 → C.kernel (S \ U) ω G ≠ 0 →
        (C.kernel S ω)[A | G] = (C.kernel (S \ U) ω)[A | G] := Iff.rfl

/-- Having no conditional causal effect on `A` given `G` rules out having an active conditional
causal effect on `A` given `G`. -/
theorem HasNoCondCausalEffect.not_hasActiveCondCausalEffect {C : CausalSpace E} {U : Set T}
    {A G : Set (∀ t, E t)} (h : C.HasNoCondCausalEffect U A G) :
    ¬ C.HasActiveCondCausalEffect U A G := by
  rintro ⟨ω, hobs, hker, hne⟩
  have hobs' : C.kernel (U \ U) ω G ≠ 0 := by
    rwa [Set.sdiff_self, C.kernel_empty_apply]
  have hU := h U ω hker hobs'
  rw [Set.sdiff_self, C.kernel_empty_apply] at hU
  exact hne hU

/-- Events `A` and `B` are **causally independent** on $\mathscr{H}_U$
($A \perp\!\!\!\perp_{K_U} B$) if `C.kernel U ω (A ∩ B) = C.kernel U ω A * C.kernel U ω B` for
every `ω`. -/
def CausallyIndepSet (C : CausalSpace E) (U : Set T) (A B : Set (∀ t, E t)) : Prop :=
  ∀ ω : ∀ t, E t, C.kernel U ω (A ∩ B) = C.kernel U ω A * C.kernel U ω B

/-- Characterization of `CausallyIndepSet`. -/
@[simp, grind =]
theorem causallyIndepSet_iff {C : CausalSpace E} {U : Set T} {A B : Set (∀ t, E t)} :
    C.CausallyIndepSet U A B ↔
      ∀ ω : ∀ t, E t, C.kernel U ω (A ∩ B) = C.kernel U ω A * C.kernel U ω B := Iff.rfl

/-- Symmetry of `CausallyIndepSet`. -/
@[symm]
theorem CausallyIndepSet.symm {C : CausalSpace E} {U : Set T} {A B : Set (∀ t, E t)}
    (h : C.CausallyIndepSet U A B) : C.CausallyIndepSet U B A := fun ω ↦ by
  rw [Set.inter_comm, h ω, mul_comm]

/-- Sub-$\sigma$-algebras `mF₁` and `mF₂` are **causally independent** on $\mathscr{H}_U$
($\mathscr{F}_1 \perp\!\!\!\perp_{K_U} \mathscr{F}_2$) if all `A` in `mF₁` and `B` in `mF₂` are
causally independent on $\mathscr{H}_U$. -/
def CausallyIndep (C : CausalSpace E) (U : Set T)
    (mF₁ mF₂ : MeasurableSpace (∀ t, E t)) : Prop :=
  ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF₁] A →
    ∀ ⦃B : Set (∀ t, E t)⦄, MeasurableSet[mF₂] B → C.CausallyIndepSet U A B

/-- Characterization of `CausallyIndep`. -/
@[simp, grind =]
theorem causallyIndep_iff {C : CausalSpace E} {U : Set T}
    {mF₁ mF₂ : MeasurableSpace (∀ t, E t)} :
    C.CausallyIndep U mF₁ mF₂ ↔
      ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF₁] A →
        ∀ ⦃B : Set (∀ t, E t)⦄, MeasurableSet[mF₂] B → C.CausallyIndepSet U A B := Iff.rfl

/-- Symmetry of `CausallyIndep`. -/
@[symm]
theorem CausallyIndep.symm {C : CausalSpace E} {U : Set T}
    {mF₁ mF₂ : MeasurableSpace (∀ t, E t)} (h : C.CausallyIndep U mF₁ mF₂) :
    C.CausallyIndep U mF₂ mF₁ :=
  fun _ hB _ hA ↦ (h hA hB).symm

/-- Every `cylinderEvents U`-measurable event `A` is causally independent of every measurable event
`B` on $\mathscr{H}_U$ by interventional determinism. -/
theorem causallyIndepSet_of_measurableSet_cylinderEvents (C : CausalSpace E) (U : Set T)
    {A B : Set (∀ t, E t)} (hA : MeasurableSet[cylinderEvents U] A) (hB : MeasurableSet B) :
    C.CausallyIndepSet U A B := fun ω ↦ by
  rw [C.kernel_inter_eq_indicator_mul U ω hA hB, C.kernel_apply_self U ω hA]

end EffectsAndIndependence

/-! ### 5. Sources and the Fundamental Theorem of Causal Spaces -/

section SourcesAndFundamentalTheorem

variable {T : Type u} {E : T → Type v} [∀ t, MeasurableSpace (E t)]

/-- $\mathscr{H}_U$ is a **(local) source** of an event `A` if `ω ↦ (C.kernel U ω).real A` agrees
`C.obs`-almost everywhere with `C.obs[A.indicator (fun _ ↦ (1 : ℝ)) | cylinderEvents U]`. -/
def IsLocalSource (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t)) : Prop :=
  (fun ω ↦ (C.kernel U ω).real A) =ᵐ[C.obs]
    C.obs[A.indicator (fun _ ↦ (1 : ℝ)) | cylinderEvents U]

/-- Characterization of `IsLocalSource`. -/
@[simp, grind =]
theorem isLocalSource_iff {C : CausalSpace E} {U : Set T} {A : Set (∀ t, E t)} :
    C.IsLocalSource U A ↔
      (fun ω ↦ (C.kernel U ω).real A) =ᵐ[C.obs]
        C.obs[A.indicator (fun _ ↦ (1 : ℝ)) | cylinderEvents U] := Iff.rfl

/-- $\mathscr{H}_U$ is a **(local) source** of a sub-$\sigma$-algebra `mF` if it is a local source
of every `mF`-measurable event. -/
def IsSourceOn (C : CausalSpace E) (U : Set T) (mF : MeasurableSpace (∀ t, E t)) : Prop :=
  ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF] A → C.IsLocalSource U A

/-- Characterization of `IsSourceOn`. -/
@[simp, grind =]
theorem isSourceOn_iff {C : CausalSpace E} {U : Set T} {mF : MeasurableSpace (∀ t, E t)} :
    C.IsSourceOn U mF ↔ ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF] A → C.IsLocalSource U A :=
  Iff.rfl

/-- $\mathscr{H}_U$ is a **global source** of `C` if it is a local source of every measurable event
`A` in `MeasurableSpace.pi`. -/
def IsGlobalSource (C : CausalSpace E) (U : Set T) : Prop :=
  ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet A → C.IsLocalSource U A

/-- Characterization of `IsGlobalSource`. -/
@[simp, grind =]
theorem isGlobalSource_iff {C : CausalSpace E} {U : Set T} :
    C.IsGlobalSource U ↔ ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet A → C.IsLocalSource U A :=
  Iff.rfl

/-- Intervening on `cylinderEvents U` via any probability measure `Q` leaves `interveneKernel U Q U`
equal to `C.kernel U`. -/
@[simp, grind =]
theorem interveneKernel_self (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [hQ : @IsProbabilityMeasure _ (cylinderEvents U) Q] :
    C.interveneKernel U Q U = C.kernel U := by
  ext ω A hA
  rw [C.interveneKernel_apply U Q U ω hA]
  have hcongr : ∀ ω' : ∀ t, E t,
      C.kernel (U ∪ U) (patchConfig U ω ω') A = C.kernel U ω A := fun ω' ↦ by
    rw [C.kernel_eq_of_eq (Set.union_self U)]
    exact congrArg (· A) (C.kernel_congr fun _ hs ↦ patchConfig_of_mem ω ω' hs)
  simp_rw [hcongr]
  rw [@lintegral_const _ (cylinderEvents U) Q (C.kernel U ω A), hQ.measure_univ, mul_one]

/-- **Fundamental Theorem of Causal Spaces, Part (i)** (Park et al. 2023, Theorem D.2(i)):
intervening on `cylinderEvents U` via any probability measure `Q` leaves the causal kernel on
`cylinderEvents U` unchanged (`(C.intervene U Q).kernel U = C.kernel U`). -/
theorem intervene_kernel_self (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [hQ : @IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (C.intervene U Q).kernel U = C.kernel U :=
  C.interveneKernel_self U Q

/-- **Fundamental Theorem of Causal Spaces, Part (ii)** (Park et al. 2023, Theorem D.2(ii)):
after intervening on `cylinderEvents U` via any probability measure `Q`, `cylinderEvents U` is a
global source of the intervened causal space `C.intervene U Q`. -/
theorem isGlobalSource_intervene (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [hQ : @IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (C.intervene U Q).IsGlobalSource U := by
  intro A hA
  rw [isLocalSource_iff, intervene_kernel_self, intervene_obs]
  set P' : Measure (∀ t, E t) := C.interveneObs U Q
  set g : (∀ t, E t) → ℝ := fun ω ↦ (C.kernel U ω).real A
  have hg_meas_U : @Measurable (∀ t, E t) ℝ (cylinderEvents U) _ g :=
    ENNReal.measurable_toReal.comp ((C.kernel U).measurable_coe hA)
  have hg_sm : StronglyMeasurable[cylinderEvents U] g := hg_meas_U.stronglyMeasurable
  have hg_int : Integrable g P' := by
    refine Integrable.of_bound (hg_sm.mono cylinderEvents_le_pi).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    simpa [g, Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  refine ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi
    ((integrable_const (1 : ℝ)).indicator hA)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun B hB _ ↦ ?_) hg_sm.aestronglyMeasurable
  have hBm : MeasurableSet B := cylinderEvents_le_pi B hB
  have hrhs : ∫ ω in B, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P' = P'.real (B ∩ A) := by
    rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  let f : (∀ t, E t) → ℝ≥0∞ := B.indicator (fun ω ↦ C.kernel U ω A)
  have hf_meas_U : @Measurable (∀ t, E t) ℝ≥0∞ (cylinderEvents U) _ f :=
    ((C.kernel U).measurable_coe hA).indicator hB
  have hf_lt_top : ∀ᵐ ω ∂P', f ω < ∞ := Eventually.of_forall fun ω ↦ by
    by_cases hω : ω ∈ B
    · simp only [f, Set.indicator_of_mem hω]; exact measure_lt_top _ A
    · simp [f, hω]
  have hlhs_eq : ∫ ω in B, g ω ∂P' = ∫ ω, (f ω).toReal ∂P' := by
    rw [← integral_indicator hBm]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ B <;> simp [g, f, Measure.real, hω]
  rw [hlhs_eq, integral_toReal (hf_meas_U.mono cylinderEvents_le_pi le_rfl).aemeasurable hf_lt_top,
    hrhs, Measure.real]
  congr 1
  rw [← lintegral_trim cylinderEvents_le_pi hf_meas_U, C.interveneObs_trim_eq U Q]
  have hf_ker : ∀ ω : ∀ t, E t, f ω = C.kernel U ω (B ∩ A) := fun ω ↦ by
    rw [C.kernel_inter_eq_indicator_mul U ω hB hA]
    by_cases hω : ω ∈ B <;> simp [f, hω]
  simp_rw [hf_ker]
  exact (C.interveneObs_apply U Q (hBm.inter hA)).symm

end SourcesAndFundamentalTheorem

end CausalSpace

end ProbabilityTheory
