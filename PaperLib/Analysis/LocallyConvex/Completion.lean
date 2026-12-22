/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Normed.Group.SeparationQuotient
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample
public import TauCeti.Topology.Algebra.UniformMulAction

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Completions of Locally Convex Spaces, Fréchet Spaces, and Local Banach Completions

Separated uniform completions of locally convex spaces, continuous extensions of seminorms,
countable monotone generating families and Fréchet spaces (`IsFrechetSpace`), local normed
quotients `p.LocalQuotient`, local Banach completions `p.LocalCompletion`, linking operators, and
Hilbert seminorms (`Seminorm.IsHilbert`) inducing inner product structures on local completions.

## Main declarations

- `Seminorm.uniformContinuous_of_continuous`, `Seminorm.completion`, `Seminorm.completion_def`,
  `Seminorm.completion_coe`, `Seminorm.continuous_completion`, `Seminorm.completion_le_of_le`,
  `WithSeminorms.completion`, `WithSeminorms.polynormableSpace_completion`: uniform extension of
  continuous seminorms and `WithSeminorms` structure on `UniformSpace.Completion E`.
- `WithSeminorms.exists_monotone_nat`, `IsFrechetSpace`, `IsFrechetSpace.of_withSeminorms`,
  `IsFrechetSpace.of_normed`, `IsFrechetSpace.isCompletelyMetrizableSpace`,
  `IsFrechetSpace.baireSpace`, `IsFrechetSpace.barrelledSpace`,
  `IsFrechetSpace.locallyConvexSpace`, `IsFrechetSpace.completion`,
  `IsFrechetSpace.submodule_of_isClosed`, `IsFrechetSpace.prod`, `IsFrechetSpace.pi`,
  `IsFrechetSpace.exists_monotone_nat`, `isFrechetSpace_euclideanSpace_fin_two`,
  `not_isFrechetSpace_finiteSupportL2`: Fréchet spaces, completeness/Baire/barrelled consequences,
  permanence, and separation witnesses.
- `Seminorm.Pre`, `Seminorm.toPre`, `Seminorm.ofPre`, `Seminorm.LocalQuotient`,
  `Seminorm.toLocalQuotient`, `Seminorm.LocalCompletion`, `Seminorm.toLocalCompletion`,
  `Seminorm.localQuotientToCompletion`, `Seminorm.localCompletionInduction`,
  `Seminorm.localCompletionLift`, `Seminorm.localLinking`, `Seminorm.localLinkingOfLe`,
  `Seminorm.localQuotientLinking`: local normed quotients, local Banach completions, universal
  lifts, and continuous linking operators.
- `Seminorm.IsHilbert`, `Seminorm.LocalCompletion.innerProductSpace`,
  `isHilbert_normSeminorm_euclideanSpace_fin_two`, `not_isHilbert_normSeminorm_piLp_one_fin_two`:
  Hilbert seminorms, Jordan–von Neumann inner product structures on local completions, and
  separation witnesses.

## References

* Zhen Rong, *Mixing unilateral backward shifts*, arXiv:2207.06063 (2022) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped NNReal Uniformity

/-! ### Separated uniform completion and seminorm extension -/

section SeminormCompletion

namespace Seminorm

section UniformContinuous

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E]

/-- Every continuous seminorm on a uniform additive group is uniformly continuous. -/
theorem uniformContinuous_of_continuous {q : Seminorm 𝕜 E} (hq : Continuous q) :
    UniformContinuous q :=
  q.uniformContinuous_of_continuousAt_zero hq.continuousAt

end UniformContinuous

section CompletionDef

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [UniformContinuousConstSMul 𝕜 E]

/-- The unique continuous extension of a continuous seminorm `q : Seminorm 𝕜 E` to the separated
uniform completion `UniformSpace.Completion E`. -/
noncomputable def completion (q : Seminorm 𝕜 E) (hq : Continuous q) :
    Seminorm 𝕜 (UniformSpace.Completion E) where
  toFun := UniformSpace.Completion.extension q
  map_zero' := by
    rw [← UniformSpace.Completion.coe_zero,
      UniformSpace.Completion.extension_coe (q.uniformContinuous_of_continuous hq), map_zero]
  add_le' x y := by
    have huc := q.uniformContinuous_of_continuous hq
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_le (UniformSpace.Completion.continuous_extension.comp continuous_add)
        ((UniformSpace.Completion.continuous_extension.comp continuous_fst).add
          (UniformSpace.Completion.continuous_extension.comp continuous_snd))
    | ih a b =>
      simp only [← UniformSpace.Completion.coe_add, UniformSpace.Completion.extension_coe huc]
      exact map_add_le_add q a b
  neg' x := by
    have huc := q.uniformContinuous_of_continuous hq
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (UniformSpace.Completion.continuous_extension.comp continuous_neg)
        UniformSpace.Completion.continuous_extension
    | ih a =>
      simp only [← UniformSpace.Completion.coe_neg, UniformSpace.Completion.extension_coe huc,
        map_neg_eq_map]
  smul' c x := by
    have huc := q.uniformContinuous_of_continuous hq
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (UniformSpace.Completion.continuous_extension.comp (continuous_const_smul c))
        (continuous_const.mul UniformSpace.Completion.continuous_extension)
    | ih a =>
      simp only [← UniformSpace.Completion.coe_smul, UniformSpace.Completion.extension_coe huc,
        map_smul_eq_mul]

/-- Definitional characterization of `Seminorm.completion` via
`UniformSpace.Completion.extension`. -/
theorem completion_def (q : Seminorm 𝕜 E) (hq : Continuous q) :
    (q.completion hq : UniformSpace.Completion E → ℝ) = UniformSpace.Completion.extension q := rfl

/-- The extended seminorm `q.completion hq` agrees with `q` on the canonical image of `E`. -/
@[simp, grind =]
theorem completion_coe (q : Seminorm 𝕜 E) (hq : Continuous q) (x : E) :
    q.completion hq (x : UniformSpace.Completion E) = q x :=
  UniformSpace.Completion.extension_coe (q.uniformContinuous_of_continuous hq) x

/-- The extended seminorm `q.completion hq` is continuous on `UniformSpace.Completion E`. -/
@[fun_prop]
theorem continuous_completion (q : Seminorm 𝕜 E) (hq : Continuous q) :
    Continuous (q.completion hq) :=
  UniformSpace.Completion.continuous_extension

/-- Pointwise domination between continuous seminorms extends to their completions. -/
theorem completion_le_of_le {q₁ q₂ : Seminorm 𝕜 E} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    (h : q₁ ≤ q₂) : q₁.completion hq₁ ≤ q₂.completion hq₂ := fun x ↦ by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (q₁.continuous_completion hq₁) (q₂.continuous_completion hq₂)
  | ih a => simpa only [completion_coe] using h a

end CompletionDef

end Seminorm

namespace WithSeminorms

variable {𝕜 E ι : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [UniformContinuousConstSMul 𝕜 E]

/-- If the topology of `E` is generated by a seminorm family `p`, then the topology of its
separated uniform completion `UniformSpace.Completion E` is generated by the extended seminorm
family `i ↦ (p i).completion (hp.continuous_seminorm i)`. -/
theorem completion {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) :
    WithSeminorms (fun i ↦ (p i).completion (hp.continuous_seminorm i)) := by
  let pHat : SeminormFamily 𝕜 (UniformSpace.Completion E) ι :=
    fun i ↦ (p i).completion (hp.continuous_seminorm i)
  have hpHat_cont : ∀ i, Continuous (pHat i) :=
    fun i ↦ (p i).continuous_completion (hp.continuous_seminorm i)
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun i ↦ ?_) fun U hU ↦ ?_
  · rw [← Filter.tendsto_iff_comap]
    exact (hpHat_cont i).tendsto' 0 0 (map_zero _)
  · obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hCU⟩ :=
      (closed_nhds_basis (0 : UniformSpace.Completion E)).mem_iff.mp hU
    have hC_pre : ((↑) : E → UniformSpace.Completion E) ⁻¹' C ∈ 𝓝 (0 : E) :=
      (UniformSpace.Completion.continuous_coe E).continuousAt (by simpa using hC_nhds)
    obtain ⟨⟨s, r⟩, hr, hsr⟩ := hp.hasBasis_zero_ball.mem_iff.mp hC_pre
    have hW_mem : (s.sup pHat).ball 0 r ∈ ⨅ i, (𝓝 0).comap (pHat i) := by
      rw [← pHat.filter_eq_iInf]
      exact pHat.moduleFilterBasis.toFilterBasis.mem_filter_of_mem (pHat.basisSets_mem s hr)
    refine Filter.mem_of_superset hW_mem fun x hx ↦ hCU ?_
    have hW_open : IsOpen ((s.sup pHat).ball 0 r) := by
      rw [Seminorm.ball_zero_eq_preimage_ball]
      exact Metric.isOpen_ball.preimage (Seminorm.continuous_finsetSup fun i _ ↦ hpHat_cont i)
    change x ∈ C
    rw [← hC_closed.closure_eq, mem_closure_iff_nhds]
    intro V hV
    obtain ⟨a, haV, haW⟩ :=
      (UniformSpace.Completion.denseRange_coe (α := E)).mem_nhds
        (Filter.inter_mem hV (hW_open.mem_nhds hx))
    refine ⟨(a : UniformSpace.Completion E), haV, hsr ?_⟩
    rw [Seminorm.mem_ball_zero] at haW ⊢
    refine Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_
    have hle : pHat i (a : UniformSpace.Completion E) ≤
        (s.sup pHat) (a : UniformSpace.Completion E) :=
      (Finset.le_sup (f := pHat) hi) (a : UniformSpace.Completion E)
    simpa only [pHat, Seminorm.completion_coe] using hle.trans_lt haW

/-- The separated uniform completion of a `WithSeminorms` space is `PolynormableSpace`. -/
theorem polynormableSpace_completion {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) :
    PolynormableSpace 𝕜 (UniformSpace.Completion E) :=
  hp.completion.toPolynormableSpace

end WithSeminorms

end SeminormCompletion

/-! ### Countable monotone seminorm families and Fréchet spaces -/

section FrechetSpace

/-- Every first-countable polynormable space over a normed field admits a monotone sequence of
seminorms generating its topology. -/
theorem WithSeminorms.exists_monotone_nat (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [FirstCountableTopology E] [PolynormableSpace 𝕜 E] :
    ∃ p : ℕ → Seminorm 𝕜 E, Monotone p ∧ WithSeminorms p := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 (0 : E))
  have hchoose : ∀ n : ℕ, ∃ q : Seminorm 𝕜 E, Continuous q ∧ q.ball 0 1 ⊆ U n := fun n ↦
    (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp (hU.mem n)
  choose q hq_cont hq_sub using hchoose
  let p : ℕ → Seminorm 𝕜 E := fun n ↦ (Finset.Iic n).sup q
  refine ⟨p, fun m n hmn ↦ Finset.sup_mono (Finset.Iic_subset_Iic.mpr hmn), ?_⟩
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun n ↦ ?_) fun V hV ↦ ?_
  · rw [← Filter.tendsto_iff_comap]
    exact (Seminorm.continuous_finsetSup fun k _ ↦ hq_cont k).tendsto' 0 0 (map_zero _)
  · obtain ⟨n, hn⟩ := hU.mem_iff.mp hV
    refine Filter.mem_of_superset
      (Filter.mem_iInf_of_mem n
        ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one,
          ((p n).ball_zero_eq_preimage_ball (r := 1)).symm.subset⟩) ?_
    refine Subset.trans ?_ (hq_sub n |>.trans hn)
    intro x hx
    rw [Seminorm.mem_ball_zero] at hx ⊢
    exact (Finset.le_sup (f := q) (Finset.mem_Iic.mpr le_rfl) x).trans_lt hx

/-- A **Fréchet space** over a nontrivially normed field `𝕜` is a complete, Hausdorff,
first-countable, polynormable uniform topological vector space. -/
@[mk_iff]
class IsFrechetSpace (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] : Prop where
  /-- The topology of `E` is generated by its continuous `𝕜`-seminorms. -/
  polynormableSpace : PolynormableSpace 𝕜 E
  /-- The uniformity of `E` is compatible with its additive group structure. -/
  isUniformAddGroup : IsUniformAddGroup E
  /-- `E` is first-countable (equivalently metrizable). -/
  firstCountableTopology : FirstCountableTopology E
  /-- `E` is Hausdorff. -/
  t2Space : T2Space E
  /-- `E` is complete with respect to its uniformity. -/
  completeSpace : CompleteSpace E

namespace IsFrechetSpace

/-- Every Fréchet space over `𝕜` is a `PolynormableSpace` over `𝕜`. -/
instance (priority := 100) toPolynormableSpace {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [h : IsFrechetSpace 𝕜 E] :
    PolynormableSpace 𝕜 E :=
  h.polynormableSpace

section Properties

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]

/-- A complete Hausdorff uniform additive group whose topology is generated by a countable family
of `𝕜`-seminorms is a Fréchet space. -/
theorem of_withSeminorms {ι : Type*} [Countable ι] {p : SeminormFamily 𝕜 E ι}
    (hp : WithSeminorms p) [IsUniformAddGroup E] [T2Space E] [CompleteSpace E] :
    IsFrechetSpace 𝕜 E where
  polynormableSpace := hp.toPolynormableSpace
  isUniformAddGroup := inferInstance
  firstCountableTopology := hp.firstCountableTopology
  t2Space := inferInstance
  completeSpace := inferInstance

/-- Every Fréchet space is completely metrizable. -/
theorem isCompletelyMetrizableSpace [h : IsFrechetSpace 𝕜 E] :
    TopologicalSpace.IsCompletelyMetrizableSpace E := by
  have := h.isUniformAddGroup; have := h.firstCountableTopology
  have := h.t2Space; have := h.completeSpace
  have : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  infer_instance

/-- Every Fréchet space is a Baire space. -/
theorem baireSpace [h : IsFrechetSpace 𝕜 E] : BaireSpace E := by
  have := h.isCompletelyMetrizableSpace; infer_instance

/-- Every Fréchet space is barrelled. -/
theorem barrelledSpace [h : IsFrechetSpace 𝕜 E] : BarrelledSpace 𝕜 E := by
  have := h.isUniformAddGroup; have := h.baireSpace; infer_instance

/-- Every Fréchet space over a normed `ℝ`-algebra field `𝕜` is locally convex over `ℝ`. -/
theorem locallyConvexSpace [NormedSpace ℝ 𝕜] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [IsFrechetSpace 𝕜 E] : LocallyConvexSpace ℝ E :=
  (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace

/-- Every Fréchet space admits a monotone sequence of seminorms generating its topology. -/
theorem exists_monotone_nat [h : IsFrechetSpace 𝕜 E] :
    ∃ p : ℕ → Seminorm 𝕜 E, Monotone p ∧ WithSeminorms p := by
  have := h.firstCountableTopology; exact WithSeminorms.exists_monotone_nat 𝕜 E

/-- The separated uniform completion of a space with a countable generating seminorm family is a
Fréchet space. -/
theorem completion [IsUniformAddGroup E] [UniformContinuousConstSMul 𝕜 E]
    {ι : Type*} [Countable ι] {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) :
    IsFrechetSpace 𝕜 (UniformSpace.Completion E) :=
  of_withSeminorms hp.completion

/-- A closed linear subspace of a Fréchet space is a Fréchet space. -/
theorem submodule_of_isClosed [h : IsFrechetSpace 𝕜 E] {S : Submodule 𝕜 E}
    (hS : IsClosed (S : Set E)) : IsFrechetSpace 𝕜 S := by
  have := h.isUniformAddGroup; have := h.firstCountableTopology
  have := h.t2Space; have := h.completeSpace
  have : IsUniformAddGroup S := IsUniformAddGroup.comap S.subtype.toAddMonoidHom
  have : FirstCountableTopology S := Topology.IsInducing.subtypeVal.firstCountableTopology
  have : CompleteSpace S := hS.completeSpace_coe
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end Properties

/-- Every Banach space over a nontrivially normed field is a Fréchet space. -/
theorem of_normed {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] : IsFrechetSpace 𝕜 E :=
  of_withSeminorms (norm_withSeminorms 𝕜 E)

/-- The binary product of two Fréchet spaces is a Fréchet space. -/
theorem prod {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]
    [hE : IsFrechetSpace 𝕜 E] [hF : IsFrechetSpace 𝕜 F] : IsFrechetSpace 𝕜 (E × F) := by
  have := hE.isUniformAddGroup; have := hE.firstCountableTopology
  have := hE.t2Space; have := hE.completeSpace
  have := hF.isUniformAddGroup; have := hF.firstCountableTopology
  have := hF.t2Space; have := hF.completeSpace
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- A countable product of Fréchet spaces is a Fréchet space. -/
theorem pi {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Countable ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, UniformSpace (E i)]
    [hE : ∀ i, IsFrechetSpace 𝕜 (E i)] : IsFrechetSpace 𝕜 (∀ i, E i) := by
  have : ∀ i, IsUniformAddGroup (E i) := fun i ↦ (hE i).isUniformAddGroup
  have : ∀ i, FirstCountableTopology (E i) := fun i ↦ (hE i).firstCountableTopology
  have : ∀ i, T2Space (E i) := fun i ↦ (hE i).t2Space
  have : ∀ i, CompleteSpace (E i) := fun i ↦ (hE i).completeSpace
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end IsFrechetSpace

/-- Positive nontrivial witness: `EuclideanSpace 𝕜 (Fin 2)` is a Fréchet space over `[RCLike 𝕜]`. -/
theorem isFrechetSpace_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (EuclideanSpace 𝕜 (Fin 2)) ∧ IsFrechetSpace 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
  ⟨inferInstance, IsFrechetSpace.of_normed⟩

/-- Negative nontrivial witness: `TauCeti.finiteSupportL2 𝕜` is nontrivial and not a Fréchet space
because it is incomplete in the inherited `ℓ²` norm. -/
theorem not_isFrechetSpace_finiteSupportL2 (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (TauCeti.finiteSupportL2 𝕜) ∧ ¬ IsFrechetSpace 𝕜 (TauCeti.finiteSupportL2 𝕜) := by
  refine ⟨⟨0, ⟨lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 1, ?_⟩, ?_⟩,
    fun h ↦ TauCeti.not_completeSpace_finiteSupportL2 𝕜 h.completeSpace⟩
  · rw [TauCeti.mem_finiteSupportL2_iff]
    refine (Set.finite_singleton (0 : ℕ)).subset fun n hn ↦ ?_
    by_contra hne
    have hne0 : n ≠ 0 := by simpa only [Set.mem_singleton_iff] using hne
    exact hn (by simp [lp.single_apply, Pi.single_eq_of_ne hne0])
  · intro h
    have h0 := congr_arg (fun z : TauCeti.finiteSupportL2 𝕜 ↦ (z : lp (fun _ : ℕ ↦ 𝕜) 2) 0) h
    simp [lp.single_apply] at h0

end FrechetSpace

/-! ### Local normed quotients, local Banach completions, and linking maps -/

section LocalBanach

namespace Seminorm

/-- Type copy of `E` equipped with the seminormed structure `‖x‖ = p x.toCarrier`. -/
@[ext]
structure Pre {𝕜 E : Type*} [SeminormedRing 𝕜] [AddGroup E] [SMul 𝕜 E]
    (p : Seminorm 𝕜 E) where
  /-- The underlying vector in `E`. -/
  toCarrier : E

section PreInstances

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Additive commutative group structure on `p.Pre`, transported from `E`. -/
instance Pre.instAddCommGroup (p : Seminorm 𝕜 E) : AddCommGroup p.Pre :=
  Equiv.addCommGroup (show p.Pre ≃ E from ⟨Pre.toCarrier, Pre.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- `𝕜`-module structure on `p.Pre`, transported from `E`. -/
instance Pre.instModule (p : Seminorm 𝕜 E) : Module 𝕜 p.Pre where
  smul c x := ⟨c • x.toCarrier⟩
  one_smul x := Pre.ext (one_smul 𝕜 x.toCarrier)
  mul_smul c₁ c₂ x := Pre.ext (mul_smul c₁ c₂ x.toCarrier)
  smul_zero c := Pre.ext (smul_zero c)
  smul_add c x y := Pre.ext (smul_add c x.toCarrier y.toCarrier)
  add_smul c₁ c₂ x := Pre.ext (add_smul c₁ c₂ x.toCarrier)
  zero_smul x := Pre.ext (zero_smul 𝕜 x.toCarrier)

/-- The canonical `𝕜`-linear equivalence `E ≃ₗ[𝕜] p.Pre`. -/
def toPre (p : Seminorm 𝕜 E) : E ≃ₗ[𝕜] p.Pre where
  toFun x := ⟨x⟩
  invFun x := x.toCarrier
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical `𝕜`-linear equivalence `p.Pre ≃ₗ[𝕜] E` inverse to `p.toPre`. -/
def ofPre (p : Seminorm 𝕜 E) : p.Pre ≃ₗ[𝕜] E := p.toPre.symm

@[simp, grind =]
theorem toCarrier_toPre (p : Seminorm 𝕜 E) (x : E) : (p.toPre x).toCarrier = x := rfl

@[simp, grind =]
theorem toPre_toCarrier (p : Seminorm 𝕜 E) (x : p.Pre) : p.toPre x.toCarrier = x := rfl

@[simp, grind =]
theorem ofPre_apply (p : Seminorm 𝕜 E) (x : p.Pre) : p.ofPre x = x.toCarrier := rfl

/-- Left inverse identity `p.ofPre (p.toPre x) = x`. -/
theorem ofPre_toPre (p : Seminorm 𝕜 E) (x : E) : p.ofPre (p.toPre x) = x := rfl

/-- Right inverse identity `p.toPre (p.ofPre x) = x`. -/
theorem toPre_ofPre (p : Seminorm 𝕜 E) (x : p.Pre) : p.toPre (p.ofPre x) = x := rfl

/-- Seminormed additive commutative group structure on `p.Pre` with norm `‖x‖ = p x.toCarrier`. -/
noncomputable instance Pre.instSeminormedAddCommGroup (p : Seminorm 𝕜 E) :
    SeminormedAddCommGroup p.Pre :=
  (p.comp p.ofPre.toLinearMap).toAddGroupSeminorm.toSeminormedAddCommGroup

/-- The norm on `p.Pre` is given directly by `p x.toCarrier`. -/
theorem Pre.norm_def (p : Seminorm 𝕜 E) (x : p.Pre) : ‖x‖ = p x.toCarrier := rfl

@[simp, grind =] theorem norm_toPre (p : Seminorm 𝕜 E) (x : E) : ‖p.toPre x‖ = p x := rfl

/-- When `p` is continuous on a topological additive group `E`, `p.toPre` is continuous. -/
theorem continuous_toPre [TopologicalSpace E] [IsTopologicalAddGroup E] {p : Seminorm 𝕜 E}
    (hp : Continuous p) : Continuous p.toPre := by
  refine continuous_of_continuousAt_zero p.toPre.toLinearMap ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [p.ball_mem_nhds hp hε] with x hx
  rw [Seminorm.mem_ball_zero] at hx
  simpa only [dist_zero_right, LinearEquiv.coe_toLinearMap, norm_toPre] using hx

end PreInstances

section NormedFieldLocal

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Normed `𝕜`-vector space structure on `p.Pre`. -/
instance Pre.instNormedSpace (p : Seminorm 𝕜 E) : NormedSpace 𝕜 p.Pre where
  norm_smul_le c x := (map_smul_eq_mul p c x.toCarrier).le

/-- The local normed quotient `E / ker p`, realized as `SeparationQuotient p.Pre`. -/
def LocalQuotient (p : Seminorm 𝕜 E) : Type _ := SeparationQuotient p.Pre

/-- Normed additive commutative group structure on `p.LocalQuotient`. -/
noncomputable instance LocalQuotient.instNormedAddCommGroup (p : Seminorm 𝕜 E) :
    NormedAddCommGroup p.LocalQuotient :=
  inferInstanceAs (NormedAddCommGroup (SeparationQuotient p.Pre))

/-- Normed `𝕜`-vector space structure on `p.LocalQuotient`. -/
noncomputable instance LocalQuotient.instNormedSpace (p : Seminorm 𝕜 E) :
    NormedSpace 𝕜 p.LocalQuotient :=
  inferInstanceAs (NormedSpace 𝕜 (SeparationQuotient p.Pre))

/-- Canonical quotient map `E →ₗ[𝕜] p.LocalQuotient`. -/
noncomputable def toLocalQuotient (p : Seminorm 𝕜 E) : E →ₗ[𝕜] p.LocalQuotient :=
  (SeparationQuotient.mkCLM 𝕜 p.Pre).toLinearMap.comp p.toPre.toLinearMap

/-- Definitional characterization of `p.toLocalQuotient`. -/
theorem toLocalQuotient_def (p : Seminorm 𝕜 E) (x : E) :
    p.toLocalQuotient x = SeparationQuotient.mk (p.toPre x) := rfl

/-- `p.toLocalQuotient` is surjective onto `p.LocalQuotient`. -/
theorem surjective_toLocalQuotient (p : Seminorm 𝕜 E) : Function.Surjective p.toLocalQuotient :=
  SeparationQuotient.surjective_mk.comp p.toPre.surjective

@[simp, grind =]
theorem norm_toLocalQuotient (p : Seminorm 𝕜 E) (x : E) : ‖p.toLocalQuotient x‖ = p x :=
  SeparationQuotient.norm_mk (p.toPre x)

@[simp, grind =]
theorem toLocalQuotient_eq_zero_iff {p : Seminorm 𝕜 E} {x : E} :
    p.toLocalQuotient x = 0 ↔ p x = 0 := by rw [← norm_eq_zero, norm_toLocalQuotient]

/-- When `p` is continuous on a topological additive group `E`, `p.toLocalQuotient` is
continuous. -/
theorem continuous_toLocalQuotient [TopologicalSpace E] [IsTopologicalAddGroup E]
    {p : Seminorm 𝕜 E} (hp : Continuous p) : Continuous p.toLocalQuotient :=
  SeparationQuotient.continuous_mk.comp (continuous_toPre hp)

/-- The local Banach completion `E_{(p)}`, realized as `UniformSpace.Completion p.Pre`. -/
def LocalCompletion (p : Seminorm 𝕜 E) : Type _ := UniformSpace.Completion p.Pre

/-- Normed additive commutative group structure on `p.LocalCompletion`. -/
noncomputable instance LocalCompletion.instNormedAddCommGroup (p : Seminorm 𝕜 E) :
    NormedAddCommGroup p.LocalCompletion :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion p.Pre))

/-- Normed `𝕜`-vector space structure on `p.LocalCompletion`. -/
noncomputable instance LocalCompletion.instNormedSpace (p : Seminorm 𝕜 E) :
    NormedSpace 𝕜 p.LocalCompletion :=
  inferInstanceAs (NormedSpace 𝕜 (UniformSpace.Completion p.Pre))

/-- `p.LocalCompletion` is a complete metric (hence Banach) space. -/
instance LocalCompletion.instCompleteSpace (p : Seminorm 𝕜 E) : CompleteSpace p.LocalCompletion :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion p.Pre))

/-- Canonical seminorm-preserving linear map `π_p : E →ₗ[𝕜] p.LocalCompletion`. -/
noncomputable def toLocalCompletion (p : Seminorm 𝕜 E) : E →ₗ[𝕜] p.LocalCompletion :=
  (UniformSpace.Completion.toComplL (S := 𝕜) (α := p.Pre)).toLinearMap.comp p.toPre.toLinearMap

/-- Definitional characterization of `p.toLocalCompletion`. -/
theorem toLocalCompletion_def (p : Seminorm 𝕜 E) (x : E) :
    p.toLocalCompletion x = ((p.toPre x : p.Pre) : UniformSpace.Completion p.Pre) := rfl

@[simp, grind =]
theorem norm_toLocalCompletion (p : Seminorm 𝕜 E) (x : E) : ‖p.toLocalCompletion x‖ = p x :=
  UniformSpace.Completion.norm_coe (p.toPre x)

@[simp, grind =]
theorem toLocalCompletion_eq_zero_iff {p : Seminorm 𝕜 E} {x : E} :
    p.toLocalCompletion x = 0 ↔ p x = 0 := by rw [← norm_eq_zero, norm_toLocalCompletion]

/-- The image of `p.toLocalCompletion` is dense in `p.LocalCompletion`. -/
theorem denseRange_toLocalCompletion (p : Seminorm 𝕜 E) : DenseRange p.toLocalCompletion :=
  UniformSpace.Completion.denseRange_coe.comp p.toPre.surjective.denseRange
    (UniformSpace.Completion.continuous_coe p.Pre)

/-- When `p` is continuous on a topological additive group `E`, `p.toLocalCompletion` is
continuous. -/
theorem continuous_toLocalCompletion [TopologicalSpace E] [IsTopologicalAddGroup E]
    {p : Seminorm 𝕜 E} (hp : Continuous p) : Continuous p.toLocalCompletion :=
  (UniformSpace.Completion.continuous_coe p.Pre).comp (continuous_toPre hp)

/-- Canonical dense linear isometry from the local normed quotient `p.LocalQuotient` into the
local Banach completion `p.LocalCompletion`. -/
noncomputable def localQuotientToCompletion (p : Seminorm 𝕜 E) :
    p.LocalQuotient →ₗᵢ[𝕜] p.LocalCompletion :=
  let g : p.Pre →L[𝕜] UniformSpace.Completion p.Pre :=
    UniformSpace.Completion.toComplL (S := 𝕜) (α := p.Pre)
  let f : SeparationQuotient p.Pre →L[𝕜] UniformSpace.Completion p.Pre :=
    SeparationQuotient.liftCLM g fun x y hxy ↦ by
      rw [Metric.inseparable_iff, dist_eq_norm] at hxy
      apply eq_of_sub_eq_zero
      rw [← map_sub, ← norm_eq_zero, UniformSpace.Completion.coe_toComplL,
        UniformSpace.Completion.norm_coe, hxy]
  { toLinearMap := f.toLinearMap
    norm_map' := fun x ↦ by
      obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk x
      exact UniformSpace.Completion.norm_coe y }

@[simp, grind =]
theorem localQuotientToCompletion_apply_toLocalQuotient (p : Seminorm 𝕜 E) (x : E) :
    p.localQuotientToCompletion (p.toLocalQuotient x) = p.toLocalCompletion x := rfl

/-- `p.localQuotientToCompletion` has dense range in `p.LocalCompletion`. -/
theorem denseRange_localQuotientToCompletion (p : Seminorm 𝕜 E) :
    DenseRange p.localQuotientToCompletion := by
  refine p.denseRange_toLocalCompletion.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨p.toLocalQuotient x, rfl⟩

/-- Closed-predicate induction principle on `p.LocalCompletion` along `p.toLocalCompletion`. -/
@[elab_as_elim]
theorem localCompletionInduction {p : Seminorm 𝕜 E} {motive : p.LocalCompletion → Prop}
    (x : p.LocalCompletion) (hclosed : IsClosed {y | motive y})
    (ih : ∀ a : E, motive (p.toLocalCompletion a)) : motive x :=
  UniformSpace.Completion.induction_on (p := motive) x hclosed fun y ↦ ih y.toCarrier

/-- Universal lifting of a `p`-bounded linear map `f : E →ₗ[𝕜] F` into a Banach space `F` to a
continuous linear map `p.LocalCompletion →L[𝕜] F`. -/
noncomputable def localCompletionLift {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] (p : Seminorm 𝕜 E) (f : E →ₗ[𝕜] F) (C : ℝ)
    (hf : ∀ x : E, ‖f x‖ ≤ C * p x) : p.LocalCompletion →L[𝕜] F :=
  ((f.comp p.ofPre.toLinearMap).mkContinuous C fun x ↦ hf x.toCarrier).fromCompletion

@[simp, grind =]
theorem localCompletionLift_apply_toLocalCompletion {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [CompleteSpace F] (p : Seminorm 𝕜 E) (f : E →ₗ[𝕜] F) (C : ℝ)
    (hf : ∀ x : E, ‖f x‖ ≤ C * p x) (x : E) :
    p.localCompletionLift f C hf (p.toLocalCompletion x) = f x :=
  ContinuousLinearMap.fromCompletion_apply_coe _ (p.toPre x)

/-- Pointwise norm estimate `‖p.localCompletionLift f C hf x‖ ≤ C * ‖x‖` on `p.LocalCompletion`. -/
theorem norm_localCompletionLift_apply_le {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] (p : Seminorm 𝕜 E) (f : E →ₗ[𝕜] F) (C : ℝ)
    (hf : ∀ x : E, ‖f x‖ ≤ C * p x) (x : p.LocalCompletion) :
    ‖p.localCompletionLift f C hf x‖ ≤ C * ‖x‖ := by
  induction x using p.localCompletionInduction with
  | hclosed => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a =>
    simpa only [localCompletionLift_apply_toLocalCompletion, norm_toLocalCompletion] using hf a

/-- Uniqueness of continuous linear extensions from `p.LocalCompletion` agreeing on `E`. -/
theorem localCompletionLift_unique {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] (p : Seminorm 𝕜 E) (f : E →ₗ[𝕜] F) (C : ℝ)
    (hf : ∀ x : E, ‖f x‖ ≤ C * p x) {g : p.LocalCompletion →L[𝕜] F}
    (hg : ∀ x : E, g (p.toLocalCompletion x) = f x) : g = p.localCompletionLift f C hf := by
  ext x
  induction x using p.localCompletionInduction with
  | hclosed => exact isClosed_eq g.continuous (p.localCompletionLift f C hf).continuous
  | ih a => rw [hg, localCompletionLift_apply_toLocalCompletion]

/-- Canonical continuous linear linking map `q.LocalCompletion →L[𝕜] p.LocalCompletion` induced
by a domination `p ≤ C • q`. -/
noncomputable def localLinking {p q : Seminorm 𝕜 E} {C : ℝ≥0} (hpq : p ≤ C • q) :
    q.LocalCompletion →L[𝕜] p.LocalCompletion :=
  q.localCompletionLift p.toLocalCompletion C fun x ↦ by
    rw [norm_toLocalCompletion]
    exact hpq x

@[simp, grind =]
theorem localLinking_apply_toLocalCompletion {p q : Seminorm 𝕜 E} {C : ℝ≥0} (hpq : p ≤ C • q)
    (x : E) : localLinking hpq (q.toLocalCompletion x) = p.toLocalCompletion x :=
  q.localCompletionLift_apply_toLocalCompletion p.toLocalCompletion C _ x

/-- Pointwise norm estimate `‖localLinking hpq x‖ ≤ C * ‖x‖`. -/
theorem norm_localLinking_apply_le {p q : Seminorm 𝕜 E} {C : ℝ≥0} (hpq : p ≤ C • q)
    (x : q.LocalCompletion) : ‖localLinking hpq x‖ ≤ C * ‖x‖ :=
  q.norm_localCompletionLift_apply_le p.toLocalCompletion C _ x

/-- Functorial composition of local linking maps between local Banach completions. -/
theorem localLinking_comp {p q r : Seminorm 𝕜 E} {C₁ C₂ C₃ : ℝ≥0}
    (hpq : p ≤ C₁ • q) (hqr : q ≤ C₂ • r) (hpr : p ≤ C₃ • r) :
    (localLinking hpq).comp (localLinking hqr) = localLinking hpr := by
  ext x
  induction x using r.localCompletionInduction with
  | hclosed =>
    exact isClosed_eq ((localLinking hpq).comp (localLinking hqr)).continuous
      (localLinking hpr).continuous
  | ih a =>
    simp only [ContinuousLinearMap.comp_apply, localLinking_apply_toLocalCompletion]

/-- A self-linking map on `p.LocalCompletion` equals the identity operator. -/
theorem localLinking_id {p : Seminorm 𝕜 E} {C : ℝ≥0} (hpp : p ≤ C • p) :
    localLinking hpp = ContinuousLinearMap.id 𝕜 p.LocalCompletion := by
  ext x
  induction x using p.localCompletionInduction with
  | hclosed => exact isClosed_eq (localLinking hpp).continuous continuous_id
  | ih a => simp only [localLinking_apply_toLocalCompletion, ContinuousLinearMap.id_apply]

/-- Contractive linking map `J_{p, q} : q.LocalCompletion →L[𝕜] p.LocalCompletion` induced by
`p ≤ q`. -/
noncomputable def localLinkingOfLe {p q : Seminorm 𝕜 E} (hpq : p ≤ q) :
    q.LocalCompletion →L[𝕜] p.LocalCompletion :=
  localLinking (C := 1) (by simpa only [one_smul] using hpq)

@[simp, grind =]
theorem localLinkingOfLe_apply_toLocalCompletion {p q : Seminorm 𝕜 E} (hpq : p ≤ q) (x : E) :
    localLinkingOfLe hpq (q.toLocalCompletion x) = p.toLocalCompletion x :=
  localLinking_apply_toLocalCompletion _ x

/-- Pointwise contractivity `‖localLinkingOfLe hpq x‖ ≤ ‖x‖`. -/
theorem norm_localLinkingOfLe_apply_le {p q : Seminorm 𝕜 E} (hpq : p ≤ q)
    (x : q.LocalCompletion) : ‖localLinkingOfLe hpq x‖ ≤ ‖x‖ := by
  induction x using q.localCompletionInduction with
  | hclosed => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a =>
    rw [localLinkingOfLe_apply_toLocalCompletion, norm_toLocalCompletion, norm_toLocalCompletion]
    exact hpq a

/-- Functorial composition of contractive linking maps `localLinkingOfLe`. -/
theorem localLinkingOfLe_comp {p q r : Seminorm 𝕜 E} (hpq : p ≤ q) (hqr : q ≤ r) :
    (localLinkingOfLe hpq).comp (localLinkingOfLe hqr) = localLinkingOfLe (hpq.trans hqr) :=
  localLinking_comp _ _ _

/-- The contractive self-linking map `localLinkingOfLe le_rfl` is the identity operator. -/
theorem localLinkingOfLe_refl (p : Seminorm 𝕜 E) :
    localLinkingOfLe (le_refl p) = ContinuousLinearMap.id 𝕜 p.LocalCompletion :=
  localLinking_id _

/-- Canonical continuous linear linking map `q.LocalQuotient →L[𝕜] p.LocalQuotient` induced by
`p ≤ C • q`. -/
noncomputable def localQuotientLinking {p q : Seminorm 𝕜 E} {C : ℝ≥0} (hpq : p ≤ C • q) :
    q.LocalQuotient →L[𝕜] p.LocalQuotient :=
  let f : q.Pre →L[𝕜] p.LocalQuotient :=
    (p.toLocalQuotient.comp q.ofPre.toLinearMap).mkContinuous C fun x ↦ by
      change ‖p.toLocalQuotient x.toCarrier‖ ≤ (C : ℝ) * q x.toCarrier
      rw [norm_toLocalQuotient]
      exact hpq x.toCarrier
  SeparationQuotient.liftCLM f fun x y hxy ↦ by
    rw [Metric.inseparable_iff, dist_eq_norm] at hxy
    apply eq_of_sub_eq_zero
    rw [← map_sub, ← norm_eq_zero]
    change ‖p.toLocalQuotient (x - y).toCarrier‖ = 0
    rw [norm_toLocalQuotient]
    have hle : p (x - y).toCarrier ≤ (C : ℝ) * q (x - y).toCarrier := hpq (x - y).toCarrier
    have hq0 : q (x - y).toCarrier = 0 := hxy
    rw [hq0, mul_zero] at hle
    exact le_antisymm hle (apply_nonneg p _)

@[simp, grind =]
theorem localQuotientLinking_apply_toLocalQuotient {p q : Seminorm 𝕜 E} {C : ℝ≥0}
    (hpq : p ≤ C • q) (x : E) :
    localQuotientLinking hpq (q.toLocalQuotient x) = p.toLocalQuotient x := rfl

/-- Pointwise norm estimate `‖localQuotientLinking hpq x‖ ≤ C * ‖x‖`. -/
theorem norm_localQuotientLinking_apply_le {p q : Seminorm 𝕜 E} {C : ℝ≥0} (hpq : p ≤ C • q)
    (x : q.LocalQuotient) : ‖localQuotientLinking hpq x‖ ≤ C * ‖x‖ := by
  obtain ⟨y, rfl⟩ := q.surjective_toLocalQuotient x
  rw [localQuotientLinking_apply_toLocalQuotient, norm_toLocalQuotient, norm_toLocalQuotient]
  exact hpq y

/-- The quotient linking map commutes with the canonical inclusions into local Banach
completions. -/
theorem localQuotientToCompletion_comp_localQuotientLinking {p q : Seminorm 𝕜 E} {C : ℝ≥0}
    (hpq : p ≤ C • q) (x : q.LocalQuotient) :
    p.localQuotientToCompletion (localQuotientLinking hpq x) =
      localLinking hpq (q.localQuotientToCompletion x) := by
  obtain ⟨y, rfl⟩ := q.surjective_toLocalQuotient x
  simp only [localQuotientLinking_apply_toLocalQuotient,
    localQuotientToCompletion_apply_toLocalQuotient, localLinking_apply_toLocalCompletion]

end NormedFieldLocal

section OperatorNormBounds

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Operator norm bound `‖p.localCompletionLift f C hf‖ ≤ C` for `0 ≤ C`. -/
theorem norm_localCompletionLift_le {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] (p : Seminorm 𝕜 E) (f : E →ₗ[𝕜] F) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x : E, ‖f x‖ ≤ C * p x) : ‖p.localCompletionLift f C hf‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (p.norm_localCompletionLift_apply_le f C hf)

/-- Operator norm bound `‖localLinking hpq‖ ≤ C`. -/
theorem norm_localLinking_le {p q : Seminorm 𝕜 E} {C : ℝ≥0} (hpq : p ≤ C • q) :
    ‖localLinking hpq‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg (norm_localLinking_apply_le hpq)

/-- Operator norm bound `‖localLinkingOfLe hpq‖ ≤ 1`. -/
theorem norm_localLinkingOfLe_le {p q : Seminorm 𝕜 E} (hpq : p ≤ q) :
    ‖localLinkingOfLe hpq‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_localLinkingOfLe_apply_le hpq x

/-- Operator norm bound `‖localQuotientLinking hpq‖ ≤ C`. -/
theorem norm_localQuotientLinking_le {p q : Seminorm 𝕜 E} {C : ℝ≥0} (hpq : p ≤ C • q) :
    ‖localQuotientLinking hpq‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg (norm_localQuotientLinking_apply_le hpq)

end OperatorNormBounds

/-! ### Hilbert seminorms and inner product structures on local completions -/

section HilbertSeminorm

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- A seminorm `p` on `E` is a **Hilbert seminorm** (`p.IsHilbert`) if it satisfies the
parallelogram identity `p (x + y)^2 + p (x - y)^2 = 2 * (p x^2 + p y^2)` for all `x, y : E`. -/
def IsHilbert (p : Seminorm 𝕜 E) : Prop :=
  ∀ x y : E, p (x + y) * p (x + y) + p (x - y) * p (x - y) = 2 * (p x * p x + p y * p y)

/-- Definitional unfolding of `Seminorm.IsHilbert`. -/
theorem isHilbert_def (p : Seminorm 𝕜 E) :
    p.IsHilbert =
      (∀ x y : E, p (x + y) * p (x + y) + p (x - y) * p (x - y) = 2 * (p x * p x + p y * p y)) :=
  rfl

/-- Characterization of `Seminorm.IsHilbert` via the parallelogram identity. -/
@[simp, grind =]
theorem isHilbert_iff {p : Seminorm 𝕜 E} :
    p.IsHilbert ↔
      ∀ x y : E, p (x + y) * p (x + y) + p (x - y) * p (x - y) = 2 * (p x * p x + p y * p y) :=
  Iff.rfl

end HilbertSeminorm

/-- **Jordan–von Neumann local Hilbert completion**: if `p : Seminorm 𝕜 E` is a Hilbert seminorm
over `[RCLike 𝕜]`, then its local Banach completion `p.LocalCompletion` carries a compatible
`InnerProductSpace 𝕜` structure. -/
@[instance_reducible]
noncomputable def LocalCompletion.innerProductSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {p : Seminorm 𝕜 E} (hp : p.IsHilbert) :
    InnerProductSpace 𝕜 p.LocalCompletion :=
  InnerProductSpace.ofNorm (𝕜 := 𝕜) (E := p.LocalCompletion) fun x y ↦ by
    induction x using p.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a =>
      induction y using p.localCompletionInduction with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih b =>
        rw [← map_add, ← map_sub, norm_toLocalCompletion, norm_toLocalCompletion,
          norm_toLocalCompletion, norm_toLocalCompletion]
        exact hp a b

end Seminorm

/-- Positive witness for `Seminorm.IsHilbert`: the Euclidean norm seminorm on
`EuclideanSpace ℝ (Fin 2)` satisfies the parallelogram identity. -/
theorem isHilbert_normSeminorm_euclideanSpace_fin_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))).IsHilbert :=
  ⟨inferInstance, fun x y ↦ parallelogram_law_with_norm_mul ℝ x y⟩

/-- Negative witness for `Seminorm.IsHilbert`: the `ℓ¹` norm seminorm on
`PiLp 1 (fun _ : Fin 2 ↦ ℝ)` violates the parallelogram identity. -/
theorem not_isHilbert_normSeminorm_piLp_one_fin_two :
    Nontrivial (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) ∧
      ¬ (normSeminorm ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ))).IsHilbert := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  let x : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
  let y : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![0, 1]
  have hxy := h x y
  have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  simp only [coe_normSeminorm, PiLp.norm_eq_sum h1, ENNReal.toReal_one, Real.rpow_one, one_div,
    inv_one, Fin.sum_univ_two] at hxy
  norm_num [x, y] at hxy

end LocalBanach
